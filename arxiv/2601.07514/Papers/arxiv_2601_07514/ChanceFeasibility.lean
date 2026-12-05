module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Garbelli, "Data-Driven Stochastic
   VRP: Integration of Forecast Duration into Optimization for Utility Workforce Management",
   arXiv:2601.07514 (v1), https://arxiv.org/abs/2601.07514. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import Papers.arxiv_2601_07514.ScheduleCorrespondence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Sub-Gaussian Chance Feasibility, Buffer Calibration, and Conformal Route Coverage

This module formalizes sub-Gaussian residual concentration, route- and fleet-level chance
feasibility via `subgaussianRouteBuffer` (`arXiv:2601.07514v1`, Proposition 3.1), adaptive
conservatism and subadditive risk pooling across routes, and distribution-free Bonferroni conformal
route coverage (Remark 3.1) bridged to `Statistics.split_conformal_coverage_ge`.

## Main declarations

- `Papers.arxiv_2601_07514.integral_eq_zero_of_hasSubgaussianMGF`,
  `Papers.arxiv_2601_07514.subgaussian_route_residual_tail_le`,
  `Papers.arxiv_2601_07514.route_chance_feasibility_of_subgaussian_buffer`,
  `Papers.arxiv_2601_07514.activeEndTime_chance_feasibility_tight`,
  `Papers.arxiv_2601_07514.activeEndTime_chance_feasibility_of_subgaussian_buffer`,
  `Papers.arxiv_2601_07514.windowedEndTime_chance_feasibility_on_event`,
  `Papers.arxiv_2601_07514.windowedEndTime_chance_feasibility_of_prob_noWait`,
  `Papers.arxiv_2601_07514.windowedEndTime_chance_feasibility_of_ae_noWait`,
  `Papers.arxiv_2601_07514.windowedEndTime_chance_feasibility_of_subgaussian_buffer`,
  `Papers.arxiv_2601_07514.realizedSchedule`,
  `Papers.arxiv_2601_07514.realizedSchedule_span_eq_windowedEndTime_sub`,
  `Papers.arxiv_2601_07514.scheduleOfRoutes_span_chance_feasibility_on_event`,
  `Papers.arxiv_2601_07514.scheduleOfRoutes_span_chance_feasibility_of_prob_noWait`,
  `Papers.arxiv_2601_07514.scheduleOfRoutes_span_chance_feasibility_of_noWait`,
  `Papers.arxiv_2601_07514.fleet_chance_feasibility_of_subgaussian_buffers`,
  `Papers.arxiv_2601_07514.isFeasibleCapacitatedStochCVRPTW_scheduleOfRoutes`:
  zero-mean property, residual concentration, and route/fleet/CVRPTW chance feasibility under
  `subgaussianRouteBuffer`.
- `Papers.arxiv_2601_07514.subgaussianRouteBuffer_mono_variance`,
  `Papers.arxiv_2601_07514.subgaussianRouteBuffer_anti_alpha`,
  `Papers.arxiv_2601_07514.subgaussianRouteBuffer_append_le`,
  `Papers.arxiv_2601_07514.subgaussianRouteBuffer_append_lt`:
  variance monotonicity, risk-level calibration, and subadditive risk pooling.
- `Papers.arxiv_2601_07514.conformal_route_coverage_of_bonferroni`,
  `Papers.arxiv_2601_07514.route_chance_feasibility_of_conformal_buffer`,
  `Papers.arxiv_2601_07514.split_conformal_route_coverage_of_bonferroni`,
  `Papers.arxiv_2601_07514.subgaussianRouteBuffer_le_bonferroni_conformalRouteBuffer`:
  Bonferroni conformal route coverage, split-conformal coverage instantiation, and comparison with
  the sub-Gaussian buffer.

## Source correspondence

From `manuscript.tex` (`arXiv:2601.07514v1`):

- Residual concentration (lines 257–260) & `\label{eq:sg-buffer}` (line 263):
  `integral_eq_zero_of_hasSubgaussianMGF`, `subgaussian_route_residual_tail_le`.
- `\label{prop3.1}` (Proposition 3.1, lines 268–281):
  `route_chance_feasibility_of_subgaussian_buffer`,
  `activeEndTime_chance_feasibility_tight`,
  `activeEndTime_chance_feasibility_of_subgaussian_buffer`,
  `windowedEndTime_chance_feasibility_on_event`,
  `windowedEndTime_chance_feasibility_of_prob_noWait`,
  `windowedEndTime_chance_feasibility_of_ae_noWait`,
  `windowedEndTime_chance_feasibility_of_subgaussian_buffer`,
  `realizedSchedule`, `realizedSchedule_span_eq_windowedEndTime_sub`,
  `scheduleOfRoutes_span_chance_feasibility_on_event`,
  `scheduleOfRoutes_span_chance_feasibility_of_prob_noWait`,
  `scheduleOfRoutes_span_chance_feasibility_of_noWait`,
  `fleet_chance_feasibility_of_subgaussian_buffers`,
  `isFeasibleStochCVRPTW_scheduleOfRoutes_of_subgaussian_buffers`,
  `isFeasibleCapacitatedStochCVRPTW_scheduleOfRoutes`.
- Adaptive conservatism & risk calibration (lines 263, 640–655, 1094):
  `subgaussianRouteBuffer_mono_variance`, `subgaussianRouteBuffer_lt_of_variance_lt`,
  `subgaussianRouteBuffer_anti_alpha`, `subgaussianRouteBuffer_lt_of_alpha_lt`,
  `subgaussianRouteBuffer_append_le`, `subgaussianRouteBuffer_append_lt`.
- Remark 3.1 (lines 286–293): `conformal_route_coverage_of_bonferroni`,
  `route_chance_feasibility_of_conformal_buffer`,
  `split_conformal_route_coverage_of_bonferroni`,
  `subgaussianRouteBuffer_le_bonferroni_conformalRouteBuffer`,
  `subgaussianRouteBuffer_lt_bonferroni_conformalRouteBuffer`.
-/

public section

namespace Papers.arxiv_2601_07514

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-! ### Sub-Gaussian residual concentration and route chance feasibility -/

/-- Any random variable with a sub-Gaussian moment-generating function under a probability measure
automatically has zero expectation. -/
theorem integral_eq_zero_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c P) :
    ∫ ω, X ω ∂P = 0 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X P) := by simp [h.integrableExpSet_eq_univ]
  have hcgf_diff : DifferentiableAt ℝ (cgf X P) 0 := (analyticAt_cgf h0).differentiableAt
  have hquad : HasDerivAt (fun t : ℝ ↦ (c : ℝ) * t ^ 2 / 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (c : ℝ)).div_const 2
  have hsub : HasDerivAt (fun t : ℝ ↦ (c : ℝ) * t ^ 2 / 2 - cgf X P t)
      (0 - deriv (cgf X P) 0) 0 := hquad.sub hcgf_diff.hasDerivAt
  have hmin : IsLocalMin (fun t : ℝ ↦ (c : ℝ) * t ^ 2 / 2 - cgf X P t) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simp [sub_nonneg, h.cgf_le t]
  have hd0 : deriv (cgf X P) 0 = 0 := by linarith [hmin.hasDerivAt_eq_zero hsub]
  rwa [deriv_cgf_zero h0, probReal_univ, div_one] at hd0

/-- Decomposition of cumulative stochastic service time along `R` into deterministic point-forecast
sum plus cumulative residual sum. -/
theorem routeServiceSum_serviceDuration {N Ω : Type*} (μ : N → ℝ) (ε : N → Ω → ℝ)
    (R : List N) (ω : Ω) :
    routeServiceSum (serviceDuration μ ε) R ω =
      routeMeanService μ R + (R.map fun i ↦ ε i ω).sum := by
  induction R with
  | nil => simp
  | cons i rest ih =>
    simp only [routeServiceSum_cons, serviceDuration_apply, routeMeanService_cons,
      List.map_cons, List.sum_cons, ih]; ring

/-- Decomposition of realized stochastic route duration into `routeDeterministicDuration` plus
cumulative residual sum. -/
theorem stochasticRouteDuration_serviceDuration {N Ω : Type*} (μ : N → ℝ) (ε : N → Ω → ℝ)
    (t : DepotVertex N → DepotVertex N → ℝ) (R : List N) (ω : Ω) :
    stochasticRouteDuration (serviceDuration μ ε) t R ω =
      routeDeterministicDuration μ t R + (R.map fun i ↦ ε i ω).sum := by
  rw [stochasticRouteDuration_apply, routeDeterministicDuration_apply,
    routeServiceSum_serviceDuration]; ring

/-- Upper-tail concentration inequality for cumulative sub-Gaussian residuals along a
duplicate-free customer route `R`. -/
theorem subgaussian_route_residual_tail_le {N Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {R : List N}
    (hR : R.Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ i ∈ R, HasSubgaussianMGF (ε i) (σSq i) P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ (R.map fun i ↦ ε i ω).sum} ≤
      Real.exp (-u ^ 2 / (2 * (routeProxyVariance σSq R : ℝ))) := by
  classical
  have hset : {ω | u ≤ (R.map fun i ↦ ε i ω).sum} = {ω | u ≤ ∑ i ∈ R.toFinset, ε i ω} := by
    ext ω; simp [List.sum_toFinset (fun i ↦ ε i ω) hR]
  have hvar : ∑ i ∈ R.toFinset, σSq i = routeProxyVariance σSq R := by
    rw [routeProxyVariance_def, List.sum_toFinset σSq hR]
  rw [hset, ← hvar]
  exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep
    (fun i hi ↦ h_subG i (List.mem_toFinset.mp hi)) hu

/-- Sufficient condition for route-level shift chance feasibility: if deterministic route duration
plus `subgaussianRouteBuffer σSq α R` does not exceed shift limit `H`, then the route satisfies
`IsRouteChanceFeasible` at risk level `α`. -/
theorem route_chance_feasibility_of_subgaussian_buffer {N Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : N → ℝ} {ε : N → Ω → ℝ}
    {t : DepotVertex N → DepotVertex N → ℝ} {σSq : N → ℝ≥0} {H α : ℝ} {R : List N}
    (hR : R.Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ i ∈ R, HasSubgaussianMGF (ε i) (σSq i) P) (hα : α ∈ Set.Ioc 0 1)
    (h_buf : routeMeanService μ R + routeTravelTime t R +
      subgaussianRouteBuffer σSq α R ≤ H) :
    IsRouteChanceFeasible P (serviceDuration μ ε) t H α R := by
  classical
  rw [isRouteChanceFeasible_iff]
  let buf := subgaussianRouteBuffer σSq α R
  let Z : Ω → ℝ := fun ω ↦ (R.map fun i ↦ ε i ω).sum
  have hsub_event : {ω | Z ω ≤ buf} ⊆
      {ω | stochasticRouteDuration (serviceDuration μ ε) t R ω ≤ H} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, stochasticRouteDuration_serviceDuration,
      routeDeterministicDuration_apply]
    change Z ω ≤ buf at hω; linarith
  refine le_trans ?_ (measureReal_mono hsub_event)
  have hZ_eq : Z = fun ω ↦ ∑ i ∈ R.toFinset, ε i ω := by
    ext ω; exact (List.sum_toFinset (fun i ↦ ε i ω) hR).symm
  have hvar_eq : ∑ i ∈ R.toFinset, σSq i = routeProxyVariance σSq R := by
    rw [routeProxyVariance_def, List.sum_toFinset σSq hR]
  have hZ_subG : HasSubgaussianMGF Z (routeProxyVariance σSq R) P := by
    rw [hZ_eq, ← hvar_eq]
    exact HasSubgaussianMGF.sum_of_iIndepFun h_indep
      fun i hi ↦ h_subG i (List.mem_toFinset.mp hi)
  by_cases hV : routeProxyVariance σSq R = 0
  · rw [hV] at hZ_subG
    have h_ae_univ : ({ω | Z ω ≤ buf} : Set Ω) =ᵐ[P] Set.univ := by
      filter_upwards [hZ_subG.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      simp [hω, subgaussianRouteBuffer_nonneg σSq α R, buf]
    rw [measureReal_congr h_ae_univ, probReal_univ]; linarith [hα.1]
  · have hV_pos : 0 < (routeProxyVariance σSq R : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hV)
    have hcompl := measureReal_compl₀ (μ := P)
      (hZ_subG.aemeasurable.nullMeasurable (measurableSet_Iic (a := buf)))
    rw [probReal_univ] at hcompl
    have hsub_compl : ({ω | Z ω ≤ buf}ᶜ : Set Ω) ⊆ {ω | buf ≤ Z ω} := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢; exact hω.le
    have htail_compl : P.real {ω | Z ω ≤ buf}ᶜ ≤
        Real.exp (-buf ^ 2 / (2 * (routeProxyVariance σSq R : ℝ))) :=
      (measureReal_mono hsub_compl).trans
        (subgaussian_route_residual_tail_le hR h_indep h_subG
          (subgaussianRouteBuffer_nonneg σSq α R))
    have hlog_nonneg : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα.1 hα.2)
    have hbuf_sq : buf ^ 2 = 2 * (routeProxyVariance σSq R : ℝ) * Real.log (1 / α) := by
      dsimp [buf]; rw [subgaussianRouteBuffer_def, Real.sq_sqrt]; positivity
    have h2V : (2 * (routeProxyVariance σSq R : ℝ)) ≠ 0 := by positivity
    have hdiv : -buf ^ 2 / (2 * (routeProxyVariance σSq R : ℝ)) = Real.log α := by
      rw [hbuf_sq, one_div, Real.log_inv]; field_simp [h2V]
    rw [hdiv, Real.exp_log hα.1] at htail_compl
    change P.real {ω | Z ω ≤ buf}ᶜ = 1 - P.real {ω | Z ω ≤ buf} at hcompl
    linarith

/-- Tight waiting-free realized shift-span route chance feasibility at the exact
deterministic-plus-buffer threshold
`routeMeanService μ R + routeTravelTime t R + subgaussianRouteBuffer σSq α R`. -/
theorem activeEndTime_chance_feasibility_tight {N Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : N → ℝ} {ε : N → Ω → ℝ}
    {t : DepotVertex N → DepotVertex N → ℝ} {σSq : N → ℝ≥0} {α : ℝ} (t₀ : ℝ) {R : List N}
    (hR : R.Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ i ∈ R, HasSubgaussianMGF (ε i) (σSq i) P) (hα : α ∈ Set.Ioc 0 1) :
    1 - α ≤
      P.real {ω | activeEndTime (fun i ↦ serviceDuration μ ε i ω) t t₀ R - t₀ ≤
        routeMeanService μ R + routeTravelTime t R + subgaussianRouteBuffer σSq α R} := by
  have h := route_chance_feasibility_of_subgaussian_buffer (μ := μ) (t := t)
    hR h_indep h_subG hα le_rfl
  rw [isRouteChanceFeasible_iff] at h
  simpa only [activeEndTime_sub_start_stoch] using h

/-- Waiting-free realized shift-span route chance feasibility: under the
deterministic-plus-buffer bound against `net.shiftLimit k`,
`activeEndTime - t₀ ≤ net.shiftLimit k` holds with probability at least `1 - α`. -/
theorem activeEndTime_chance_feasibility_of_subgaussian_buffer {N K Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (net : CVRPTWNetwork N K)
    (k : K) {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : ℝ} (t₀ : ℝ) {R : List N}
    (hR : R.Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ i ∈ R, HasSubgaussianMGF (ε i) (σSq i) P) (hα : α ∈ Set.Ioc 0 1)
    (h_buf : routeMeanService μ R + routeTravelTime net.travelTime R +
      subgaussianRouteBuffer σSq α R ≤ net.shiftLimit k) :
    1 - α ≤
      P.real {ω | activeEndTime (fun i ↦ serviceDuration μ ε i ω) net.travelTime t₀ R - t₀ ≤
        net.shiftLimit k} := by
  have h := route_chance_feasibility_of_subgaussian_buffer hR h_indep h_subG hα h_buf
  rw [isRouteChanceFeasible_iff] at h
  simpa only [activeEndTime_sub_start_stoch] using h

private lemma nullMeasurableSet_activeEndTime_le {N Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : N → ℝ} {ε : N → Ω → ℝ} {t : DepotVertex N → DepotVertex N → ℝ}
    {σSq : N → ℝ≥0} (t₀ H : ℝ) {R : List N} (hR : R.Nodup)
    (h_subG : ∀ i ∈ R, HasSubgaussianMGF (ε i) (σSq i) P) :
    NullMeasurableSet
      {ω | activeEndTime (fun i ↦ serviceDuration μ ε i ω) t t₀ R - t₀ ≤ H} P := by
  classical
  have h_ae : AEMeasurable (fun ω ↦ ∑ i ∈ R.toFinset, ε i ω) P := by
    have hsum : (fun ω ↦ ∑ i ∈ R.toFinset, ε i ω) = ∑ i ∈ R.toFinset, ε i := by
      ext ω; simp
    rw [hsum]
    exact Finset.aemeasurable_sum R.toFinset fun i hi ↦
      (h_subG i (List.mem_toFinset.mp hi)).aemeasurable
  have h_sum_ae :
      AEMeasurable (fun ω ↦ activeEndTime (fun i ↦ serviceDuration μ ε i ω) t t₀ R - t₀) P := by
    have heq : (fun ω ↦ activeEndTime (fun i ↦ serviceDuration μ ε i ω) t t₀ R - t₀) =
        fun ω ↦ routeDeterministicDuration μ t R + ∑ i ∈ R.toFinset, ε i ω := by
      ext ω
      rw [activeEndTime_sub_start_stoch, stochasticRouteDuration_serviceDuration,
        List.sum_toFinset (fun i ↦ ε i ω) hR]
    rw [heq]
    exact h_ae.const_add _
  exact h_sum_ae.nullMeasurable measurableSet_Iic

/-- Event-restricted time-window-clamped shift-span route chance feasibility: whenever
`IsRouteNoWait` holds on an arbitrary event `E : Set Ω`, both `E ∩ {ω | windowedEndTime ...}`
and `{ω | windowedEndTime ...}` have probability at least `P.real E - α`. -/
theorem windowedEndTime_chance_feasibility_on_event {N K Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : ℝ} (k : K) (t₀ : ℝ) {R : List N}
    (E : Set Ω) (hR : R.Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ i ∈ R, HasSubgaussianMGF (ε i) (σSq i) P) (hα : α ∈ Set.Ioc 0 1)
    (h_noWait : ∀ ω ∈ E, IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) t₀ R)
    (h_buf : routeMeanService μ R + routeTravelTime net.travelTime R +
      subgaussianRouteBuffer σSq α R ≤ net.shiftLimit k) :
    P.real E - α ≤
      P.real (E ∩ {ω | windowedEndTime net (fun i ↦ serviceDuration μ ε i ω) t₀ R - t₀ ≤
        net.shiftLimit k}) := by
  let A : Set Ω :=
    {ω | activeEndTime (fun i ↦ serviceDuration μ ε i ω) net.travelTime t₀ R - t₀ ≤
      net.shiftLimit k}
  let B : Set Ω :=
    {ω | windowedEndTime net (fun i ↦ serviceDuration μ ε i ω) t₀ R - t₀ ≤ net.shiftLimit k}
  have hA_prob : 1 - α ≤ P.real A :=
    activeEndTime_chance_feasibility_of_subgaussian_buffer net k t₀ hR h_indep h_subG hα h_buf
  have hA_null : NullMeasurableSet A P :=
    nullMeasurableSet_activeEndTime_le t₀ (net.shiftLimit k) hR h_subG
  have hA_compl : P.real Aᶜ ≤ α := by
    have hc := measureReal_compl₀ (μ := P) hA_null
    rw [probReal_univ] at hc
    linarith
  have hdiff : P.real (E \ A) ≤ α :=
    (measureReal_mono (fun _ (hω : _ ∈ E \ A) ↦ hω.2)).trans hA_compl
  have hsplit : P.real (E ∩ A) + P.real (E \ A) = P.real E := by
    have hm := measure_inter_add_sdiff₀ E hA_null
    have hfin₁ : P (E ∩ A) ≠ ⊤ := measure_ne_top P _
    have hfin₂ : P (E \ A) ≠ ⊤ := measure_ne_top P _
    have hreal := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add hfin₁ hfin₂] at hreal
    exact hreal
  have h_inter_eq : E ∩ B = E ∩ A := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, A]
    constructor
    · rintro ⟨hωE, hωB⟩
      exact ⟨hωE, by rwa [← windowedEndTime_eq_activeEndTime_of_noWait net _ t₀ (h_noWait ω hωE)]⟩
    · rintro ⟨hωE, hωA⟩
      exact ⟨hωE, by rwa [windowedEndTime_eq_activeEndTime_of_noWait net _ t₀ (h_noWait ω hωE)]⟩
  rw [h_inter_eq]
  linarith

/-- Marginal lower bound `P.real E - α ≤ P.real {ω | windowedEndTime ... - t₀ ≤ net.shiftLimit k}`
derived from `windowedEndTime_chance_feasibility_on_event`. -/
theorem windowedEndTime_chance_feasibility_of_event {N K Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : ℝ} (k : K) (t₀ : ℝ) {R : List N}
    (E : Set Ω) (hR : R.Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ i ∈ R, HasSubgaussianMGF (ε i) (σSq i) P) (hα : α ∈ Set.Ioc 0 1)
    (h_noWait : ∀ ω ∈ E, IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) t₀ R)
    (h_buf : routeMeanService μ R + routeTravelTime net.travelTime R +
      subgaussianRouteBuffer σSq α R ≤ net.shiftLimit k) :
    P.real E - α ≤
      P.real {ω | windowedEndTime net (fun i ↦ serviceDuration μ ε i ω) t₀ R - t₀ ≤
        net.shiftLimit k} :=
  (windowedEndTime_chance_feasibility_on_event k t₀ E hR h_indep h_subG hα h_noWait h_buf).trans
    (measureReal_mono Set.inter_subset_right)

/-- Probabilistic no-wait time-window-clamped shift-span route chance feasibility: when
`IsRouteNoWait` holds with probability at least `1 - β`, `windowedEndTime - t₀ ≤ net.shiftLimit k`
holds with probability at least `1 - (α + β)`. -/
theorem windowedEndTime_chance_feasibility_of_prob_noWait {N K Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α β : ℝ} (k : K) (t₀ : ℝ) {R : List N}
    (hR : R.Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ i ∈ R, HasSubgaussianMGF (ε i) (σSq i) P) (hα : α ∈ Set.Ioc 0 1)
    (h_noWait : 1 - β ≤ P.real {ω | IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) t₀ R})
    (h_buf : routeMeanService μ R + routeTravelTime net.travelTime R +
      subgaussianRouteBuffer σSq α R ≤ net.shiftLimit k) :
    1 - (α + β) ≤
      P.real {ω | windowedEndTime net (fun i ↦ serviceDuration μ ε i ω) t₀ R - t₀ ≤
        net.shiftLimit k} := by
  have hev := windowedEndTime_chance_feasibility_of_event k t₀
    {ω | IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) t₀ R}
    hR h_indep h_subG hα (fun _ hω ↦ hω) h_buf
  linarith

/-- Almost-everywhere no-wait time-window-clamped shift-span route chance feasibility: when
`IsRouteNoWait` holds `P`-almost everywhere, `windowedEndTime - t₀ ≤ net.shiftLimit k` holds with
probability at least `1 - α`. -/
theorem windowedEndTime_chance_feasibility_of_ae_noWait {N K Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : ℝ} (k : K) (t₀ : ℝ) {R : List N}
    (hR : R.Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ i ∈ R, HasSubgaussianMGF (ε i) (σSq i) P) (hα : α ∈ Set.Ioc 0 1)
    (h_noWait : ∀ᵐ ω ∂P, IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) t₀ R)
    (h_buf : routeMeanService μ R + routeTravelTime net.travelTime R +
      subgaussianRouteBuffer σSq α R ≤ net.shiftLimit k) :
    1 - α ≤
      P.real {ω | windowedEndTime net (fun i ↦ serviceDuration μ ε i ω) t₀ R - t₀ ≤
        net.shiftLimit k} := by
  have hE_ae :
      {ω | IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) t₀ R} =ᵐ[P] Set.univ := by
    filter_upwards [h_noWait] with ω hω
    exact ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
  have hE_prob :
      1 - (0 : ℝ) ≤ P.real {ω | IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) t₀ R} := by
    rw [measureReal_congr hE_ae, probReal_univ, sub_zero]
  simpa using windowedEndTime_chance_feasibility_of_prob_noWait k t₀ hR h_indep h_subG hα
    hE_prob h_buf

/-- Time-window-clamped shift-span route chance feasibility: when arrival at every customer
occurs at or after `earliestStart` across all realizations (`IsRouteNoWait`),
`windowedEndTime - t₀ ≤ net.shiftLimit k` holds with probability at least `1 - α`. -/
theorem windowedEndTime_chance_feasibility_of_subgaussian_buffer {N K Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : ℝ} (k : K) (t₀ : ℝ) {R : List N}
    (hR : R.Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ i ∈ R, HasSubgaussianMGF (ε i) (σSq i) P) (hα : α ∈ Set.Ioc 0 1)
    (h_noWait : ∀ ω, IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) t₀ R)
    (h_buf : routeMeanService μ R + routeTravelTime net.travelTime R +
      subgaussianRouteBuffer σSq α R ≤ net.shiftLimit k) :
    1 - α ≤
      P.real {ω | windowedEndTime net (fun i ↦ serviceDuration μ ε i ω) t₀ R - t₀ ≤
        net.shiftLimit k} :=
  windowedEndTime_chance_feasibility_of_ae_noWait k t₀ hR h_indep h_subG hα
    (Filter.Eventually.of_forall h_noWait) h_buf

/-- Realized stochastic routing schedule obtained by evaluating `scheduleOfRoutes` at realized
service durations `fun i ↦ S i ω`. -/
noncomputable def realizedSchedule {N K Ω : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (S : N → Ω → ℝ) (routes : K → List N) (t₀ : K → ℝ) (ω : Ω) :
    RoutingSchedule N K :=
  scheduleOfRoutes net (fun i ↦ S i ω) routes t₀

theorem realizedSchedule_def {N K Ω : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (S : N → Ω → ℝ) (routes : K → List N) (t₀ : K → ℝ) :
    realizedSchedule net S routes t₀ = fun ω ↦ scheduleOfRoutes net (fun i ↦ S i ω) routes t₀ := by
  rfl

@[simp]
theorem realizedSchedule_apply {N K Ω : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (S : N → Ω → ℝ) (routes : K → List N) (t₀ : K → ℝ) (ω : Ω) :
    realizedSchedule net S routes t₀ ω = scheduleOfRoutes net (fun i ↦ S i ω) routes t₀ := by
  rfl

/-- The realized depot-to-depot span of vehicle `k` under `realizedSchedule` equals
`windowedEndTime net (fun i ↦ S i ω) (t₀ k) (routes k) - t₀ k`. -/
theorem realizedSchedule_span_eq_windowedEndTime_sub {N K Ω : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (S : N → Ω → ℝ) (routes : K → List N) (t₀ : K → ℝ) (k : K)
    (ω : Ω) :
    (realizedSchedule net S routes t₀ ω).startTime .endDepot k -
        (realizedSchedule net S routes t₀ ω).startTime .startDepot k =
      windowedEndTime net (fun i ↦ S i ω) (t₀ k) (routes k) - t₀ k :=
  scheduleOfRoutes_span_eq_windowedEndTime_sub net (fun i ↦ S i ω) routes t₀ k

/-- Event-restricted realized schedule span chance feasibility for `scheduleOfRoutes`. -/
theorem scheduleOfRoutes_span_chance_feasibility_on_event {N K Ω : Type*} [Fintype K]
    [DecidableEq N] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : ℝ}
    (routes : K → List N) (t₀ : K → ℝ) (k : K) (E : Set Ω) (hR : (routes k).Nodup)
    (h_indep : iIndepFun ε P) (h_subG : ∀ i ∈ routes k, HasSubgaussianMGF (ε i) (σSq i) P)
    (hα : α ∈ Set.Ioc 0 1)
    (h_noWait : ∀ ω ∈ E, IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) (t₀ k) (routes k))
    (h_buf : routeMeanService μ (routes k) + routeTravelTime net.travelTime (routes k) +
      subgaussianRouteBuffer σSq α (routes k) ≤ net.shiftLimit k) :
    P.real E - α ≤
      P.real (E ∩ {ω |
        (scheduleOfRoutes net (fun i ↦ serviceDuration μ ε i ω) routes t₀).startTime .endDepot
          k - (scheduleOfRoutes net (fun i ↦ serviceDuration μ ε i ω) routes t₀).startTime
          .startDepot k ≤ net.shiftLimit k}) := by
  simpa only [scheduleOfRoutes_span_eq_windowedEndTime_sub] using
    windowedEndTime_chance_feasibility_on_event k (t₀ k) E hR h_indep h_subG hα h_noWait h_buf

/-- Probabilistic no-wait realized schedule span chance feasibility for `scheduleOfRoutes`. -/
theorem scheduleOfRoutes_span_chance_feasibility_of_prob_noWait {N K Ω : Type*} [Fintype K]
    [DecidableEq N] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α β : ℝ}
    (routes : K → List N) (t₀ : K → ℝ) (k : K) (hR : (routes k).Nodup)
    (h_indep : iIndepFun ε P) (h_subG : ∀ i ∈ routes k, HasSubgaussianMGF (ε i) (σSq i) P)
    (hα : α ∈ Set.Ioc 0 1)
    (h_noWait : 1 - β ≤
      P.real {ω | IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) (t₀ k) (routes k)})
    (h_buf : routeMeanService μ (routes k) + routeTravelTime net.travelTime (routes k) +
      subgaussianRouteBuffer σSq α (routes k) ≤ net.shiftLimit k) :
    1 - (α + β) ≤
      P.real {ω |
        (scheduleOfRoutes net (fun i ↦ serviceDuration μ ε i ω) routes t₀).startTime .endDepot
          k - (scheduleOfRoutes net (fun i ↦ serviceDuration μ ε i ω) routes t₀).startTime
          .startDepot k ≤ net.shiftLimit k} := by
  simpa only [scheduleOfRoutes_span_eq_windowedEndTime_sub] using
    windowedEndTime_chance_feasibility_of_prob_noWait k (t₀ k) hR h_indep h_subG hα h_noWait h_buf

/-- Realized schedule span chance feasibility for `scheduleOfRoutes` under everywhere
`IsRouteNoWait`. -/
theorem scheduleOfRoutes_span_chance_feasibility_of_noWait {N K Ω : Type*} [Fintype K]
    [DecidableEq N] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : ℝ}
    (routes : K → List N) (t₀ : K → ℝ) (k : K) (hR : (routes k).Nodup)
    (h_indep : iIndepFun ε P) (h_subG : ∀ i ∈ routes k, HasSubgaussianMGF (ε i) (σSq i) P)
    (hα : α ∈ Set.Ioc 0 1)
    (h_noWait : ∀ ω, IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) (t₀ k) (routes k))
    (h_buf : routeMeanService μ (routes k) + routeTravelTime net.travelTime (routes k) +
      subgaussianRouteBuffer σSq α (routes k) ≤ net.shiftLimit k) :
    1 - α ≤
      P.real {ω |
        (scheduleOfRoutes net (fun i ↦ serviceDuration μ ε i ω) routes t₀).startTime .endDepot
          k - (scheduleOfRoutes net (fun i ↦ serviceDuration μ ε i ω) routes t₀).startTime
          .startDepot k ≤ net.shiftLimit k} := by
  simpa only [scheduleOfRoutes_span_eq_windowedEndTime_sub] using
    windowedEndTime_chance_feasibility_of_subgaussian_buffer k (t₀ k) hR h_indep h_subG hα
      h_noWait h_buf

/-- Fleet-level chance feasibility corollary: if every duplicate-free vehicle route `routes k`
satisfies its shift limit `net.shiftLimit k` with sub-Gaussian buffer at risk level `α k`, then
the fleet routing plan satisfies `IsFleetChanceFeasible`. -/
theorem fleet_chance_feasibility_of_subgaussian_buffers {N K Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : K → ℝ} {routes : K → List N}
    (h_nodup : ∀ k : K, (routes k).Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ (k : K), ∀ i ∈ routes k, HasSubgaussianMGF (ε i) (σSq i) P)
    (hα : ∀ k : K, α k ∈ Set.Ioc 0 1)
    (h_buf : ∀ k : K, routeMeanService μ (routes k) +
      routeTravelTime net.travelTime (routes k) +
      subgaussianRouteBuffer σSq (α k) (routes k) ≤ net.shiftLimit k) :
    IsFleetChanceFeasible P net (serviceDuration μ ε) α routes :=
  isFleetChanceFeasible_iff.mpr fun k ↦
    route_chance_feasibility_of_subgaussian_buffer (h_nodup k) h_indep
      (h_subG k) (hα k) (h_buf k)

/-- Full stochastic CVRPTW feasibility of `scheduleOfRoutes` when customer routes partition `N`,
planned arrivals satisfy `IsRouteNoWait`, and each route satisfies the sub-Gaussian buffer shift
constraint. -/
theorem isFeasibleStochCVRPTW_scheduleOfRoutes_of_subgaussian_buffers {N K Ω : Type*}
    [Fintype N] [Fintype K] [DecidableEq N] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : K → ℝ} {routes : K → List N}
    {t₀ : K → ℝ} {bigM : ℝ}
    (h_nodup : ∀ k : K, (routes k).Nodup) (h_part : ∀ i : N, ∃! k : K, i ∈ routes k)
    (h_adj : ∀ k : K, ∀ e ∈ routeArcs (routes k), net.graph.Adj e.1 e.2)
    (ht : ∀ u v, 0 ≤ net.travelTime u v) (hμ : ∀ i, 0 ≤ μ i) (ht₀ : ∀ k, 0 ≤ t₀ k)
    (hM : ∀ u v k, (u, v) ∉ routeArcs (routes k) →
      (scheduleOfRoutes net μ routes t₀).startTime u k + nodeMeanDuration μ u +
        net.travelTime u v - (scheduleOfRoutes net μ routes t₀).startTime v k ≤ bigM)
    (h_noWait : ∀ k : K, IsRouteNoWait net μ (t₀ k) (routes k))
    (h_indep : iIndepFun ε P)
    (h_subG : ∀ (k : K), ∀ i ∈ routes k, HasSubgaussianMGF (ε i) (σSq i) P)
    (hα : ∀ k : K, α k ∈ Set.Ioc 0 1)
    (h_buf : ∀ k : K, routeMeanService μ (routes k) +
      routeTravelTime net.travelTime (routes k) +
      subgaussianRouteBuffer σSq (α k) (routes k) ≤ net.shiftLimit k) :
    IsFeasibleStochCVRPTW P net μ bigM (serviceDuration μ ε) α
      (scheduleOfRoutes net μ routes t₀) routes := by
  have h_det : ∀ k : K,
      routeDeterministicDuration μ net.travelTime (routes k) ≤ net.shiftLimit k := fun k ↦ by
    rw [routeDeterministicDuration_apply]
    linarith [h_buf k, subgaussianRouteBuffer_nonneg σSq (α k) (routes k)]
  exact isFeasibleStochCVRPTW_iff.mpr
    ⟨hasUnitDepotFlow_scheduleOfRoutes net μ routes t₀ h_nodup,
      conservesCustomerFlow_scheduleOfRoutes net μ routes t₀ h_nodup,
      visitsEachCustomerOnce_scheduleOfRoutes net μ routes t₀ h_nodup h_part,
      propagatesStartTimes_scheduleOfRoutes net μ routes t₀ h_nodup hM,
      respectsSoftTimeWindows_scheduleOfRoutes net μ routes t₀,
      isBinaryArcSchedule_scheduleOfRoutes net μ routes t₀ h_adj ht hμ ht₀,
      hasBoundedPlannedSpan_scheduleOfRoutes_of_noWait net μ routes t₀ h_noWait h_det,
      tracksRouteFamily_scheduleOfRoutes net μ routes t₀,
      fleet_chance_feasibility_of_subgaussian_buffers h_nodup h_indep h_subG hα h_buf⟩

/-- Full capacitated stochastic CVRPTW feasibility of `scheduleOfRoutes` combining
`isFeasibleStochCVRPTW_scheduleOfRoutes_of_subgaussian_buffers` with vehicle load capacity
bounds. -/
theorem isFeasibleCapacitatedStochCVRPTW_scheduleOfRoutes {N K Ω : Type*}
    [Fintype N] [Fintype K] [DecidableEq N] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : K → ℝ} {routes : K → List N}
    {t₀ : K → ℝ} {bigM : ℝ}
    (h_nodup : ∀ k : K, (routes k).Nodup) (h_part : ∀ i : N, ∃! k : K, i ∈ routes k)
    (h_cap : ∀ k : K, ((routes k).map net.demand).sum ≤ net.capacity)
    (h_adj : ∀ k : K, ∀ e ∈ routeArcs (routes k), net.graph.Adj e.1 e.2)
    (ht : ∀ u v, 0 ≤ net.travelTime u v) (hμ : ∀ i, 0 ≤ μ i) (ht₀ : ∀ k, 0 ≤ t₀ k)
    (hM : ∀ u v k, (u, v) ∉ routeArcs (routes k) →
      (scheduleOfRoutes net μ routes t₀).startTime u k + nodeMeanDuration μ u +
        net.travelTime u v - (scheduleOfRoutes net μ routes t₀).startTime v k ≤ bigM)
    (h_noWait : ∀ k : K, IsRouteNoWait net μ (t₀ k) (routes k))
    (h_indep : iIndepFun ε P)
    (h_subG : ∀ (k : K), ∀ i ∈ routes k, HasSubgaussianMGF (ε i) (σSq i) P)
    (hα : ∀ k : K, α k ∈ Set.Ioc 0 1)
    (h_buf : ∀ k : K, routeMeanService μ (routes k) +
      routeTravelTime net.travelTime (routes k) +
      subgaussianRouteBuffer σSq (α k) (routes k) ≤ net.shiftLimit k) :
    IsFeasibleCapacitatedStochCVRPTW P net μ bigM (serviceDuration μ ε) α
      (scheduleOfRoutes net μ routes t₀) routes :=
  isFeasibleCapacitatedStochCVRPTW_iff.mpr
    ⟨isFeasibleStochCVRPTW_scheduleOfRoutes_of_subgaussian_buffers h_nodup h_part h_adj ht hμ ht₀
      hM h_noWait h_indep h_subG hα h_buf,
      respectsVehicleCapacity_scheduleOfRoutes net μ routes t₀ h_nodup h_cap⟩

/-! ### Adaptive conservatism and risk-calibration properties of `subgaussianRouteBuffer` -/

/-- Monotonicity of cumulative route proxy variance under pointwise dominance on `R`. -/
theorem routeProxyVariance_mono {N : Type*} {σSq₁ σSq₂ : N → ℝ≥0} {R : List N}
    (hσ : ∀ i ∈ R, σSq₁ i ≤ σSq₂ i) :
    routeProxyVariance σSq₁ R ≤ routeProxyVariance σSq₂ R := by
  induction R with
  | nil => simp
  | cons i rest ih =>
    simp only [routeProxyVariance_cons]
    exact add_le_add (hσ i List.mem_cons_self) (ih fun j hj ↦ hσ j (List.mem_cons_of_mem i hj))

/-- Adaptive conservatism: larger residual proxy variances along route `R` produce a larger or
equal sub-Gaussian safety buffer. -/
theorem subgaussianRouteBuffer_mono_variance {N : Type*} {σSq₁ σSq₂ : N → ℝ≥0} {α : ℝ}
    {R : List N} (hα : α ∈ Set.Ioc 0 1) (hσ : ∀ i ∈ R, σSq₁ i ≤ σSq₂ i) :
    subgaussianRouteBuffer σSq₁ α R ≤ subgaussianRouteBuffer σSq₂ α R := by
  rw [subgaussianRouteBuffer_def, subgaussianRouteBuffer_def]
  have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα.1 hα.2)
  have hvar : (routeProxyVariance σSq₁ R : ℝ) ≤ (routeProxyVariance σSq₂ R : ℝ) := by
    exact_mod_cast routeProxyVariance_mono hσ
  exact Real.sqrt_le_sqrt (by gcongr)

/-- Strict adaptive conservatism: when `α ∈ (0, 1)` and cumulative proxy variance strictly
increases, `subgaussianRouteBuffer` strictly increases. -/
theorem subgaussianRouteBuffer_lt_of_variance_lt {N : Type*} {σSq₁ σSq₂ : N → ℝ≥0} {α : ℝ}
    {R : List N} (hα : α ∈ Set.Ioo 0 1)
    (hvar : routeProxyVariance σSq₁ R < routeProxyVariance σSq₂ R) :
    subgaussianRouteBuffer σSq₁ α R < subgaussianRouteBuffer σSq₂ α R := by
  rw [subgaussianRouteBuffer_def, subgaussianRouteBuffer_def]
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  have hvar' : (routeProxyVariance σSq₁ R : ℝ) < (routeProxyVariance σSq₂ R : ℝ) := by
    exact_mod_cast hvar
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Risk-tolerance calibration: tightening overtime risk tolerance from `α₂` down to `α₁`
increases or preserves `subgaussianRouteBuffer`. -/
theorem subgaussianRouteBuffer_anti_alpha {N : Type*} (σSq : N → ℝ≥0) (R : List N)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (h₁₂ : α₁ ≤ α₂) :
    subgaussianRouteBuffer σSq α₂ R ≤ subgaussianRouteBuffer σSq α₁ R := by
  rw [subgaussianRouteBuffer_def, subgaussianRouteBuffer_def]
  have hlog : Real.log (1 / α₂) ≤ Real.log (1 / α₁) :=
    Real.log_le_log (one_div_pos.mpr (hα₁.trans_le h₁₂)) (one_div_le_one_div_of_le hα₁ h₁₂)
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hlog (mul_nonneg zero_le_two (NNReal.coe_nonneg _)))

/-- Strict risk-tolerance calibration: on any route with positive proxy variance, strictly smaller
risk tolerance `α₁ < α₂ ≤ 1` requires a strictly larger safety buffer. -/
theorem subgaussianRouteBuffer_lt_of_alpha_lt {N : Type*} {σSq : N → ℝ≥0} {R : List N}
    (hV : 0 < routeProxyVariance σSq R) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (h₁₂ : α₁ < α₂) (hα₂ : α₂ ≤ 1) :
    subgaussianRouteBuffer σSq α₂ R < subgaussianRouteBuffer σSq α₁ R := by
  rw [subgaussianRouteBuffer_def, subgaussianRouteBuffer_def]
  have hα₂_pos : 0 < α₂ := hα₁.trans h₁₂
  have hlog_nonneg : 0 ≤ Real.log (1 / α₂) := Real.log_nonneg (one_le_one_div hα₂_pos hα₂)
  have hlog_lt : Real.log (1 / α₂) < Real.log (1 / α₁) :=
    Real.log_lt_log (one_div_pos.mpr hα₂_pos) (one_div_lt_one_div_of_lt hα₁ h₁₂)
  have hV_pos : 0 < (routeProxyVariance σSq R : ℝ) := NNReal.coe_pos.mpr hV
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Subadditivity (risk pooling) of `subgaussianRouteBuffer` across concatenated route segments. -/
theorem subgaussianRouteBuffer_append_le {N : Type*} (σSq : N → ℝ≥0) {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (R₁ R₂ : List N) :
    subgaussianRouteBuffer σSq α (R₁ ++ R₂) ≤
      subgaussianRouteBuffer σSq α R₁ + subgaussianRouteBuffer σSq α R₂ := by
  rw [subgaussianRouteBuffer_def, subgaussianRouteBuffer_def, subgaussianRouteBuffer_def,
    routeProxyVariance_append, NNReal.coe_add]
  have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα.1 hα.2)
  set a := 2 * (routeProxyVariance σSq R₁ : ℝ) * Real.log (1 / α)
  set b := 2 * (routeProxyVariance σSq R₂ : ℝ) * Real.log (1 / α)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : 2 * ((routeProxyVariance σSq R₁ : ℝ) + (routeProxyVariance σSq R₂ : ℝ)) *
      Real.log (1 / α) = a + b := by ring
  rw [hab, Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  have hsq : (√a + √b) ^ 2 = a + b + 2 * (√a * √b) := by
    calc (√a + √b) ^ 2 = √a ^ 2 + √b ^ 2 + 2 * (√a * √b) := by ring
    _ = a + b + 2 * (√a * √b) := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Strict risk pooling: when both route segments have positive proxy variance and `α ∈ (0, 1)`,
the combined route buffer is strictly smaller than the sum of separate segment buffers. -/
theorem subgaussianRouteBuffer_append_lt {N : Type*} {σSq : N → ℝ≥0} {α : ℝ}
    {R₁ R₂ : List N} (hV₁ : 0 < routeProxyVariance σSq R₁)
    (hV₂ : 0 < routeProxyVariance σSq R₂) (hα : α ∈ Set.Ioo 0 1) :
    subgaussianRouteBuffer σSq α (R₁ ++ R₂) <
      subgaussianRouteBuffer σSq α R₁ + subgaussianRouteBuffer σSq α R₂ := by
  rw [subgaussianRouteBuffer_def, subgaussianRouteBuffer_def, subgaussianRouteBuffer_def,
    routeProxyVariance_append, NNReal.coe_add]
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  have hV₁' : 0 < (routeProxyVariance σSq R₁ : ℝ) := NNReal.coe_pos.mpr hV₁
  have hV₂' : 0 < (routeProxyVariance σSq R₂ : ℝ) := NNReal.coe_pos.mpr hV₂
  set a := 2 * (routeProxyVariance σSq R₁ : ℝ) * Real.log (1 / α)
  set b := 2 * (routeProxyVariance σSq R₂ : ℝ) * Real.log (1 / α)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : 2 * ((routeProxyVariance σSq R₁ : ℝ) + (routeProxyVariance σSq R₂ : ℝ)) *
      Real.log (1 / α) = a + b := by ring
  rw [hab]
  refine lt_of_pow_lt_pow_left₀ 2 (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)) ?_
  have hsq_lhs : √(a + b) ^ 2 = a + b := Real.sq_sqrt (by positivity)
  have hsq_rhs : (√a + √b) ^ 2 = a + b + 2 * (√a * √b) := by
    calc (√a + √b) ^ 2 = √a ^ 2 + √b ^ 2 + 2 * (√a * √b) := by ring
    _ = a + b + 2 * (√a * √b) := by rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  linarith [mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)]

/-! ### Distribution-free conformal prediction route coverage via Bonferroni union bound -/

private lemma routeServiceSum_le_of_forall {N Ω : Type*} {S : N → Ω → ℝ} {μ : N → ℝ}
    {U : N → Ω → ℝ} {R : List N} {ω : Ω} (h : ∀ i ∈ R, S i ω ≤ μ i + U i ω) :
    routeServiceSum S R ω ≤ routeMeanService μ R + (R.map fun i ↦ U i ω).sum := by
  induction R with
  | nil => simp
  | cons i rest ih =>
    simp only [routeServiceSum_cons, routeMeanService_cons, List.map_cons, List.sum_cons]
    linarith [h i List.mem_cons_self, ih fun j hj ↦ h j (List.mem_cons_of_mem i hj)]

/-- Random-width Bonferroni route coverage: if possibly sample-dependent conformal upper bounds
`U i ω` satisfy measurable individual coverage `1 - α / |R|`, then the aggregate route service
time stays within `routeMeanService μ R + ∑ i ∈ R, U i ω` with probability at least `1 - α`. -/
theorem conformal_route_coverage_of_bonferroni_random {N Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : N → Ω → ℝ} {μ : N → ℝ} {U : N → Ω → ℝ}
    {α : ℝ} {R : List N} (h_ne : R ≠ [])
    (h_meas : ∀ i ∈ R, AEMeasurable (fun ω ↦ S i ω - U i ω) P)
    (h_cov : ∀ i ∈ R, 1 - α / (R.length : ℝ) ≤ P.real {ω | S i ω ≤ μ i + U i ω}) :
    1 - α ≤ P.real {ω | routeServiceSum S R ω ≤
      routeMeanService μ R + (R.map fun i ↦ U i ω).sum} := by
  let G : Fin R.length → Set Ω :=
    fun m ↦ {ω | S (R.get m) ω ≤ μ (R.get m) + U (R.get m) ω}
  have hsub : (⋂ m : Fin R.length, G m) ⊆
      {ω | routeServiceSum S R ω ≤ routeMeanService μ R + (R.map fun i ↦ U i ω).sum} := by
    intro ω hω; simp only [Set.mem_iInter] at hω
    refine routeServiceSum_le_of_forall fun i hi ↦ ?_
    rcases List.mem_iff_get.mp hi with ⟨m, rfl⟩; exact hω m
  refine le_trans ?_ (measureReal_mono hsub)
  have hG_null : ∀ m : Fin R.length, NullMeasurableSet (G m) P := fun m ↦ by
    have heq : G m = {ω | (fun ω' ↦ S (R.get m) ω' - U (R.get m) ω') ω ≤ μ (R.get m)} := by
      ext ω; simp [G]
    rw [heq]
    exact (h_meas (R.get m) (List.get_mem R m)).nullMeasurable measurableSet_Iic
  have hcompl := measureReal_compl₀ (μ := P) (NullMeasurableSet.iInter hG_null)
  rw [probReal_univ] at hcompl
  have hbad_bound : ∀ m : Fin R.length, P.real (G m)ᶜ ≤ α / (R.length : ℝ) := fun m ↦ by
    have hm_compl := measureReal_compl₀ (μ := P) (hG_null m); rw [probReal_univ] at hm_compl
    have hm_cov := h_cov (R.get m) (List.get_mem R m)
    change 1 - α / (R.length : ℝ) ≤ P.real (G m) at hm_cov; linarith
  have hunion : P.real (⋂ m : Fin R.length, G m)ᶜ ≤ α := by
    rw [Set.compl_iInter]
    calc P.real (⋃ m : Fin R.length, (G m)ᶜ)
      _ ≤ ∑ m : Fin R.length, P.real (G m)ᶜ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _m : Fin R.length, (α / (R.length : ℝ)) := Finset.sum_le_sum fun m _ ↦ hbad_bound m
      _ = α := by
          have hlen_ne : (R.length : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil h_ne).ne'
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hlen_ne]
  linarith

/-- Distribution-free conformal route coverage: if one-sided conformal upper widths `U i` achieve
individual coverage `1 - α / |R|` for every customer `i ∈ R` on a non-empty route `R`, then
`routeServiceSum S R ω ≤ routeMeanService μ R + conformalRouteBuffer U R` holds with probability
at least `1 - α`. -/
theorem conformal_route_coverage_of_bonferroni {N Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : N → Ω → ℝ} {μ U : N → ℝ}
    {α : ℝ} {R : List N} (h_ne : R ≠ []) (h_meas : ∀ i ∈ R, AEMeasurable (S i) P)
    (h_cov : ∀ i ∈ R, 1 - α / (R.length : ℝ) ≤ P.real {ω | S i ω ≤ μ i + U i}) :
    1 - α ≤ P.real {ω | routeServiceSum S R ω ≤
      routeMeanService μ R + conformalRouteBuffer U R} := by
  simpa [conformalRouteBuffer_def] using conformal_route_coverage_of_bonferroni_random
    (U := fun i _ ↦ U i) h_ne (fun i hi ↦ (h_meas i hi).sub_const (U i)) h_cov

/-- Sufficient condition for distribution-free route shift chance feasibility under Bonferroni
conformal upper bounds `U`. -/
theorem route_chance_feasibility_of_conformal_buffer {N Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : N → Ω → ℝ} {μ U : N → ℝ}
    {t : DepotVertex N → DepotVertex N → ℝ} {H α : ℝ} {R : List N} (h_ne : R ≠ [])
    (h_meas : ∀ i ∈ R, AEMeasurable (S i) P)
    (h_cov : ∀ i ∈ R, 1 - α / (R.length : ℝ) ≤ P.real {ω | S i ω ≤ μ i + U i})
    (h_buf : routeDeterministicDuration μ t R + conformalRouteBuffer U R ≤ H) :
    IsRouteChanceFeasible P S t H α R := by
  rw [isRouteChanceFeasible_iff]
  have hsub : {ω | routeServiceSum S R ω ≤ routeMeanService μ R + conformalRouteBuffer U R} ⊆
      {ω | stochasticRouteDuration S t R ω ≤ H} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, stochasticRouteDuration_apply] at hω ⊢
    rw [routeDeterministicDuration_apply] at h_buf; linarith
  exact (conformal_route_coverage_of_bonferroni h_ne h_meas h_cov).trans (measureReal_mono hsub)

/-- Split-conformal Bonferroni route coverage instantiation via
`Statistics.split_conformal_coverage_ge`: when each customer `i ∈ R` has `m` calibration residuals
`(E i 0, ..., E i (m - 1))` exchangeable with the test residual `E i (Fin.last m) = S i - μ i`
and `1 / (m + 1) ≤ α / |R|`, the real-valued split-conformal quantiles achieve joint route
coverage at least `1 - α`. -/
theorem split_conformal_route_coverage_of_bonferroni {N Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {S : N → Ω → ℝ} {μ : N → ℝ}
    {E : N → Fin (m + 1) → Ω → ℝ} {α : ℝ} {R : List N} (h_ne : R ≠ [])
    (h_test : ∀ i ∈ R, E i (Fin.last m) = fun ω ↦ S i ω - μ i)
    (h_meas : ∀ i ∈ R, ∀ j, Measurable (E i j))
    (h_exch : ∀ i ∈ R, ∀ j : Fin m,
      Statistics.swappedJointScoreLaw P (E i) j = Statistics.jointScoreLaw P (E i))
    (hα : α < 1)
    (h_cal : (1 : ℝ) / ((m : ℝ) + 1) ≤ α / (R.length : ℝ)) :
    let wCalib := Statistics.conformalNormWeight (fun _ : Fin m ↦ (1 : ℝ))
    let wTest := Statistics.conformalTestWeight (fun _ : Fin m ↦ (1 : ℝ))
    let U : N → Ω → ℝ := fun i ω ↦
      Statistics.weightedConformalQuantileReal wCalib wTest (fun j ↦ E i j.castSucc ω)
        (1 - α / (R.length : ℝ))
    1 - α ≤ P.real {ω | routeServiceSum S R ω ≤
      routeMeanService μ R + (R.map fun i ↦ U i ω).sum} := by
  classical
  dsimp only
  have hlen : (1 : ℝ) ≤ (R.length : ℝ) := by exact_mod_cast List.length_pos_of_ne_nil h_ne
  have hlen_pos : (0 : ℝ) < (R.length : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hα_Ioo : α / (R.length : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (one_div_pos.mpr hm_pos) h_cal, (div_lt_one hlen_pos).mpr (hα.trans_le hlen)⟩
  have h_cal_compl : 1 - α / (R.length : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
    have hm_ne : (m : ℝ) + 1 ≠ 0 := hm_pos.ne'
    have hdiv : 1 - (1 : ℝ) / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
      field_simp [hm_ne]
      ring
    linarith
  let wCalib := Statistics.conformalNormWeight (fun _ : Fin m ↦ (1 : ℝ))
  let wTest := Statistics.conformalTestWeight (fun _ : Fin m ↦ (1 : ℝ))
  let U : N → Ω → ℝ := fun i ω ↦
    Statistics.weightedConformalQuantileReal wCalib wTest (fun j ↦ E i j.castSucc ω)
      (1 - α / (R.length : ℝ))
  have hw0 : ∀ _ : Fin m, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hw_nonneg : ∀ j, 0 ≤ wCalib j := Statistics.conformalNormWeight_nonneg hw0
  have hsum_wCalib : ∑ j : Fin m, wCalib j = (m : ℝ) / ((m : ℝ) + 1) := by
    simp [wCalib, Statistics.conformalNormWeight_const_one, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  have hlevel0 : 0 < 1 - α / (R.length : ℝ) := sub_pos.mpr hα_Ioo.2
  have hlevel : 1 - α / (R.length : ℝ) ≤ ∑ j : Fin m, wCalib j :=
    h_cal_compl.trans_eq hsum_wCalib.symm
  refine conformal_route_coverage_of_bonferroni_random h_ne (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hmeas_S : Measurable (S i) := by
      have hsub := (h_meas i hi (Fin.last m)).add_const (μ i)
      rw [h_test i hi] at hsub
      simpa only [sub_add_cancel] using hsub
    have hmeas_U : Measurable (U i) := by
      have hset : ∀ x : ℝ, MeasurableSet {ω | U i ω ≤ x} := fun x ↦ by
        simp only [U, Statistics.weightedConformalQuantileReal_le_iff hw_nonneg wTest _
          hlevel0 hlevel]
        have hsub : {ω | 1 - α / (R.length : ℝ) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ E i j.castSucc ω ≤ x), wCalib j} =
            ⋃ I : Finset (Fin m),
              if 1 - α / (R.length : ℝ) ≤ ∑ j ∈ I, wCalib j
              then ⋂ j ∈ I, {ω | E i j.castSucc ω ≤ x}
              else ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          refine ⟨fun h ↦ ⟨Finset.univ.filter (fun j ↦ E i j.castSucc ω ≤ x), ?_⟩, ?_⟩
          · simp [h]
          · rintro ⟨I, hI⟩
            by_cases hsumI : 1 - α / (R.length : ℝ) ≤ ∑ j ∈ I, wCalib j
            · simp only [hsumI, ↓reduceIte, Set.mem_iInter, Set.mem_ofPred_eq] at hI
              refine hsumI.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
                fun j _ _ ↦ hw_nonneg j)
              intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI j hj⟩
            · simp only [hsumI, ↓reduceIte, Set.mem_empty_iff_false] at hI
        rw [hsub]
        refine MeasurableSet.iUnion fun I ↦ ?_
        split_ifs
        · exact Finset.measurableSet_biInter I fun j _ ↦
            measurableSet_le (h_meas i hi j.castSucc) measurable_const
        · exact MeasurableSet.empty
      exact measurable_of_Iic hset
    exact (hmeas_S.sub hmeas_U).aemeasurable
  · have hcov := Statistics.split_conformal_coverage_ge P hα_Ioo (h_meas i hi) (h_exch i hi)
    have hev : {ω | (E i (Fin.last m) ω : EReal) ≤
          Statistics.weightedConformalQuantile wCalib wTest (fun j ↦ E i j.castSucc ω)
            (1 - α / (R.length : ℝ))} =
        {ω | S i ω ≤ μ i + U i ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, h_test i hi, U,
        ← Statistics.coe_weightedConformalQuantileReal hw_nonneg wTest _ hlevel0 hlevel,
        EReal.coe_le_coe_iff, sub_le_iff_le_add']
    rwa [hev] at hcov

private lemma subgaussianRouteBuffer_le_sum_singletons {N : Type*} (σSq : N → ℝ≥0) {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (R : List N) :
    subgaussianRouteBuffer σSq α R ≤
      (R.map fun i ↦ √(2 * (σSq i : ℝ) * Real.log (1 / α))).sum := by
  induction R with
  | nil => simp
  | cons i rest ih =>
    calc subgaussianRouteBuffer σSq α ([i] ++ rest)
      _ ≤ subgaussianRouteBuffer σSq α [i] + subgaussianRouteBuffer σSq α rest :=
          subgaussianRouteBuffer_append_le σSq hα [i] rest
      _ ≤ √(2 * (σSq i : ℝ) * Real.log (1 / α)) +
            (rest.map fun j ↦ √(2 * (σSq j : ℝ) * Real.log (1 / α))).sum := by
          rw [subgaussianRouteBuffer_def]; simp only [routeProxyVariance_cons,
            routeProxyVariance_nil, add_zero]; gcongr
      _ = ((i :: rest).map fun j ↦ √(2 * (σSq j : ℝ) * Real.log (1 / α))).sum := by simp

private lemma list_map_sum_le {N : Type*} {f g : N → ℝ} {L : List N}
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private lemma list_map_sum_lt {N : Type*} {f g : N → ℝ} {L : List N}
    (hle : ∀ x ∈ L, f x ≤ g x) (hlt : ∃ x ∈ L, f x < g x) :
    (L.map f).sum < (L.map g).sum := by
  induction L with
  | nil => rcases hlt with ⟨_, hm, _⟩; cases hm
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases hlt with ⟨y, hy, hylt⟩
    rcases List.mem_cons.mp hy with rfl | hy_rest
    · exact add_lt_add_of_lt_of_le hylt
        (list_map_sum_le fun z hz ↦ hle z (List.mem_cons_of_mem y hz))
    · exact add_lt_add_of_le_of_lt (hle x List.mem_cons_self)
        (ih (fun z hz ↦ hle z (List.mem_cons_of_mem x hz)) ⟨y, hy_rest, hylt⟩)

/-- Buffer conservatism comparison: when individual widths `U i` are calibrated via Bonferroni
level `α / |R|` under sub-Gaussian tails, `subgaussianRouteBuffer` never exceeds
`conformalRouteBuffer`. -/
theorem subgaussianRouteBuffer_le_bonferroni_conformalRouteBuffer {N : Type*}
    {σSq : N → ℝ≥0} {U : N → ℝ} {α : ℝ} {R : List N} (h_ne : R ≠ [])
    (hα : α ∈ Set.Ioc 0 1)
    (hU : ∀ i ∈ R, U i = √(2 * (σSq i : ℝ) * Real.log ((R.length : ℝ) / α))) :
    subgaussianRouteBuffer σSq α R ≤ conformalRouteBuffer U R := by
  have hlen : (1 : ℝ) ≤ (R.length : ℝ) := by exact_mod_cast List.length_pos_of_ne_nil h_ne
  have hlog : Real.log (1 / α) ≤ Real.log ((R.length : ℝ) / α) :=
    Real.log_le_log (one_div_pos.mpr hα.1) (div_le_div_of_nonneg_right hlen hα.1.le)
  rw [conformalRouteBuffer_def]
  refine (subgaussianRouteBuffer_le_sum_singletons σSq hα R).trans (list_map_sum_le fun i hi ↦ ?_)
  rw [hU i hi]
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hlog (mul_nonneg zero_le_two (NNReal.coe_nonneg _)))

/-- Strict conservatism of Bonferroni conformal buffers on multi-customer routes: whenever
`2 ≤ R.length` and cumulative proxy variance is positive, `subgaussianRouteBuffer` is strictly
smaller than the Bonferroni-corrected `conformalRouteBuffer`. -/
theorem subgaussianRouteBuffer_lt_bonferroni_conformalRouteBuffer {N : Type*}
    {σSq : N → ℝ≥0} {U : N → ℝ} {α : ℝ} {R : List N} (hlen : 2 ≤ R.length)
    (hα : α ∈ Set.Ioc 0 1) (hV : 0 < routeProxyVariance σSq R)
    (hU : ∀ i ∈ R, U i = √(2 * (σSq i : ℝ) * Real.log ((R.length : ℝ) / α))) :
    subgaussianRouteBuffer σSq α R < conformalRouteBuffer U R := by
  have hlen_gt : (1 : ℝ) < (R.length : ℝ) := by exact_mod_cast (by omega : 1 < R.length)
  have hlog_nonneg : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα.1 hα.2)
  have hlog_lt : Real.log (1 / α) < Real.log ((R.length : ℝ) / α) :=
    Real.log_lt_log (one_div_pos.mpr hα.1) (div_lt_div_of_pos_right hlen_gt hα.1)
  have hex_pos : ∃ i ∈ R, 0 < σSq i := by
    by_contra! hzero
    have hV0 : routeProxyVariance σSq R = 0 := by
      rw [routeProxyVariance_def]
      have h0 : ∀ L : List N, (∀ i ∈ L, σSq i ≤ 0) → (L.map σSq).sum = 0 := by
        intro L hL; induction L with
        | nil => rfl
        | cons j rest ih =>
          have hj0 : σSq j = 0 := le_antisymm (hL j List.mem_cons_self) zero_le
          simp only [List.map_cons, List.sum_cons, hj0,
            ih fun m hm ↦ hL m (List.mem_cons_of_mem j hm), add_zero]
      exact h0 R hzero
    exact hV.ne' hV0
  rw [conformalRouteBuffer_def]
  refine lt_of_le_of_lt (subgaussianRouteBuffer_le_sum_singletons σSq hα R)
    (list_map_sum_lt (fun i hi ↦ ?_) ?_)
  · rw [hU i hi]
    exact Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hlog_lt.le (mul_nonneg zero_le_two (NNReal.coe_nonneg _)))
  · rcases hex_pos with ⟨i, hi, hipos⟩
    refine ⟨i, hi, ?_⟩
    rw [hU i hi]
    have hσi : 0 < (σSq i : ℝ) := NNReal.coe_pos.mpr hipos
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

end Papers.arxiv_2601_07514
