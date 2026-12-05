module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Guastalla, Jean-François Côté,
   Roberto Aringhieri, "The Stochastic Team Orienteering Problem", arXiv:2608.29119,
   https://arxiv.org/abs/2608.29119. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29119.Formulation
public import TauCeti.Probability.Quantile

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2608_29119.RouteDecomposition
import Papers.arxiv_2608_29119.RouteReconstruction

/-!
# Stochastic Team Orienteering Problem: Time-Budget Lifting

Gaussian quantile API (`MeasureTheory.Measure.quantile (ProbabilityTheory.gaussianReal m v) q`),
the time-budget lifting step and iterative procedure (`timeBudgetLiftStep`, `timeBudgetLiftIter`),
validity of the resulting expectation upper bound and lifted Gavish–Graves flow constraints under
`1 / 2 ≤ I.α < 1`, and two sharpness counterexamples on `Fin 3` and `Fin 4`, all proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29119.continuous_cdf_gaussianReal`,
  `Papers.arxiv_2608_29119.strictMonoOn_cdf_gaussianReal_preimage`,
  `Papers.arxiv_2608_29119.cdf_gaussianReal_quantile`,
  `Papers.arxiv_2608_29119.gaussianReal_quantile_eq_add_mul`,
  `Papers.arxiv_2608_29119.gaussianReal_quantile_zero_var`,
  `Papers.arxiv_2608_29119.gaussianReal_quantile_one_sub_eq`,
  `Papers.arxiv_2608_29119.nonneg_quantile_gaussianReal_zero_one`,
  `Papers.arxiv_2608_29119.quantile_gaussianReal_zero_one_one_sub_nonpos`,
  `Papers.arxiv_2608_29119.gaussianReal_quantile_one_sub_antitone_var`
- `Papers.arxiv_2608_29119.timeBudgetLiftStep`,
  `Papers.arxiv_2608_29119.timeBudgetLiftIter`,
  `Papers.arxiv_2608_29119.timeBudgetLiftStep_symm_prob`,
  `Papers.arxiv_2608_29119.StopInstance.routeMean_le_timeBudgetLiftStep`,
  `Papers.arxiv_2608_29119.StopInstance.timeBudgetLiftIter_valid`,
  `Papers.arxiv_2608_29119.StopInstance.liftedFlowUB_of_routeMean_le`,
  `Papers.arxiv_2608_29119.StopInstance.satisfiesFlowUB_of_routeMean_le`,
  `Papers.arxiv_2608_29119.StopInstance.satisfiesFlowUB_timeBudgetLiftIter`,
  `Papers.arxiv_2608_29119.StopInstance.exists_z_lifted_isRelaxedFirstStage_of_routeMean_le`,
  `Papers.arxiv_2608_29119.StopInstance.exists_z_lifted_isRelaxedFirstStage_timeBudgetLiftIter`
- `Papers.arxiv_2608_29119.StopInstance`:
  `exists_not_routeMean_le_timeBudgetLiftStep_of_alpha_lt_half`,
  `exists_algo1_rvlb_ge_cuts_off_feasible_route`,
  `exists_liftedFlowUB_violated_on_empty_arc`,
  `exists_empty_instance_no_z_lifted_isRelaxedFirstStage`

## Source correspondence

`main.tex` (`\label{ssec:cl}`, `\eqref{eq:quantile}`).

## Formalization Notes

Three exact hypotheses for time-budget lifting are surfaced and proved sharp:
1. Validity of `timeBudgetLiftStep` as an upper bound on feasible route expectations requires
   `1 / 2 ≤ I.α`; when `0 < I.α < 1 / 2`, a feasible route on `Fin 3` can exceed the lifted bound
   (`StopInstance.exists_not_routeMean_le_timeBudgetLiftStep_of_alpha_lt_half`).
2. Minimizing route variance over routes with `μ_r ≥ μ_UB` (instead of lower-bounding the variance
   over feasible routes with `μ_r ≤ μ_UB`) can over-tighten `μ_UB` and cut off an optimal feasible
   route on `Fin 4` (`StopInstance.exists_algo1_rvlb_ge_cuts_off_feasible_route`).
3. Tightening `Tmax` to `μ_UB` across all arcs `A` in `\eqref{eq:2STOPUB}` includes the empty-route
   arc `(source, sink)`: at fixed `sol.z`, feasible unused-vehicle solutions can violate the lifted
   bound (`exists_liftedFlowUB_violated_on_empty_arc`), while re-choosing `z` on `(source, sink)`
   succeeds whenever a non-empty feasible route exists or `μ_{source,sink} ≤ μ_UB`
   (`exists_z_lifted_isRelaxedFirstStage_timeBudgetLiftIter`), failing only on empty instances with
   `μ_UB < μ_{source,sink}` (`exists_empty_instance_no_z_lifted_isRelaxedFirstStage`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2608_29119

/-! ### Section 1: Gaussian Quantile API -/

section GaussianQuantile

/-- Continuity of the cumulative distribution function of a nondegenerate Gaussian law. -/
theorem continuous_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal m v)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal m hv x).continuousAt

/-- Strict monotonicity of a nondegenerate Gaussian cdf on the preimage of `(0, 1)`. -/
theorem strictMonoOn_cdf_gaussianReal_preimage (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMonoOn (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal m v))
      (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal m v) ⁻¹' Set.Ioo 0 1) :=
  (TauCeti.Probability.strictMono_cdf_gaussianReal m hv).strictMonoOn _

/-- A nondegenerate Gaussian cdf at its quantile recovers the interior probability level. -/
theorem cdf_gaussianReal_quantile (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal m v)
      ((ProbabilityTheory.gaussianReal m v).quantile q) = q :=
  MeasureTheory.Measure.cdf_quantile _ (continuous_cdf_gaussianReal m hv) hq0 hq1

/-- Affine standardization of an interior quantile of a nondegenerate Gaussian law. -/
theorem gaussianReal_quantile_eq_add_mul (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    (ProbabilityTheory.gaussianReal m v).quantile q =
      m + √(v : ℝ) * (ProbabilityTheory.gaussianReal 0 1).quantile q := by
  refine MeasureTheory.Measure.quantile_eq_of_cdf_eq _
    (strictMonoOn_cdf_gaussianReal_preimage m hv) ?_ ⟨hq0, hq1⟩
  have hsqrt : √(v : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne'
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hsqrt, cdf_gaussianReal_quantile 0 one_ne_zero hq0 hq1]

/-- Every positive quantile up to level `1` of a zero-variance Gaussian equals its mean. -/
theorem gaussianReal_quantile_zero_var (m q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (ProbabilityTheory.gaussianReal m 0).quantile q = m := by
  rw [MeasureTheory.Measure.quantile_def]
  have hset :
      {x : ℝ | q ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal m 0) x} = Set.Ici m := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_Ici, TauCeti.Probability.cdf_gaussianReal_zero]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ hq1⟩
    · exact ⟨fun hle ↦ absurd (hq0.trans_le hle) (lt_irrefl 0), fun hm ↦ absurd hm h⟩
  rw [hset, csInf_Ici]

/-- Symmetry of Gaussian quantiles around the mean under `q ↦ 1 - q`. -/
theorem gaussianReal_quantile_one_sub_eq (Tmax : ℝ) (v : ℝ≥0) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    (ProbabilityTheory.gaussianReal Tmax v).quantile (1 - α) =
      2 * Tmax - (ProbabilityTheory.gaussianReal Tmax v).quantile α := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_quantile_zero_var Tmax (1 - α) (sub_pos.mpr hα1) (sub_le_self 1 hα0.le),
      gaussianReal_quantile_zero_var Tmax α hα0 hα1.le]
    ring
  · refine MeasureTheory.Measure.quantile_eq_of_cdf_eq _
      (strictMonoOn_cdf_gaussianReal_preimage Tmax hv) ?_ ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩
    have hneg :
        (2 * Tmax - (ProbabilityTheory.gaussianReal Tmax v).quantile α - Tmax) / √(v : ℝ) =
          -(((ProbabilityTheory.gaussianReal Tmax v).quantile α - Tmax) / √(v : ℝ)) := by
      ring
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one Tmax hv, hneg,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      ← TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one Tmax hv,
      cdf_gaussianReal_quantile Tmax hv hα0 hα1]

/-- Standard Gaussian quantiles at levels `1 / 2 ≤ α < 1` are nonnegative. -/
theorem nonneg_quantile_gaussianReal_zero_one {α : ℝ} (hα : 1 / 2 ≤ α) (hα1 : α < 1) :
    0 ≤ (ProbabilityTheory.gaussianReal 0 1).quantile α := by
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) hα
  refine not_lt.mp fun hlt ↦ ?_
  have hcdf := (MeasureTheory.Measure.quantile_lt_iff _ (continuous_cdf_gaussianReal 0 one_ne_zero)
    (strictMonoOn_cdf_gaussianReal_preimage 0 one_ne_zero) hα0 hα1).mp hlt
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hcdf
  linarith

/-- Standard Gaussian quantiles at complementary levels `1 - α` for `1 / 2 ≤ α < 1` are
nonpositive. -/
theorem quantile_gaussianReal_zero_one_one_sub_nonpos {α : ℝ} (hα : 1 / 2 ≤ α) (hα1 : α < 1) :
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - α) ≤ 0 := by
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) hα
  rw [MeasureTheory.Measure.quantile_le_iff _ (sub_pos.mpr hα1) (sub_lt_self 1 hα0),
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  linarith

private lemma gaussianReal_quantile_eq_add_mul_all (m : ℝ) (v : ℝ≥0) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    (ProbabilityTheory.gaussianReal m v).quantile q =
      m + √(v : ℝ) * (ProbabilityTheory.gaussianReal 0 1).quantile q := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_quantile_zero_var m q hq0 hq1.le]; simp
  · exact gaussianReal_quantile_eq_add_mul m hv hq0 hq1

/-- For `1 / 2 ≤ α < 1`, the `(1 - α)`-quantile of `gaussianReal Tmax v` is antitone in the
variance `v`. -/
theorem gaussianReal_quantile_one_sub_antitone_var (Tmax : ℝ) {v₁ v₂ : ℝ≥0} (hv : v₁ ≤ v₂)
    {α : ℝ} (hα : 1 / 2 ≤ α) (hα1 : α < 1) :
    (ProbabilityTheory.gaussianReal Tmax v₂).quantile (1 - α) ≤
      (ProbabilityTheory.gaussianReal Tmax v₁).quantile (1 - α) := by
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) hα
  have hq0 : 0 < 1 - α := sub_pos.mpr hα1
  have hq1 : 1 - α < 1 := sub_lt_self 1 hα0
  rw [gaussianReal_quantile_eq_add_mul_all Tmax v₂ hq0 hq1,
    gaussianReal_quantile_eq_add_mul_all Tmax v₁ hq0 hq1]
  have hmul := mul_le_mul_of_nonpos_right (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr hv))
    (quantile_gaussianReal_zero_one_one_sub_nonpos hα hα1)
  linarith

end GaussianQuantile

/-! ### Section 2: Time-Budget Lifting Step, Iteration, and Validity -/

section TimeBudgetLifting

/-- Single time-budget lifting step: the `(1 - α)`-quantile of `N(Tmax, σSqLB)`. -/
noncomputable def timeBudgetLiftStep (Tmax α : ℝ) (σSqLB : ℝ≥0) : ℝ :=
  (ProbabilityTheory.gaussianReal Tmax σSqLB).quantile (1 - α)

/-- Definitional expansion of `timeBudgetLiftStep`. -/
lemma timeBudgetLiftStep_def (Tmax α : ℝ) (σSqLB : ℝ≥0) :
    timeBudgetLiftStep Tmax α σSqLB =
      (ProbabilityTheory.gaussianReal Tmax σSqLB).quantile (1 - α) := by
  rfl

/-- At zero variance lower bound, `timeBudgetLiftStep` leaves `Tmax` unchanged. -/
@[simp] theorem timeBudgetLiftStep_zero_var (Tmax : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    timeBudgetLiftStep Tmax α 0 = Tmax := by
  rw [timeBudgetLiftStep_def]
  exact gaussianReal_quantile_zero_var Tmax (1 - α) (sub_pos.mpr hα1) (sub_le_self 1 hα0)

/-- For `1 / 2 ≤ α < 1`, `timeBudgetLiftStep Tmax α v` never exceeds `Tmax`. -/
theorem timeBudgetLiftStep_le_self (Tmax : ℝ) (v : ℝ≥0) {α : ℝ} (hα : 1 / 2 ≤ α) (hα1 : α < 1) :
    timeBudgetLiftStep Tmax α v ≤ Tmax := by
  have h0 : 0 ≤ α := le_trans (by norm_num) hα
  calc timeBudgetLiftStep Tmax α v
      = (ProbabilityTheory.gaussianReal Tmax v).quantile (1 - α) := rfl
    _ ≤ (ProbabilityTheory.gaussianReal Tmax 0).quantile (1 - α) :=
        gaussianReal_quantile_one_sub_antitone_var Tmax bot_le hα hα1
    _ = Tmax := gaussianReal_quantile_zero_var Tmax (1 - α) (sub_pos.mpr hα1) (sub_le_self 1 h0)

/-- Symmetry probabilities for `timeBudgetLiftStep` at positive variance: both the reflected point
`2 * Tmax - μUB` under `N(Tmax, v)` and `Tmax` under the shifted law `N(μUB, v)` have cdf `α`. -/
theorem timeBudgetLiftStep_symm_prob (Tmax α : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hα0 : 0 < α)
    (hα1 : α < 1) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal Tmax v)
        (2 * Tmax - timeBudgetLiftStep Tmax α v) = α ∧
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal (timeBudgetLiftStep Tmax α v) v)
        Tmax = α := by
  have h1 :
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal Tmax v)
        (2 * Tmax - timeBudgetLiftStep Tmax α v) = α := by
    rw [timeBudgetLiftStep_def, gaussianReal_quantile_one_sub_eq Tmax v hα0 hα1,
      sub_sub_cancel, cdf_gaussianReal_quantile Tmax hv hα0 hα1]
  refine ⟨h1, ?_⟩
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv]
  have hshift :
      (Tmax - timeBudgetLiftStep Tmax α v) / √(v : ℝ) =
        ((2 * Tmax - timeBudgetLiftStep Tmax α v) - Tmax) / √(v : ℝ) := by
    ring
  rw [hshift, ← TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one Tmax hv]
  exact h1

/-- Iterative time-budget lifting sequence starting at `Tmax` and updating by `rvlb`. -/
noncomputable def timeBudgetLiftIter (Tmax α : ℝ) (rvlb : ℝ → ℝ≥0) : ℕ → ℝ
  | 0 => Tmax
  | n + 1 => timeBudgetLiftStep Tmax α (rvlb (timeBudgetLiftIter Tmax α rvlb n))

/-- Base value of `timeBudgetLiftIter` at step `0`. -/
@[simp, grind =] theorem timeBudgetLiftIter_zero (Tmax α : ℝ) (rvlb : ℝ → ℝ≥0) :
    timeBudgetLiftIter Tmax α rvlb 0 = Tmax := by
  rfl

/-- Step recurrence of `timeBudgetLiftIter`. -/
@[simp, grind =] theorem timeBudgetLiftIter_succ (Tmax α : ℝ) (rvlb : ℝ → ℝ≥0) (n : ℕ) :
    timeBudgetLiftIter Tmax α rvlb (n + 1) =
      timeBudgetLiftStep Tmax α (rvlb (timeBudgetLiftIter Tmax α rvlb n)) := by
  rfl

/-- Any route with reliability at least `I.α` (`1 / 2 ≤ I.α < 1`) and variance at least `σSqLB`
has expected travel time at most `timeBudgetLiftStep I.Tmax I.α σSqLB`. -/
theorem StopInstance.routeMean_le_timeBudgetLiftStep {V : Type*} [Fintype V] [DecidableEq V]
    {I : StopInstance V} (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1) {σSqLB : ℝ≥0} {r : List V}
    (hσ : σSqLB ≤ I.routeVar r) (hr : I.α ≤ I.routeReliability r) :
    I.routeMean r ≤ timeBudgetLiftStep I.Tmax I.α σSqLB := by
  have hα0 : 0 < I.α := lt_of_lt_of_le (by norm_num) hα
  by_cases hv : I.routeVar r = 0
  · have hσ0 : σSqLB = 0 := le_bot_iff.mp (hσ.trans hv.le)
    subst hσ0
    rw [timeBudgetLiftStep_zero_var I.Tmax hα0.le hα1]
    exact (I.half_le_routeReliability_iff_routeMean_le r).mp (hα.trans hr)
  · have hstep := (timeBudgetLiftStep_symm_prob I.Tmax I.α hv hα0 hα1).2
    rw [I.routeReliability_eq_cdf_gaussianReal] at hr
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (I.routeMean r) hv] at hr
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one
      (timeBudgetLiftStep I.Tmax I.α (I.routeVar r)) hv] at hstep
    have hdiv :
        (I.Tmax - timeBudgetLiftStep I.Tmax I.α (I.routeVar r)) / √(I.routeVar r : ℝ) ≤
          (I.Tmax - I.routeMean r) / √(I.routeVar r : ℝ) :=
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp
        (hstep.trans_le hr)
    have hsqrt : 0 < √(I.routeVar r : ℝ) :=
      Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    have hmean_step : I.routeMean r ≤ timeBudgetLiftStep I.Tmax I.α (I.routeVar r) := by
      have hsub := (div_le_div_iff_of_pos_right hsqrt).mp hdiv
      linarith
    exact hmean_step.trans
      (gaussianReal_quantile_one_sub_antitone_var I.Tmax hσ hα hα1)

/-- Feasible-route convenience form of `StopInstance.routeMean_le_timeBudgetLiftStep`. -/
theorem StopInstance.IsFeasibleRoute.routeMean_le_timeBudgetLiftStep {V : Type*} [Fintype V]
    [DecidableEq V] {I : StopInstance V} (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1) {σSqLB : ℝ≥0}
    {r : List V} (hσ : σSqLB ≤ I.routeVar r) (hr : I.IsFeasibleRoute r) :
    I.routeMean r ≤ timeBudgetLiftStep I.Tmax I.α σSqLB :=
  I.routeMean_le_timeBudgetLiftStep hα hα1 hσ ((I.isFeasibleRoute_iff).mp hr).2

/-- Every iterate of `timeBudgetLiftIter` is a valid upper bound on the expected travel time of
every feasible non-empty route, provided `rvlb` returns a valid variance lower bound whenever `μUB`
is a valid mean upper bound. -/
theorem StopInstance.timeBudgetLiftIter_valid {V : Type*} [Fintype V] [DecidableEq V]
    {I : StopInstance V} (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1) (rvlb : ℝ → ℝ≥0)
    (hrvlb : ∀ μUB : ℝ,
      (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeMean r ≤ μUB) →
      ∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → rvlb μUB ≤ I.routeVar r) :
    ∀ (n : ℕ) (r : List V), I.IsNonEmptyRoute r → I.IsFeasibleRoute r →
      I.routeMean r ≤ timeBudgetLiftIter I.Tmax I.α rvlb n
  | 0, r, _, hr => by
    rw [timeBudgetLiftIter_zero]
    exact (I.half_le_routeReliability_iff_routeMean_le r).mp
      (hα.trans ((I.isFeasibleRoute_iff).mp hr).2)
  | n + 1, r, hne, hr => by
    rw [timeBudgetLiftIter_succ]
    have ih := I.timeBudgetLiftIter_valid hα hα1 rvlb hrvlb n
    exact I.routeMean_le_timeBudgetLiftStep hα hα1
      (hrvlb (timeBudgetLiftIter I.Tmax I.α rvlb n) ih r hne hr)
      ((I.isFeasibleRoute_iff).mp hr).2

/-- Every active route of a chance-constrained feasible first-stage solution has expected travel
time at most `timeBudgetLiftIter I.Tmax I.α rvlb n`. -/
theorem StopInstance.routeMean_le_timeBudgetLiftIter_of_active {V : Type*} [Fintype V]
    [DecidableEq V] {I : StopInstance V} {sol : FirstStageVars V} (hα : 1 / 2 ≤ I.α)
    (hα1 : I.α < 1) (rvlb : ℝ → ℝ≥0)
    (hrvlb : ∀ μUB : ℝ,
      (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeMean r ≤ μUB) →
      ∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → rvlb μUB ≤ I.routeVar r)
    (hsol : I.IsFeasibleFirstStage sol) (n : ℕ) {r : List V} (hr : r ∈ I.activeRoutes sol) :
    I.routeMean r ≤ timeBudgetLiftIter I.Tmax I.α rvlb n :=
  I.timeBudgetLiftIter_valid hα hα1 rvlb hrvlb n r ((I.mem_activeRoutes_iff sol).mp hr).1
    (((I.satisfiesChanceConstraints_iff sol).mp hsol.satisfiesChanceConstraints) r hr)

end TimeBudgetLifting

/-! ### Section 3: Lifted Gavish–Graves Flow Upper Bound -/

section LiftedFlowUB
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma z_eq_zero_of_x_eq_zero {I : StopInstance V} {sol : FirstStageVars V}
    (hub : I.SatisfiesFlowUB sol) (hz0 : ∀ e ∈ fullArcFinset V, 0 ≤ sol.z e)
    {e : V × V} (he : e ∈ fullArcFinset V) (hx : sol.x e = 0) : sol.z e = 0 :=
  le_antisymm (by simpa [hx] using (I.satisfiesFlowUB_iff sol).mp hub e he) (hz0 e he)

private lemma z_succ_of_customer_step {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsLiteralRelaxedFirstStage sol) {u k v : V} (hk : k ∈ I.customers)
    (huk : u ≠ k) (hkv : k ≠ v) (hx_in : sol.x (u, k) = 1) (hx_out : sol.x (k, v) = 1) :
    sol.z (k, v) = sol.z (u, k) + I.μ k v := by
  obtain ⟨_, hconn, hfb, hub, _, _, hint⟩ := (I.isLiteralRelaxedFirstStage_iff sol).mp hsol
  rw [I.satisfiesConnectivity_iff] at hconn
  rw [I.satisfiesFlowBalance_iff] at hfb
  obtain ⟨hy_dom, hx_dom, hz0, _⟩ := (I.satisfiesIntDomains_iff sol).mp hint
  have hkc := I.mem_customers_iff.mp hk
  have hy_le : sol.y k ≤ 1 := by rcases hy_dom k hk with h | h <;> linarith
  have hin_mem : (u, k) ∈ (fullArcFinset V).filter (·.2 = k) := by simp [huk]
  have hout_mem : (k, v) ∈ (fullArcFinset V).filter (·.1 = k) := by simp [hkv]
  have hin0 : ∀ e ∈ (fullArcFinset V).filter (·.2 = k), 0 ≤ sol.x e := fun e he ↦ by
    rcases hx_dom e (Finset.mem_of_mem_filter e he) (fun h ↦
      hkc.2 ((Finset.mem_filter.mp he).2 ▸ congrArg Prod.snd h)) with h | h <;> linarith
  have hout0 : ∀ e ∈ (fullArcFinset V).filter (·.1 = k), 0 ≤ sol.x e := fun e he ↦ by
    rcases hx_dom e (Finset.mem_of_mem_filter e he) (fun h ↦
      hkc.1 ((Finset.mem_filter.mp he).2 ▸ congrArg Prod.fst h)) with h | h <;> linarith
  have hin_z : ∀ e ∈ ((fullArcFinset V).filter (·.2 = k)).erase (u, k), sol.x e = 0 := fun e he ↦ by
    have hsum := (hconn k hk).1
    rw [← Finset.add_sum_erase _ _ hin_mem, hx_in] at hsum
    linarith [Finset.single_le_sum (fun a ha ↦ hin0 a (Finset.mem_of_mem_erase ha)) he,
      hin0 e (Finset.mem_of_mem_erase he)]
  have hout_z : ∀ e ∈ ((fullArcFinset V).filter (·.1 = k)).erase (k, v), sol.x e = 0 :=
    fun e he ↦ by
      have hsum := (hconn k hk).2
      rw [← Finset.add_sum_erase _ _ hout_mem, hx_out] at hsum
      linarith [Finset.single_le_sum (fun a ha ↦ hout0 a (Finset.mem_of_mem_erase ha)) he,
        hout0 e (Finset.mem_of_mem_erase he)]
  have hzin : ∑ e ∈ (fullArcFinset V).filter (·.2 = k), sol.z e = sol.z (u, k) := by
    rw [← Finset.add_sum_erase _ _ hin_mem, Finset.sum_eq_zero fun e he ↦
      z_eq_zero_of_x_eq_zero hub hz0 (Finset.mem_of_mem_filter e (Finset.mem_of_mem_erase he))
        (hin_z e he), add_zero]
  have hzout : ∑ e ∈ (fullArcFinset V).filter (·.1 = k), sol.z e = sol.z (k, v) := by
    rw [← Finset.add_sum_erase _ _ hout_mem, Finset.sum_eq_zero fun e he ↦
      z_eq_zero_of_x_eq_zero hub hz0 (Finset.mem_of_mem_filter e (Finset.mem_of_mem_erase he))
        (hout_z e he), add_zero]
  have hμout : ∑ e ∈ (fullArcFinset V).filter (·.1 = k), I.μ e.1 e.2 * sol.x e = I.μ k v := by
    rw [← Finset.add_sum_erase _ _ hout_mem, hx_out, mul_one,
      Finset.sum_eq_zero fun e he ↦ by rw [hout_z e he, mul_zero], add_zero]
  linarith [hfb k hk]

private lemma z_prefix_eq_sum_of_route_prefix {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsLiteralRelaxedFirstStage sol) :
    ∀ (l : List V) (j : V), (I.source :: (l ++ [j])).Nodup →
      (∀ k ∈ l, k ∈ I.customers) → (l = [] → j ∈ I.customers) →
      (∀ e ∈ arcList (I.source :: (l ++ [j])), sol.x e = 1) →
      sol.z ((I.source :: l).getLast (List.cons_ne_nil _ _), j) =
        ((arcList (I.source :: (l ++ [j]))).map fun e ↦ I.μ e.1 e.2).sum := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro j _ _ hj hx
    have hjc := hj rfl
    have hdep := (I.satisfiesDepotFlow_iff sol).mp
      ((I.isLiteralRelaxedFirstStage_iff sol).mp hsol).2.2.2.2.2.1 j hjc
    simp [hdep, hx (I.source, j) (by simp)]
  | append_singleton l' b ih =>
    intro j hnd hl _ hx
    have hb : b ∈ I.customers := hl b (by simp)
    have hp_eq : I.source :: ((l' ++ [b]) ++ [j]) = (I.source :: (l' ++ [b])) ++ [j] := by
      simp [List.append_assoc]
    have hp_ne : I.source :: (l' ++ [b]) ≠ [] := List.cons_ne_nil _ _
    have hp_last : (I.source :: (l' ++ [b])).getLast hp_ne = b := by
      rw [List.getLast_cons (by simp), List.getLast_append_singleton]
    have harc_split : arcList (I.source :: ((l' ++ [b]) ++ [j])) =
        arcList (I.source :: (l' ++ [b])) ++ [(b, j)] := by
      rw [hp_eq, arcList_append hp_ne (List.cons_ne_nil j []), hp_last]
      simp
    have hnd_init : (I.source :: (l' ++ [b])).Nodup := (List.nodup_append.mp (hp_eq ▸ hnd)).1
    have hx_init : ∀ e ∈ arcList (I.source :: (l' ++ [b])), sol.x e = 1 := fun e he ↦
      hx e (by rw [harc_split]; exact List.mem_append_left _ he)
    let a : V := (I.source :: l').getLast (List.cons_ne_nil _ _)
    have ha_eq : I.source :: (l' ++ [b]) = (I.source :: l') ++ [b] := by simp
    have harc_ab : arcList (I.source :: (l' ++ [b])) = arcList (I.source :: l') ++ [(a, b)] := by
      rw [ha_eq, arcList_append (List.cons_ne_nil _ _) (List.cons_ne_nil b [])]
      simp [a]
    have hab_ne : a ≠ b := fun h ↦ (List.nodup_append.mp (ha_eq ▸ hnd_init)).2.2 a
      (List.getLast_mem _) b (List.mem_singleton_self b) h
    have hbj_ne : b ≠ j := fun h ↦ (List.nodup_append.mp (hp_eq ▸ hnd)).2.2 b (by simp) j
      (List.mem_singleton_self j) h
    rw [hp_last, z_succ_of_customer_step hsol hb hab_ne hbj_ne
      (hx_init (a, b) (by rw [harc_ab]; simp)) (hx (b, j) (by rw [harc_split]; simp)),
      ih b hnd_init (fun k hk ↦ hl k (List.mem_append_left _ hk)) (fun _ ↦ hb) hx_init, harc_split]
    simp

omit [Fintype V] [DecidableEq V] in
private lemma exists_split_of_mem_arcList :
    ∀ {w : List V} {i j : V}, (i, j) ∈ arcList w →
      ∃ A B : List V, w = A ++ [i, j] ++ B
  | [], _, _, he => by simp at he
  | [_], _, _, he => by simp at he
  | u :: v :: xs, i, j, he => by
    rw [arcList_cons_cons, List.mem_cons] at he
    rcases he with h1 | htail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact ⟨[], xs, rfl⟩
    · obtain ⟨A, B, hAB⟩ := exists_split_of_mem_arcList htail
      exact ⟨u :: A, B, by rw [hAB, List.cons_append, List.cons_append]⟩

private lemma z_add_sink_mean_le_routeMean_of_mem_activeRoutes {I : StopInstance V}
    {sol : FirstStageVars V} (hfl : I.IsLiteralRelaxedFirstStage sol)
    (hμ : I.MeanTriangleIneq) (hsink : I.μ I.sink I.sink = 0) {r : List V}
    (hr : r ∈ I.activeRoutes sol) {i j : V} (hij : (i, j) ∈ arcFinset r) :
    sol.z (i, j) + I.μ j I.sink ≤ I.routeMean r := by
  obtain ⟨hr_ne, hx_r⟩ := (I.mem_activeRoutes_iff sol).mp hr
  have hroute : I.IsRoute r := (I.isNonEmptyRoute_iff.mp hr_ne).1
  have hnd : r.Nodup := hroute.nodup
  obtain ⟨A, B, hAB⟩ := exists_split_of_mem_arcList (mem_arcFinset_iff.mp hij)
  have hr_split : r = (A ++ [i]) ++ (j :: B) := by
    rw [hAB]; simp [List.append_assoc]
  have hP_ne : A ++ [i] ≠ [] := by simp
  have hP_head : (A ++ [i]).head? = some I.source := by
    have hhd := hroute.head?_eq
    rw [hr_split, List.head?_append_of_ne_nil _ hP_ne] at hhd
    exact hhd
  obtain ⟨l, hl_eq⟩ : ∃ l : List V, A ++ [i] = I.source :: l := by
    cases hP : A ++ [i] with
    | nil => exact absurd hP hP_ne
    | cons a t =>
      have ha : a = I.source := by simpa [hP] using hP_head
      exact ⟨t, ha ▸ rfl⟩
  have hP_last : (I.source :: l).getLast (List.cons_ne_nil _ _) = i := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast, ← hl_eq, List.getLast?_concat]
  have hr_eq : r = (I.source :: (l ++ [j])) ++ B := by
    rw [hr_split, hl_eq]; simp [List.append_assoc]
  have hnd_pref : (I.source :: (l ++ [j])).Nodup :=
    (List.nodup_append.mp (hr_eq ▸ hnd)).1
  have hl_cust : ∀ k ∈ l, k ∈ I.customers := fun k hk ↦ by
    have hk_P : k ∈ A ++ [i] := hl_eq ▸ List.mem_cons_of_mem I.source hk
    have hk_r : k ∈ r := hr_split ▸ List.mem_append_left _ hk_P
    refine I.mem_customers_iff.mpr ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hnd' : (I.source :: l).Nodup := hl_eq ▸ (List.nodup_append.mp (hr_split ▸ hnd)).1
      exact (List.nodup_cons.mp hnd').1 (h0 ▸ hk)
    · have hsnk : I.sink ∈ j :: B :=
        List.mem_of_getLast? (by simpa [hr_split] using hroute.getLast?_eq)
      exact (List.nodup_append.mp (hr_split ▸ hnd)).2.2 k hk_P I.sink hsnk h0
  have hl_nil : l = [] → j ∈ I.customers := fun h0 ↦ by
    have hij_ne_ss : (i, j) ≠ (I.source, I.sink) := (hr_ne.arc_props hij).1
    have hi_src : i = I.source := by
      have := hP_last; rw [h0, List.getLast_singleton] at this; exact this.symm
    have hj_ne_snk : j ≠ I.sink := fun h ↦ hij_ne_ss (Prod.ext hi_src h)
    have hj_ne_src : j ≠ I.source := fun h ↦ by
      have hnd' := hnd_pref; rw [h0] at hnd'
      exact (List.nodup_cons.mp hnd').1 (by simp [h])
    exact I.mem_customers_iff.mpr ⟨hj_ne_src, hj_ne_snk⟩
  have harc_r : arcList r = arcList (I.source :: (l ++ [j])) ++ arcList (j :: B) := by
    have hj_ne : j :: B ≠ [] := List.cons_ne_nil j B
    have hpref_ne : I.source :: l ≠ [] := List.cons_ne_nil _ _
    have h1 : r = (I.source :: l) ++ (j :: B) := by rw [hr_split, hl_eq]
    have h2 : I.source :: (l ++ [j]) = (I.source :: l) ++ [j] := by simp
    rw [h1, arcList_append hpref_ne hj_ne, h2, arcList_append hpref_ne (List.cons_ne_nil j []),
      hP_last]
    simp [List.append_assoc]
  have hx_pref : ∀ e ∈ arcList (I.source :: (l ++ [j])), sol.x e = 1 := fun e he ↦
    hx_r e (mem_arcFinset_iff.mpr (by rw [harc_r]; exact List.mem_append_left _ he))
  have hz_eq := z_prefix_eq_sum_of_route_prefix hfl l j hnd_pref hl_cust hl_nil hx_pref
  rw [hP_last] at hz_eq
  rw [I.routeMean_eq_list_sum hnd, harc_r, List.map_append, List.sum_append, ← hz_eq]
  refine add_le_add le_rfl ?_
  cases B with
  | nil =>
    have hlast : ([j] : List V).getLast? = some I.sink := by
      simpa [hr_split] using hroute.getLast?_eq
    obtain rfl : j = I.sink := by simpa using hlast
    simp [hsink]
  | cons b bs =>
    have hjB_nd : (j :: b :: bs).Nodup :=
      (List.nodup_append.mp (hr_split ▸ hnd)).2.1
    have hjB_dir : (stopDigraph V).IsDirectedPath (j :: b :: bs) :=
      isDirectedPath_stopDigraph_iff.mpr ⟨List.cons_ne_nil _ _, hjB_nd⟩
    have hjB_last : (j :: b :: bs).getLast? = some I.sink := by
      simpa [hr_split] using hroute.getLast?_eq
    rw [← I.routeMean_eq_list_sum hjB_nd]
    exact hμ.arc_le_routeMean hjB_dir (by simp) rfl hjB_last

/-- Under mean triangle inequality and `I.μ I.sink I.sink = 0`, any valid upper bound `μUB` on
all active route expectations tightens the Gavish–Graves arrival-time flow upper bound on every
arc distinct from `(I.source, I.sink)`. -/
theorem StopInstance.liftedFlowUB_of_routeMean_le {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsRelaxedFirstStage sol) (hμ : I.MeanTriangleIneq) (hsink : I.μ I.sink I.sink = 0)
    {μUB : ℝ} (hUB : ∀ r ∈ I.activeRoutes sol, I.routeMean r ≤ μUB)
    {e : V × V} (he : e ∈ fullArcFinset V) (hne : e ≠ (I.source, I.sink)) :
    sol.z e ≤ (μUB - I.μ e.2 I.sink) * sol.x e := by
  have hfl := hsol.isLiteralRelaxedFirstStage
  have hflow := hsol.isIntegerRouteFlow
  rcases hflow.x_eq_zero_or_one hne with hx0 | hx1
  · obtain ⟨_, _, _, hub, _, _, hint⟩ := (I.isLiteralRelaxedFirstStage_iff sol).mp hfl
    obtain ⟨_, _, hz0, _⟩ := (I.satisfiesIntDomains_iff sol).mp hint
    rw [hx0, z_eq_zero_of_x_eq_zero hub hz0 he hx0, mul_zero]
  · obtain ⟨r, hr, her⟩ := (hflow.x_eq_one_iff he hne).mp hx1
    rcases e with ⟨i, j⟩
    have hle := (z_add_sink_mean_le_routeMean_of_mem_activeRoutes hfl hμ hsink hr her).trans
      (hUB r hr)
    dsimp only at hx1 ⊢
    rw [hx1, mul_one]
    linarith

/-- Full lifted `SatisfiesFlowUB` for `{ I with Tmax := μUB }`, holding whenever
`(I.source, I.sink)` either carries zero empty-route flow or already satisfies the lifted bound. -/
theorem StopInstance.satisfiesFlowUB_of_routeMean_le {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol) (hμ : I.MeanTriangleIneq)
    (hsink : I.μ I.sink I.sink = 0) {μUB : ℝ}
    (hUB : ∀ r ∈ I.activeRoutes sol, I.routeMean r ≤ μUB)
    (hss : sol.x (I.source, I.sink) = 0 ∨
      sol.z (I.source, I.sink) ≤ (μUB - I.μ I.sink I.sink) * sol.x (I.source, I.sink)) :
    ({ I with Tmax := μUB } : StopInstance V).SatisfiesFlowUB sol := by
  rw [StopInstance.satisfiesFlowUB_iff]
  intro e he
  by_cases hne : e = (I.source, I.sink)
  · subst hne
    rcases hss with hx0 | hle
    · obtain ⟨_, _, _, hub, _, _, hint⟩ :=
        (I.isLiteralRelaxedFirstStage_iff sol).mp hsol.isLiteralRelaxedFirstStage
      obtain ⟨_, _, hz0, _⟩ := (I.satisfiesIntDomains_iff sol).mp hint
      rw [hx0, z_eq_zero_of_x_eq_zero hub hz0 he hx0, mul_zero]
    · exact hle
  · exact I.liftedFlowUB_of_routeMean_le hsol hμ hsink hUB he hne

/-- Time-budget lifting iterates preserve `SatisfiesFlowUB` for any chance-constrained feasible
first-stage solution whenever empty-route flow on `(I.source, I.sink)` vanishes or respects the
lifted bound. -/
theorem StopInstance.satisfiesFlowUB_timeBudgetLiftIter {I : StopInstance V}
    {sol : FirstStageVars V} (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1) (rvlb : ℝ → ℝ≥0)
    (hrvlb : ∀ μUB : ℝ,
      (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeMean r ≤ μUB) →
      ∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → rvlb μUB ≤ I.routeVar r)
    (hsol : I.IsFeasibleFirstStage sol) (hμ : I.MeanTriangleIneq) (hsink : I.μ I.sink I.sink = 0)
    (n : ℕ) (hss : sol.x (I.source, I.sink) = 0 ∨
      sol.z (I.source, I.sink) ≤
        (timeBudgetLiftIter I.Tmax I.α rvlb n - I.μ I.sink I.sink) * sol.x (I.source, I.sink)) :
    ({ I with Tmax := timeBudgetLiftIter I.Tmax I.α rvlb n } : StopInstance V).SatisfiesFlowUB
      sol :=
  I.satisfiesFlowUB_of_routeMean_le hsol.isRelaxedFirstStage hμ hsink
    (fun _ hr ↦ I.routeMean_le_timeBudgetLiftIter_of_active hα hα1 rvlb hrvlb hsol n hr) hss

/-- Modifying `sol.z` on `(I.source, I.sink)` preserves `(sol.x, sol.y)` and satisfies the full
chance-relaxed formulation `{ I with Tmax := μUB }.IsRelaxedFirstStage` whenever either
`sol.x (I.source, I.sink) = 0` or `0 ≤ μUB ∧ I.μ I.source I.sink ≤ μUB`. -/
theorem StopInstance.exists_z_lifted_isRelaxedFirstStage_of_routeMean_le {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol) (hμ : I.MeanTriangleIneq)
    (hdiag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0) {μUB : ℝ}
    (hUB : ∀ r ∈ I.activeRoutes sol, I.routeMean r ≤ μUB)
    (hss : sol.x (I.source, I.sink) = 0 ∨ (0 ≤ μUB ∧ I.μ I.source I.sink ≤ μUB)) :
    ∃ z : V × V → ℝ,
      ({ I with Tmax := μUB } : StopInstance V).IsRelaxedFirstStage
        { x := sol.x, y := sol.y, z := z } := by
  let I' : StopInstance V := { I with Tmax := μUB }
  have hcust : I'.customers = I.customers := by simp [I', StopInstance.customers_def]
  let z' : V × V → ℝ := fun e ↦
    if e = (I.source, I.sink) then min (sol.z (I.source, I.sink)) (μUB * sol.x (I.source, I.sink))
    else sol.z e
  obtain ⟨hfl, hbnd, hsec⟩ := (I.isRelaxedFirstStage_iff sol).mp hsol
  obtain ⟨hse, hconn, hfb, _, hlb, hdf, hint⟩ := (I.isLiteralRelaxedFirstStage_iff sol).mp hfl
  obtain ⟨hy_dom, hx_dom, hz0, m₀, hm₀⟩ := (I.satisfiesIntDomains_iff sol).mp hint
  have hx_ss_nonneg : 0 ≤ sol.x (I.source, I.sink) := hm₀ ▸ Nat.cast_nonneg m₀
  refine ⟨z', (I'.isRelaxedFirstStage_iff _).mpr
    ⟨(I'.isLiteralRelaxedFirstStage_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [I'.satisfiesStartEnd_iff]; exact (I.satisfiesStartEnd_iff sol).mp hse
  · rw [I'.satisfiesConnectivity_iff, hcust]; exact (I.satisfiesConnectivity_iff sol).mp hconn
  · rw [I'.satisfiesFlowBalance_iff, hcust]
    intro k hk
    have hkc := I.mem_customers_iff.mp hk
    dsimp only
    rw [Finset.sum_congr rfl fun e he ↦ ite_eq_right_iff.mpr fun h ↦
          absurd ((congrArg Prod.fst h).symm.trans (Finset.mem_filter.mp he).2) hkc.1.symm,
      Finset.sum_congr rfl fun e he ↦ ite_eq_right_iff.mpr fun h ↦
          absurd ((congrArg Prod.snd h).symm.trans (Finset.mem_filter.mp he).2) hkc.2.symm]
    exact (I.satisfiesFlowBalance_iff sol).mp hfb k hk
  · rw [I'.satisfiesFlowUB_iff]
    intro e he
    by_cases hne : e = (I.source, I.sink)
    · subst hne; dsimp only [I', z']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hdiag.2, sub_zero]
      exact min_le_right _ _
    · dsimp only [I', z']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact I.liftedFlowUB_of_routeMean_le hsol hμ hdiag.2 hUB he hne
  · rw [I'.satisfiesFlowLB_iff]
    intro e he
    by_cases hne : e = (I.source, I.sink)
    · subst hne; dsimp only [I', z']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine le_min (((I.satisfiesFlowLB_iff sol).mp hlb) (I.source, I.sink) he) ?_
      rw [hdiag.1, zero_add]
      rcases hss with hx0 | ⟨_, hμss⟩
      · rw [hx0, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right hμss hx_ss_nonneg
    · dsimp only [I', z']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact ((I.satisfiesFlowLB_iff sol).mp hlb) e he
  · rw [I'.satisfiesDepotFlow_iff, hcust]
    intro k hk
    have hne : (I.source, k) ≠ (I.source, I.sink) := fun h ↦
      (I.mem_customers_iff.mp hk).2 (Prod.mk.inj h).2
    dsimp only [I', z']
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact (I.satisfiesDepotFlow_iff sol).mp hdf k hk
  · rw [I'.satisfiesIntDomains_iff, hcust]
    refine ⟨hy_dom, hx_dom, fun e he ↦ ?_, m₀, hm₀⟩
    by_cases hne : e = (I.source, I.sink)
    · subst hne; dsimp only [z']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine le_min (hz0 (I.source, I.sink) he) ?_
      rcases hss with hx0 | ⟨hμUB, _⟩
      · rw [hx0, mul_zero]
      · exact mul_nonneg hμUB hx_ss_nonneg
    · dsimp only [z']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact hz0 e he
  · rw [I'.satisfiesDepotBoundary_iff, hcust]; exact (I.satisfiesDepotBoundary_iff sol).mp hbnd
  · rw [I'.satisfiesSubtourElim_iff, hcust]; exact (I.satisfiesSubtourElim_iff sol).mp hsec

/-- Any chance-constrained feasible first-stage solution admits lifted arrival-time flows `z`
satisfying `{ I with Tmax := timeBudgetLiftIter I.Tmax I.α rvlb n }.IsRelaxedFirstStage` whenever
empty-route flow vanishes or `0 ≤ μUB` and `I.μ I.source I.sink ≤ μUB`. -/
theorem StopInstance.exists_z_lifted_isRelaxedFirstStage_timeBudgetLiftIter {I : StopInstance V}
    {sol : FirstStageVars V} (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1) (rvlb : ℝ → ℝ≥0)
    (hrvlb : ∀ μUB : ℝ,
      (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeMean r ≤ μUB) →
      ∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → rvlb μUB ≤ I.routeVar r)
    (hsol : I.IsFeasibleFirstStage sol) (hμ : I.MeanTriangleIneq)
    (hdiag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0) (n : ℕ)
    (hss : sol.x (I.source, I.sink) = 0 ∨
      (0 ≤ timeBudgetLiftIter I.Tmax I.α rvlb n ∧
        I.μ I.source I.sink ≤ timeBudgetLiftIter I.Tmax I.α rvlb n)) :
    ∃ z : V × V → ℝ,
      ({ I with Tmax := timeBudgetLiftIter I.Tmax I.α rvlb n } : StopInstance V).IsRelaxedFirstStage
        { x := sol.x, y := sol.y, z := z } :=
  I.exists_z_lifted_isRelaxedFirstStage_of_routeMean_le hsol.isRelaxedFirstStage hμ hdiag
    (fun _ hr ↦ I.routeMean_le_timeBudgetLiftIter_of_active hα hα1 rvlb hrvlb hsol n hr) hss

/-- When `0 ≤ I.μ I.source I.sink` and at least one feasible non-empty route exists, every feasible
first-stage solution admits lifted arrival-time flows `z` for `timeBudgetLiftIter` without
extra hypotheses on `(I.source, I.sink)`. -/
theorem StopInstance.exists_z_lifted_isRelaxedFirstStage_timeBudgetLiftIter_of_exists_feasibleRoute
    {I : StopInstance V} {sol : FirstStageVars V} (hα : 1 / 2 ≤ I.α) (hα1 : I.α < 1)
    (rvlb : ℝ → ℝ≥0)
    (hrvlb : ∀ μUB : ℝ,
      (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeMean r ≤ μUB) →
      ∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → rvlb μUB ≤ I.routeVar r)
    (hsol : I.IsFeasibleFirstStage sol) (hμ : I.MeanTriangleIneq)
    (hdiag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ_ss : 0 ≤ I.μ I.source I.sink)
    (hfeas_ne : ∃ r₀ : List V, I.IsNonEmptyRoute r₀ ∧ I.IsFeasibleRoute r₀) (n : ℕ) :
    ∃ z : V × V → ℝ,
      ({ I with Tmax := timeBudgetLiftIter I.Tmax I.α rvlb n } : StopInstance V).IsRelaxedFirstStage
        { x := sol.x, y := sol.y, z := z } := by
  obtain ⟨r₀, hr₀_ne, hr₀_feas⟩ := hfeas_ne
  have hr₀ := I.isRoute_iff.mp (I.isNonEmptyRoute_iff.mp hr₀_ne).1
  have hle : I.μ I.source I.sink ≤ timeBudgetLiftIter I.Tmax I.α rvlb n :=
    (hμ.arc_le_routeMean hr₀.1 (le_of_lt (I.isNonEmptyRoute_iff.mp hr₀_ne).2)
      hr₀.2.1 hr₀.2.2).trans (I.timeBudgetLiftIter_valid hα hα1 rvlb hrvlb n r₀ hr₀_ne hr₀_feas)
  exact I.exists_z_lifted_isRelaxedFirstStage_timeBudgetLiftIter hα hα1 rvlb hrvlb hsol hμ hdiag n
    (.inr ⟨hμ_ss.trans hle, hle⟩)

end LiftedFlowUB

/-! ### Section 4: Sharpness Counterexamples -/

section Counterexamples

private noncomputable def counterexampleAlphaLtHalfInstance : StopInstance (Fin 3) where
  source := 0
  sink := 2
  source_ne_sink := by decide
  profit _ := 1
  profit_nonneg _ _ _ := by norm_num
  μ u v := if u = v then 0 else 1
  σSq u v := if u = v then 0 else if u = 0 ∧ v = 1 then 4 else 5
  Tmax := 0
  α := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-1)
  fleetSize := 1

/-- Counterexample showing sharpness of `1 / 2 ≤ I.α` for
`StopInstance.routeMean_le_timeBudgetLiftStep`: there exists a `Fin 3` instance satisfying both
triangle inequalities with `0 < I.α < 1 / 2`, a feasible non-empty route `r`, and a variance
lower bound `σSqLB ≤ I.routeVar r` with `timeBudgetLiftStep I.Tmax I.α σSqLB < I.routeMean r`. -/
theorem StopInstance.exists_not_routeMean_le_timeBudgetLiftStep_of_alpha_lt_half :
    ∃ (I : StopInstance (Fin 3)) (r : List (Fin 3)) (σSqLB : ℝ≥0),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 0 < I.α ∧ I.α < 1 / 2 ∧
        I.IsNonEmptyRoute r ∧ I.IsFeasibleRoute r ∧ σSqLB ≤ I.routeVar r ∧
        timeBudgetLiftStep I.Tmax I.α σSqLB < I.routeMean r := by
  let I := counterexampleAlphaLtHalfInstance
  let r : List (Fin 3) := [0, 1, 2]
  let σSqLB : ℝ≥0 := 1
  have hμ : I.MeanTriangleIneq := by
    rw [I.meanTriangleIneq_def]
    intro i j k hij hjk hik
    simp [I, counterexampleAlphaLtHalfInstance, hij, hjk, hik]
  have hσ : I.VarTriangleIneq := by
    rw [I.varTriangleIneq_def]
    intro i j k hij hjk hik
    simp only [I, counterexampleAlphaLtHalfInstance, hij, hjk, hik, ↓reduceIte]
    split_ifs <;> norm_num
  have hα0 : 0 < I.α :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-1)
  have hα1 : I.α < 1 / 2 := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  have hr_route : I.IsRoute r := by
    rw [I.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    exact ⟨by decide, by decide, rfl, rfl⟩
  have hr_ne : I.IsNonEmptyRoute r := (I.isNonEmptyRoute_iff).mpr ⟨hr_route, by decide⟩
  have hmean : I.routeMean r = 2 := by
    rw [I.routeMean_eq_list_sum hr_route.nodup]
    simp [r, I, counterexampleAlphaLtHalfInstance, arcList_cons_cons, arcList_singleton]
    norm_num
  have hvar : I.routeVar r = 9 := by
    rw [I.routeVar_eq_list_sum hr_route.nodup]
    simp [r, I, counterexampleAlphaLtHalfInstance, arcList_cons_cons, arcList_singleton]
    norm_num
  have hrel :
      I.routeReliability r =
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-2 / 3) := by
    rw [I.routeReliability_eq_cdf_zero_one (by rw [hvar]; norm_num), hmean, hvar]
    change ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      ((0 - 2) / √((9 : ℝ≥0) : ℝ)) = _
    congr 1
    have h9 : ((9 : ℝ≥0) : ℝ) = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
    ring
  have hr_feas : I.IsFeasibleRoute r := by
    refine (I.isFeasibleRoute_iff).mpr ⟨hr_route, ?_⟩
    rw [hrel]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)).le
  have hq_alpha : (ProbabilityTheory.gaussianReal 0 1).quantile I.α = -1 :=
    MeasureTheory.Measure.quantile_eq_of_cdf_eq _
      (strictMonoOn_cdf_gaussianReal_preimage 0 one_ne_zero) rfl
      ⟨hα0, hα1.trans (by norm_num)⟩
  have hstep : timeBudgetLiftStep I.Tmax I.α σSqLB = 1 := by
    rw [timeBudgetLiftStep_def]
    change (ProbabilityTheory.gaussianReal 0 1).quantile (1 - I.α) = 1
    rw [gaussianReal_quantile_one_sub_eq 0 1 hα0 (hα1.trans (by norm_num)), hq_alpha]
    ring
  refine ⟨I, r, σSqLB, hμ, hσ, hα0, hα1, hr_ne, hr_feas, by rw [hvar]; norm_num, ?_⟩
  rw [hstep, hmean]
  norm_num

private noncomputable def counterexampleAlgo1GeInstance : StopInstance (Fin 4) where
  source := 0
  sink := 3
  source_ne_sink := by decide
  profit k := if k = 1 then 10 else 0
  profit_nonneg _ _ _ := by split_ifs <;> norm_num
  μ u v :=
    |(![(0 : ℝ), 4, 5, 9] u) - (![(0 : ℝ), 4, 5, 9] v)| +
      (if u ≠ v ∧ (u = 2 ∨ v = 2) then 1 / 2 else 0)
  σSq u v := if u = v then 0 else if u = 2 ∨ v = 2 then 50 else 1 / 2
  Tmax := 10
  α := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (1 / 2)
  fleetSize := 1

private lemma algo1Ge_routeMean_opt :
    counterexampleAlgo1GeInstance.routeMean [0, 1, 3] = 9 := by
  rw [counterexampleAlgo1GeInstance.routeMean_eq_list_sum (by decide)]
  simp [counterexampleAlgo1GeInstance, arcList_cons_cons, arcList_singleton]
  norm_num

private lemma algo1Ge_two_mem_pathInterior {r : List (Fin 4)}
    (hne : counterexampleAlgo1GeInstance.IsNonEmptyRoute r)
    (hmean : counterexampleAlgo1GeInstance.Tmax ≤ counterexampleAlgo1GeInstance.routeMean r) :
    (2 : Fin 4) ∈ Digraph.pathInterior r := by
  by_contra hnot
  obtain ⟨hr, hw_ne⟩ := counterexampleAlgo1GeInstance.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hne
  set w := Digraph.pathInterior r
  have hw_nd : w.Nodup := hr.nodup.sublist (List.IsInfix.sublist
    ⟨[0], [3], hr.eq_cons_pathInterior_concat.symm⟩)
  have hw_eq1 : ∀ x ∈ w, x = (1 : Fin 4) := fun x hx ↦ by
    have hcust := counterexampleAlgo1GeInstance.mem_customers_iff.mp
      (counterexampleAlgo1GeInstance.customerFinset_subset_customers r
        (by rw [counterexampleAlgo1GeInstance.customerFinset_isRoute hr, mem_nodeFinset_iff]
            exact hx))
    have hx2 : x ≠ 2 := fun h ↦ hnot (h ▸ hx)
    fin_cases x <;> simp_all [counterexampleAlgo1GeInstance]
  have hw_single : w = [1] := by
    cases hw : w with
    | nil => exact absurd hw hw_ne
    | cons a t =>
      have ha1 : a = 1 := hw_eq1 a (by simp [hw])
      cases t with
      | nil => simp [ha1]
      | cons b bs =>
        have hb1 : b = 1 := hw_eq1 b (by simp [hw])
        rw [hw] at hw_nd
        exact absurd (ha1 ▸ hb1 ▸ List.mem_cons_self) (List.nodup_cons.mp hw_nd).1
  have hr_eq : r = [0, 1, 3] := by
    simpa [counterexampleAlgo1GeInstance, w, hw_single] using hr.eq_cons_pathInterior_concat
  rw [hr_eq, algo1Ge_routeMean_opt] at hmean
  dsimp [counterexampleAlgo1GeInstance] at hmean
  norm_num at hmean

private lemma algo1Ge_hundred_le_routeVar {r : List (Fin 4)}
    (hne : counterexampleAlgo1GeInstance.IsNonEmptyRoute r)
    (hmean : counterexampleAlgo1GeInstance.Tmax ≤ counterexampleAlgo1GeInstance.routeMean r) :
    (100 : ℝ≥0) ≤ counterexampleAlgo1GeInstance.routeVar r := by
  have hr := (counterexampleAlgo1GeInstance.isNonEmptyRoute_iff.mp hne).1
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (algo1Ge_two_mem_pathInterior hne hmean)
  let a : Fin 4 := (0 :: A).getLast (List.cons_ne_nil 0 A)
  let b : Fin 4 := (B ++ [3]).head (by simp)
  have hr_eq : r = ((0 :: A).dropLast ++ [a]) ++ [2] ++ ([b] ++ (B ++ [3]).tail) := by
    have h1 := hr.eq_cons_pathInterior_concat
    have h2 : (0 :: A).dropLast ++ [a] = 0 :: A :=
      List.dropLast_append_getLast (List.cons_ne_nil 0 A)
    have h3 : [b] ++ (B ++ [3]).tail = B ++ [3] := by
      cases B <;> simp [b]
    rw [h1, hAB, h2, h3]
    simp [counterexampleAlgo1GeInstance, List.append_assoc]
  have hinf : [a, 2, b] <:+: r :=
    ⟨(0 :: A).dropLast, (B ++ [3]).tail, by simpa [List.append_assoc] using hr_eq.symm⟩
  have hsub : {(a, 2), (2, b)} ⊆ arcFinset r := fun e he ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    refine arcFinset_infix_subset hinf (mem_arcFinset_iff.mpr ?_)
    rcases he with rfl | rfl <;> simp [arcList_cons_cons]
  have ha2 : a ≠ 2 := fun h ↦ by
    have hnd := hr.nodup
    have ha_mem : a ∈ 0 :: A := List.getLast_mem (List.cons_ne_nil 0 A)
    have h1 : r = (0 :: A) ++ 2 :: (B ++ [3]) := by
      simpa [counterexampleAlgo1GeInstance, hAB, List.append_assoc] using
        hr.eq_cons_pathInterior_concat
    rw [h1] at hnd
    exact (List.nodup_append.mp hnd).2.2 a ha_mem 2 (by simp) h
  have hb2 : 2 ≠ b := fun h ↦ by
    have hnd := hr.nodup
    have hb_mem : b ∈ B ++ [3] := List.head_mem (by simp)
    have h1 : r = (0 :: A) ++ 2 :: (B ++ [3]) := by
      simpa [counterexampleAlgo1GeInstance, hAB, List.append_assoc] using
        hr.eq_cons_pathInterior_concat
    rw [h1] at hnd
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (h ▸ hb_mem)
  have hpair_ne : (a, (2 : Fin 4)) ≠ (2, b) := fun h ↦ ha2 (Prod.mk.inj h).1
  calc (100 : ℝ≥0)
      = counterexampleAlgo1GeInstance.σSq a 2 + counterexampleAlgo1GeInstance.σSq 2 b := by
          simp [counterexampleAlgo1GeInstance, ha2, hb2]; norm_num
    _ = ∑ e ∈ ({(a, 2), (2, b)} : Finset (Fin 4 × Fin 4)),
          counterexampleAlgo1GeInstance.σSq e.1 e.2 := by
          rw [Finset.sum_pair hpair_ne]
    _ ≤ counterexampleAlgo1GeInstance.routeVar r := by
          rw [counterexampleAlgo1GeInstance.routeVar_def]
          exact Finset.sum_le_sum_of_subset hsub

/-- Counterexample showing that minimizing route variance subject to `μUB ≤ routeMean r` (with
the reversed mean inequality) can cut off an optimal feasible route even when `1 / 2 < I.α < 1`
and both triangle inequalities hold. -/
theorem StopInstance.exists_algo1_rvlb_ge_cuts_off_feasible_route :
    ∃ (I : StopInstance (Fin 4)) (r_opt r_bad : List (Fin 4)),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 1 / 2 < I.α ∧ I.α < 1 ∧
        I.IsNonEmptyRoute r_opt ∧ I.IsFeasibleRoute r_opt ∧
        I.IsNonEmptyRoute r_bad ∧ I.Tmax ≤ I.routeMean r_bad ∧ ¬ I.IsFeasibleRoute r_bad ∧
        (∀ r, I.IsNonEmptyRoute r → I.Tmax ≤ I.routeMean r → (100 : ℝ≥0) ≤ I.routeVar r) ∧
        (∀ σSqLB : ℝ≥0, (100 : ℝ≥0) ≤ σSqLB →
          timeBudgetLiftStep I.Tmax I.α σSqLB < I.routeMean r_opt) ∧
        (∀ rvlb : ℝ → ℝ≥0,
          (∀ μUB : ℝ, (∃ r, I.IsNonEmptyRoute r ∧ μUB ≤ I.routeMean r) →
            ∃ r, I.IsNonEmptyRoute r ∧ μUB ≤ I.routeMean r ∧ I.routeVar r ≤ rvlb μUB) →
          timeBudgetLiftIter I.Tmax I.α rvlb 1 < I.routeMean r_opt) := by
  let I := counterexampleAlgo1GeInstance
  let r_opt : List (Fin 4) := [0, 1, 3]
  let r_bad : List (Fin 4) := [0, 2, 3]
  have hμ : I.MeanTriangleIneq := by
    rw [I.meanTriangleIneq_def]
    intro i j k hij hjk hik
    dsimp [I, counterexampleAlgo1GeInstance]
    have habs := abs_sub_le ((![(0 : ℝ), 4, 5, 9] i)) ((![(0 : ℝ), 4, 5, 9] j))
      ((![(0 : ℝ), 4, 5, 9] k))
    have hδ :
        (if i ≠ k ∧ (i = 2 ∨ k = 2) then (1 / 2 : ℝ) else 0) ≤
          (if i ≠ j ∧ (i = 2 ∨ j = 2) then (1 / 2 : ℝ) else 0) +
            (if j ≠ k ∧ (j = 2 ∨ k = 2) then (1 / 2 : ℝ) else 0) := by
      by_cases hi2 : i = 2
      · have h1 : i ≠ j ∧ (i = 2 ∨ j = 2) := ⟨hij, .inl hi2⟩
        have h2 : i ≠ k ∧ (i = 2 ∨ k = 2) := ⟨hik, .inl hi2⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        split_ifs <;> norm_num
      · by_cases hk2 : k = 2
        · have h1 : j ≠ k ∧ (j = 2 ∨ k = 2) := ⟨hjk, .inr hk2⟩
          have h2 : i ≠ k ∧ (i = 2 ∨ k = 2) := ⟨hik, .inr hk2⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
          split_ifs <;> norm_num
        · have h2 : ¬ (i ≠ k ∧ (i = 2 ∨ k = 2)) := fun h ↦ h.2.elim hi2 hk2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
          split_ifs <;> norm_num
    linarith
  have hσ : I.VarTriangleIneq := by
    rw [I.varTriangleIneq_def]
    intro i j k hij hjk hik
    dsimp [I, counterexampleAlgo1GeInstance]
    simp only [hij, hjk, hik, ↓reduceIte]
    by_cases hi2 : i = 2
    · subst hi2; simp
    · by_cases hk2 : k = 2
      · subst hk2; simp
      · simp only [hi2, hk2, or_self, ↓reduceIte]
        rw [← NNReal.coe_le_coe]
        split_ifs <;> push_cast <;> norm_num
  have hα_half : 1 / 2 < I.α := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  have hα1 : I.α < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (1 / 2)
  have hopt_route : I.IsRoute r_opt := by
    rw [I.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    exact ⟨by decide, by decide, rfl, rfl⟩
  have hopt_ne : I.IsNonEmptyRoute r_opt := (I.isNonEmptyRoute_iff).mpr ⟨hopt_route, by decide⟩
  have hopt_mean : I.routeMean r_opt = 9 := algo1Ge_routeMean_opt
  have hopt_var : I.routeVar r_opt = 1 := by
    rw [I.routeVar_eq_list_sum hopt_route.nodup]
    simp [r_opt, I, counterexampleAlgo1GeInstance, arcList_cons_cons, arcList_singleton]
    norm_num
  have hopt_rel :
      I.routeReliability r_opt = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 := by
    rw [I.routeReliability_eq_cdf_zero_one (by rw [hopt_var]; norm_num), hopt_mean, hopt_var]
    change ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      ((10 - 9) / √((1 : ℝ≥0) : ℝ)) = _
    congr 1; norm_num
  have hopt_feas : I.IsFeasibleRoute r_opt := by
    refine (I.isFeasibleRoute_iff).mpr ⟨hopt_route, ?_⟩
    rw [hopt_rel]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)).le
  have hbad_route : I.IsRoute r_bad := by
    rw [I.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    exact ⟨by decide, by decide, rfl, rfl⟩
  have hbad_ne : I.IsNonEmptyRoute r_bad := (I.isNonEmptyRoute_iff).mpr ⟨hbad_route, by decide⟩
  have hbad_mean : I.routeMean r_bad = 10 := by
    rw [I.routeMean_eq_list_sum hbad_route.nodup]
    simp [r_bad, I, counterexampleAlgo1GeInstance, arcList_cons_cons, arcList_singleton]
    norm_num
  have hbad_ge : I.Tmax ≤ I.routeMean r_bad := by
    rw [hbad_mean]; dsimp [I, counterexampleAlgo1GeInstance]; norm_num
  have hbad_var : I.routeVar r_bad = 100 := by
    rw [I.routeVar_eq_list_sum hbad_route.nodup]
    simp [r_bad, I, counterexampleAlgo1GeInstance, arcList_cons_cons, arcList_singleton]
    norm_num
  have hbad_infeas : ¬ I.IsFeasibleRoute r_bad := fun h ↦ by
    have hrel := ((I.isFeasibleRoute_iff).mp h).2
    rw [I.routeReliability_eq_cdf_gaussianReal, hbad_mean, hbad_var] at hrel
    change I.α ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 10 100) 10 at hrel
    rw [TauCeti.Probability.cdf_gaussianReal_self 10 (by norm_num : (100 : ℝ≥0) ≠ 0)] at hrel
    linarith
  have hq_alpha : (ProbabilityTheory.gaussianReal 0 1).quantile I.α = 1 / 2 :=
    MeasureTheory.Measure.quantile_eq_of_cdf_eq _
      (strictMonoOn_cdf_gaussianReal_preimage 0 one_ne_zero) rfl
      ⟨lt_of_lt_of_le (by norm_num) hα_half.le, hα1⟩
  have hstep100 : timeBudgetLiftStep I.Tmax I.α 100 = 5 := by
    have hα0 : 0 < I.α := lt_of_lt_of_le (by norm_num) hα_half.le
    rw [timeBudgetLiftStep_def]
    change (ProbabilityTheory.gaussianReal 10 100).quantile (1 - I.α) = 5
    rw [gaussianReal_quantile_one_sub_eq 10 100 hα0 hα1,
      gaussianReal_quantile_eq_add_mul 10 (by norm_num : (100 : ℝ≥0) ≠ 0) hα0 hα1, hq_alpha]
    have hsqrt : √((100 : ℝ≥0) : ℝ) = 10 := by
      have h100 : ((100 : ℝ≥0) : ℝ) = 10 ^ 2 := by norm_num
      rw [h100, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  have hcut : ∀ σSqLB : ℝ≥0, (100 : ℝ≥0) ≤ σSqLB →
      timeBudgetLiftStep I.Tmax I.α σSqLB < I.routeMean r_opt := fun σSqLB hσLB ↦ by
    have hanti := gaussianReal_quantile_one_sub_antitone_var I.Tmax hσLB hα_half.le hα1
    change timeBudgetLiftStep I.Tmax I.α σSqLB ≤ timeBudgetLiftStep I.Tmax I.α 100 at hanti
    linarith [hanti, hstep100, hopt_mean]
  refine ⟨I, r_opt, r_bad, hμ, hσ, hα_half, hα1, hopt_ne, hopt_feas, hbad_ne, hbad_ge,
    hbad_infeas, fun _ hne hm ↦ algo1Ge_hundred_le_routeVar hne hm, hcut, fun rvlb hrvlb ↦ ?_⟩
  rw [timeBudgetLiftIter_succ, timeBudgetLiftIter_zero]
  obtain ⟨r, hr_ne, hr_mean, hr_var⟩ := hrvlb I.Tmax ⟨r_bad, hbad_ne, hbad_ge⟩
  exact hcut (rvlb I.Tmax) ((algo1Ge_hundred_le_routeVar hr_ne hr_mean).trans hr_var)

private noncomputable def counterexampleEmptyArcUBInstance : StopInstance (Fin 4) where
  source := 0
  sink := 3
  source_ne_sink := by decide
  profit _ := 1
  profit_nonneg _ _ _ := by norm_num
  μ u v := |(u.1 : ℝ) - (v.1 : ℝ)|
  σSq u v := if u = v then 0 else 1
  Tmax := 4
  α := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (1 / 2)
  fleetSize := 2

/-- Counterexample showing that at fixed `sol.z`, a chance-constrained feasible first-stage
solution with positive recourse and unused vehicles (`0 < sol.x (I.source, I.sink)`) can violate
the lifted flow upper bound `({ I with Tmax := μUB }).SatisfiesFlowUB sol` on the empty-route
arc `(I.source, I.sink)`. -/
theorem StopInstance.exists_liftedFlowUB_violated_on_empty_arc :
    ∃ (I : StopInstance (Fin 4)) (sol : FirstStageVars (Fin 4)) (rvlb : ℝ → ℝ≥0),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 1 / 2 < I.α ∧ I.α < 1 ∧
        I.μ I.sink I.sink = 0 ∧
        (∀ μUB : ℝ,
          (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeMean r ≤ μUB) →
          ∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → rvlb μUB ≤ I.routeVar r) ∧
        I.IsFeasibleFirstStage sol ∧ 0 < I.firstStageRecourse sol ∧
        0 < sol.x (I.source, I.sink) ∧
        (timeBudgetLiftIter I.Tmax I.α rvlb 1 - I.μ I.sink I.sink) * sol.x (I.source, I.sink) <
          sol.z (I.source, I.sink) ∧
        ¬ ({ I with Tmax := timeBudgetLiftIter I.Tmax I.α rvlb 1 } :
            StopInstance (Fin 4)).SatisfiesFlowUB sol := by
  let I := counterexampleEmptyArcUBInstance
  let r₀ : List (Fin 4) := [0, 1, 3]
  let rvlb : ℝ → ℝ≥0 := fun _ ↦ 2
  have hμ : I.MeanTriangleIneq := by
    rw [I.meanTriangleIneq_def]; intro i j k _ _ _
    simpa [I, counterexampleEmptyArcUBInstance] using abs_sub_le (i.1 : ℝ) (j.1 : ℝ) (k.1 : ℝ)
  have hσ : I.VarTriangleIneq := by
    rw [I.varTriangleIneq_def]; intro i j k hij hjk hik
    dsimp [I, counterexampleEmptyArcUBInstance]; simp [hij, hjk, hik]
  have hα_half : 1 / 2 < I.α := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  have hα1 : I.α < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (1 / 2)
  have hr₀_ne : I.IsNonEmptyRoute r₀ := (I.isNonEmptyRoute_iff).mpr ⟨(I.isRoute_iff).mpr
    ((isDirectedPathFromTo_stopDigraph_iff).mpr ⟨by decide, by decide, rfl, rfl⟩), by decide⟩
  have hr₀_mean : I.routeMean r₀ = 3 := by
    rw [I.routeMean_eq_list_sum (by decide)]
    simp [r₀, I, counterexampleEmptyArcUBInstance, arcList_cons_cons, arcList_singleton]
    norm_num
  have hr₀_var : I.routeVar r₀ = 2 := by
    rw [I.routeVar_eq_list_sum (by decide)]
    simp [r₀, I, counterexampleEmptyArcUBInstance, arcList_cons_cons, arcList_singleton]
    norm_num
  have hr₀_feas : I.IsFeasibleRoute r₀ := by
    refine (I.isFeasibleRoute_iff).mpr ⟨(I.isNonEmptyRoute_iff.mp hr₀_ne).1, ?_⟩
    rw [I.routeReliability_eq_cdf_zero_one (by rw [hr₀_var]; norm_num), hr₀_mean, hr₀_var]
    refine (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero ?_).le
    have hsqrt : √(2 : ℝ) < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hpos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    push_cast; rw [lt_div_iff₀ hpos]; dsimp [I, counterexampleEmptyArcUBInstance]; linarith
  have hrvlb : ∀ μUB : ℝ,
      (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeMean r ≤ μUB) →
      ∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → rvlb μUB ≤ I.routeVar r := by
    intro μUB _ r hr_ne _
    have hnd := (I.isNonEmptyRoute_iff.mp hr_ne).1.nodup
    have hlen : 2 ≤ (arcFinset r).card := by
      rw [arcFinset_card_of_nodup hnd]; have := (I.isNonEmptyRoute_iff.mp hr_ne).2; omega
    calc rvlb μUB = ((2 : ℕ) : ℝ≥0) := by norm_num
      _ ≤ (arcFinset r).card := Nat.cast_le.mpr hlen
      _ = ∑ _ ∈ arcFinset r, (1 : ℝ≥0) := by simp
      _ = I.routeVar r := by
        rw [I.routeVar_def]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hne : e.1 ≠ e.2 := mem_fullArcFinset_iff.mp (arcFinset_subset_fullArcFinset hnd he)
        simp [I, counterexampleEmptyArcUBInstance, hne]
  have hR : I.IsValidRouteSet ({r₀} : Finset (List (Fin 4))) :=
    (I.isValidRouteSet_iff _).mpr ⟨fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ hr₀_ne,
      by simp, by simp [I, counterexampleEmptyArcUBInstance]⟩
  let sol₀ := I.varsOfRouteSet {r₀}
  have hsol₀ : I.IsFeasibleFirstStage sol₀ := hR.isFeasibleFirstStage_varsOfRouteSet
    (fun _ _ ↦ abs_nonneg _) ⟨by simp [I, counterexampleEmptyArcUBInstance],
      by simp [I, counterexampleEmptyArcUBInstance]⟩
    hμ (fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ hr₀_feas) hα_half.le
    (.inr (by simp [I, counterexampleEmptyArcUBInstance]; norm_num))
  let sol : FirstStageVars (Fin 4) :=
    { x := sol₀.x, y := sol₀.y, z := fun e ↦ if e = (I.source, I.sink) then I.Tmax else sol₀.z e }
  have hsol : I.IsFeasibleFirstStage sol := by
    obtain ⟨hrel₀, hcc₀⟩ := (I.isFeasibleFirstStage_iff sol₀).mp hsol₀
    obtain ⟨hfl₀, hbnd₀, hsec₀⟩ := (I.isRelaxedFirstStage_iff sol₀).mp hrel₀
    obtain ⟨hse, hconn, hfb, hub, hlb, hdf, hint⟩ := (I.isLiteralRelaxedFirstStage_iff sol₀).mp hfl₀
    obtain ⟨hy_dom, hx_dom, hz0, m₀, hm₀⟩ := (I.satisfiesIntDomains_iff sol₀).mp hint
    refine (I.isFeasibleFirstStage_iff sol).mpr ⟨(I.isRelaxedFirstStage_iff sol).mpr
      ⟨(I.isLiteralRelaxedFirstStage_iff sol).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
      ?_⟩
    · rw [I.satisfiesStartEnd_iff]; exact (I.satisfiesStartEnd_iff sol₀).mp hse
    · rw [I.satisfiesConnectivity_iff]; exact (I.satisfiesConnectivity_iff sol₀).mp hconn
    · rw [I.satisfiesFlowBalance_iff]; intro k hk
      have hkc := I.mem_customers_iff.mp hk
      dsimp [sol]
      rw [Finset.sum_congr rfl fun e he ↦ ite_eq_right_iff.mpr fun h ↦
            absurd ((congrArg Prod.fst h).symm.trans (Finset.mem_filter.mp he).2) hkc.1.symm,
        Finset.sum_congr rfl fun e he ↦ ite_eq_right_iff.mpr fun h ↦
            absurd ((congrArg Prod.snd h).symm.trans (Finset.mem_filter.mp he).2) hkc.2.symm]
      exact (I.satisfiesFlowBalance_iff sol₀).mp hfb k hk
    · rw [I.satisfiesFlowUB_iff]; intro e he; dsimp [sol]
      by_cases hne : e = (I.source, I.sink)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h, hne, I.varsOfRouteSet_x_source_sink]
        simp [I, counterexampleEmptyArcUBInstance, Finset.card_singleton]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        exact (I.satisfiesFlowUB_iff sol₀).mp hub e he
    · rw [I.satisfiesFlowLB_iff]; intro e he; dsimp [sol]
      by_cases hne : e = (I.source, I.sink)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h, hne, I.varsOfRouteSet_x_source_sink]
        simp [I, counterexampleEmptyArcUBInstance, Finset.card_singleton]; norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        exact (I.satisfiesFlowLB_iff sol₀).mp hlb e he
    · rw [I.satisfiesDepotFlow_iff]; intro k hk; dsimp [sol]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h).2 (I.mem_customers_iff.mp hk).2]
      exact (I.satisfiesDepotFlow_iff sol₀).mp hdf k hk
    · rw [I.satisfiesIntDomains_iff]; refine ⟨hy_dom, hx_dom, fun e he ↦ ?_, m₀, hm₀⟩
      dsimp [sol]; split_ifs
      · dsimp [I, counterexampleEmptyArcUBInstance]; norm_num
      · exact hz0 e he
    · rw [I.satisfiesDepotBoundary_iff]; exact (I.satisfiesDepotBoundary_iff sol₀).mp hbnd₀
    · rw [I.satisfiesSubtourElim_iff]; exact (I.satisfiesSubtourElim_iff sol₀).mp hsec₀
    · rw [I.satisfiesChanceConstraints_iff]; intro r hr
      have hr' : r ∈ I.activeRoutes sol₀ := by
        simpa [I.mem_activeRoutes_iff, sol] using hr
      exact (I.satisfiesChanceConstraints_iff sol₀).mp hcc₀ r hr'
  have hrec_pos : 0 < I.firstStageRecourse sol := by
    have hact : I.activeRoutes sol = {r₀} := by
      have heq : I.activeRoutes sol = I.activeRoutes sol₀ := by
        ext r; simp [I.mem_activeRoutes_iff, sol]
      rw [heq, hR.activeRoutes_varsOfRouteSet]
    have hcf : I.customerFinset r₀ = {1} := by
      ext ⟨k, hk⟩; simp only [StopInstance.mem_customerFinset_iff, Finset.mem_singleton,
        List.mem_cons, List.not_mem_nil, or_false, I, counterexampleEmptyArcUBInstance, r₀]; omega
    rw [I.firstStageRecourse_def, hact, I.solutionRecourse_def, Finset.sum_singleton,
      I.routeRecourse_def, hcf, Finset.sum_singleton]
    have hrel_pos : 0 < I.routeReliability r₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (hα_half.le.trans ((I.isFeasibleRoute_iff).mp hr₀_feas).2)
    have hp1 : I.profit 1 = 1 := rfl
    rw [hp1, mul_one]; exact hrel_pos
  have hx_ss : sol.x (I.source, I.sink) = 1 := by
    dsimp [sol, sol₀]; rw [I.varsOfRouteSet_x_source_sink]
    simp [I, counterexampleEmptyArcUBInstance]
  have hz_ss : sol.z (I.source, I.sink) = 4 := by
    simp [sol, I, counterexampleEmptyArcUBInstance]
  have hiter_lt : timeBudgetLiftIter I.Tmax I.α rvlb 1 < 4 := by
    have hα0 : 0 < I.α := lt_of_lt_of_le (by norm_num) hα_half.le
    have hq_alpha : (ProbabilityTheory.gaussianReal 0 1).quantile I.α = 1 / 2 :=
      MeasureTheory.Measure.quantile_eq_of_cdf_eq _
        (strictMonoOn_cdf_gaussianReal_preimage 0 one_ne_zero) rfl ⟨hα0, hα1⟩
    rw [timeBudgetLiftIter_succ, timeBudgetLiftIter_zero, timeBudgetLiftStep_def]
    dsimp [rvlb]
    rw [gaussianReal_quantile_one_sub_eq I.Tmax 2 hα0 hα1,
      gaussianReal_quantile_eq_add_mul I.Tmax (by norm_num : (2 : ℝ≥0) ≠ 0) hα0 hα1, hq_alpha]
    have hsqrt_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    push_cast; dsimp [I, counterexampleEmptyArcUBInstance]; linarith
  have hμss0 : I.μ I.sink I.sink = 0 := by simp [I, counterexampleEmptyArcUBInstance]
  have hviol : (timeBudgetLiftIter I.Tmax I.α rvlb 1 - I.μ I.sink I.sink) *
      sol.x (I.source, I.sink) < sol.z (I.source, I.sink) := by
    rw [hx_ss, hμss0, hz_ss, sub_zero, mul_one]; exact hiter_lt
  refine ⟨I, sol, rvlb, hμ, hσ, hα_half, hα1, hμss0, hrvlb, hsol, hrec_pos,
    by rw [hx_ss]; norm_num, hviol, fun hub ↦ ?_⟩
  have hle := (StopInstance.satisfiesFlowUB_iff _ _).mp hub (I.source, I.sink)
    (mem_fullArcFinset_iff.mpr I.source_ne_sink)
  exact not_lt_of_ge hle hviol

private noncomputable def counterexampleEmptyNoFeasibleInstance : StopInstance (Fin 3) where
  source := 0
  sink := 2
  source_ne_sink := by decide
  profit _ := 1
  profit_nonneg _ _ _ := by norm_num
  μ u v := if u = v then 0 else if u = 0 ∧ v = 2 then 2 else 1
  σSq u v := if u = v then 0 else 10
  Tmax := 2
  α := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (1 / 10)
  fleetSize := 1

/-- Counterexample showing that if an instance admits no non-empty feasible routes and `RVLB`
returns `μ_UB < I.μ I.source I.sink`, even re-choosing `z` fails on the feasible empty solution
`varsOfRouteSet ∅` in `{ I with Tmax := μ_UB }.IsRelaxedFirstStage`. -/
theorem StopInstance.exists_empty_instance_no_z_lifted_isRelaxedFirstStage :
    ∃ (I : StopInstance (Fin 3)) (sol : FirstStageVars (Fin 3)) (rvlb : ℝ → ℝ≥0),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 1 / 2 < I.α ∧ I.α < 1 ∧
        (∀ r, I.IsNonEmptyRoute r → ¬ I.IsFeasibleRoute r) ∧
        (∀ μUB : ℝ,
          (∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → I.routeMean r ≤ μUB) →
          ∀ r, I.IsNonEmptyRoute r → I.IsFeasibleRoute r → rvlb μUB ≤ I.routeVar r) ∧
        I.IsFeasibleFirstStage sol ∧ 0 < sol.x (I.source, I.sink) ∧
        timeBudgetLiftIter I.Tmax I.α rvlb 1 < I.μ I.source I.sink ∧
        ¬ ∃ z : Fin 3 × Fin 3 → ℝ,
          ({ I with Tmax := timeBudgetLiftIter I.Tmax I.α rvlb 1 } :
            StopInstance (Fin 3)).IsRelaxedFirstStage { x := sol.x, y := sol.y, z := z } := by
  let I := counterexampleEmptyNoFeasibleInstance
  let rvlb : ℝ → ℝ≥0 := fun _ ↦ 20
  have hμ : I.MeanTriangleIneq := by
    rw [I.meanTriangleIneq_def]; intro i j k hij hjk hik
    dsimp [I, counterexampleEmptyNoFeasibleInstance]; simp [hij, hjk, hik]
    split_ifs <;> norm_num
  have hσ : I.VarTriangleIneq := by
    rw [I.varTriangleIneq_def]; intro i j k hij hjk hik
    dsimp [I, counterexampleEmptyNoFeasibleInstance]; simp [hij, hjk, hik]
  have hα_half : 1 / 2 < I.α := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  have hα1 : I.α < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (1 / 10)
  have hno_feas : ∀ r, I.IsNonEmptyRoute r → ¬ I.IsFeasibleRoute r := by
    intro r hr_ne hr_feas
    have hr := (I.isNonEmptyRoute_iff.mp hr_ne).1
    have hhr := (I.isRoute_iff.mp hr)
    have hmean_ge : 2 ≤ I.routeMean r := by
      have harc := hμ.arc_le_routeMean hhr.1
        (le_of_lt (I.isNonEmptyRoute_iff.mp hr_ne).2) hhr.2.1 hhr.2.2
      simpa [I, counterexampleEmptyNoFeasibleInstance] using harc
    have hmean_le : I.routeMean r ≤ 2 := by
      simpa [I, counterexampleEmptyNoFeasibleInstance] using
        (I.half_le_routeReliability_iff_routeMean_le r).mp
          (hα_half.le.trans ((I.isFeasibleRoute_iff).mp hr_feas).2)
    have hmean_eq : I.routeMean r = 2 := le_antisymm hmean_le hmean_ge
    have hv_ne : I.routeVar r ≠ 0 := by
      have hcard : 2 ≤ (arcFinset r).card := by
        rw [arcFinset_card_of_nodup hr.nodup]; have := (I.isNonEmptyRoute_iff.mp hr_ne).2; omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (arcFinset r).card)
      have hne_e : e.1 ≠ e.2 :=
        mem_fullArcFinset_iff.mp (arcFinset_subset_fullArcFinset hr.nodup he)
      have hle_v : (10 : ℝ≥0) ≤ I.routeVar r := by
        rw [I.routeVar_def]
        have he_val : I.σSq e.1 e.2 = 10 := by
          simp [I, counterexampleEmptyNoFeasibleInstance, hne_e]
        rw [← he_val]
        exact Finset.single_le_sum (f := fun e : Fin 3 × Fin 3 ↦ I.σSq e.1 e.2)
          (fun _ _ ↦ bot_le) he
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) hle_v)
    have hrel_half : I.routeReliability r = 1 / 2 := by
      rw [I.routeReliability_eq_cdf_gaussianReal, hmean_eq]
      change ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 2 (I.routeVar r)) 2 = 1 / 2
      exact TauCeti.Probability.cdf_gaussianReal_self 2 hv_ne
    linarith [((I.isFeasibleRoute_iff).mp hr_feas).2]
  have hR : I.IsValidRouteSet (∅ : Finset (List (Fin 3))) :=
    (I.isValidRouteSet_iff _).mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      by simp, by simp [I, counterexampleEmptyNoFeasibleInstance]⟩
  let sol := I.varsOfRouteSet ∅
  have hsol : I.IsFeasibleFirstStage sol := hR.isFeasibleFirstStage_varsOfRouteSet
    (fun _ _ ↦ by dsimp [I, counterexampleEmptyNoFeasibleInstance]; split_ifs <;> norm_num)
    ⟨by simp [I, counterexampleEmptyNoFeasibleInstance],
      by simp [I, counterexampleEmptyNoFeasibleInstance]⟩
    hμ (fun _ h ↦ absurd h (Finset.notMem_empty _)) hα_half.le
    (.inr (by simp [I, counterexampleEmptyNoFeasibleInstance]))
  have hiter_lt : timeBudgetLiftIter I.Tmax I.α rvlb 1 < I.μ I.source I.sink := by
    have hα0 : 0 < I.α := lt_of_lt_of_le (by norm_num) hα_half.le
    have hq_alpha : (ProbabilityTheory.gaussianReal 0 1).quantile I.α = 1 / 10 :=
      MeasureTheory.Measure.quantile_eq_of_cdf_eq _
        (strictMonoOn_cdf_gaussianReal_preimage 0 one_ne_zero) rfl ⟨hα0, hα1⟩
    rw [timeBudgetLiftIter_succ, timeBudgetLiftIter_zero, timeBudgetLiftStep_def]
    dsimp [rvlb]
    rw [gaussianReal_quantile_one_sub_eq I.Tmax 20 hα0 hα1,
      gaussianReal_quantile_eq_add_mul I.Tmax (by norm_num : (20 : ℝ≥0) ≠ 0) hα0 hα1, hq_alpha]
    have hsqrt_pos : 0 < √(20 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    push_cast; dsimp [I, counterexampleEmptyNoFeasibleInstance]; simp; linarith
  refine ⟨I, sol, rvlb, hμ, hσ, hα_half, hα1, hno_feas,
    fun _ _ r hr_ne hr_feas ↦ absurd hr_feas (hno_feas r hr_ne), hsol, ?_, hiter_lt, ?_⟩
  · dsimp [sol]; rw [I.varsOfRouteSet_x_source_sink]
    simp [I, counterexampleEmptyNoFeasibleInstance]
  · rintro ⟨z, hz⟩
    have hfl := hz.isLiteralRelaxedFirstStage
    obtain ⟨_, _, _, hub, hlb, _, _⟩ := (StopInstance.isLiteralRelaxedFirstStage_iff _ _).mp hfl
    have he : (I.source, I.sink) ∈ fullArcFinset (Fin 3) :=
      mem_fullArcFinset_iff.mpr I.source_ne_sink
    have h1 := ((StopInstance.satisfiesFlowLB_iff _ _).mp hlb) (I.source, I.sink) he
    have h2 := ((StopInstance.satisfiesFlowUB_iff _ _).mp hub) (I.source, I.sink) he
    have hx1 : sol.x (I.source, I.sink) = 1 := by
      dsimp [sol]; rw [I.varsOfRouteSet_x_source_sink]
      simp [I, counterexampleEmptyNoFeasibleInstance]
    have hμ00 : I.μ I.source I.source = 0 := by simp [I, counterexampleEmptyNoFeasibleInstance]
    have hμss : I.μ I.source I.sink = 2 := by simp [I, counterexampleEmptyNoFeasibleInstance]
    have hμ22 : I.μ I.sink I.sink = 0 := by simp [I, counterexampleEmptyNoFeasibleInstance]
    dsimp only at h1 h2
    rw [hμ00, hμss, hx1, zero_add, mul_one] at h1
    rw [hμ22, hx1, sub_zero, mul_one] at h2
    rw [hμss] at hiter_lt
    linarith

end Counterexamples

end Papers.arxiv_2608_29119
