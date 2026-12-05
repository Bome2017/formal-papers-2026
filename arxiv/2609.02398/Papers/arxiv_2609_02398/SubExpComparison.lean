module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
El Mahdi Khribch and Badr-Eddine Chérief-Abdellatif,
"Convex Order Comparisons for Sub-Gamma Random Variables",
arXiv:2609.02398 (2026-09-02), https://arxiv.org/abs/2609.02398v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_2609_02398.Defs
public import Papers.arxiv_2609_02398.FiniteWindowKearnsSaul
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2609_02398.Hinge
import Papers.arxiv_2609_02398.LaplaceTransport
import Papers.arxiv_2609_02398.SeriesInequalities
import Papers.arxiv_2609_02398.TwoPointEdge

import all Papers.arxiv_2609_02398.Defs

/-!
# Exact Sub-Exponential Convex Order Comparison, Strictness, and Empirical Averages

This module completes the convex-order comparison theory for the two-parameter sub-exponential
class `SE(σ^2, α)` in `arXiv:2609.02398v1` under standard Lean axioms:

1. **First admissibility bound (`prop:firstbound`)**:
   `isAdmissibleSubExp_max_two_mul` (`σ ∨ 2α` is admissible) and
   `sigma_le_subExpOptConst_le_max_two_mul` (`σ ≤ c^{SE}(σ, α) ≤ σ ∨ 2α`).
2. **Variational formula (`prop:var`, `eqn:varformula`)**:
   `subExpRatio` (`R(p, a)`), reduction of admissibility to `p (1 - p) ν_max(p, a) ≤ c Λ(p)`
   and `R(p, a) ≤ c`, boundedness of `{R(p, a) : p ∈ (0, 1/2]}`,
   `subExpOptConst_one_eq_sSup`, and attainment of the infimum in `eqn:defc`
   (`isAdmissibleSubExp_subExpOptConst`, `isLeast_isAdmissibleSubExp_optConst`).
3. **Endpoint-branch bound (`prop:Rbound`, `eqn:master`)**:
   `subExpRatio_lt_of_lt_thresholdWeight` (`R(p, a) < a` on `(0, p̄(a))` for `a ≥ 1`).
4. **Endpoint asymptotics (`lem:limR`, `eqn:mexpand`)**:
   `tendsto_one_sub_mul_subExpMaxSpread_sub_log_nhdsGT_zero`,
   `tendsto_subExpRatio_nhdsGT_zero` (`R(p, a) → a` as `p ↓ 0`), and `le_subExpOptConst_one`.
5. **Exact comparison constant, strictness, and extremal pairs (`thm:exact`, `eqn:strict`,
   `cor:noextremal`)**:
   `subExpOptConst_eq_max` (`c^{SE}(σ, α) = σ ∨ α`),
   `isConvexOrderLe_laplaceMeasure_max_of_inSubExpClass`,
   `callPriceMeasure_lt_laplaceMeasure_of_inSubExpClass`,
   `strict_integral_lt_of_inSubExpClass_of_not_affine`, `not_isExtremalPairSubExp_of_lt`,
   `isExtremalPairSubExp_rademacher_mul`, and `exists_isExtremalPairSubExp_iff`.
6. **Empirical averages (`eqn:avg`)**:
   `isConvexOrderLe_empAvg_laplaceMeasure_of_inSubExpClass`.

## Main declarations

* `isAdmissibleSubExp_max_two_mul`, `isConvexOrderLe_laplaceMeasure_max_two_mul_of_inSubExpClass`,
  `subExpOptConst_le_max_two_mul`, `sigma_le_subExpOptConst_le_max_two_mul`
* `subExpRatio`, `subExpRatio_def`, `subExpRatio_apply`, `subExpRatio_half`,
  `isAdmissibleSubExp_one_iff_forall_le`, `isAdmissibleSubExp_one_iff_forall_subExpRatio_le`,
  `bddAbove_subExpRatio`, `subExpOptConst_one_eq_sSup`,
  `isAdmissibleSubExp_subExpOptConst`, `isLeast_isAdmissibleSubExp_optConst`
* `subExpRatio_lt_of_lt_thresholdWeight`
* `tendsto_one_sub_mul_subExpMaxSpread_sub_log_nhdsGT_zero`,
  `tendsto_subExpRatio_nhdsGT_zero`, `le_subExpOptConst_one`
* `subExpOptConst_one_eq`, `subExpOptConst_eq_max`, `isAdmissibleSubExp_max`,
  `isLeast_isAdmissibleSubExp`, `isConvexOrderLe_laplaceMeasure_max_of_inSubExpClass`,
  `callPriceMeasure_lt_laplaceMeasure_of_inSubExpClass`,
  `strict_integral_lt_of_inSubExpClass_of_not_affine`, `not_isExtremalPairSubExp_of_lt`,
  `not_isExtremalPairSubExp_max_of_lt`, `isExtremalPairSubExp_rademacher_mul`,
  `isExtremalPairSubExp_id_rademacherMeasure_map_mul`, `exists_isExtremalPairSubExp_iff`
* `isConvexOrderLe_empAvg_laplaceMeasure_of_inSubExpClass`

## Source correspondence

Read against `sections/results_se.tex` and
`sections/app_se.tex` (`arXiv:2609.02398v1`):

* `\label{prop:firstbound}` (`app_se.tex:339-420`):
  `isAdmissibleSubExp_max_two_mul`, `isConvexOrderLe_laplaceMeasure_max_two_mul_of_inSubExpClass`,
  `subExpOptConst_le_max_two_mul`, `sigma_le_subExpOptConst_le_max_two_mul`.
* `\label{prop:var}`, `\label{eqn:varformula}` (`app_se.tex:501-589`):
  `subExpRatio`, `isAdmissibleSubExp_one_iff_forall_le`,
  `isAdmissibleSubExp_one_iff_forall_subExpRatio_le`, `bddAbove_subExpRatio`,
  `subExpOptConst_one_eq_sSup`, `isAdmissibleSubExp_subExpOptConst`,
  `isLeast_isAdmissibleSubExp_optConst`.
* `\label{prop:Rbound}`, `\label{eqn:master}` (`app_se.tex:879-916`):
  `subExpRatio_lt_of_lt_thresholdWeight`.
* `\label{lem:limR}`, `\label{eqn:mexpand}` (`app_se.tex:944-977`):
  `tendsto_one_sub_mul_subExpMaxSpread_sub_log_nhdsGT_zero`,
  `tendsto_subExpRatio_nhdsGT_zero`, `le_subExpOptConst_one`.
* `\label{thm:exact}`, `\label{eqn:strict}` (`results_se.tex:6-13`, `app_se.tex:979-1038`):
  `subExpOptConst_one_eq`, `subExpOptConst_eq_max`, `isAdmissibleSubExp_max`,
  `isLeast_isAdmissibleSubExp`, `isConvexOrderLe_laplaceMeasure_max_of_inSubExpClass`,
  `callPriceMeasure_lt_laplaceMeasure_of_inSubExpClass`,
  `isExtremalPairSubExp_rademacher_mul`, `isExtremalPairSubExp_id_rademacherMeasure_map_mul`,
  `exists_isExtremalPairSubExp_iff`.
* `\label{cor:noextremal}` (`results_se.tex:19-26`, `app_se.tex:1042-1053`):
  `strict_integral_lt_of_inSubExpClass_of_not_affine`, `not_isExtremalPairSubExp_of_lt`,
  `not_isExtremalPairSubExp_max_of_lt`.
* `\label{eqn:avg}` (`results_se.tex:48-51`, `app_se.tex:1071-1075`):
  `isConvexOrderLe_empAvg_laplaceMeasure_of_inSubExpClass`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2609_02398

section Helpers

private lemma half_sub_mul_le_callPriceMeasure_laplaceMeasure {c p t : ℝ} (hc : 0 < c)
    (hp : 1 / 2 ≤ p) (ht : 0 ≤ t) :
    c / 2 - p * t ≤ callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) t := by
  rw [callPriceMeasure_laplaceMeasure_eq hc ht]
  have hexp : 1 - t / c ≤ Real.exp (-t / c) := by
    have h := Real.add_one_le_exp (-t / c)
    have hneg : -t / c = -(t / c) := by ring
    linarith
  have h1 : c / 2 - t / 2 ≤ (c / 2) * Real.exp (-t / c) := by
    have hmul := mul_le_mul_of_nonneg_left hexp (half_pos hc).le
    refine le_trans ?_ hmul
    have hc0 : c ≠ 0 := hc.ne'
    ring_nf
    have : c * (t * c⁻¹) * (1 / 2) = t / 2 := by field_simp [hc0]
    linarith
  have h2 : t / 2 ≤ p * t := by nlinarith
  linarith

private lemma callPriceMeasure_map_const_mul {μ : Measure ℝ} {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    callPriceMeasure (μ.map (fun x ↦ σ * x)) t = σ * callPriceMeasure μ (t / σ) := by
  have hm : AEMeasurable (fun x : ℝ ↦ σ * x) μ := (measurable_const.mul measurable_id).aemeasurable
  rw [callPriceMeasure_apply, callPriceMeasure_apply,
    integral_map hm (lipschitzWith_one_callPayoff_right t).continuous.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [callPayoff_apply]
  have heq : σ * x - t = σ * (x - t / σ) := by field_simp [hσ.ne']
  rw [heq, mul_max_of_nonneg (x - t / σ) 0 hσ.le, mul_zero]

end Helpers

/-! ### 1. First comparison bound (`prop:firstbound`) -/

section FirstBound

/-- Explicit first admissibility bound (`prop:firstbound`): for `0 < σ` and `0 < α`,
`max σ (2 * α)` is sub-exponentially admissible for `SE(σ^2, α)`. -/
theorem isAdmissibleSubExp_max_two_mul {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsAdmissibleSubExp σ α (max σ (2 * α)) := by
  set c : ℝ := max σ (2 * α)
  have hc_pos : 0 < c := lt_of_lt_of_le hσ (le_max_left _ _)
  rw [isAdmissibleSubExp_iff_forall_callPriceMeasure hσ hα hc_pos]
  intro μ _ hμ t ht
  rcases (measureReal_nonneg (μ := μ) (s := Set.Ioi t)).eq_or_lt with hp0 | hp_pos
  · rw [callPriceMeasure_eq_zero_of_measureReal_Ioi_eq_zero hp0.symm]
    exact (callPriceMeasure_laplaceMeasure_ge_max hc_pos t).2.le
  · obtain ⟨ν, hν, hp_Ioo, _, _, hY_se, hcall_eq⟩ :=
      exists_twoPointLaw_projection_of_inSubExpClass hμ ht hp_pos
    let p : ℝ := μ.real (Set.Ioi t)
    change p ∈ Set.Ioo (0 : ℝ) 1 at hp_Ioo
    change InSubExpClass id (σ ^ 2) α (twoPointLaw p ν) at hY_se
    change callPriceMeasure (twoPointLaw p ν) t = callPriceMeasure (μ.map id) t at hcall_eq
    rw [Measure.map_id] at hcall_eq
    rw [← hcall_eq, callPriceMeasure_twoPointLaw_eq (Set.Ioo_subset_Icc_self hp_Ioo) hν.le t]
    refine max_le (callPriceMeasure_laplaceMeasure_ge_max hc_pos t).1 ?_
    have hp0_pos : 0 < p := hp_Ioo.1
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_Ioo.2
    rcases lt_trichotomy p (1 / 2) with hp_lt | hp_eq | hp_gt
    · have hspread := spread_le_of_inSubExpClass hp_Ioo hp_lt.ne hν hσ hY_se
      rw [← ksSpreadFactor_of_ne hp_lt.ne,
        abs_of_pos (bernoulliLogOdds_pos ⟨hp0_pos, hp_lt⟩)] at hspread
      have h1p_nu : (1 - p) * ν ≤ c * (1 + Real.log (1 / (2 * p))) := by
        have hmul := mul_le_mul_of_nonneg_left hspread h1p_pos.le
        rw [mul_max_of_nonneg _ _ h1p_pos.le] at hmul
        have hA : (1 - p) * (σ * ksSpreadFactor p) ≤ c * (1 + Real.log (1 / (2 * p))) := by
          have h1 := ksSpreadFactor_mul_one_sub_le ⟨hp0_pos, hp_lt.le⟩
          have h2 : σ * ((1 - p) * ksSpreadFactor p) ≤ c * (1 + Real.log (1 / (2 * p))) :=
            mul_le_mul (le_max_left _ _) h1 (mul_nonneg h1p_pos.le (ksSpreadFactor_pos hp_Ioo).le)
              hc_pos.le
          linarith
        have hB : (1 - p) * (2 * α * bernoulliLogOdds p) ≤ c * (1 + Real.log (1 / (2 * p))) := by
          have h1 := one_sub_mul_bernoulliLogOdds_le ⟨hp0_pos, hp_lt.le⟩
          have hβ : 0 ≤ bernoulliLogOdds p := (bernoulliLogOdds_pos ⟨hp0_pos, hp_lt⟩).le
          have h2 : 2 * α * ((1 - p) * bernoulliLogOdds p) ≤ c * (1 + Real.log (1 / (2 * p))) :=
            mul_le_mul (le_max_right _ _) h1 (mul_nonneg h1p_pos.le hβ) hc_pos.le
          linarith
        exact hmul.trans (max_le hA hB)
      have hlin : p * ((1 - p) * ν - t) ≤ c * tangentFun p - p * t := by
        have hmul := mul_le_mul_of_nonneg_left h1p_nu hp0_pos.le
        rw [tangentFun_apply]
        linarith
      exact hlin.trans (callPriceMeasure_laplaceMeasure_ge_tangentFun hc_pos ⟨hp0_pos, hp_lt.le⟩ t)
    · have hY_half : InSubExpClass id (σ ^ 2) α (twoPointLaw (1 / 2) ν) := by
        simpa only [hp_eq] using hY_se
      have hspread := spread_le_two_mul_of_inSubExpClass_half hν hσ hY_half
      have htan : p * ((1 - p) * ν - t) ≤ c * tangentFun (1 / 2) - (1 / 2) * t := by
        rw [hp_eq, tangentFun_half]
        have hσc : σ ≤ c := le_max_left _ _
        nlinarith
      exact htan.trans (callPriceMeasure_laplaceMeasure_ge_tangentFun hc_pos (by norm_num) t)
    · have hspread := spread_le_of_inSubExpClass hp_Ioo hp_gt.ne' hν hσ hY_se
      rw [← ksSpreadFactor_of_ne hp_gt.ne'] at hspread
      have hp1p_pos : 0 < p * (1 - p) := mul_pos hp0_pos h1p_pos
      have hC : p * (1 - p) * (σ * ksSpreadFactor p) ≤ c / 2 := by
        have h1 := mul_one_sub_mul_ksSpreadFactor_le hp_Ioo
        have hks : 0 ≤ p * (1 - p) * ksSpreadFactor p :=
          mul_nonneg hp1p_pos.le (ksSpreadFactor_pos hp_Ioo).le
        have h2 : σ * (p * (1 - p) * ksSpreadFactor p) ≤ c * (1 / 2) :=
          mul_le_mul (le_max_left _ _) h1 hks hc_pos.le
        linarith
      have hD : p * (1 - p) * (2 * α * |bernoulliLogOdds p|) ≤ c / 2 := by
        have h1 := mul_one_sub_mul_abs_bernoulliLogOdds_le hp_Ioo
        have hsqrt2 : Real.sqrt 2 ≤ 3 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have h2 : 2 * α * (p * (1 - p) * |bernoulliLogOdds p|) ≤ 2 * α * (√2 / 6) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 2 * α * (√2 / 6) ≤ α := by nlinarith
        have h4 : α ≤ c / 2 := by
          have : 2 * α ≤ c := le_max_right _ _
          linarith
        linarith
      have hp1p_nu : p * (1 - p) * ν ≤ c / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hspread hp1p_pos.le
        rw [mul_max_of_nonneg _ _ hp1p_pos.le] at hmul
        exact hmul.trans (max_le hC hD)
      have hlin : p * ((1 - p) * ν - t) ≤ c / 2 - p * t := by linarith
      exact hlin.trans (half_sub_mul_le_callPriceMeasure_laplaceMeasure hc_pos hp_gt.le ht)

/-- Direct universe-polymorphic convex-order comparison with the first bound `max σ (2 * α)`
(`prop:firstbound`). -/
theorem isConvexOrderLe_laplaceMeasure_max_two_mul_of_inSubExpClass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ α : ℝ} (hσ : 0 < σ) (hX : InSubExpClass X (σ ^ 2) α P) :
    IsConvexOrderLe (P.map X) (TauCeti.Probability.laplaceMeasure 0 (max σ (2 * α))) :=
  (isAdmissibleSubExp_max_two_mul hσ hX.α_pos).isConvexOrderLe hX

/-- Upper bound `subExpOptConst σ α ≤ max σ (2 * α)` (`prop:firstbound`). -/
theorem subExpOptConst_le_max_two_mul {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    subExpOptConst σ α ≤ max σ (2 * α) := by
  rw [subExpOptConst_def]
  exact csInf_le ⟨0, fun _ hc ↦ hc.2.2.1.le⟩ (isAdmissibleSubExp_max_two_mul hσ hα)

/-- Two-sided bounds `σ ≤ subExpOptConst σ α ≤ max σ (2 * α)` (`prop:firstbound`). -/
theorem sigma_le_subExpOptConst_le_max_two_mul {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    σ ≤ subExpOptConst σ α ∧ subExpOptConst σ α ≤ max σ (2 * α) := by
  refine ⟨?_, subExpOptConst_le_max_two_mul hσ hα⟩
  rw [subExpOptConst_def]
  exact le_csInf ⟨max σ (2 * α), isAdmissibleSubExp_max_two_mul hσ hα⟩
    fun c hc ↦ sigma_le_of_isAdmissibleSubExp hσ hα hc.2.2.1 hc

end FirstBound

/-! ### 2. Variational identity (`prop:var`, `eqn:varformula`) -/

section VariationalIdentity

/-- Variational ratio `R(p, a) = (1 - p) * ν_max(p, a) / (1 + log (1 / (2 * p)))`
(`eqn:varformula`). -/
noncomputable def subExpRatio (p a : ℝ) : ℝ :=
  (1 - p) * subExpMaxSpread p a / (1 + Real.log (1 / (2 * p)))

/-- Function-level definitional unfolding of `subExpRatio`. -/
theorem subExpRatio_def :
    subExpRatio = fun p a ↦ (1 - p) * subExpMaxSpread p a / (1 + Real.log (1 / (2 * p))) := by
  rfl

/-- Pointwise evaluation formula for `subExpRatio`. -/
theorem subExpRatio_apply (p a : ℝ) :
    subExpRatio p a = (1 - p) * subExpMaxSpread p a / (1 + Real.log (1 / (2 * p))) := by
  rfl

/-- At `p = 1 / 2`, `subExpRatio (1 / 2) a = 1` for every `a > 0`. -/
theorem subExpRatio_half {a : ℝ} (ha : 0 < a) : subExpRatio (1 / 2) a = 1 := by
  rw [subExpRatio_apply, subExpMaxSpread_half ha]
  norm_num

/-- Variational characterization of admissibility (`prop:var`, `eqn:varcond`): for `0 < a` and
`0 < c`, `IsAdmissibleSubExp 1 a c` holds iff `p * (1 - p) * subExpMaxSpread p a ≤ c * tangentFun p`
for every `p ∈ (0, 1 / 2]`. -/
theorem isAdmissibleSubExp_one_iff_forall_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsAdmissibleSubExp 1 a c ↔
      ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), p * (1 - p) * subExpMaxSpread p a ≤ c * tangentFun p := by
  constructor
  · intro hadm p hp
    have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    have hν : 0 < subExpMaxSpread p a := subExpMaxSpread_pos hp_Ioo ha
    have hY_se : InSubExpClass id (1 ^ 2) a (twoPointLaw p (subExpMaxSpread p a)) := by
      simpa only [one_pow] using inSubExpClass_twoPointLaw_subExpMaxSpread hp_Ioo ha
    have hcx : IsConvexOrderLe (twoPointLaw p (subExpMaxSpread p a))
        (TauCeti.Probability.laplaceMeasure 0 c) := by
      simpa only [Measure.map_id] using hadm.isConvexOrderLe hY_se
    have hle := le_of_twoPointLaw_isConvexOrderLe_laplaceMeasure hp hν hc hcx
    have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
    have hmul := (div_le_iff₀ hden_pos).mp hle
    have hmul' := mul_le_mul_of_nonneg_left hmul hp.1.le
    rw [tangentFun_apply]
    linarith
  · intro hcond
    rw [isAdmissibleSubExp_iff_forall_callPriceMeasure zero_lt_one ha hc]
    intro μ _ hμ t ht
    have hμ1 : InSubExpClass id 1 a μ := by simpa only [one_pow] using hμ
    rcases (measureReal_nonneg (μ := μ) (s := Set.Ioi t)).eq_or_lt with hp0 | hp_pos
    · rw [callPriceMeasure_eq_zero_of_measureReal_Ioi_eq_zero hp0.symm]
      exact (callPriceMeasure_laplaceMeasure_ge_max hc t).2.le
    · obtain ⟨ν, hν, hp_Ioo, _, _, hY_se, hcall_eq⟩ :=
        exists_twoPointLaw_projection_of_inSubExpClass hμ1 ht hp_pos
      let p : ℝ := μ.real (Set.Ioi t)
      change p ∈ Set.Ioo (0 : ℝ) 1 at hp_Ioo
      change InSubExpClass id 1 a (twoPointLaw p ν) at hY_se
      change callPriceMeasure (twoPointLaw p ν) t = callPriceMeasure (μ.map id) t at hcall_eq
      rw [Measure.map_id] at hcall_eq
      have hν_le : ν ≤ subExpMaxSpread p a :=
        (inSubExpClass_twoPointLaw_iff_le_subExpMaxSpread hp_Ioo ha hν).mp hY_se
      rw [← hcall_eq, callPriceMeasure_twoPointLaw_eq (Set.Ioo_subset_Icc_self hp_Ioo) hν.le t]
      refine max_le (callPriceMeasure_laplaceMeasure_ge_max hc t).1 ?_
      have hp0_pos : 0 < p := hp_Ioo.1
      have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_Ioo.2
      rcases le_or_gt p (1 / 2) with hp_le | hp_gt
      · have hp_Ioc : p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp0_pos, hp_le⟩
        have hstep1 : p * (1 - p) * ν ≤ p * (1 - p) * subExpMaxSpread p a :=
          mul_le_mul_of_nonneg_left hν_le (mul_nonneg hp0_pos.le h1p_pos.le)
        have hstep2 := hcond p hp_Ioc
        have hlin : p * ((1 - p) * ν - t) ≤ c * tangentFun p - p * t := by linarith
        exact hlin.trans (callPriceMeasure_laplaceMeasure_ge_tangentFun hc hp_Ioc t)
      · have hp'_Ioc : 1 - p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨h1p_pos, by linarith⟩
        have hstep1 : p * (1 - p) * ν ≤ (1 - p) * (1 - (1 - p)) * subExpMaxSpread (1 - p) a := by
          rw [subExpMaxSpread_one_sub]
          have heq : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hν_le (mul_nonneg hp0_pos.le h1p_pos.le)
        have hstep2 : (1 - p) * (1 - (1 - p)) * subExpMaxSpread (1 - p) a ≤
            c * tangentFun (1 - p) := hcond (1 - p) hp'_Ioc
        have hstep3 : c * tangentFun (1 - p) ≤ c / 2 := by
          have := mul_le_mul_of_nonneg_left (tangentFun_le_half hp'_Ioc) hc.le
          linarith
        have hlin : p * ((1 - p) * ν - t) ≤ c / 2 - p * t := by linarith
        exact hlin.trans (half_sub_mul_le_callPriceMeasure_laplaceMeasure hc hp_gt.le ht)

/-- Pointwise ratio characterization of admissibility (`prop:var`): for `0 < a` and `0 < c`,
`IsAdmissibleSubExp 1 a c ↔ ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), subExpRatio p a ≤ c`. -/
theorem isAdmissibleSubExp_one_iff_forall_subExpRatio_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsAdmissibleSubExp 1 a c ↔
      ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), subExpRatio p a ≤ c := by
  rw [isAdmissibleSubExp_one_iff_forall_le ha hc]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hden : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
    rw [subExpRatio_apply, div_le_iff₀ hden]
    have hmul := h p hp
    rw [tangentFun_apply] at hmul
    have hle : p * ((1 - p) * subExpMaxSpread p a) ≤ p * (c * (1 + Real.log (1 / (2 * p)))) := by
      linarith
    exact le_of_mul_le_mul_left hle hp.1
  · have hden : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
    have hratio : (1 - p) * subExpMaxSpread p a ≤ c * (1 + Real.log (1 / (2 * p))) := by
      simpa only [subExpRatio_apply, div_le_iff₀ hden] using h p hp
    have hmul := mul_le_mul_of_nonneg_left hratio hp.1.le
    rw [tangentFun_apply]
    linarith

/-- Boundedness above of `{subExpRatio p a | p ∈ (0, 1 / 2]}` for `a > 0` (`prop:var`). -/
theorem bddAbove_subExpRatio {a : ℝ} (ha : 0 < a) :
    BddAbove ((fun p ↦ subExpRatio p a) '' Set.Ioc (0 : ℝ) (1 / 2)) := by
  have hc : 0 < max (1 : ℝ) (2 * a) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hadm := (isAdmissibleSubExp_one_iff_forall_subExpRatio_le ha hc).mp
    (isAdmissibleSubExp_max_two_mul zero_lt_one ha)
  refine ⟨max 1 (2 * a), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hadm p hp

/-- Variational formula for `subExpOptConst 1 a` (`prop:var`, `eqn:varformula`):
`subExpOptConst 1 a = sSup ((fun p ↦ subExpRatio p a) '' Set.Ioc (0 : ℝ) (1 / 2))`. -/
theorem subExpOptConst_one_eq_sSup {a : ℝ} (ha : 0 < a) :
    subExpOptConst 1 a = sSup ((fun p ↦ subExpRatio p a) '' Set.Ioc (0 : ℝ) (1 / 2)) := by
  let S : Set ℝ := (fun p ↦ subExpRatio p a) '' Set.Ioc (0 : ℝ) (1 / 2)
  have hS_ne : S.Nonempty := ⟨subExpRatio (1 / 2) a, 1 / 2, by norm_num, rfl⟩
  have hS_bdd : BddAbove S := bddAbove_subExpRatio ha
  have hM_ge : 1 ≤ sSup S := by
    rw [← subExpRatio_half ha]
    exact le_csSup hS_bdd ⟨1 / 2, by norm_num, rfl⟩
  have hM_pos : 0 < sSup S := lt_of_lt_of_le zero_lt_one hM_ge
  have hleast : IsLeast {c : ℝ | IsAdmissibleSubExp 1 a c} (sSup S) := by
    refine ⟨?_, fun c hc ↦ ?_⟩
    · change IsAdmissibleSubExp 1 a (sSup S)
      rw [isAdmissibleSubExp_one_iff_forall_subExpRatio_le ha hM_pos]
      intro p hp
      exact le_csSup hS_bdd ⟨p, hp, rfl⟩
    · have hforall := (isAdmissibleSubExp_one_iff_forall_subExpRatio_le ha hc.2.2.1).mp hc
      refine csSup_le hS_ne ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hforall p hp
  rw [subExpOptConst_def]
  exact hleast.csInf_eq

/-- The infimum in `subExpOptConst σ α` is attained (`prop:var`): for `0 < σ` and `0 < α`,
`subExpOptConst σ α` is itself admissible for `SE(σ^2, α)`. -/
theorem isAdmissibleSubExp_subExpOptConst {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsAdmissibleSubExp σ α (subExpOptConst σ α) := by
  have ha : 0 < α / σ := div_pos hα hσ
  have h1 : IsAdmissibleSubExp 1 (α / σ) (subExpOptConst 1 (α / σ)) := by
    let S : Set ℝ := (fun p ↦ subExpRatio p (α / σ)) '' Set.Ioc (0 : ℝ) (1 / 2)
    have hS_bdd : BddAbove S := bddAbove_subExpRatio ha
    have hM_ge : 1 ≤ sSup S := by
      rw [← subExpRatio_half ha]
      exact le_csSup hS_bdd ⟨1 / 2, by norm_num, rfl⟩
    have hM_pos : 0 < subExpOptConst 1 (α / σ) := by
      rw [subExpOptConst_one_eq_sSup ha]
      exact lt_of_lt_of_le zero_lt_one hM_ge
    rw [isAdmissibleSubExp_one_iff_forall_subExpRatio_le ha hM_pos,
      subExpOptConst_one_eq_sSup ha]
    intro p hp
    exact le_csSup hS_bdd ⟨p, hp, rfl⟩
  rw [isAdmissibleSubExp_iff_div hσ hα, subExpOptConst_eq hσ hα,
    mul_div_cancel_left₀ _ hσ.ne']
  exact h1

/-- `subExpOptConst σ α` is the least element of `{c | IsAdmissibleSubExp σ α c}` (`prop:var`). -/
theorem isLeast_isAdmissibleSubExp_optConst {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsLeast {c : ℝ | IsAdmissibleSubExp σ α c} (subExpOptConst σ α) := by
  refine ⟨isAdmissibleSubExp_subExpOptConst hσ hα, fun c hc ↦ ?_⟩
  rw [subExpOptConst_def]
  exact csInf_le ⟨0, fun _ h ↦ h.2.2.1.le⟩ hc

end VariationalIdentity

/-! ### 3. Endpoint branch domination for `a ≥ 1` (`prop:Rbound`, `eqn:master`) -/

section EndpointBranchBound

/-- Endpoint-branch bound (`prop:Rbound`, `eqn:master`): for `1 ≤ a` and
`p ∈ (0, subExpThresholdWeight a)`, `(1 - p) * subExpMaxSpread p a < a * (1 + log (1 / (2 * p)))`
and `subExpRatio p a < a`. -/
theorem subExpRatio_lt_of_lt_thresholdWeight {a p : ℝ} (ha : 1 ≤ a)
    (hp : p ∈ Set.Ioo (0 : ℝ) (subExpThresholdWeight a)) :
    (1 - p) * subExpMaxSpread p a < a * (1 + Real.log (1 / (2 * p))) ∧
      subExpRatio p a < a := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hbar := subExpThresholdWeight_mem_Ioo ha_pos
  have hp_Ioo_half : p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hp.1, hp.2.trans hbar.2⟩
  have hp_Ioc_half : p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp.1, hp_Ioo_half.2.le⟩
  have hp_Ioo_one : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp_Ioo_half.2]⟩
  have hbr : a⁻¹ < ksThresholdFreq p :=
    (lt_subExpThresholdWeight_iff ha_pos hp_Ioc_half).mp hp.2
  set m : ℝ := subExpEndpointRoot p a
  have hm := subExpEndpointRoot_mem_Ioo hp_Ioo_half ha_pos hbr
  have hspread : subExpMaxSpread p a = a * m :=
    subExpMaxSpread_eq_branch_two hp_Ioo_half ha_pos hbr
  have hroot := twoPoint_mgf_subExpEndpointRoot_eq hp_Ioo_half ha_pos hbr
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_Ioo_one.2
  have hsub_gt : 2 / 5 < (1 - p) * Real.exp (-p * m) := by
    have hlt_exp : -2 * p * bernoulliLogOdds p < -p * m := by nlinarith [hp.1, hm.2]
    have h1 : weightPowRatio p < (1 - p) * Real.exp (-p * m) := by
      rw [← one_sub_mul_exp_neg_two_mul_logOdds_eq_weightPowRatio hp_Ioo_one]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt_exp) h1p_pos
    exact (two_fifths_lt_weightPowRatio hp_Ioc_half).trans h1
  have hexp_half : Real.exp (1 / (2 * a ^ 2)) ≤ Real.exp (1 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have ha2 : (1 : ℝ) ≤ a ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp_exp_lt : p * Real.exp ((1 - p) * m) < Real.exp 1 / 2 := by
    have hnum := numeric_exp_half_sub_lt
    linarith
  have hexp_lt : Real.exp ((1 - p) * m) < Real.exp 1 / (2 * p) := by
    have h1 := (lt_div_iff₀' hp.1).mpr hp_exp_lt
    refine h1.trans_eq ?_
    ring
  have hlog_eq : Real.log (Real.exp 1 / (2 * p)) = 1 + Real.log (1 / (2 * p)) := by
    have hsplit : Real.exp 1 / (2 * p) = Real.exp 1 * (1 / (2 * p)) := by ring
    rw [hsplit, Real.log_mul (Real.exp_pos 1).ne' (div_pos one_pos (by linarith [hp.1])).ne',
      Real.log_exp]
  have hm_lt : (1 - p) * m < 1 + Real.log (1 / (2 * p)) := by
    have hlog := (Real.log_lt_log_iff (Real.exp_pos _)
      (div_pos (Real.exp_pos 1) (by linarith [hp.1]))).mpr hexp_lt
    rwa [Real.log_exp, hlog_eq] at hlog
  have hfirst : (1 - p) * subExpMaxSpread p a < a * (1 + Real.log (1 / (2 * p))) := by
    rw [hspread]
    calc (1 - p) * (a * m) = a * ((1 - p) * m) := by ring
      _ < a * (1 + Real.log (1 / (2 * p))) := mul_lt_mul_of_pos_left hm_lt ha_pos
  have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) :=
    one_add_log_one_div_two_mul_pos hp.1 hp_Ioo_half.2.le
  refine ⟨hfirst, ?_⟩
  rw [subExpRatio_apply, div_lt_iff₀ hden_pos]
  simpa only [mul_comm a] using hfirst

end EndpointBranchBound

/-! ### 4. Endpoint asymptotics `p ↓ 0` (`lem:limR`, `eqn:mexpand`) -/

section EndpointAsymptotics

/-- Endpoint-branch expansion (`lem:limR`, `eqn:mexpand`): for `0 < a`,
`(1 - p) * subExpMaxSpread p a - a * (log (1 / p) + log (exp (1 / (2 * a ^ 2)) - 1)) → 0`
as `p → 0⁺`. -/
theorem tendsto_one_sub_mul_subExpMaxSpread_sub_log_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun p : ℝ ↦
        (1 - p) * subExpMaxSpread p a -
          a * (Real.log (1 / p) + Real.log (Real.exp (1 / (2 * a ^ 2)) - 1)))
      (𝓝[>] 0) (𝓝 0) := by
  have hbar := subExpThresholdWeight_mem_Ioo ha
  have hK_pos : 0 < Real.exp (1 / (2 * a ^ 2)) - 1 := by
    have h1 : 1 < Real.exp (1 / (2 * a ^ 2)) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  have hmul_log_zero : Tendsto (fun p : ℝ ↦ p * Real.log p) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [zero_mul] using hcont
  have hmul_log_one_sub : Tendsto (fun p : ℝ ↦ p * Real.log (1 - p)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ p * Real.log (1 - p)) 0 := by
      refine continuousAt_id.mul (ContinuousAt.log (by fun_prop) (by norm_num))
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [zero_mul] using h0
  have h2pβ : Tendsto (fun p : ℝ ↦ 2 * p * bernoulliLogOdds p) (𝓝[>] 0) (𝓝 0) := by
    have hsub := (hmul_log_one_sub.sub hmul_log_zero).const_mul 2
    rw [sub_zero, mul_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hbar.1] with p hp
    have h1p : 0 < 1 - p := by linarith [hp.2, hbar.2]
    rw [bernoulliLogOdds_apply, Real.log_div h1p.ne' hp.1.ne']
    ring
  have hpm : Tendsto (fun p : ℝ ↦ p * subExpEndpointRoot p a) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2pβ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hbar.1] with p hp
      have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hp.1, hp.2.trans hbar.2⟩
      have hbr : a⁻¹ < ksThresholdFreq p :=
        (lt_subExpThresholdWeight_iff ha ⟨hp.1, hp_Ioo.2.le⟩).mp hp.2
      exact (mul_pos hp.1 (subExpEndpointRoot_mem_Ioo hp_Ioo ha hbr).1).le
    · filter_upwards [Ioo_mem_nhdsGT hbar.1] with p hp
      have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hp.1, hp.2.trans hbar.2⟩
      have hbr : a⁻¹ < ksThresholdFreq p :=
        (lt_subExpThresholdWeight_iff ha ⟨hp.1, hp_Ioo.2.le⟩).mp hp.2
      have hm_lt := (subExpEndpointRoot_mem_Ioo hp_Ioo ha hbr).2
      have hmul := mul_le_mul_of_nonneg_left hm_lt.le hp.1.le
      linarith
  have hθ : Tendsto (fun p : ℝ ↦ (1 - p) * Real.exp (-p * subExpEndpointRoot p a))
      (𝓝[>] 0) (𝓝 1) := by
    have h1p : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 1) := by
      have hcont : ContinuousAt (fun p : ℝ ↦ 1 - p) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hexp : Tendsto (fun p : ℝ ↦ Real.exp (-p * subExpEndpointRoot p a)) (𝓝[>] 0) (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp (by simpa only [neg_zero] using hpm.neg)
      rw [Real.exp_zero] at h
      exact h.congr fun p ↦ by simp [neg_mul]
    simpa only [mul_one] using h1p.mul hexp
  have hlog_diff : Tendsto
      (fun p : ℝ ↦ a * (Real.log (Real.exp (1 / (2 * a ^ 2)) -
          (1 - p) * Real.exp (-p * subExpEndpointRoot p a)) -
        Real.log (Real.exp (1 / (2 * a ^ 2)) - 1)))
      (𝓝[>] 0) (𝓝 0) := by
    have harg : Tendsto
        (fun p : ℝ ↦ Real.exp (1 / (2 * a ^ 2)) - (1 - p) * Real.exp (-p * subExpEndpointRoot p a))
        (𝓝[>] 0) (𝓝 (Real.exp (1 / (2 * a ^ 2)) - 1)) := tendsto_const_nhds.sub hθ
    have hlog := (Real.continuousAt_log hK_pos.ne').tendsto.comp harg
    have hsub := hlog.sub (tendsto_const_nhds (x := Real.log (Real.exp (1 / (2 * a ^ 2)) - 1)))
    have hmul := hsub.const_mul a
    simpa only [Function.comp_apply, sub_self, mul_zero] using hmul
  refine hlog_diff.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hbar.1] with p hp
  have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hp.1, hp.2.trans hbar.2⟩
  have hbr : a⁻¹ < ksThresholdFreq p :=
    (lt_subExpThresholdWeight_iff ha ⟨hp.1, hp_Ioo.2.le⟩).mp hp.2
  have hspread : subExpMaxSpread p a = a * subExpEndpointRoot p a :=
    subExpMaxSpread_eq_branch_two hp_Ioo ha hbr
  have hroot := twoPoint_mgf_subExpEndpointRoot_eq hp_Ioo ha hbr
  have hpos_lhs : 0 < p * Real.exp ((1 - p) * subExpEndpointRoot p a) :=
    mul_pos hp.1 (Real.exp_pos _)
  have hdiff_eq : Real.exp (1 / (2 * a ^ 2)) - (1 - p) * Real.exp (-p * subExpEndpointRoot p a) =
      p * Real.exp ((1 - p) * subExpEndpointRoot p a) := by
    linarith
  rw [hdiff_eq, Real.log_mul hp.1.ne' (Real.exp_pos _).ne', Real.log_exp, hspread]
  have hlogp : Real.log (1 / p) = -Real.log p := by rw [one_div, Real.log_inv]
  rw [hlogp]
  ring

/-- Limit of `subExpRatio p a` as `p → 0⁺` is `a` (`lem:limR`). -/
theorem tendsto_subExpRatio_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p : ℝ ↦ subExpRatio p a) (𝓝[>] 0) (𝓝 a) := by
  let K : ℝ := Real.log (Real.exp (1 / (2 * a ^ 2)) - 1)
  let err : ℝ → ℝ := fun p ↦
    (1 - p) * subExpMaxSpread p a - a * (Real.log (1 / p) + K)
  let den : ℝ → ℝ := fun p ↦ 1 + Real.log (1 / (2 * p))
  have herr : Tendsto err (𝓝[>] 0) (𝓝 0) :=
    tendsto_one_sub_mul_subExpMaxSpread_sub_log_nhdsGT_zero ha
  have hden : Tendsto den (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun p : ℝ ↦ (2 * p)⁻¹) (𝓝[>] 0) atTop := by
      have h2p : Tendsto (fun p : ℝ ↦ 2 * p) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun p : ℝ ↦ 2 * p) 0 := by fun_prop
          simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
          exact mul_pos two_pos hp
      exact tendsto_inv_nhdsGT_zero.comp h2p
    have hlog := Real.tendsto_log_atTop.comp hinv
    have hadd := tendsto_const_nhds (x := (1 : ℝ)).add_atTop hlog
    refine hadd.congr fun p ↦ ?_
    simp only [den, Function.comp_apply, one_div]
  have hquot : Tendsto (fun p : ℝ ↦ (a * (K - (1 - Real.log 2)) + err p) / den p)
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_const_nhds.add herr).div_atTop hden
  have hlim : Tendsto (fun p : ℝ ↦ a + (a * (K - (1 - Real.log 2)) + err p) / den p)
      (𝓝[>] 0) (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add hquot
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
  have hden_pos : 0 < den p := one_add_log_one_div_two_mul_pos hp.1 hp.2.le
  have hden_eq : den p = Real.log (1 / p) + (1 - Real.log 2) :=
    one_add_log_one_div_two_mul_eq hp.1
  have hnum_eq : (1 - p) * subExpMaxSpread p a =
      a * den p + (a * (K - (1 - Real.log 2)) + err p) := by
    dsimp only [err]
    rw [hden_eq]
    ring
  rw [subExpRatio_apply]
  change a + (a * (K - (1 - Real.log 2)) + err p) / den p =
    (1 - p) * subExpMaxSpread p a / den p
  rw [hnum_eq]
  field_simp [hden_pos.ne']

/-- Lower bound `a ≤ subExpOptConst 1 a` from `lem:limR`. -/
theorem le_subExpOptConst_one {a : ℝ} (ha : 0 < a) : a ≤ subExpOptConst 1 a := by
  rw [subExpOptConst_one_eq_sSup ha]
  refine le_of_tendsto (tendsto_subExpRatio_nhdsGT_zero ha) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
  exact le_csSup (bddAbove_subExpRatio ha) ⟨p, ⟨hp.1, hp.2.le⟩, rfl⟩

end EndpointAsymptotics

/-! ### 5. Exact constant, strictness, and extremal pairs (`thm:exact`, `eqn:strict`,
`cor:noextremal`) -/

section ExactConstantAndStrictness

private lemma subExpRatio_le_one_of_branch_one {a p : ℝ} (ha : 0 < a)
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hbr : subExpThresholdWeight a ≤ p) :
    subExpRatio p a ≤ 1 := by
  rcases hp.2.eq_or_lt with rfl | hp_lt
  · rw [subExpRatio_half ha]
  · have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hp.1, hp_lt⟩
    have hks : ksThresholdFreq p ≤ a⁻¹ := (subExpThresholdWeight_le_iff ha hp).mp hbr
    rw [subExpRatio_apply, subExpMaxSpread_eq_branch_one hp_Ioo ha hks,
      ← ksSpreadFactor_of_ne hp_lt.ne]
    exact (div_le_one (one_add_log_one_div_two_mul_pos hp.1 hp.2)).mpr
      (ksSpreadFactor_mul_one_sub_le hp)

private lemma subExpRatio_le_of_one_le {a p : ℝ} (ha : 1 ≤ a)
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) : subExpRatio p a ≤ a := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rcases lt_or_ge p (subExpThresholdWeight a) with hlt | hge
  · exact (subExpRatio_lt_of_lt_thresholdWeight ha ⟨hp.1, hlt⟩).2.le
  · exact (subExpRatio_le_one_of_branch_one ha_pos hp hge).trans ha

/-- Exact normalized constant `subExpOptConst 1 a = max 1 a` (`thm:exact`). -/
theorem subExpOptConst_one_eq {a : ℝ} (ha : 0 < a) : subExpOptConst 1 a = max 1 a := by
  apply le_antisymm
  · rw [subExpOptConst_one_eq_sSup ha]
    refine csSup_le ⟨subExpRatio (1 / 2) a, 1 / 2, by norm_num, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    rcases le_or_gt 1 a with ha1 | ha1
    · exact (subExpRatio_le_of_one_le ha1 hp).trans (le_max_right _ _)
    · have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
      have hmono := monotoneOn_subExpMaxSpread_right hp_Ioo ha zero_lt_one ha1.le
      have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
      have h1p_nn : 0 ≤ 1 - p := by linarith [hp.2]
      have hR_le : subExpRatio p a ≤ subExpRatio p 1 := by
        rw [subExpRatio_apply, subExpRatio_apply]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono h1p_nn) hden_pos.le
      exact (hR_le.trans (subExpRatio_le_of_one_le le_rfl hp)).trans (le_max_left _ _)
  · exact max_le (sigma_le_subExpOptConst_le_max_two_mul zero_lt_one ha).1
      (le_subExpOptConst_one ha)

/-- Exact comparison constant `subExpOptConst σ α = max σ α` for `0 < σ` and `0 < α`
(`thm:exact`). -/
theorem subExpOptConst_eq_max {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    subExpOptConst σ α = max σ α := by
  rw [subExpOptConst_eq hσ hα, subExpOptConst_one_eq (div_pos hα hσ),
    mul_max_of_nonneg _ _ hσ.le, mul_one, mul_div_cancel₀ α hσ.ne']

/-- Admissibility of `max σ α` for `SE(σ^2, α)` (`thm:exact`). -/
theorem isAdmissibleSubExp_max {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsAdmissibleSubExp σ α (max σ α) := by
  rw [← subExpOptConst_eq_max hσ hα]
  exact isAdmissibleSubExp_subExpOptConst hσ hα

/-- `max σ α` is the least admissible Laplace scale for `SE(σ^2, α)` (`thm:exact`). -/
theorem isLeast_isAdmissibleSubExp {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsLeast {c : ℝ | IsAdmissibleSubExp σ α c} (max σ α) := by
  rw [← subExpOptConst_eq_max hσ hα]
  exact isLeast_isAdmissibleSubExp_optConst hσ hα

/-- Direct universe-polymorphic sharp comparison (`thm:exact`): for `0 < σ`, every
`X ∈ SE(σ^2, α)` satisfies `IsConvexOrderLe (P.map X) (laplaceMeasure 0 (max σ α))`. -/
theorem isConvexOrderLe_laplaceMeasure_max_of_inSubExpClass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ α : ℝ} (hσ : 0 < σ) (hX : InSubExpClass X (σ ^ 2) α P) :
    IsConvexOrderLe (P.map X) (TauCeti.Probability.laplaceMeasure 0 (max σ α)) :=
  (isAdmissibleSubExp_max hσ hX.α_pos).isConvexOrderLe hX

private lemma mul_one_sub_mul_subExpMaxSpread_lt_of_one_lt {a p : ℝ} (ha : 1 < a)
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    p * (1 - p) * subExpMaxSpread p a < a * tangentFun p := by
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  rcases hp.2.eq_or_lt with rfl | hp_lt
  · rw [subExpMaxSpread_half ha_pos, tangentFun_half]
    linarith
  · have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hp.1, hp_lt⟩
    have hnum_lt : (1 - p) * subExpMaxSpread p a < a * (1 + Real.log (1 / (2 * p))) := by
      rcases lt_or_ge p (subExpThresholdWeight a) with hlt | hge
      · exact (subExpRatio_lt_of_lt_thresholdWeight ha.le ⟨hp.1, hlt⟩).1
      · have hks : ksThresholdFreq p ≤ a⁻¹ := (subExpThresholdWeight_le_iff ha_pos hp).mp hge
        have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) :=
          one_add_log_one_div_two_mul_pos hp.1 hp.2
        have hA : (1 - p) * subExpMaxSpread p a < 1 + Real.log (1 / (2 * p)) := by
          rw [subExpMaxSpread_eq_branch_one hp_Ioo ha_pos hks]
          exact sqrt_two_mul_logOdds_mul_one_sub_lt hp_Ioo
        exact hA.trans (lt_mul_of_one_lt_left hden_pos ha)
    have hmul := mul_lt_mul_of_pos_left hnum_lt hp.1
    rw [tangentFun_apply]
    linarith

private lemma callPriceMeasure_lt_laplaceMeasure_of_inSubExpClass_one_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {a : ℝ} (ha : 1 < a) (hZ : InSubExpClass Z 1 a P) {t : ℝ} (ht : 0 ≤ t) :
    callPriceMeasure (P.map Z) t < callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 a) t := by
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hprob : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
  have hμ_se : InSubExpClass id 1 a (P.map Z) := (InSubExpClass.id_map_iff hZ.aemeasurable).mpr hZ
  set μ := P.map Z
  rcases (measureReal_nonneg (μ := μ) (s := Set.Ioi t)).eq_or_lt with hp0 | hp_pos
  · rw [callPriceMeasure_eq_zero_of_measureReal_Ioi_eq_zero hp0.symm]
    exact (callPriceMeasure_laplaceMeasure_ge_max ha_pos t).2
  · obtain ⟨ν, hν, hp_Ioo, _, _, hY_se, hcall_eq⟩ :=
      exists_twoPointLaw_projection_of_inSubExpClass hμ_se ht hp_pos
    let p : ℝ := μ.real (Set.Ioi t)
    change p ∈ Set.Ioo (0 : ℝ) 1 at hp_Ioo
    change InSubExpClass id 1 a (twoPointLaw p ν) at hY_se
    change callPriceMeasure (twoPointLaw p ν) t = callPriceMeasure (μ.map id) t at hcall_eq
    rw [Measure.map_id] at hcall_eq
    have hν_le : ν ≤ subExpMaxSpread p a :=
      (inSubExpClass_twoPointLaw_iff_le_subExpMaxSpread hp_Ioo ha_pos hν).mp hY_se
    rw [← hcall_eq, callPriceMeasure_twoPointLaw_eq (Set.Ioo_subset_Icc_self hp_Ioo) hν.le t]
    have hL_pos := (callPriceMeasure_laplaceMeasure_ge_max ha_pos t).2
    have hmax_lt : max 0 (-t) < callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 a) t :=
      max_lt hL_pos (lt_of_le_of_lt (neg_nonpos.mpr ht) hL_pos)
    refine max_lt hmax_lt ?_
    have hp0_pos : 0 < p := hp_Ioo.1
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_Ioo.2
    rcases le_or_gt p (1 / 2) with hp_le | hp_gt
    · have hp_Ioc : p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp0_pos, hp_le⟩
      have h1 : p * (1 - p) * ν ≤ p * (1 - p) * subExpMaxSpread p a :=
        mul_le_mul_of_nonneg_left hν_le (mul_nonneg hp0_pos.le h1p_pos.le)
      have h2 := mul_one_sub_mul_subExpMaxSpread_lt_of_one_lt ha hp_Ioc
      have h3 := callPriceMeasure_laplaceMeasure_ge_tangentFun ha_pos hp_Ioc t
      linarith
    · have hp'_Ioc : 1 - p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨h1p_pos, by linarith⟩
      have h1 : p * (1 - p) * ν ≤ (1 - p) * (1 - (1 - p)) * subExpMaxSpread (1 - p) a := by
        rw [subExpMaxSpread_one_sub]
        have heq : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hν_le (mul_nonneg hp0_pos.le h1p_pos.le)
      have h2 := mul_one_sub_mul_subExpMaxSpread_lt_of_one_lt ha hp'_Ioc
      have h3 : a * tangentFun (1 - p) ≤ a / 2 := by
        have := mul_le_mul_of_nonneg_left (tangentFun_le_half hp'_Ioc) ha_pos.le
        linarith
      have h4 := half_sub_mul_le_callPriceMeasure_laplaceMeasure ha_pos hp_gt.le ht
      linarith

/-- Strict stop-loss dominance in the window-driven regime (`eqn:strict`): for `0 < σ < α`,
every `X ∈ SE(σ^2, α)` and every `t : ℝ` satisfy
`callPriceMeasure (P.map X) t < callPriceMeasure (laplaceMeasure 0 α) t`. -/
theorem callPriceMeasure_lt_laplaceMeasure_of_inSubExpClass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ α : ℝ} (hσ : 0 < σ) (hσα : σ < α)
    (hX : InSubExpClass X (σ ^ 2) α P) (t : ℝ) :
    callPriceMeasure (P.map X) t < callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 α) t := by
  let a : ℝ := α / σ
  have ha : 1 < a := (one_lt_div hσ).mpr hσα
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  let μ : Measure ℝ := P.map X
  have hprob_μ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hμ : InSubExpClass id (σ ^ 2) α μ := (InSubExpClass.id_map_iff hX.aemeasurable).mpr hX
  have hdiv_meas : Measurable (fun x : ℝ ↦ x / σ) := measurable_id.div_const σ
  have hmul_meas : Measurable (fun x : ℝ ↦ σ * x) := measurable_const.mul measurable_id
  let ν : Measure ℝ := μ.map (fun x ↦ x / σ)
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hdiv_meas.aemeasurable).mpr hprob_μ
  have hν : InSubExpClass id 1 a ν := by
    rw [InSubExpClass.id_map_iff hdiv_meas.aemeasurable, inSubExpClass_div_const_iff hσ]
    exact hμ
  have hν_strict : ∀ s : ℝ,
      callPriceMeasure ν s < callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 a) s := by
    intro s
    rcases le_or_gt 0 s with hs | hs
    · simpa only [Measure.map_id] using
        callPriceMeasure_lt_laplaceMeasure_of_inSubExpClass_one_nonneg ha hν hs
    · have hs_pos : 0 ≤ -s := (neg_pos.mpr hs).le
      have hprob_neg : IsProbabilityMeasure (ν.map Neg.neg) :=
        (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr hprob_ν
      have hν_neg : InSubExpClass id 1 a (ν.map Neg.neg) :=
        (InSubExpClass.id_map_iff measurable_neg.aemeasurable).mpr hν.symm
      have hν_mean : ∫ x, x ∂ν = 0 := by simpa using hν.integral_eq_zero
      have hflipν := callPriceMeasure_map_neg_eq hν.integrable hν_mean s
      have hflipL := callPriceMeasure_laplaceMeasure_neg_eq ha_pos s
      have hneg_lt :=
        callPriceMeasure_lt_laplaceMeasure_of_inSubExpClass_one_nonneg ha hν_neg hs_pos
      rw [Measure.map_id] at hneg_lt
      linarith
  have hmap_eq : ν.map (fun x ↦ σ * x) = μ := by
    dsimp only [ν]
    rw [Measure.map_map hmul_meas hdiv_meas]
    have hcomp : (fun x : ℝ ↦ σ * x) ∘ (fun x : ℝ ↦ x / σ) = id :=
      funext fun x ↦ mul_div_cancel₀ x hσ.ne'
    rw [hcomp, Measure.map_id]
  have hL_eq : (TauCeti.Probability.laplaceMeasure 0 a).map (fun x ↦ σ * x) =
      TauCeti.Probability.laplaceMeasure 0 α := by
    rw [laplaceMeasure_map_const_mul hσ.ne', abs_of_pos hσ, mul_div_cancel₀ α hσ.ne']
  have hprobL : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 a) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure ha_pos 0
  have hcallν := callPriceMeasure_map_const_mul (μ := ν) hσ t
  have hcallL := callPriceMeasure_map_const_mul (μ := TauCeti.Probability.laplaceMeasure 0 a) hσ t
  rw [hmap_eq] at hcallν
  rw [hL_eq] at hcallL
  rw [hcallν, hcallL]
  exact mul_lt_mul_of_pos_left (hν_strict (t / σ)) hσ

/-- Strict expectation comparison (`cor:noextremal`): for `0 < σ < α`, every `X ∈ SE(σ^2, α)`,
and every convex non-affine test function `f : ℝ → ℝ` integrable against `laplaceMeasure 0 α`,
`f ∘ X` is `P`-integrable and `∫ ω, f (X ω) ∂P < ∫ y, f y ∂(laplaceMeasure 0 α)`. -/
theorem strict_integral_lt_of_inSubExpClass_of_not_affine
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ α : ℝ} (hσ : 0 < σ) (hσα : σ < α)
    (hX : InSubExpClass X (σ ^ 2) α P) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf_not_affine : ¬ ∃ a b : ℝ, ∀ x : ℝ, f x = a * x + b)
    (hfL : Integrable f (TauCeti.Probability.laplaceMeasure 0 α)) :
    Integrable (fun ω ↦ f (X ω)) P ∧
      ∫ ω, f (X ω) ∂P < ∫ y, f y ∂(TauCeti.Probability.laplaceMeasure 0 α) := by
  have hα_pos : 0 < α := hσ.trans hσα
  have hprobX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hprobL : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 α) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hα_pos 0
  have hX_map : InSubExpClass id (σ ^ 2) α (P.map X) :=
    (InSubExpClass.id_map_iff hX.aemeasurable).mpr hX
  have hX_mean : ∫ x, x ∂(P.map X) = 0 := by simpa using hX_map.integral_eq_zero
  have hL_mean : ∫ y, y ∂(TauCeti.Probability.laplaceMeasure 0 α) = 0 :=
    TauCeti.Probability.integral_id_laplaceMeasure hα_pos 0
  have hres := integral_lt_of_callPriceMeasure_lt_of_not_affine hX_map.integrable
    (TauCeti.Probability.integrable_id_laplaceMeasure (b := α) 0) hX_mean hL_mean
    (callPriceMeasure_lt_laplaceMeasure_of_inSubExpClass hσ hσα hX) hf hf_not_affine hfL
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  refine ⟨(integrable_map_measure hfc.aestronglyMeasurable hX.aemeasurable).mp hres.1, ?_⟩
  rw [← integral_map hX.aemeasurable hfc.aestronglyMeasurable]
  exact hres.2

/-- Nonexistence of extremal pairs for `α * L` when `0 < σ < α` (`cor:noextremal`). -/
theorem not_isExtremalPairSubExp_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {σ α : ℝ} (hσ : 0 < σ) (hσα : σ < α) :
    ¬ IsExtremalPairSubExp X σ α P f α := by
  rintro ⟨_, _, _, hX, ⟨hf_conv, hf_not_aff, hf_intL⟩, _, heq⟩
  have hlt := (strict_integral_lt_of_inSubExpClass_of_not_affine hσ hσα hX
    hf_conv hf_not_aff hf_intL).2
  linarith

/-- Nonexistence of extremal pairs for `(max σ α) * L` when `0 < σ < α` (`cor:noextremal`). -/
theorem not_isExtremalPairSubExp_max_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {σ α : ℝ} (hσ : 0 < σ) (hσα : σ < α) :
    ¬ IsExtremalPairSubExp X σ α P f (max σ α) := by
  simpa only [max_eq_right hσα.le] using not_isExtremalPairSubExp_of_lt hσ hσα

private lemma convexOn_abs_real : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) := by
  simpa only [zero_sub, abs_neg] using convexOn_abs_sub_left (0 : ℝ)

private lemma not_affine_abs_real : ¬ ∃ a b : ℝ, ∀ x : ℝ, |x| = a * x + b := by
  rintro ⟨a, b, hab⟩
  have h0 := hab 0
  have h1 := hab 1
  have hm1 := hab (-1)
  norm_num at h0 h1 hm1
  linarith

/-- Extremal pair witness for `α ≤ σ` (`thm:exact`): `σ * ε` (`ε` Rademacher) with `f(x) = |x|`
attains equality against `laplaceMeasure 0 (max σ α)`. -/
theorem isExtremalPairSubExp_rademacher_mul {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hασ : α ≤ σ) :
    IsExtremalPairSubExp (fun x ↦ σ * x) σ α TauCeti.Probability.rademacherMeasure abs
      (max σ α) := by
  have hc_eq : max σ α = σ := max_eq_left hασ
  rw [hc_eq]
  refine ⟨hσ, hα, hσ, inSubExpClass_rademacher_mul σ hα,
    ⟨convexOn_abs_real, not_affine_abs_real, ?_⟩,
    TauCeti.Probability.integrable_rademacherMeasure _, ?_⟩
  · simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := σ) 0 1
  · rw [TauCeti.Probability.integral_rademacherMeasure, integral_abs_laplaceMeasure_zero hσ]
    simp only [smul_eq_mul, mul_neg, mul_one, abs_neg, abs_of_pos hσ]
    ring

/-- Pushforward extremal pair witness (`thm:exact`): `id` under `rademacherMeasure.map (σ * ·)`
with `f(x) = |x|` is an extremal pair for `max σ α` when `α ≤ σ`. -/
theorem isExtremalPairSubExp_id_rademacherMeasure_map_mul {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hασ : α ≤ σ) :
    IsExtremalPairSubExp id σ α
      (TauCeti.Probability.rademacherMeasure.map (fun x ↦ σ * x)) abs (max σ α) := by
  have hm : Measurable (fun x : ℝ ↦ σ * x) := measurable_const.mul measurable_id
  have hc_eq : max σ α = σ := max_eq_left hασ
  rw [hc_eq]
  refine ⟨hσ, hα, hσ, inSubExpClass_rademacherMeasure_map_mul σ hα,
    ⟨convexOn_abs_real, not_affine_abs_real, ?_⟩, ?_, ?_⟩
  · simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := σ) 0 1
  · exact (integrable_map_measure continuous_abs.aestronglyMeasurable hm.aemeasurable).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  · simp only [id_eq]
    rw [integral_map hm.aemeasurable continuous_abs.aestronglyMeasurable,
      TauCeti.Probability.integral_rademacherMeasure, integral_abs_laplaceMeasure_zero hσ]
    simp only [smul_eq_mul, mul_neg, mul_one, abs_neg, abs_of_pos hσ]
    ring

/-- Exact characterization of extremal-pair existence at `(max σ α) * L` (`thm:exact`):
an extremal pair exists iff `α ≤ σ`. -/
theorem exists_isExtremalPairSubExp_iff {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    (∃ (X : ℝ → ℝ) (f : ℝ → ℝ) (P : Measure ℝ),
        IsProbabilityMeasure P ∧ IsExtremalPairSubExp X σ α P f (max σ α)) ↔
      α ≤ σ := by
  constructor
  · rintro ⟨X, f, P, hP, hExt⟩
    by_contra! hσα
    exact not_isExtremalPairSubExp_max_of_lt hσ hσα hExt
  · intro hασ
    exact ⟨fun x ↦ σ * x, abs, TauCeti.Probability.rademacherMeasure, inferInstance,
      isExtremalPairSubExp_rademacher_mul hσ hα hασ⟩

end ExactConstantAndStrictness

/-! ### 6. Empirical averages of independent SE members (`eqn:avg`) -/

section EmpiricalAverage

/-- Convex-order Laplace comparison for empirical averages of independent sub-exponential
random variables (`eqn:avg`): if `X 0, ..., X (n - 1)` are independent members of `SE(σ^2, α)`
(`0 < n`), then `(n : ℝ)⁻¹ * ∑ i, X i ≤cx max (σ / √n) (α / n) * L`. -/
theorem isConvexOrderLe_empAvg_laplaceMeasure_of_inSubExpClass {σ α : ℝ} (hσ : 0 < σ)
    (hα : 0 < α) {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i : Fin n, InSubExpClass (X i) (σ ^ 2) α P) :
    IsConvexOrderLe (P.map (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω))
      (TauCeti.Probability.laplaceMeasure 0 (max (σ / Real.sqrt n) (α / n))) := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsum := InSubExpClass.sum_of_iIndepFun h_indep huniv (v := fun _ ↦ σ ^ 2)
    (α := fun _ ↦ α) fun i _ ↦ hX i
  have hv_eq : ∑ _i ∈ (Finset.univ : Finset (Fin n)), σ ^ 2 = (n : ℝ) * σ ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hα_eq : (Finset.univ : Finset (Fin n)).sup' huniv (fun _ ↦ α) = α :=
    Finset.sup'_const huniv α
  rw [hv_eq, hα_eq] at hsum
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale := hsum.const_mul (b := (n : ℝ)⁻¹) (inv_ne_zero hn_pos.ne')
  have hv_scaled : ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * σ ^ 2) = (σ / Real.sqrt n) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hα_scaled : |(n : ℝ)⁻¹| * α = α / n := by
    rw [abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div]
  rw [hv_scaled, hα_scaled] at hscale
  have hσ_div : 0 < σ / Real.sqrt n := div_pos hσ (Real.sqrt_pos.mpr hn_pos)
  have hα_div : 0 < α / n := div_pos hα hn_pos
  exact (isAdmissibleSubExp_max hσ_div hα_div).isConvexOrderLe hscale

end EmpiricalAverage

end Papers.arxiv_2609_02398
