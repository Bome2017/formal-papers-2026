module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.MinorHJB

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Minor-Agent Dynamic-Programming Verification, Value Bounds, and MFNE Characterization

Exact verification identity, value bounds, simplex viability for KFP solutions, and necessity /
sufficiency characterization (`prop:minor_charac`) of minor-agent mean field Nash equilibria for
*Epidemic Control using Stackelberg Mean Field Game with Budget Constraint* (`arXiv:2609.19641`).

## Main declarations

- `minorCostFrom_sub_minorHjbSol_eq`, `minorCostFrom_sub_minorHjbSol_eq_sq`,
  `minorHjbSol_add_sq_gap_le_minorCostFrom`, `minorCostFrom_bestResp_eq_minorHjbSol`:
  exact dynamic-programming verification identity (including the clamping complementarity term),
  strong-convexity value gap, and equality under best-response feedback.
- `minorHjbSol_eq_minorValue`, `minorValue_le_cI_mul_remaining`, `minorHjbSol_mem_Icc`:
  identification of `minorHjbSol` with the value function `minorValue` and uniform `[0, c_I * T]`
  a priori bounds.
- `minorStateFlow_eq_add_intervalIntegral`, `simplex_viability_of_kfp_eq`:
  integral representation and simplex viability for forward KFP solutions.
- `prop_minor_charac_verification`, `prop_minor_charac_interior`, `prop_minor_charac_necessity`:
  sufficiency and necessity characterization of MFNEs via the coupled clamped HJB-KFP system.

## Source correspondence

- `main.tex`:
  - Section `Model Formulation` (`Minor Agent's Game`), Proposition `prop:minor_charac`:
    `minorHjbSol_eq_minorValue`, `prop_minor_charac_verification`,
    `prop_minor_charac_interior`, `prop_minor_charac_necessity`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2609_19641

/-! ## 2. Exact Verification Identity, Value Bounds, and MFNE Characterization -/

section MinorVerification

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private def matrixEntryCLM (i j : HealthState) : Matrix HealthState HealthState ℝ →L[ℝ] ℝ :=
  { toFun := fun M => M i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := continuous_apply_apply i j }

private lemma minorVerification_pointwise_id (qS qI qR uS uI uR aS aUnc αS αI αR
    lS lI lR v beta gamma eta cI Z0 : ℝ)
    (haUnc : aUnc = lS + beta * Z0 * (uS - uI) / 2) :
    (((qS * (-(beta * αS * Z0 + v)) + qI * 0 + qR * eta) * uS +
        qS * (beta * aS * Z0 * (uS - uI) + v * (uS - uR) - (lS - aS) ^ 2)) +
      ((qS * (beta * αS * Z0) + qI * (-gamma) + qR * 0) * uI +
        qI * (gamma * (uI - uR) - cI)) +
      ((qS * v + qI * gamma + qR * (-eta)) * uR +
        qR * (eta * (uR - uS)))) +
      (qS * (lS - αS) ^ 2 + qI * ((lI - αI) ^ 2 + cI) + qR * (lR - αR) ^ 2) =
      qS * ((αS - aS) ^ 2 + 2 * (aS - aUnc) * (αS - aS)) +
        qI * (αI - lI) ^ 2 + qR * (αR - lR) ^ 2 := by
  subst haUnc; ring

private lemma sq_sub_le_one_of_mem {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    (x - y) ^ 2 ≤ 1 := by
  have habs : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  nlinarith [sq_abs (x - y), abs_nonneg (x - y)]

private lemma integrableOn_minorCostFrom_integrand {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ} {t : ℝ}
    (hθ : IsAdmissiblePolicy prm θ) (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hα : IsAdmissibleMinorControl prm.T α) (ht : t ∈ Icc 0 prm.T) (e : HealthState) :
    IntegrableOn (fun τ => ∑ e' : HealthState,
      Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e e' *
        minorRunningCost θ prm.cI τ e' (α τ e')) (Icc t prm.T) := by
  let Q := clampedMinorGenerator prm θ Z α
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α
    (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    (((measurable_minorControl_iff α).mp hα.1 HealthState.S).indicator measurableSet_Icc)
  refine integrable_finsetSum _ fun e' _ => ?_
  have hq_cont := (matrixEntryCLM e e').continuous.comp_continuousOn
    (Matrix.continuousOn_markovEvolution ha ht.1 ht.2)
  have hm_cost : Measurable (fun τ => minorRunningCost θ prm.cI τ e' (α τ e')) := by
    have hα_m := (measurable_minorControl_iff α).mp hα.1 e'
    cases e' <;> simp only [minorRunningCost_apply]
    · exact (hθ.1.sub hα_m).pow_const 2
    · exact ((hθ.2.1.sub hα_m).pow_const 2).add measurable_const
    · exact (hθ.2.2.1.sub hα_m).pow_const 2
  refine (integrableOn_const (C := 1 + prm.cI) (hs := measure_Icc_lt_top.ne)).mono'
    ((hq_cont.aestronglyMeasurable measurableSet_Icc).mul hm_cost.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have hτ0 : τ ∈ Icc 0 prm.T := ⟨ht.1.trans hτ.1, hτ.2⟩
  have hst := Matrix.isStochasticMatrix_markovEvolution ha ht.1 hτ.1
  have hq_le : Matrix.markovEvolution Q t τ e e' ≤ 1 := hst.row_sum e ▸
    Finset.single_le_sum (fun j _ => hst.nonneg e j) (Finset.mem_univ e')
  have hc_le : minorRunningCost θ prm.cI τ e' (α τ e') ≤ 1 + prm.cI := by
    have hαb := hα.2 τ hτ0 e'; have hθb := hθ.2.2.2.2 τ hτ0
    cases e' <;> simp only [minorRunningCost_apply]
    · linarith [sq_sub_le_one_of_mem hθb.1 hαb, prm.hcI]
    · linarith [sq_sub_le_one_of_mem hθb.2.1 hαb]
    · linarith [sq_sub_le_one_of_mem hθb.2.2.1 hαb, prm.hcI]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hst.nonneg e e'),
    abs_of_nonneg (minorRunningCost_nonneg θ prm.hcI.le τ e' (α τ e'))]
  exact (mul_le_mul hq_le hc_le (minorRunningCost_nonneg θ prm.hcI.le τ e' (α τ e'))
    zero_le_one).trans_eq (one_mul _)

private lemma minorVerification_gap_id_and_integrable {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ} {t : ℝ}
    (hθ : IsAdmissiblePolicy prm θ) (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1) (hα : IsAdmissibleMinorControl prm.T α)
    (ht : t ∈ Icc 0 prm.T) (e : HealthState) :
    let fullGap := fun τ =>
      Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .S *
        ((α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ) ^ 2 +
          2 * (minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ -
            minorAlphaHatS prm.beta (θ.lS τ) 1 (Z τ)
              (minorHjbSol prm θ Z τ .S) (minorHjbSol prm θ Z τ .I)) *
            (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ)) +
        Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .I *
          (α τ .I - θ.lI τ) ^ 2 +
        Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .R *
          (α τ .R - θ.lR τ) ^ 2
    minorCostFrom prm θ Z α t e - minorHjbSol prm θ Z t e = ∫ τ in t..prm.T, fullGap τ ∧
      IntervalIntegrable fullGap volume t prm.T := by
  intro fullGap
  let Q := clampedMinorGenerator prm θ Z α
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α
    (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    (((measurable_minorControl_iff α).mp hα.1 HealthState.S).indicator measurableSet_Icc)
  have hlS_ind : Measurable ((Icc 0 prm.T).indicator θ.lS) := hθ.1.indicator measurableSet_Icc
  have hv_ind : Measurable ((Icc 0 prm.T).indicator θ.v) :=
    hθ.2.2.2.1.indicator measurableSet_Icc
  let u := minorHjbSol prm θ Z
  let q : ℝ → HealthState → ℝ := fun τ e' => Matrix.markovEvolution Q t τ e e'
  let Φ : ℝ → ℝ := fun τ => ∑ e' : HealthState, q τ e' * u τ e'
  have hterm_ac (e' : HealthState) :
      AbsolutelyContinuousOnInterval (fun τ => q τ e' * u τ e') t prm.T :=
    ((matrixEntryCLM e e').lipschitzWith.comp_absolutelyContinuousOnInterval
      (Matrix.absolutelyContinuousOnInterval_markovEvolution ha ht.1 ht.2)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) e').lipschitzWith.comp_absolutelyContinuousOnInterval
        ((absolutelyContinuousOnInterval_minorHjbSol hlS_ind hv_ind hZm).mono
          (by rw [uIcc_of_le ht.2, uIcc_of_le prm.hT.le]; exact Icc_subset_Icc_left ht.1)))
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ t prm.T := by
    rw [show Φ = fun τ => q τ .S * u τ .S + q τ .I * u τ .I + q τ .R * u τ .R by
      ext τ; simp only [Φ, sum_healthState]]
    exact ((hterm_ac .S).add (hterm_ac .I)).add (hterm_ac .R)
  have hΦ_t : Φ t = u t e := by
    simp only [Φ, q, Matrix.markovEvolution_self, sum_healthState, Matrix.one_apply]
    cases e <;> simp
  have hΦ_T : Φ prm.T = 0 := by
    simp only [Φ, u, minorHjbSol_terminal, PiLp.zero_apply, mul_zero, Finset.sum_const_zero]
  have hftc : -u t e = ∫ τ in t..prm.T, deriv Φ τ := by
    rw [hΦ_ac.integral_deriv_eq_sub, hΦ_T, hΦ_t, zero_sub]
  have hcost_int : IntervalIntegrable (fun τ => ∑ e' : HealthState,
      q τ e' * minorRunningCost θ prm.cI τ e' (α τ e')) volume t prm.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (integrableOn_minorCostFrom_integrand hθ hZm hα ht e)
  have hΦ'_int := AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hΦ_ac
  have hcongr : ∀ᵐ τ, τ ∈ uIoc t prm.T →
      (∑ e' : HealthState, q τ e' * minorRunningCost θ prm.cI τ e' (α τ e')) + deriv Φ τ =
        fullGap τ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (Matrix.ae_hasDerivAt_markovEvolution ha ht.1 ht.2),
      (ae_restrict_iff' measurableSet_Icc).mp (ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_left ht.1) (ae_hasDerivAt_minorHjbSol hlS_ind hv_ind hZm))] with
      τ hdQ hdu hτ
    have hτt : τ ∈ Icc t prm.T := Ioc_subset_Icc_self (uIoc_of_le ht.2 ▸ hτ)
    have hτ0 : τ ∈ Icc 0 prm.T := ⟨ht.1.trans hτt.1, hτt.2⟩
    have hdΦ : HasDerivAt Φ (∑ e' : HealthState,
        ((Matrix.markovEvolution Q t τ * Q τ) e e' * u τ e' +
          q τ e' * minorHjbRhs prm θ Z τ (u τ) e')) τ :=
      HasDerivAt.fun_sum fun e' _ =>
        ((matrixEntryCLM e e').hasFDerivAt.comp_hasDerivAt τ (hdQ hτt)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) e').hasFDerivAt.comp_hasDerivAt τ (hdu hτt))
    rw [add_comm, hdΦ.deriv]
    have hθb := hθ.2.2.2.2 τ hτ0
    have hQτ : Q τ = minorRateMatrix prm.beta prm.gamma prm.eta θ.v Z α τ :=
      clampedMinorGenerator_eq_minorRateMatrix hτ0 hθb.2.2.2 (hZb τ hτ0) (hα.2 τ hτ0 .S)
    simp only [sum_healthState, Matrix.mul_apply, hQτ, minorRateMatrix_apply,
      minorRunningCost_apply, minorHjbRhs_apply_S, minorHjbRhs_apply_I, minorHjbRhs_apply_R,
      clamp01_eq_self hθb.1, clamp01_eq_self (hZb τ hτ0), clampBox_eq_self prm.hV.le hθb.2.2.2]
    exact minorVerification_pointwise_id (q τ .S) (q τ .I) (q τ .R) (u τ .S) (u τ .I) (u τ .R)
      (minorBestRespS prm θ Z (u τ) τ)
      (minorAlphaHatS prm.beta (θ.lS τ) 1 (Z τ) (u τ .S) (u τ .I))
      (α τ .S) (α τ .I) (α τ .R) (θ.lS τ) (θ.lI τ) (θ.lR τ) (θ.v τ)
      prm.beta prm.gamma prm.eta prm.cI (Z τ) (by simp only [minorAlphaHatS_def, one_mul])
  refine ⟨?_, ?_⟩
  · rw [minorCostFrom_def, sub_eq_add_neg, hftc, ← intervalIntegral.integral_add hcost_int hΦ'_int]
    exact intervalIntegral.integral_congr_ae hcongr
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mp
      (hcost_int.add hΦ'_int)).congr_fun_ae
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (hcongr.mono fun τ hτ hmem => hτ (uIoc_of_le ht.2 ▸ hmem)))

/-- Exact dynamic-programming value-gap identity comparing `minorCostFrom prm θ Z α t e` with
the global backward HJB solution `minorHjbSol prm θ Z t e` (including the exact clamping
complementarity term `2 * (aS - aUnc) * (α_S - aS)`). -/
theorem minorCostFrom_sub_minorHjbSol_eq {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ} {t : ℝ}
    (hθ : IsAdmissiblePolicy prm θ) (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1) (hα : IsAdmissibleMinorControl prm.T α)
    (ht : t ∈ Icc 0 prm.T) (e : HealthState) :
    minorCostFrom prm θ Z α t e - minorHjbSol prm θ Z t e =
      ∫ τ in t..prm.T,
        Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .S *
          ((α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ) ^ 2 +
            2 * (minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ -
              minorAlphaHatS prm.beta (θ.lS τ) 1 (Z τ)
                (minorHjbSol prm θ Z τ .S) (minorHjbSol prm θ Z τ .I)) *
              (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ)) +
          Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .I *
            (α τ .I - θ.lI τ) ^ 2 +
          Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .R *
            (α τ .R - θ.lR τ) ^ 2 :=
  (minorVerification_gap_id_and_integrable hθ hZm hZb hα ht e).1

private lemma intervalIntegrable_minorGap {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    {α : ℝ → HealthState → ℝ} {t : ℝ} (hθ : IsAdmissiblePolicy prm θ)
    (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hα : IsAdmissibleMinorControl prm.T α) (ht : t ∈ Icc 0 prm.T) (e : HealthState) :
    IntervalIntegrable (fun τ =>
      Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .S *
        (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ) ^ 2 +
      Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .I *
        (α τ .I - θ.lI τ) ^ 2 +
      Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .R *
        (α τ .R - θ.lR τ) ^ 2) volume t prm.T := by
  let Q := clampedMinorGenerator prm θ Z α
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α
    (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    (((measurable_minorControl_iff α).mp hα.1 HealthState.S).indicator measurableSet_Icc)
  have hm_α (e' : HealthState) := (measurable_minorControl_iff α).mp hα.1 e'
  have hm_aS : AEStronglyMeasurable
      (fun τ => minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ)
      (volume.restrict (Icc t prm.T)) := by
    have huS := indicator_measurable_of_continuousOn (continuousOn_minorHjbSol_coord prm θ Z .S)
    have huI := indicator_measurable_of_continuousOn (continuousOn_minorHjbSol_coord prm θ Z .I)
    have hmS : Measurable (fun τ => clamp01 (minorAlphaHatS prm.beta (clamp01 (θ.lS τ)) 1
        (clamp01 ((Icc 0 prm.T).indicator Z τ))
        ((Icc 0 prm.T).indicator (fun s => minorHjbSol prm θ Z s .S) τ)
        ((Icc 0 prm.T).indicator (fun s => minorHjbSol prm θ Z s .I) τ))) := by
      simp only [minorAlphaHatS_def]
      exact measurable_clamp01.comp ((measurable_clamp01.comp hθ.1).add
        ((((measurable_const.mul (measurable_const.mul (measurable_clamp01.comp hZm))).mul
          (huS.sub huI)).div_const 2)))
    refine hmS.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hτ0 : τ ∈ Icc 0 prm.T := ⟨ht.1.trans hτ.1, hτ.2⟩
    simp only [minorBestRespS_apply, Set.indicator_of_mem hτ0]
  have hterm (f : ℝ → ℝ) (hf_m : AEStronglyMeasurable f (volume.restrict (Icc t prm.T)))
      (hf_b : ∀ τ ∈ Icc t prm.T, |f τ| ≤ 1) (e' : HealthState) :
      IntervalIntegrable (fun τ => Matrix.markovEvolution Q t τ e e' * f τ) volume t prm.T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.2]
    refine (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).mono'
      ((((matrixEntryCLM e e').continuous.comp_continuousOn
        (Matrix.continuousOn_markovEvolution ha ht.1 ht.2)).aestronglyMeasurable
          measurableSet_Icc).mul hf_m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hst := Matrix.isStochasticMatrix_markovEvolution ha ht.1 hτ.1
    have hq_le : Matrix.markovEvolution Q t τ e e' ≤ 1 := hst.row_sum e ▸
      Finset.single_le_sum (fun j _ => hst.nonneg e j) (Finset.mem_univ e')
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hst.nonneg e e')]
    exact (mul_le_mul hq_le (hf_b τ hτ) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hS_i := hterm (fun τ => (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ) ^ 2)
    ((((hm_α .S).aestronglyMeasurable).sub hm_aS).pow 2)
    (fun τ hτ => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_sub_le_one_of_mem (hα.2 τ ⟨ht.1.trans hτ.1, hτ.2⟩ .S)
        (minorBestRespS_mem_Icc _ _ _ _ _)) .S
  have hI_i := hterm (fun τ => (α τ .I - θ.lI τ) ^ 2)
    (((hm_α .I).sub hθ.2.1).pow_const 2).aestronglyMeasurable
    (fun τ hτ => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_sub_le_one_of_mem (hα.2 τ ⟨ht.1.trans hτ.1, hτ.2⟩ .I)
        (hθ.2.2.2.2 τ ⟨ht.1.trans hτ.1, hτ.2⟩).2.1) .I
  have hR_i := hterm (fun τ => (α τ .R - θ.lR τ) ^ 2)
    (((hm_α .R).sub hθ.2.2.1).pow_const 2).aestronglyMeasurable
    (fun τ hτ => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_sub_le_one_of_mem (hα.2 τ ⟨ht.1.trans hτ.1, hτ.2⟩ .R)
        (hθ.2.2.2.2 τ ⟨ht.1.trans hτ.1, hτ.2⟩).2.2.1) .R
  exact (hS_i.add hI_i).add hR_i

/-- Strong-convexity lower bound on the control suboptimality gap in `minorCostFrom`. -/
theorem minorHjbSol_add_sq_gap_le_minorCostFrom {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ} {t : ℝ}
    (hθ : IsAdmissiblePolicy prm θ) (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1) (hα : IsAdmissibleMinorControl prm.T α)
    (ht : t ∈ Icc 0 prm.T) (e : HealthState) :
    minorHjbSol prm θ Z t e +
      ∫ τ in t..prm.T,
        (Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .S *
          (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ) ^ 2 +
          Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .I *
            (α τ .I - θ.lI τ) ^ 2 +
          Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .R *
            (α τ .R - θ.lR τ) ^ 2) ≤
      minorCostFrom prm θ Z α t e := by
  obtain ⟨hid, hfull_int⟩ := minorVerification_gap_id_and_integrable hθ hZm hZb hα ht e
  let Q := clampedMinorGenerator prm θ Z α
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α
    (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    (((measurable_minorControl_iff α).mp hα.1 HealthState.S).indicator measurableSet_Icc)
  have hgap_int := intervalIntegrable_minorGap hθ hZm hα ht e
  have hcomp_int : IntervalIntegrable (fun τ =>
      Matrix.markovEvolution Q t τ e .S *
        (2 * (minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ -
          minorAlphaHatS prm.beta (θ.lS τ) 1 (Z τ)
            (minorHjbSol prm θ Z τ .S) (minorHjbSol prm θ Z τ .I)) *
          (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ))) volume t prm.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mp
      (hfull_int.sub hgap_int)).congr_fun (fun τ _ => by dsimp only [Q]; ring) measurableSet_Ioc
  have hint_pos : 0 ≤ ∫ τ in t..prm.T,
      Matrix.markovEvolution Q t τ e .S *
        (2 * (minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ -
          minorAlphaHatS prm.beta (θ.lS τ) 1 (Z τ)
            (minorHjbSol prm θ Z τ .S) (minorHjbSol prm θ Z τ .I)) *
          (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ)) := by
    refine intervalIntegral.integral_nonneg ht.2 fun τ hτ => ?_
    have hτ0 : τ ∈ Icc 0 prm.T := ⟨ht.1.trans hτ.1, hτ.2⟩
    rw [minorBestRespS_eq_of_mem (hθ.2.2.2.2 τ hτ0).1 (hZb τ hτ0)]
    exact mul_nonneg ((Matrix.isStochasticMatrix_markovEvolution ha ht.1 hτ.1).nonneg e .S)
      (minorHjb_clamping_gap_nonneg _ (hα.2 τ hτ0 .S))
  have hgap_nn : 0 ≤ ∫ τ in t..prm.T,
      (Matrix.markovEvolution Q t τ e .S *
        (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ) ^ 2 +
        Matrix.markovEvolution Q t τ e .I * (α τ .I - θ.lI τ) ^ 2 +
        Matrix.markovEvolution Q t τ e .R * (α τ .R - θ.lR τ) ^ 2) := by
    refine intervalIntegral.integral_nonneg ht.2 fun τ hτ => ?_
    have hst := Matrix.isStochasticMatrix_markovEvolution ha ht.1 hτ.1
    exact add_nonneg (add_nonneg (mul_nonneg (hst.nonneg e .S) (sq_nonneg _))
      (mul_nonneg (hst.nonneg e .I) (sq_nonneg _))) (mul_nonneg (hst.nonneg e .R) (sq_nonneg _))
  have hsum := (intervalIntegral.integral_add hgap_int hcomp_int).symm.trans
    ((intervalIntegral.integral_congr fun τ _ => by dsimp only [Q]; ring).trans hid.symm)
  linarith [hint_pos, hgap_nn, hsum]

theorem minorCostFrom_sub_minorHjbSol_eq_sq {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ} {t : ℝ}
    (hθ : IsAdmissiblePolicy prm θ) (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1) (hα : IsAdmissibleMinorControl prm.T α)
    (ht : t ∈ Icc 0 prm.T)
    (hInt : ∀ τ ∈ Icc t prm.T, minorAlphaHatS prm.beta (θ.lS τ) 1 (Z τ)
      (minorHjbSol prm θ Z τ .S) (minorHjbSol prm θ Z τ .I) ∈ Icc 0 1)
    (e : HealthState) :
    minorCostFrom prm θ Z α t e - minorHjbSol prm θ Z t e =
      ∫ τ in t..prm.T,
        Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .S *
          (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ) ^ 2 +
          Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .I *
            (α τ .I - θ.lI τ) ^ 2 +
          Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .R *
            (α τ .R - θ.lR τ) ^ 2 := by
  rw [minorCostFrom_sub_minorHjbSol_eq hθ hZm hZb hα ht e]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  have hτt : τ ∈ Icc t prm.T := uIcc_of_le ht.2 ▸ hτ
  have hτ0 : τ ∈ Icc 0 prm.T := ⟨ht.1.trans hτt.1, hτt.2⟩
  rw [minorBestRespS_eq_of_mem (hθ.2.2.2.2 τ hτ0).1 (hZb τ hτ0), clamp01_eq_self (hInt τ hτt),
    sub_self, mul_zero, zero_mul, add_zero]

theorem minorCostFrom_bestResp_eq_minorHjbSol {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ} {t : ℝ}
    (hθ : IsAdmissiblePolicy prm θ) (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1) (hα : IsAdmissibleMinorControl prm.T α)
    (ht : t ∈ Icc 0 prm.T)
    (hEq : EqOn α (minorBestRespControl prm θ Z (minorHjbSol prm θ Z)) (Icc 0 prm.T))
    (e : HealthState) :
    minorCostFrom prm θ Z α t e = minorHjbSol prm θ Z t e := by
  have hid := minorCostFrom_sub_minorHjbSol_eq hθ hZm hZb hα ht e
  have hzero : ∫ τ in t..prm.T,
      Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .S *
        ((α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ) ^ 2 +
          2 * (minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ -
            minorAlphaHatS prm.beta (θ.lS τ) 1 (Z τ)
              (minorHjbSol prm θ Z τ .S) (minorHjbSol prm θ Z τ .I)) *
            (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ)) +
        Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .I *
          (α τ .I - θ.lI τ) ^ 2 +
        Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .R *
          (α τ .R - θ.lR τ) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun τ hτ => ?_,
      intervalIntegral.integral_zero]
    have hτt : τ ∈ Icc t prm.T := uIcc_of_le ht.2 ▸ hτ
    have hτ0 : τ ∈ Icc 0 prm.T := ⟨ht.1.trans hτt.1, hτt.2⟩
    have hS : α τ .S = minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ := by
      simpa only [minorBestRespControl_apply_S] using congrFun (hEq hτ0) HealthState.S
    have hI : α τ .I = θ.lI τ := by
      have h := congrFun (hEq hτ0) HealthState.I
      rwa [minorBestRespControl_apply_I_eq hθ Z _ hτ0] at h
    have hR : α τ .R = θ.lR τ := by
      have h := congrFun (hEq hτ0) HealthState.R
      rwa [minorBestRespControl_apply_R_eq hθ Z _ hτ0] at h
    rw [hS, hI, hR]; ring
  linarith

theorem minorHjbSol_eq_minorValue {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    (hθ : IsAdmissiblePolicy prm θ) (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 prm.T)
    (e : HealthState) : minorHjbSol prm θ Z t e = minorValue prm θ Z t e := by
  let αStar := (Icc 0 prm.T).indicator (minorBestRespControl prm θ Z (minorHjbSol prm θ Z))
  have hαStar := isAdmissibleMinorControl_indicator_minorBestRespControl hθ hZm
    (continuousOn_minorHjbSol prm θ Z)
  have hEq : EqOn αStar (minorBestRespControl prm θ Z (minorHjbSol prm θ Z)) (Icc 0 prm.T) :=
    fun _ hs => Set.indicator_of_mem hs _
  have hv_ind : Measurable ((Icc 0 prm.T).indicator θ.v) :=
    hθ.2.2.2.1.indicator measurableSet_Icc
  have hub : minorValue prm θ Z t e ≤ minorHjbSol prm θ Z t e := by
    rw [← minorCostFrom_bestResp_eq_minorHjbSol hθ hZm hZb hαStar ht hEq e, minorValue_def]
    exact csInf_le (bddBelow_minorCostFrom hv_ind hZm ht e) ⟨⟨αStar, hαStar⟩, mem_univ _, rfl⟩
  have hlb : minorHjbSol prm θ Z t e ≤ minorValue prm θ Z t e := by
    rw [minorValue_def]
    refine le_csInf ⟨minorCostFrom prm θ Z αStar t e, ⟨αStar, hαStar⟩, mem_univ _, rfl⟩ ?_
    rintro y ⟨⟨α, hα⟩, -, rfl⟩
    have hgap := minorHjbSol_add_sq_gap_le_minorCostFrom hθ hZm hZb hα ht e
    have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α
      hv_ind hZm (((measurable_minorControl_iff α).mp hα.1 HealthState.S).indicator
        measurableSet_Icc)
    have hint_nn : 0 ≤ ∫ τ in t..prm.T,
        (Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .S *
          (α τ .S - minorBestRespS prm θ Z (minorHjbSol prm θ Z τ) τ) ^ 2 +
          Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .I *
            (α τ .I - θ.lI τ) ^ 2 +
          Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e .R *
            (α τ .R - θ.lR τ) ^ 2) := by
      refine intervalIntegral.integral_nonneg ht.2 fun τ hτ => ?_
      have hst := Matrix.isStochasticMatrix_markovEvolution ha ht.1 hτ.1
      exact add_nonneg (add_nonneg (mul_nonneg (hst.nonneg e .S) (sq_nonneg _))
        (mul_nonneg (hst.nonneg e .I) (sq_nonneg _))) (mul_nonneg (hst.nonneg e .R) (sq_nonneg _))
    linarith
  exact le_antisymm hlb hub

theorem minorValue_le_cI_mul_remaining {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} (hθ : IsAdmissiblePolicy prm θ) (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) (e : HealthState) :
    minorValue prm θ Z t e ≤ prm.cI * (prm.T - t) := by
  let α0 : ℝ → HealthState → ℝ := fun τ e' => match e' with
    | .S => θ.lS τ | .I => θ.lI τ | .R => θ.lR τ
  have hα0 : IsAdmissibleMinorControl prm.T α0 := by
    refine ⟨(measurable_minorControl_iff α0).mpr fun e' => ?_, fun s hs e' => ?_⟩
    · cases e' <;> simp only [α0]; exacts [hθ.1, hθ.2.1, hθ.2.2.1]
    · have hb := hθ.2.2.2.2 s hs
      cases e' <;> simp only [α0]; exacts [hb.1, hb.2.1, hb.2.2.1]
  have hv_ind : Measurable ((Icc 0 prm.T).indicator θ.v) :=
    hθ.2.2.2.1.indicator measurableSet_Icc
  have hval : minorValue prm θ Z t e ≤ minorCostFrom prm θ Z α0 t e := by
    rw [minorValue_def]
    exact csInf_le (bddBelow_minorCostFrom hv_ind hZm ht e) ⟨⟨α0, hα0⟩, mem_univ _, rfl⟩
  let Q := clampedMinorGenerator prm θ Z α0
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α0
    hv_ind hZm (((measurable_minorControl_iff α0).mp hα0.1 HealthState.S).indicator
      measurableSet_Icc)
  have hint_le : minorCostFrom prm θ Z α0 t e ≤ ∫ τ in t..prm.T, prm.cI := by
    rw [minorCostFrom_def]
    refine intervalIntegral.integral_mono_on ht.2
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (integrableOn_minorCostFrom_integrand hθ hZm hα0 ht e))
      intervalIntegrable_const fun τ hτ => ?_
    have hst := Matrix.isStochasticMatrix_markovEvolution ha ht.1 hτ.1
    have hc_le (e' : HealthState) : minorRunningCost θ prm.cI τ e' (α0 τ e') ≤ prm.cI := by
      cases e' <;> simp [minorRunningCost_apply, α0, prm.hcI.le]
    calc ∑ e' : HealthState, Matrix.markovEvolution Q t τ e e' *
          minorRunningCost θ prm.cI τ e' (α0 τ e')
      _ ≤ ∑ e' : HealthState, Matrix.markovEvolution Q t τ e e' * prm.cI :=
          Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (hc_le e') (hst.nonneg e e')
      _ = prm.cI := by rw [← Finset.sum_mul, hst.row_sum e, one_mul]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint_le
  exact hval.trans hint_le

theorem minorHjbSol_mem_Icc {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    (hθ : IsAdmissiblePolicy prm θ) (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 prm.T)
    (e : HealthState) : minorHjbSol prm θ Z t e ∈ Icc 0 (prm.cI * prm.T) := by
  rw [minorHjbSol_eq_minorValue hθ hZm hZb ht e]
  exact ⟨minorValue_nonneg (hθ.2.2.2.1.indicator measurableSet_Icc) hZm ht e,
    (minorValue_le_cI_mul_remaining hθ hZm ht e).trans
      (mul_le_mul_of_nonneg_left (sub_le_self prm.T ht.1) prm.hcI.le)⟩

theorem norm_minorKfpRhs_le {beta gamma eta V MZ v Z aS : ℝ}
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (heta : 0 ≤ eta)
    (hv : |v| ≤ V) (hZ : |Z| ≤ MZ) (haS : |aS| ≤ 1) (p : StateDist) :
    ‖minorKfpRhs beta gamma eta v Z aS p‖ ≤ 2 * (beta * MZ + V + gamma + eta) * ‖p‖ := by
  have hS := abs_coord_le_norm p .S
  have hI := abs_coord_le_norm p .I
  have hR := abs_coord_le_norm p .R
  have hMZ : 0 ≤ MZ := (abs_nonneg Z).trans hZ
  have hV : 0 ≤ V := (abs_nonneg v).trans hv
  have hbZ : |beta * aS * Z| ≤ beta * MZ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hbeta]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left haS hbeta) hZ (abs_nonneg _)
      (mul_nonneg hbeta zero_le_one)).trans_eq (by ring)
  have h1 : |minorKfpRhs beta gamma eta v Z aS p .S| ≤ (beta * MZ + V + eta) * ‖p‖ := by
    simp only [minorKfpRhs_apply_S]
    calc |-beta * aS * Z * p .S - v * p .S + eta * p .R|
      _ ≤ |-beta * aS * Z * p .S| + |v * p .S| + |eta * p .R| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = |beta * aS * Z| * |p .S| + |v| * |p .S| + eta * |p .R| := by
          rw [show -beta * aS * Z * p .S = -(beta * aS * Z * p .S) by ring, abs_neg,
            abs_mul (beta * aS * Z), abs_mul v, abs_mul eta, abs_of_nonneg heta]
      _ ≤ beta * MZ * ‖p‖ + V * ‖p‖ + eta * ‖p‖ := by gcongr
      _ = (beta * MZ + V + eta) * ‖p‖ := by ring
  have h2 : |minorKfpRhs beta gamma eta v Z aS p .I| ≤ (beta * MZ + gamma) * ‖p‖ := by
    simp only [minorKfpRhs_apply_I]
    calc |beta * aS * Z * p .S - gamma * p .I|
      _ ≤ |beta * aS * Z| * |p .S| + gamma * |p .I| :=
          (abs_sub _ _).trans_eq (by
            rw [abs_mul (beta * aS * Z), abs_mul gamma, abs_of_nonneg hgamma])
      _ ≤ beta * MZ * ‖p‖ + gamma * ‖p‖ := by gcongr
      _ = (beta * MZ + gamma) * ‖p‖ := by ring
  have h3 : |minorKfpRhs beta gamma eta v Z aS p .R| ≤ (gamma + V + eta) * ‖p‖ := by
    simp only [minorKfpRhs_apply_R]
    calc |gamma * p .I + v * p .S - eta * p .R|
      _ ≤ gamma * |p .I| + |v| * |p .S| + eta * |p .R| :=
          ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq (by
            rw [abs_mul gamma, abs_of_nonneg hgamma, abs_mul v, abs_mul eta, abs_of_nonneg heta])
      _ ≤ gamma * ‖p‖ + V * ‖p‖ + eta * ‖p‖ := by gcongr
      _ = (gamma + V + eta) * ‖p‖ := by ring
  exact (norm_stateDist_le_sum_abs _).trans (by linarith [h1, h2, h3])

theorem aesm_minorKfpRhs {prm : ModelParams} {θ : PrincipalPolicy}
    {Z aS : ℝ → ℝ} {p : ℝ → StateDist} (hθ : IsAdmissiblePolicy prm θ)
    (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (haSm : Measurable ((Icc 0 prm.T).indicator aS))
    (hpS : Measurable ((Icc 0 prm.T).indicator (fun s => p s .S)))
    (hpI : Measurable ((Icc 0 prm.T).indicator (fun s => p s .I)))
    (hpR : Measurable ((Icc 0 prm.T).indicator (fun s => p s .R))) :
    AEStronglyMeasurable
      (fun s => minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s) (aS s) (p s))
      (volume.restrict (Icc 0 prm.T)) := by
  have hv : Measurable ((Icc 0 prm.T).indicator θ.v) := hθ.2.2.2.1.indicator measurableSet_Icc
  have hpi : Measurable (fun s (e : HealthState) => minorKfpRhs prm.beta prm.gamma prm.eta
      ((Icc 0 prm.T).indicator θ.v s) ((Icc 0 prm.T).indicator Z s)
      ((Icc 0 prm.T).indicator aS s) (WithLp.toLp 2 fun e' => match e' with
        | .S => (Icc 0 prm.T).indicator (fun r => p r .S) s
        | .I => (Icc 0 prm.T).indicator (fun r => p r .I) s
        | .R => (Icc 0 prm.T).indicator (fun r => p r .R) s) e) := by
    refine measurable_pi_iff.mpr fun e => ?_
    cases e
    · simp only [minorKfpRhs_apply_S]
      exact ((((measurable_const : Measurable fun _ : ℝ => -prm.beta).mul haSm).mul hZm).mul
        hpS |>.sub (hv.mul hpS)).add (measurable_const.mul hpR)
    · simp only [minorKfpRhs_apply_I]
      exact (((measurable_const.mul haSm).mul hZm).mul hpS).sub (measurable_const.mul hpI)
    · simp only [minorKfpRhs_apply_R]
      exact ((measurable_const.mul hpI).add (hv.mul hpS)).sub (measurable_const.mul hpR)
  refine ((PiLp.continuous_toLp 2 (fun _ : HealthState => ℝ)).comp_aestronglyMeasurable
    hpi.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  ext e; cases e <;> simp [minorKfpRhs_apply_S, minorKfpRhs_apply_I, minorKfpRhs_apply_R,
    Set.indicator_of_mem hs]

theorem minorKfpRhs_integrableOn_of_continuousOn {prm : ModelParams} {θ : PrincipalPolicy}
    {Z aS : ℝ → ℝ} {p : ℝ → StateDist} {MZ : ℝ} (hθ : IsAdmissiblePolicy prm θ)
    (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (haSm : Measurable ((Icc 0 prm.T).indicator aS))
    (hZb : ∀ s ∈ Icc 0 prm.T, |Z s| ≤ MZ) (haSb : ∀ s ∈ Icc 0 prm.T, |aS s| ≤ 1)
    (hp_cont : ContinuousOn p (Icc 0 prm.T)) :
    IntegrableOn (fun s => minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s) (aS s) (p s))
      (Icc 0 prm.T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  have h_ae := aesm_minorKfpRhs hθ hZm haSm
    (indicator_measurable_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.S).continuous.comp_continuousOn hp_cont))
    (indicator_measurable_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).continuous.comp_continuousOn hp_cont))
    (indicator_measurable_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.R).continuous.comp_continuousOn hp_cont))
  let C := 2 * (prm.beta * max MZ 0 + prm.V + prm.gamma + prm.eta) * max M 0
  refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' h_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hvb := (hθ.2.2.2.2 s hs).2.2.2
  have hM0 : 0 ≤ prm.beta * max MZ 0 + prm.V + prm.gamma + prm.eta :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg prm.hbeta.le (le_max_right MZ 0))
      prm.hV.le) prm.hgamma.le) prm.heta
  exact (norm_minorKfpRhs_le prm.hbeta.le prm.hgamma.le prm.heta
    (abs_le.mpr ⟨by linarith [hvb.1, prm.hV], hvb.2⟩) ((hZb s hs).trans (le_max_left MZ 0))
    (haSb s hs) (p s)).trans (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
      (mul_nonneg zero_le_two hM0))

theorem isCaratheodoryLipschitzOn_minorKfpRhs {prm : ModelParams} {θ : PrincipalPolicy}
    {Z aS : ℝ → ℝ} (hθ : IsAdmissiblePolicy prm θ)
    (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1)
    (haSm : Measurable ((Icc 0 prm.T).indicator aS))
    (haSb : ∀ s ∈ Icc 0 prm.T, aS s ∈ Icc 0 1) :
    ODE.IsCaratheodoryLipschitzOn
      (fun s q => minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s) (aS s) q)
      0 prm.T (fun _ => minorOdeLip prm) := by
  refine ⟨prm.hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ => minorOdeLip_nonneg prm, fun q => ?_, ?_, ?_⟩
  · exact aesm_minorKfpRhs hθ hZm haSm (measurable_const.indicator measurableSet_Icc)
      (measurable_const.indicator measurableSet_Icc) (measurable_const.indicator measurableSet_Icc)
  · have h0 : (fun s => minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s) (aS s)
        (0 : StateDist)) = 0 := by
      ext s e; cases e <;> simp [minorKfpRhs_apply_S, minorKfpRhs_apply_I, minorKfpRhs_apply_R]
    rw [h0]; exact integrableOn_zero
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs q₁ q₂
    have hvb := (hθ.2.2.2.2 s hs).2.2.2
    rw [show minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s) (aS s) q₁ -
        minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s) (aS s) q₂ =
        minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s) (aS s) (q₁ - q₂) by
      ext e; cases e <;> simp [minorKfpRhs_apply_S, minorKfpRhs_apply_I,
        minorKfpRhs_apply_R] <;> ring]
    exact (norm_minorKfpRhs_le prm.hbeta.le prm.hgamma.le prm.heta
      (abs_le.mpr ⟨by linarith [hvb.1, prm.hV], hvb.2⟩)
      (abs_le.mpr ⟨by linarith [(hZb s hs).1], (hZb s hs).2⟩)
      (abs_le.mpr ⟨by linarith [(haSb s hs).1], (haSb s hs).2⟩) (q₁ - q₂)).trans_eq
      (by rw [minorOdeLip_def]; ring)

theorem minorStateFlow_eq_add_intervalIntegral {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ} (hθ : IsAdmissiblePolicy prm θ)
    (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1) (hα : IsAdmissibleMinorControl prm.T α)
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    minorStateFlow prm θ Z α t = prm.pi0 + ∫ s in (0 : ℝ)..t,
      minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s) (α s .S)
        (minorStateFlow prm θ Z α s) := by
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α
    (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    (((measurable_minorControl_iff α).mp hα.1 HealthState.S).indicator measurableSet_Icc)
  have hg_int := minorKfpRhs_integrableOn_of_continuousOn hθ hZm
    (((measurable_minorControl_iff α).mp hα.1 HealthState.S).indicator measurableSet_Icc)
    (fun s hs => abs_le.mpr ⟨by linarith [(hZb s hs).1], (hZb s hs).2⟩)
    (fun s hs => abs_le.mpr ⟨by linarith [(hα.2 s hs .S).1], (hα.2 s hs .S).2⟩)
    (continuousOn_minorStateFlow ha)
  have heq := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    prm.hT.le hg_int).mp ⟨Matrix.absolutelyContinuousOnInterval_markovFlow ha prm.pi0 prm.hT.le,
      ae_hasDerivAt_minorStateFlow hθ hZm hZb hα⟩) t ht
  simpa only [minorStateFlow_def, Matrix.markovFlow_zero] using heq

private lemma hasDerivAt_min_zero_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ => (min x 0) ^ 2) (2 * min r 0) r := by
  have hd := hasDerivAt_principalTerminalCost (shortHorizonTableOneParams 1 zero_lt_one) r
  have hKb : (shortHorizonTableOneParams 1 zero_lt_one).Kb = 1 := rfl
  have hfn : principalTerminalCost (shortHorizonTableOneParams 1 zero_lt_one) =
      fun x : ℝ => (min x 0) ^ 2 := by
    ext x; rw [principalTerminalCost_def, hKb, one_mul, min_comm]
  rw [hfn, hKb, mul_one] at hd
  simpa only [min_comm] using hd

private lemma two_min_mul_nonneg_le {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    2 * min x 0 * (c * y) ≤ c * ((min x 0) ^ 2 + (min y 0) ^ 2) := by
  have hx0 : min x 0 ≤ 0 := min_le_right x 0
  have hy : min y 0 ≤ y := min_le_left y 0
  have h1 : 2 * min x 0 * (c * y) ≤ 2 * c * min x 0 * min y 0 := by
    rw [show 2 * min x 0 * (c * y) = (2 * min x 0 * c) * y by ring]
    exact (mul_le_mul_of_nonpos_left hy
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hx0) hc)).trans_eq
      (by ring)
  nlinarith [mul_nonneg hc (sq_nonneg (min x 0 - min y 0))]

private lemma two_min_mul_self_le {a M x : ℝ} (ha : |a| ≤ M) :
    2 * min x 0 * (a * x) ≤ 2 * M * (min x 0) ^ 2 := by
  have hmsq : min x 0 * x = (min x 0) ^ 2 := by
    rcases le_total x 0 with h0 | h0 <;> simp [h0, sq]
  rw [show 2 * min x 0 * (a * x) = (2 * a) * (min x 0 * x) by ring, hmsq]
  exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp ha).2]) (sq_nonneg _)

private lemma two_min_mul_neg_self_le_zero {c x : ℝ} (hc : 0 ≤ c) :
    2 * min x 0 * (-(c * x)) ≤ 0 := by
  have hmsq : min x 0 * x = (min x 0) ^ 2 := by
    rcases le_total x 0 with h0 | h0 <;> simp [h0, sq]
  rw [show 2 * min x 0 * (-(c * x)) = -2 * c * (min x 0 * x) by ring, hmsq]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

private lemma abs_min_zero_sq_sub_le (B : ℝ) (hB : 0 ≤ B) {x y : ℝ}
    (hx : x ∈ Icc (-B) B) (hy : y ∈ Icc (-B) B) :
    |(min x 0) ^ 2 - (min y 0) ^ 2| ≤ 2 * B * |x - y| := by
  have hmx : |min x 0| ≤ B := abs_le.mpr ⟨le_min hx.1 (by linarith), (min_le_right x 0).trans hB⟩
  have hmy : |min y 0| ≤ B := abs_le.mpr ⟨le_min hy.1 (by linarith), (min_le_right y 0).trans hB⟩
  have hsub : |min x 0 - min y 0| ≤ |x - y| := by
    rcases le_total x 0 with hx0 | hx0 <;> rcases le_total y 0 with hy0 | hy0
    · simp only [min_eq_left hx0, min_eq_left hy0, le_rfl]
    · rw [min_eq_left hx0, min_eq_right hy0, sub_zero, abs_of_nonpos hx0]
      linarith [hy0, le_abs_self (y - x), abs_sub_comm x y]
    · rw [min_eq_right hx0, min_eq_left hy0, zero_sub, abs_neg, abs_of_nonpos hy0]
      linarith [hx0, le_abs_self (x - y)]
    · simp only [min_eq_right hx0, min_eq_right hy0, sub_self, abs_zero, abs_nonneg]
  calc |(min x 0) ^ 2 - (min y 0) ^ 2|
    _ = |min x 0 + min y 0| * |min x 0 - min y 0| := by rw [← abs_mul]; congr 1; ring
    _ ≤ (|min x 0| + |min y 0|) * |x - y| :=
        mul_le_mul (abs_add_le _ _) hsub (abs_nonneg _) (by positivity)
    _ ≤ (B + B) * |x - y| := mul_le_mul_of_nonneg_right (add_le_add hmx hmy) (abs_nonneg _)
    _ = 2 * B * |x - y| := by ring

theorem simplexSet_mem_Icc {p : StateDist} (hp : p ∈ simplexSet) (e : HealthState) :
    p e ∈ Icc 0 1 := by
  refine ⟨hp.1 e, ?_⟩
  have hsum : p .S + p .I + p .R = 1 := by rw [← sum_healthState]; exact hp.2
  cases e <;> linarith [hp.1 .S, hp.1 .I, hp.1 .R]

theorem simplex_viability_of_kfp_eq {prm : ModelParams} {θ : PrincipalPolicy}
    {aS : ℝ → ℝ} {p : ℝ → StateDist} (hθ : IsAdmissiblePolicy prm θ)
    (haSm : Measurable ((Icc 0 prm.T).indicator aS))
    (haSb : ∀ s ∈ Icc 0 prm.T, aS s ∈ Icc 0 1)
    (hp_cont : ContinuousOn p (Icc 0 prm.T)) (hp0 : p 0 = prm.pi0)
    (hp_sol : ∀ t ∈ Icc 0 prm.T, p t = p 0 + ∫ s in (0 : ℝ)..t,
      minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (θ.lI s * p s .I) (aS s) (p s)) :
    ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  let B := max M 0
  have hB : 0 ≤ B := le_max_right M 0
  have hZm : Measurable ((Icc 0 prm.T).indicator (fun s => θ.lI s * p s .I)) := by
    have hpI := indicator_measurable_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).continuous.comp_continuousOn hp_cont)
    rw [show ((Icc 0 prm.T).indicator fun s => θ.lI s * p s .I) =
        fun s => θ.lI s * (Icc 0 prm.T).indicator (fun r => p r .I) s by
      ext s; by_cases hs : s ∈ Icc 0 prm.T <;> simp [Set.indicator_of_mem,
        Set.indicator_of_notMem, hs]]
    exact hθ.2.1.mul hpI
  have hZb : ∀ s ∈ Icc 0 prm.T, |θ.lI s * p s .I| ≤ B := fun s hs => by
    have hlI := (hθ.2.2.2.2 s hs).2.1
    have hpIs : |p s .I| ≤ B :=
      (abs_coord_le_norm (p s) .I).trans ((hM s hs).trans (le_max_left M 0))
    rw [abs_mul, abs_of_nonneg hlI.1]
    exact (mul_le_mul hlI.2 hpIs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hg_int := minorKfpRhs_integrableOn_of_continuousOn hθ hZm haSm hZb
    (fun s hs => abs_le.mpr ⟨by linarith [(haSb s hs).1], (haSb s hs).2⟩) hp_cont
  obtain ⟨hp_ac, hp_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      prm.hT.le hg_int).mpr hp_sol
  have hsum1 : ∀ t ∈ Icc 0 prm.T, ∑ e : HealthState, p t e = 1 := fun t ht => by
    let L : StateDist →L[ℝ] ℝ := ∑ e : HealthState, EuclideanSpace.proj e
    have hL := congrArg L (hp_sol t ht)
    have hpi0 : L (p 0) = 1 := by rw [hp0]; simpa [L, sum_apply] using prm.hpi0.2
    have hg_i : IntervalIntegrable (fun s =>
        minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (θ.lI s * p s .I) (aS s) (p s))
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [map_add, ← L.intervalIntegral_comp_comm hg_i, hpi0] at hL
    have hint0 : ∫ s in (0 : ℝ)..t, L (minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s)
        (θ.lI s * p s .I) (aS s) (p s)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s _ => ?_,
        intervalIntegral.integral_zero]
      simp [L, sum_healthState]; ring
    rw [hint0, add_zero] at hL
    simpa only [L, sum_apply, PiLp.proj_apply] using hL
  let E : ℝ → ℝ := fun t => ∑ e : HealthState, (min (p t e) 0) ^ 2
  have hE_ac : AbsolutelyContinuousOnInterval E 0 prm.T := by
    have hnegB : -B ≤ B := by linarith
    let fB : ℝ → ℝ := fun x => (min (Set.projIcc (-B) B hnegB x : ℝ) 0) ^ 2
    have hfB_lip : LipschitzWith ⟨2 * B, mul_nonneg zero_le_two hB⟩ fB :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.dist_eq, Real.dist_eq]
        exact (abs_min_zero_sq_sub_le B hB (Subtype.coe_prop (Set.projIcc (-B) B hnegB x))
          (Subtype.coe_prop (Set.projIcc (-B) B hnegB y))).trans (mul_le_mul_of_nonneg_left
            (Set.abs_projIcc_sub_projIcc hnegB) (mul_nonneg zero_le_two hB))
    have hterm_ac (e : HealthState) :
        AbsolutelyContinuousOnInterval (fun t => (min (p t e) 0) ^ 2) 0 prm.T := by
      refine (hfB_lip.comp_absolutelyContinuousOnInterval
        ((EuclideanSpace.proj (𝕜 := ℝ) e).lipschitzWith.comp_absolutelyContinuousOnInterval
          hp_ac)).congr fun t ht => ?_
      have hmem : p t e ∈ Icc (-B) B := abs_le.mp ((abs_coord_le_norm (p t) e).trans
        ((hM t (uIcc_of_le prm.hT.le ▸ ht)).trans (le_max_left M 0)))
      simp only [Function.comp_apply, PiLp.proj_apply, fB]
      rw [Set.projIcc_of_mem hnegB hmem]
    rw [show E = fun t => (min (p t .S) 0) ^ 2 + (min (p t .I) 0) ^ 2 + (min (p t .R) 0) ^ 2 by
      ext t; simp [E, sum_healthState]]
    exact ((hterm_ac .S).add (hterm_ac .I)).add (hterm_ac .R)
  let C : ℝ := 2 * (prm.beta * B + prm.V + prm.gamma + prm.eta)
  have hE_cont : ContinuousOn E (Icc 0 prm.T) := uIcc_of_le prm.hT.le ▸ hE_ac.continuousOn
  have hE_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 prm.T), deriv E s ≤ C * E s := by
    filter_upwards [hp_deriv, ae_restrict_mem measurableSet_Icc] with s hds hs
    have hd (e : HealthState) : HasDerivAt (fun t => (min (p t e) 0) ^ 2)
        (2 * min (p s e) 0 * minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s)
          (θ.lI s * p s .I) (aS s) (p s) e) s :=
      (hasDerivAt_min_zero_sq (p s e)).comp (h := fun t => p t e) s
        ((EuclideanSpace.proj (𝕜 := ℝ) e).hasFDerivAt.comp_hasDerivAt s hds)
    rw [(HasDerivAt.fun_sum fun e _ => hd e).deriv, sum_healthState]
    simp only [minorKfpRhs_apply_S, minorKfpRhs_apply_I, minorKfpRhs_apply_R]
    have hθb := hθ.2.2.2.2 s hs
    have haSs := haSb s hs
    have hS_b : 2 * min (p s .S) 0 * (-(prm.beta * aS s * (θ.lI s * p s .I)) * p s .S) ≤
        2 * (prm.beta * B) * (min (p s .S) 0) ^ 2 := by
      refine two_min_mul_self_le ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg prm.hbeta.le, abs_of_nonneg haSs.1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left haSs.2 prm.hbeta.le) (hZb s hs)
        (abs_nonneg _) (mul_nonneg prm.hbeta.le zero_le_one)).trans_eq (by ring)
    have hI_b : 2 * min (p s .I) 0 * ((prm.beta * aS s * θ.lI s * p s .S) * p s .I) ≤
        2 * (prm.beta * B) * (min (p s .I) 0) ^ 2 := by
      refine two_min_mul_self_le ?_
      have hpS_abs : |p s .S| ≤ B := (abs_coord_le_norm (p s) .S).trans
        ((hM s hs).trans (le_max_left M 0))
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg prm.hbeta.le, abs_of_nonneg haSs.1,
        abs_of_nonneg hθb.2.1.1]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left haSs.2 prm.hbeta.le) hθb.2.1.2
        hθb.2.1.1 (mul_nonneg prm.hbeta.le zero_le_one)) hpS_abs (abs_nonneg _)
        (mul_nonneg (mul_nonneg prm.hbeta.le zero_le_one) zero_le_one)).trans_eq (by ring)
    have hRS : 2 * min (p s .R) 0 * (θ.v s * p s .S) ≤
        prm.V * ((min (p s .R) 0) ^ 2 + (min (p s .S) 0) ^ 2) :=
      (two_min_mul_nonneg_le hθb.2.2.2.1 (p s .R) (p s .S)).trans
        (mul_le_mul_of_nonneg_right hθb.2.2.2.2 (by positivity))
    have hS_v := two_min_mul_neg_self_le_zero hθb.2.2.2.1 (x := p s .S)
    have hI_g := two_min_mul_neg_self_le_zero prm.hgamma.le (x := p s .I)
    have hR_e := two_min_mul_neg_self_le_zero prm.heta (x := p s .R)
    have hSR := two_min_mul_nonneg_le prm.heta (p s .S) (p s .R)
    have hRI := two_min_mul_nonneg_le prm.hgamma.le (p s .R) (p s .I)
    rw [show 2 * min (p s .S) 0 * (-prm.beta * aS s * (θ.lI s * p s .I) * p s .S -
          θ.v s * p s .S + prm.eta * p s .R) +
        2 * min (p s .I) 0 * (prm.beta * aS s * (θ.lI s * p s .I) * p s .S -
          prm.gamma * p s .I) +
        2 * min (p s .R) 0 * (prm.gamma * p s .I + θ.v s * p s .S - prm.eta * p s .R) =
      (2 * min (p s .S) 0 * (-(prm.beta * aS s * (θ.lI s * p s .I)) * p s .S) +
        2 * min (p s .S) 0 * (-(θ.v s * p s .S)) + 2 * min (p s .S) 0 * (prm.eta * p s .R)) +
        (2 * min (p s .I) 0 * (prm.beta * aS s * θ.lI s * p s .S * p s .I) +
          2 * min (p s .I) 0 * (-(prm.gamma * p s .I))) +
        (2 * min (p s .R) 0 * (prm.gamma * p s .I) + 2 * min (p s .R) 0 * (θ.v s * p s .S) +
          2 * min (p s .R) 0 * (-(prm.eta * p s .R))) by ring]
    have hbB : 0 ≤ prm.beta * B := mul_nonneg prm.hbeta.le hB
    have hsS := sq_nonneg (min (p s .S) 0)
    have hsI := sq_nonneg (min (p s .I) 0)
    have hsR := sq_nonneg (min (p s .R) 0)
    have hcoeff :
        (2 * (prm.beta * B) + prm.V + prm.eta) * (min (p s .S) 0) ^ 2 +
          (2 * (prm.beta * B) + prm.gamma) * (min (p s .I) 0) ^ 2 +
          (prm.V + prm.gamma + prm.eta) * (min (p s .R) 0) ^ 2 ≤
        C * (min (p s .S) 0) ^ 2 + C * (min (p s .I) 0) ^ 2 + C * (min (p s .R) 0) ^ 2 := by
      dsimp only [C]; gcongr <;> linarith [prm.hV, prm.hgamma.le, prm.heta, hbB]
    simp only [E, sum_healthState]
    linarith [hS_b, hI_b, hRS, hS_v, hI_g, hR_e, hSR, hRI, hcoeff]
  have hE0 : E 0 = 0 := by simp [E, hp0, sum_healthState, min_eq_right (prm.hpi0.1 _)]
  have hE_le : ∀ t ∈ Icc 0 prm.T, E t ≤ 0 + ∫ s in (0 : ℝ)..t, C * E s := fun t ht => by
    have hsub : Icc 0 t ⊆ Icc 0 prm.T := Icc_subset_Icc_right ht.2
    have hE_ac_t := hE_ac.mono (c := 0) (d := t)
      (by rw [uIcc_of_le prm.hT.le, uIcc_of_le ht.1]; exact hsub)
    have hmono := intervalIntegral.integral_mono_ae_restrict ht.1
      (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hE_ac_t)
      (((hE_cont.mono hsub).const_mul C).intervalIntegrable_of_Icc ht.1)
      (ae_restrict_of_ae_restrict_of_subset hsub hE_deriv)
    linarith [hE0, hE_ac_t.integral_deriv_eq_sub, hmono]
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg zero_le_two (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg prm.hbeta.le hB) prm.hV.le) prm.hgamma.le) prm.heta)
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hE_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ => hC0) hE_le
  intro t ht
  refine ⟨fun e => ?_, hsum1 t ht⟩
  have he_sq : (min (p t e) 0) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j => (min (p t j) 0) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ e)).trans
      (by simpa only [zero_mul] using hgr t ht)
  exact (by nlinarith [sq_nonneg (min (p t e) 0)] : min (p t e) 0 = 0) ▸ min_le_left (p t e) 0

/-- **Proposition (`prop:minor_charac`, verification / sufficiency).**
Any solution `(u, p)` on `[0, T]` to the coupled backward HJB integral equation (`u(T) = 0`) and
forward KFP integral equation (`p(0) = π_0`) with `Z_t = λ^I_t p^I_t` and `α̂` given by
`minorBestRespControl` keeps `p_t ∈ Δ³`, defines an MFNE `(α̂, Z)` whose state flow agrees with
`p`, and satisfies `minorValue prm θ Z t e = u t e` everywhere on `[0, T]`. -/
theorem prop_minor_charac_verification {prm : ModelParams} {θ : PrincipalPolicy}
    {u p : ℝ → StateDist} (hθ : IsAdmissiblePolicy prm θ)
    (hu_cont : ContinuousOn u (Icc 0 prm.T)) (hp_cont : ContinuousOn p (Icc 0 prm.T))
    (huT : u prm.T = 0) (hp0 : p 0 = prm.pi0)
    (hu_sol : ∀ t ∈ Icc 0 prm.T, u t = u prm.T - ∫ s in t..prm.T,
      minorHjbRhs prm θ (fun r => θ.lI r * p r .I) s (u s))
    (hp_sol : ∀ t ∈ Icc 0 prm.T, p t = p 0 + ∫ s in (0 : ℝ)..t,
      minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (θ.lI s * p s .I)
        (minorBestRespS prm θ (fun r => θ.lI r * p r .I) (u s) s) (p s)) :
    let Z := fun t => θ.lI t * p t .I
    let αHat := (Icc 0 prm.T).indicator (minorBestRespControl prm θ Z u)
    (∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet) ∧
      IsMFNE prm θ αHat Z ∧
      EqOn (minorStateFlow prm θ Z αHat) p (Icc 0 prm.T) ∧
      (∀ t ∈ Icc 0 prm.T, ∀ e, minorValue prm θ Z t e = u t e) := by
  intro Z αHat
  have hZm : Measurable ((Icc 0 prm.T).indicator Z) := by
    have hpI := indicator_measurable_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).continuous.comp_continuousOn hp_cont)
    rw [show ((Icc 0 prm.T).indicator Z) =
        fun s => θ.lI s * (Icc 0 prm.T).indicator (fun r => p r .I) s by
      ext s; by_cases hs : s ∈ Icc 0 prm.T <;> simp [Z, Set.indicator_of_mem,
        Set.indicator_of_notMem, hs]]
    exact hθ.2.1.mul hpI
  have hαHat : IsAdmissibleMinorControl prm.T αHat :=
    isAdmissibleMinorControl_indicator_minorBestRespControl hθ hZm hu_cont
  have haSm : Measurable ((Icc 0 prm.T).indicator
      (fun s => minorBestRespS prm θ Z (u s) s)) := by
    rw [show (Icc 0 prm.T).indicator (fun s => minorBestRespS prm θ Z (u s) s) =
        fun s => αHat s .S by
      ext s; by_cases hs : s ∈ Icc 0 prm.T <;> simp [αHat, Set.indicator_of_mem,
        Set.indicator_of_notMem, hs]]
    exact (measurable_minorControl_iff αHat).mp hαHat.1 HealthState.S
  have hp_simp : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet :=
    simplex_viability_of_kfp_eq hθ haSm (fun s _ => minorBestRespS_mem_Icc _ _ _ _ _)
      hp_cont hp0 hp_sol
  have hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1 := fun s hs => by
    have hlI := (hθ.2.2.2.2 s hs).2.1
    have hpIs := simplexSet_mem_Icc (hp_simp s hs) HealthState.I
    exact ⟨mul_nonneg hlI.1 hpIs.1,
      (mul_le_mul hlI.2 hpIs.2 hpIs.1 zero_le_one).trans_eq (one_mul _)⟩
  have hu_eq : EqOn u (minorHjbSol prm θ Z) (Icc 0 prm.T) :=
    eqOn_minorHjbSol (hθ.1.indicator measurableSet_Icc)
      (hθ.2.2.2.1.indicator measurableSet_Icc) hZm hu_cont fun t ht => by
        simpa only [huT] using hu_sol t ht
  have hαHat_eq : EqOn αHat (minorBestRespControl prm θ Z (minorHjbSol prm θ Z))
      (Icc 0 prm.T) := fun s hs => by
    have hu_s : u s = minorHjbSol prm θ Z s := hu_eq hs
    simp only [αHat, Set.indicator_of_mem hs, minorBestRespControl_def, hu_s]
  have hp_flow_eq : EqOn (minorStateFlow prm θ Z αHat) p (Icc 0 prm.T) := by
    have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z αHat
      (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
      (((measurable_minorControl_iff αHat).mp hαHat.1 HealthState.S).indicator measurableSet_Icc)
    have hf := isCaratheodoryLipschitzOn_minorKfpRhs hθ hZm hZb
      (((measurable_minorControl_iff αHat).mp hαHat.1 HealthState.S).indicator measurableSet_Icc)
      (fun s hs => hαHat.2 s hs .S)
    have hp_int := minorKfpRhs_integrableOn_of_continuousOn hθ hZm haSm
      (fun s hs => abs_le.mpr ⟨by linarith [(hZb s hs).1], (hZb s hs).2⟩)
      (fun s _ => abs_le.mpr ⟨by linarith [(minorBestRespS_mem_Icc prm θ Z (u s) s).1],
        (minorBestRespS_mem_Icc prm θ Z (u s) s).2⟩) hp_cont
    have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf (continuousOn_minorStateFlow ha)
      hp_cont hp_int
      (fun r hr => by
        rw [minorStateFlow_zero]; exact minorStateFlow_eq_add_intervalIntegral hθ hZm hZb hαHat hr)
      (fun r hr => by dsimp only [Z]; exact hp_sol r hr)
    intro t ht
    have ht_b := hbound t ht
    have hdiff0 : ∫ s in (0 : ℝ)..t, ‖minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s)
        (αHat s .S) (p s) - minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s)
        (minorBestRespS prm θ Z (u s) s) (p s)‖ = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_,
        intervalIntegral.integral_zero]
      have hs0 : s ∈ Icc 0 prm.T :=
        ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      simp only [αHat, Set.indicator_of_mem hs0, minorBestRespControl_apply_S, sub_self, norm_zero]
    rw [minorStateFlow_zero, hp0, sub_self, norm_zero, hdiff0, add_zero, zero_mul] at ht_b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ht_b)
  have hMFNE : IsMFNE prm θ αHat Z := by
    refine ⟨hαHat, hZm, fun t ht => ?_, fun α hα => ?_⟩
    · rw [hp_flow_eq ht, infectedMeanSoc_actionStateLaw (hp_simp t ht).1 (αHat t),
        congrFun (hαHat_eq ht) HealthState.I, minorBestRespControl_apply_I_eq hθ Z _ ht]
    · simp only [minorCost_def]
      refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (prm.hpi0.1 e)
      rw [minorCostFrom_bestResp_eq_minorHjbSol hθ hZm hZb hαHat ⟨le_rfl, prm.hT.le⟩ hαHat_eq e,
        minorHjbSol_eq_minorValue hθ hZm hZb ⟨le_rfl, prm.hT.le⟩ e, minorValue_def]
      exact csInf_le (bddBelow_minorCostFrom (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
        ⟨le_rfl, prm.hT.le⟩ e) ⟨⟨α, hα⟩, mem_univ _, rfl⟩
  exact ⟨hp_simp, hMFNE, hp_flow_eq, fun t ht e => by
    rw [← minorHjbSol_eq_minorValue hθ hZm hZb ht e, hu_eq ht]⟩

/-- Interior-control specialization of `prop_minor_charac_verification` yielding the exact
unclamped HJB/KFP formulas (`eq:minor_alpha_hat`, `eq:minor_HJB`) from the paper. -/
theorem prop_minor_charac_interior {prm : ModelParams} {θ : PrincipalPolicy}
    {u p : ℝ → StateDist} (hθ : IsAdmissiblePolicy prm θ)
    (hu_cont : ContinuousOn u (Icc 0 prm.T)) (hp_cont : ContinuousOn p (Icc 0 prm.T))
    (huT : u prm.T = 0) (hp0 : p 0 = prm.pi0)
    (hInt : ∀ t ∈ Icc 0 prm.T,
      minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) (p t .I) (u t .S) (u t .I) ∈ Icc 0 1)
    (hu_sol : ∀ t ∈ Icc 0 prm.T, u t = u prm.T - ∫ s in t..prm.T,
      hjbDriftVec prm.beta prm.gamma prm.eta prm.cI (u s) (p s .I)
        (θ.lS s) (θ.lI s) (θ.v s))
    (hp_sol : ∀ t ∈ Icc 0 prm.T, p t = p 0 + ∫ s in (0 : ℝ)..t,
      minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (θ.lI s * p s .I)
        (minorAlphaHatS prm.beta (θ.lS s) (θ.lI s) (p s .I) (u s .S) (u s .I)) (p s)) :
    let Z := fun t => θ.lI t * p t .I
    let αHat := (Icc 0 prm.T).indicator (minorBestRespControl prm θ Z u)
    (∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet) ∧
      IsMFNE prm θ αHat Z ∧
      (∀ t ∈ Icc 0 prm.T, αHat t .S =
        minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) (p t .I) (u t .S) (u t .I)) ∧
      EqOn (minorStateFlow prm θ Z αHat) p (Icc 0 prm.T) ∧
      (∀ t ∈ Icc 0 prm.T, ∀ e, minorValue prm θ Z t e = u t e) := by
  intro Z αHat
  have hp_simp : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet := by
    have haSm : Measurable ((Icc 0 prm.T).indicator
        (fun t => minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) (p t .I) (u t .S) (u t .I))) := by
      have huS := indicator_measurable_of_continuousOn
        ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.S).continuous.comp_continuousOn hu_cont)
      have huI := indicator_measurable_of_continuousOn
        ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).continuous.comp_continuousOn hu_cont)
      have hpI := indicator_measurable_of_continuousOn
        ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).continuous.comp_continuousOn hp_cont)
      simp only [minorAlphaHatS_def]
      rw [show ((Icc 0 prm.T).indicator fun t => θ.lS t + prm.beta * (θ.lI t * p t .I) *
            (u t .S - u t .I) / 2) = fun t => ((Icc 0 prm.T).indicator θ.lS t) +
            prm.beta * (θ.lI t * (Icc 0 prm.T).indicator (fun r => p r .I) t) *
              ((Icc 0 prm.T).indicator (fun r => u r .S) t -
                (Icc 0 prm.T).indicator (fun r => u r .I) t) / 2 by
        ext s; by_cases hs : s ∈ Icc 0 prm.T <;> simp [Set.indicator_of_mem,
          Set.indicator_of_notMem, hs]]
      exact (hθ.1.indicator measurableSet_Icc).add ((((measurable_const.mul
        (hθ.2.1.mul hpI)).mul (huS.sub huI)).div_const 2))
    exact simplex_viability_of_kfp_eq hθ haSm hInt hp_cont hp0 hp_sol
  have hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1 := fun s hs => by
    have hlI := (hθ.2.2.2.2 s hs).2.1
    have hpIs := simplexSet_mem_Icc (hp_simp s hs) HealthState.I
    exact ⟨mul_nonneg hlI.1 hpIs.1,
      (mul_le_mul hlI.2 hpIs.2 hpIs.1 zero_le_one).trans_eq (one_mul _)⟩
  have hα_eq : ∀ s ∈ Icc 0 prm.T, minorBestRespS prm θ Z (u s) s =
      minorAlphaHatS prm.beta (θ.lS s) (θ.lI s) (p s .I) (u s .S) (u s .I) := fun s hs =>
    minorBestRespS_eq_alphaHatS (hθ.2.2.2.2 s hs).1 rfl (hZb s hs) (hInt s hs)
  have hu_sol' : ∀ t ∈ Icc 0 prm.T, u t = u prm.T - ∫ s in t..prm.T,
      minorHjbRhs prm θ Z s (u s) := fun t ht => by
    rw [hu_sol t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : s ∈ Icc 0 prm.T := ⟨ht.1.trans (uIcc_of_le ht.2 ▸ hs).1, (uIcc_of_le ht.2 ▸ hs).2⟩
    exact (minorHjbRhs_eq_hjbDriftVec (pI := p s .I) (hθ.2.2.2.2 s hs0).1
      (hθ.2.2.2.2 s hs0).2.2.2 rfl (hZb s hs0) (hInt s hs0)).symm
  have hp_sol' : ∀ t ∈ Icc 0 prm.T, p t = p 0 + ∫ s in (0 : ℝ)..t,
      minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (Z s)
        (minorBestRespS prm θ Z (u s) s) (p s) := fun t ht => by
    rw [hp_sol t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [hα_eq s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩]
  obtain ⟨_, hMFNE, hflow, hval⟩ :=
    prop_minor_charac_verification hθ hu_cont hp_cont huT hp0 hu_sol' hp_sol'
  refine ⟨hp_simp, hMFNE, fun t ht => ?_, hflow, hval⟩
  simp only [αHat, Set.indicator_of_mem ht, minorBestRespControl_apply_S]
  exact hα_eq t ht

/-- **Proposition (`prop:minor_charac`, necessity).**
Every MFNE `(α̂, Ẑ)` under an admissible principal policy `θ` induces
`p = minorStateFlow prm θ Ẑ α̂` and `u = minorHjbSol prm θ Ẑ` satisfying the coupled HJB-KFP
integral/a.e. ODE system, `u t e = minorValue prm θ Ẑ t e`, `Ẑ_t = λ^I_t p^I_t` a.e. on
`[0, T]`, and optimality `α̂_t(e) = minorBestRespControl prm θ Ẑ u t e` a.e. wherever
`p_t(e) > 0`. -/
theorem prop_minor_charac_necessity {prm : ModelParams} {θ : PrincipalPolicy}
    {αHat : ℝ → HealthState → ℝ} {ZHat : ℝ → ℝ} (hθ : IsAdmissiblePolicy prm θ)
    (hMFNE : IsMFNE prm θ αHat ZHat) :
    let p := minorStateFlow prm θ ZHat αHat
    let u := minorHjbSol prm θ ZHat
    (∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet) ∧
      (∀ t ∈ Icc 0 prm.T, ∀ e, u t e = minorValue prm θ ZHat t e) ∧
      (∀ t ∈ Icc 0 prm.T, u t = 0 - ∫ s in t..prm.T, minorHjbRhs prm θ ZHat s (u s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt u (minorHjbRhs prm θ ZHat t (u t)) t) ∧
      (∀ t ∈ Icc 0 prm.T, p t = prm.pi0 + ∫ s in (0 : ℝ)..t,
        minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (ZHat s) (αHat s .S) (p s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt p
        (minorKfpRhs prm.beta prm.gamma prm.eta (θ.v t) (ZHat t) (αHat t .S) (p t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 prm.T), ZHat t = θ.lI t * p t .I) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
        ∀ e : HealthState, 0 < p t e → αHat t e = minorBestRespControl prm θ ZHat u t e) := by
  intro p u
  rcases hMFNE with ⟨hαHat, hZm, hZeq, hopt⟩
  have hv_ind : Measurable ((Icc 0 prm.T).indicator θ.v) :=
    hθ.2.2.2.1.indicator measurableSet_Icc
  have hlS_ind : Measurable ((Icc 0 prm.T).indicator θ.lS) :=
    hθ.1.indicator measurableSet_Icc
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ ZHat αHat hv_ind hZm
    (((measurable_minorControl_iff αHat).mp hαHat.1 HealthState.S).indicator measurableSet_Icc)
  have hp_simp : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet := fun t ht =>
    minorStateFlow_mem_simplex ha ht.1
  have hZb : ∀ t ∈ Icc 0 prm.T, ZHat t ∈ Icc 0 1 := fun t ht => by
    rw [hZeq t ht, infectedMeanSoc_actionStateLaw (hp_simp t ht).1 (αHat t)]
    have hαI := hαHat.2 t ht .I
    have hpI := simplexSet_mem_Icc (hp_simp t ht) HealthState.I
    exact ⟨mul_nonneg hαI.1 hpI.1,
      (mul_le_mul hαI.2 hpI.2 hpI.1 zero_le_one).trans_eq (one_mul _)⟩
  let αStar := (Icc 0 prm.T).indicator (minorBestRespControl prm θ ZHat u)
  have hαStar : IsAdmissibleMinorControl prm.T αStar :=
    isAdmissibleMinorControl_indicator_minorBestRespControl hθ hZm
      (continuousOn_minorHjbSol prm θ ZHat)
  have hEqStar : EqOn αStar (minorBestRespControl prm θ ZHat u) (Icc 0 prm.T) :=
    fun s hs => Set.indicator_of_mem hs _
  let gapIntegrand : ℝ → ℝ := fun τ =>
    p τ .S * (αHat τ .S - minorBestRespS prm θ ZHat (u τ) τ) ^ 2 +
      p τ .I * (αHat τ .I - θ.lI τ) ^ 2 + p τ .R * (αHat τ .R - θ.lR τ) ^ 2
  have hg_int (e : HealthState) :=
    intervalIntegrable_minorGap hθ hZm hαHat ⟨le_rfl, prm.hT.le⟩ e
  have hsum_gap : (∑ e : HealthState, prm.pi0 e * u 0 e) + ∫ τ in (0 : ℝ)..prm.T, gapIntegrand τ ≤
      minorCost prm θ ZHat αHat := by
    have hmul_int : (∑ e : HealthState, prm.pi0 e * ∫ τ in (0 : ℝ)..prm.T,
        (Matrix.markovEvolution (clampedMinorGenerator prm θ ZHat αHat) 0 τ e .S *
          (αHat τ .S - minorBestRespS prm θ ZHat (u τ) τ) ^ 2 +
          Matrix.markovEvolution (clampedMinorGenerator prm θ ZHat αHat) 0 τ e .I *
            (αHat τ .I - θ.lI τ) ^ 2 +
          Matrix.markovEvolution (clampedMinorGenerator prm θ ZHat αHat) 0 τ e .R *
            (αHat τ .R - θ.lR τ) ^ 2)) = ∫ τ in (0 : ℝ)..prm.T, gapIntegrand τ := by
      simp_rw [← intervalIntegral.integral_const_mul, sum_healthState]
      rw [← intervalIntegral.integral_add ((hg_int .S).const_mul _) ((hg_int .I).const_mul _),
        ← intervalIntegral.integral_add (((hg_int .S).const_mul _).add ((hg_int .I).const_mul _))
          ((hg_int .R).const_mul _)]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [gapIntegrand, p, minorStateFlow_def, Matrix.markovFlow_apply, sum_healthState]
      ring
    calc (∑ e : HealthState, prm.pi0 e * u 0 e) + ∫ τ in (0 : ℝ)..prm.T, gapIntegrand τ
      _ = ∑ e : HealthState, prm.pi0 e * (u 0 e + ∫ τ in (0 : ℝ)..prm.T, _) := by
          rw [← hmul_int, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_; ring
      _ ≤ ∑ e : HealthState, prm.pi0 e * minorCostFrom prm θ ZHat αHat 0 e :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
            (minorHjbSol_add_sq_gap_le_minorCostFrom hθ hZm hZb hαHat ⟨le_rfl, prm.hT.le⟩ e)
            (prm.hpi0.1 e)
      _ = minorCost prm θ ZHat αHat := rfl
  have hoptStar : minorCost prm θ ZHat αHat ≤ ∑ e : HealthState, prm.pi0 e * u 0 e :=
    (hopt αStar hαStar).trans_eq (Finset.sum_congr rfl fun e _ => by
      rw [minorCostFrom_bestResp_eq_minorHjbSol hθ hZm hZb hαStar ⟨le_rfl, prm.hT.le⟩ hEqStar e])
  have hint_le0 : ∫ τ in (0 : ℝ)..prm.T, gapIntegrand τ ≤ 0 := by linarith
  have hgap_nn : ∀ τ ∈ Icc 0 prm.T, 0 ≤ gapIntegrand τ := fun τ hτ => by
    have hpτ := (hp_simp τ hτ).1
    exact add_nonneg (add_nonneg (mul_nonneg (hpτ .S) (sq_nonneg _))
      (mul_nonneg (hpτ .I) (sq_nonneg _))) (mul_nonneg (hpτ .R) (sq_nonneg _))
  have hgap_int : IntervalIntegrable gapIntegrand volume 0 prm.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le prm.hT.le]
    have hsum_i := (intervalIntegrable_iff_integrableOn_Ioc_of_le prm.hT.le).mp
      ((((hg_int .S).const_mul (prm.pi0 .S)).add ((hg_int .I).const_mul (prm.pi0 .I))).add
        ((hg_int .R).const_mul (prm.pi0 .R)))
    refine hsum_i.congr_fun (fun τ _ => ?_) measurableSet_Ioc
    simp only [gapIntegrand, p, minorStateFlow_def, Matrix.markovFlow_apply, sum_healthState]
    ring
  have hint_eq0 : ∫ τ in (0 : ℝ)..prm.T, gapIntegrand τ = 0 :=
    le_antisymm hint_le0 (intervalIntegral.integral_nonneg prm.hT.le hgap_nn)
  have hgap_ae0 : ∀ᵐ τ ∂volume.restrict (Ioc 0 prm.T), gapIntegrand τ = 0 := by
    rw [intervalIntegral.integral_of_le prm.hT.le,
      MeasureTheory.integral_eq_zero_iff_of_nonneg_ae] at hint_eq0
    · exact hint_eq0
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ =>
        hgap_nn τ (Ioc_subset_Icc_self hτ)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le prm.hT.le).mp hgap_int
  have hgap_ae_icc : ∀ᵐ τ ∂volume.restrict (Icc 0 prm.T), gapIntegrand τ = 0 := by
    have h0 : ∀ᵐ τ ∂volume.restrict (Icc 0 prm.T), τ ≠ 0 :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp hgap_ae0),
      ae_restrict_mem measurableSet_Icc, h0] with τ hτ_imp hτ hne
    exact hτ_imp ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne), hτ.2⟩
  refine ⟨hp_simp, fun t ht e => by dsimp only [u]; exact minorHjbSol_eq_minorValue hθ hZm hZb ht e,
    fun t ht => minorHjbSol_eq_sub_intervalIntegral hlS_ind hv_ind hZm (t := t) ht,
    ae_hasDerivAt_minorHjbSol hlS_ind hv_ind hZm,
    fun t ht => minorStateFlow_eq_add_intervalIntegral hθ hZm hZb hαHat ht,
    ae_hasDerivAt_minorStateFlow hθ hZm hZb hαHat, ?_, ?_⟩
  · filter_upwards [hgap_ae_icc, ae_restrict_mem measurableSet_Icc] with t hgt ht
    have hpt := (hp_simp t ht).1
    have ht1 := mul_nonneg (hpt .S) (sq_nonneg (αHat t .S - minorBestRespS prm θ ZHat (u t) t))
    have ht2 := mul_nonneg (hpt .I) (sq_nonneg (αHat t .I - θ.lI t))
    have ht3 := mul_nonneg (hpt .R) (sq_nonneg (αHat t .R - θ.lR t))
    have hI0 : p t .I * (αHat t .I - θ.lI t) ^ 2 = 0 := by
      dsimp only [gapIntegrand] at hgt; linarith
    rw [hZeq t ht, infectedMeanSoc_actionStateLaw hpt (αHat t)]
    rcases mul_eq_zero.mp hI0 with hpI0 | hsq0
    · simp [hpI0]
    · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)]
  · filter_upwards [hgap_ae_icc, ae_restrict_mem measurableSet_Icc] with t hgt ht
    have hpt := (hp_simp t ht).1
    have ht1 := mul_nonneg (hpt .S) (sq_nonneg (αHat t .S - minorBestRespS prm θ ZHat (u t) t))
    have ht2 := mul_nonneg (hpt .I) (sq_nonneg (αHat t .I - θ.lI t))
    have ht3 := mul_nonneg (hpt .R) (sq_nonneg (αHat t .R - θ.lR t))
    intro e hpe
    cases e
    · have hS0 : p t .S * (αHat t .S - minorBestRespS prm θ ZHat (u t) t) ^ 2 = 0 := by
        dsimp only [gapIntegrand] at hgt; linarith
      simpa only [minorBestRespControl_apply_S] using
        sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hS0).resolve_left hpe.ne'))
    · have hI0 : p t .I * (αHat t .I - θ.lI t) ^ 2 = 0 := by
        dsimp only [gapIntegrand] at hgt; linarith
      rw [minorBestRespControl_apply_I_eq hθ ZHat u ht]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hI0).resolve_left hpe.ne'))
    · have hR0 : p t .R * (αHat t .R - θ.lR t) ^ 2 = 0 := by
        dsimp only [gapIntegrand] at hgt; linarith
      rw [minorBestRespControl_apply_R_eq hθ ZHat u ht]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hR0).resolve_left hpe.ne'))

end MinorVerification

end Papers.arxiv_2609_19641
