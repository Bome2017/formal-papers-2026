module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumin Ma, Daniel Zhuoyu Long, Lijian Lu,
   "From Optimization to Satisficing: Robust Screening under Distributional Ambiguity",
   arXiv:2605.17741, https://arxiv.org/abs/2605.17741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17741/README.md.
-/

public import Papers.arxiv_2605_17741.MechanismsAndEquivalence
public import Papers.arxiv_2605_17741.PostedPricing

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Optimal RO Mechanism, RO–RS Equivalence, and Low-Valuation Comparison

This module formalizes Section 5 (Lemma 2, Theorem 4, and Proposition 8) of
Shumin Ma, Daniel Zhuoyu Long, and Lijian Lu,
*From Optimization to Satisficing: Robust Screening under Distributional Ambiguity*
(`arXiv:2605.17741`), under standard Lean axioms.

## Main results

- `roMaxPostedRev_eq_piROPP`: equality of the minimax monopoly pricing definitions.
- `roOptimalAlpha`, `roOptimalMech`: canonical scale factor and optimal RO direct mechanism.
- `roOptimalRev_eq_roMaxPostedRev`, `roOptimalMech_closed_form`: **Lemma 2**
  (`Lm_optimalmechanism`) characterizing the maximum worst-case revenue $\Pi_{RO}^*(r)$ and the
  optimal RO mechanism $(q_{RO}^*, m_{RO}^*)$ for any reference distribution `P₀`.
- `uniformDisjointIsoIntervals`, `isoRevDist_uniformUnitDist`, `roOptimalRev_uniformUnitDist`,
  `roWorstCaseRev_uniformUnitDist_postedPriceMech`, `roOptimalPP_uniformUnitDist`:
  uniform reference distribution specialization of **Lemma 2**, including
  $p_{RO}^{PP} = (1 - \sqrt{2r}) / 2$.
- `tauEquiv`, `thm_ro_rs_equivalence`, `thm_rs_to_ro_equivalence`: **Theorem 4**
  (`Prop_Connection`) establishing exact equivalence between the RO and RS frameworks.
- `piStar_rsOptimalFragility_lt_roOptimalRev`, `prop_comparisonU`: **Proposition 8**
  (`Prop_ComparisonU`) proving $u_1(\pi^*(k_{RS}^*)) < u_1(\Pi_{RO}^*(r))$ and
  $q_{RS}^*(v) \ge q_{RO}^*(v) = 0$ for all $v \le u_1(\Pi_{RO}^*(r))$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2605_17741

/-! ### 1. Optimal RO mechanism (Lemma 2) -/

/-- `roMaxPostedRev P₀ r` coincides with `piROPP P₀ r` for every `r ≥ 0`. -/
theorem roMaxPostedRev_eq_piROPP {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ} (hr : 0 ≤ r) :
    roMaxPostedRev P₀ r = piROPP P₀ r :=
  (sInf_maxPostedRevenue_ball_eq_roMaxPostedRev hP₀ hr).symm.trans
    (minimaxMonopolyPricing_eq_piROPP hP₀ hr)

/-- For `0 < r < distMean P₀`, `roMaxPostedRev P₀ r` lies strictly inside
`(0, maxPostedRevenue P₀)`. -/
theorem roMaxPostedRev_mem_Ioo {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀) :
    roMaxPostedRev P₀ r ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) := by
  have hmem := roMaxPostedRev_mem_Icc hP₀ hr0.le
  have heq := isoRevDist_roMaxPostedRev_eq hP₀ hr0.le hrmu.le
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ ?_, lt_of_le_of_ne hmem.2 fun hmax ↦ ?_⟩
  · rw [← h0, isoRevDist_zero hP₀] at heq
    exact hrmu.ne heq.symm
  · rw [hmax, isoRevDist_eq_zero_of_maxPostedRevenue_le hP₀ le_rfl] at heq
    exact hr0.ne heq

/-- Pointwise domination: `isoRevDist P₀ pi ≤ ∫ x in isoRevStrictSet P₀ pi, 1 / x` for `pi > 0`. -/
theorem isoRevDist_le_integral_one_div_strictSet {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {pi : ℝ} (hpi : 0 < pi) :
    isoRevDist P₀ pi ≤ ∫ x in isoRevStrictSet P₀ pi, (1 / x : ℝ) := by
  have := hP₀.isProbabilityMeasure
  have hsub : isoRevStrictSet P₀ pi ⊆ Ioc (0 : ℝ) 1 := fun _ hx ↦ ⟨hx.1.1, hx.1.2.le⟩
  have hint1 : IntegrableOn (fun x ↦ max (ccdf P₀ x - pi / x) 0) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_isoRevIntegrand P₀ hpi.le)
  have hint2 : IntegrableOn ((isoRevStrictSet P₀ pi).indicator fun x : ℝ ↦ 1 / x)
      (Ioc 0 1) volume := by
    rw [integrableOn_indicator_iff (measurableSet_isoRevStrictSet P₀ pi).nullMeasurableSet,
      inter_eq_left.mpr hsub]
    exact integrableOn_one_div_isoRevStrictSet P₀ hpi
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1,
      max (ccdf P₀ x - pi / x) 0 ≤ (isoRevStrictSet P₀ pi).indicator (fun t : ℝ ↦ 1 / t) x := by
    intro x hx
    by_cases hs : x ∈ isoRevStrictSet P₀ pi
    · rw [Set.indicator_of_mem hs]
      have hccdf_le : ccdf P₀ x ≤ 1 := ccdf_le_one P₀ x
      have h1_le : (1 : ℝ) ≤ 1 / x := (one_le_div hx.1).mpr hx.2
      have hpi_nn : 0 ≤ pi / x := div_nonneg hpi.le hx.1.le
      exact max_le (by linarith) (by positivity)
    · rw [Set.indicator_of_notMem hs]
      rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · have hccdf1 : ccdf P₀ 1 = 0 := ccdf_eq_zero_of_one_le hP₀ le_rfl
        rw [hccdf1, zero_sub]
        exact max_le (neg_nonpos.mpr (div_nonneg hpi.le zero_le_one)) le_rfl
      · have hle : ccdf P₀ x ≤ pi / x := not_lt.mp fun hlt ↦ hs ⟨⟨hx.1, hx1⟩, hlt⟩
        exact max_le (sub_nonpos.mpr hle) le_rfl
  rw [isoRevDist_def, intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_mono_on hint1 hint2 measurableSet_Ioc hpt).trans_eq ?_
  rw [MeasureTheory.integral_indicator (measurableSet_isoRevStrictSet P₀ pi),
    Measure.restrict_restrict (measurableSet_isoRevStrictSet P₀ pi), inter_eq_left.mpr hsub]

/-- Scale parameter $\alpha(P_0, r) = \bigl(\int_{S_+(\Pi_{RO}^*(r))} x^{-1}\,dx\bigr)^{-1}$ for
the optimal RO randomized pricing mechanism. -/
noncomputable def roOptimalAlpha (P₀ : Measure ℝ) (r : ℝ) : ℝ :=
  1 / ∫ x in isoRevStrictSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ)

/-- Definitional unfolding of `roOptimalAlpha`. -/
theorem roOptimalAlpha_def (P₀ : Measure ℝ) (r : ℝ) :
    roOptimalAlpha P₀ r = 1 / ∫ x in isoRevStrictSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ) := by
  rfl

/-- Optimal direct mechanism $(q_{RO}^*, m_{RO}^*)$ under the RO framework with Wasserstein
radius `r`. -/
noncomputable def roOptimalMech (P₀ : Measure ℝ) (r : ℝ) : DirectMechanism :=
  optimalDirectMech P₀ (roOptimalAlpha P₀ r)

/-- Definitional unfolding of `roOptimalMech`. -/
theorem roOptimalMech_def (P₀ : Measure ℝ) (r : ℝ) :
    roOptimalMech P₀ r = optimalDirectMech P₀ (roOptimalAlpha P₀ r) := by
  rfl

/-- Positivity of `roOptimalAlpha P₀ r` when `0 < r < distMean P₀`. -/
theorem roOptimalAlpha_pos {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀) : 0 < roOptimalAlpha P₀ r := by
  have hpi := roMaxPostedRev_mem_Ioo hP₀ hr0 hrmu
  have hint_pos : 0 < ∫ x in isoRevStrictSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ) := by
    calc (0 : ℝ) < r := hr0
      _ = isoRevDist P₀ (roMaxPostedRev P₀ r) :=
          (isoRevDist_roMaxPostedRev_eq hP₀ hr0.le hrmu.le).symm
      _ ≤ ∫ x in isoRevStrictSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ) :=
          isoRevDist_le_integral_one_div_strictSet hP₀ hpi.1
  rw [roOptimalAlpha_def]
  exact one_div_pos.mpr hint_pos

/-- At `k = roOptimalAlpha P₀ r`, the fragility-adjusted worst-case revenue minimizer `piStar`
coincides with `roMaxPostedRev P₀ r`. -/
theorem piStar_roOptimalAlpha_eq {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀) :
    piStar P₀ (roOptimalAlpha P₀ r) = roMaxPostedRev P₀ r := by
  have hpi := roMaxPostedRev_mem_Ioo hP₀ hr0 hrmu
  have hα := roOptimalAlpha_pos hP₀ hr0 hrmu
  have hI_pos : 0 < ∫ x in isoRevStrictSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ) := by
    rw [roOptimalAlpha_def] at hα
    exact one_div_pos.mp hα
  have hlo : roOptimalAlpha P₀ r *
      (∫ x in isoRevStrictSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ)) ≤ 1 := by
    rw [roOptimalAlpha_def, one_div_mul_cancel hI_pos.ne']
  have hmono : (∫ x in isoRevStrictSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ)) ≤
      ∫ x in isoRevWeakSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ) :=
    setIntegral_mono_set (integrableOn_one_div_isoRevWeakSet P₀ hpi.1)
      ((ae_restrict_mem (measurableSet_isoRevWeakSet P₀ _)).mono fun _ hx ↦
        div_nonneg zero_le_one hx.1.1.le)
      (Eventually.of_forall (isoRevStrictSet_subset_weak P₀ _))
  have hhi : 1 ≤ roOptimalAlpha P₀ r *
      (∫ x in isoRevWeakSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ)) := by
    calc (1 : ℝ) = roOptimalAlpha P₀ r *
            (∫ x in isoRevStrictSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ)) := by
          rw [roOptimalAlpha_def, one_div_mul_cancel hI_pos.ne']
      _ ≤ roOptimalAlpha P₀ r *
            (∫ x in isoRevWeakSet P₀ (roMaxPostedRev P₀ r), (1 / x : ℝ)) :=
          mul_le_mul_of_nonneg_left hmono hα.le
  exact (eq_piStar_of_subdiff hP₀ hα hpi.1 hpi.2.le hlo hhi).symm

private lemma bddBelow_expectedRevenue_ball {P₀ : Measure ℝ} {r : ℝ} {M : DirectMechanism}
    (hM : M.IsFeasible) :
    BddBelow ((fun P ↦ M.expectedRevenue P) '' wassersteinBall P₀ r) := by
  refine ⟨M.m 0, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have := hP.1.isProbabilityMeasure
  dsimp only
  rw [DirectMechanism.expectedRevenue_def]
  calc M.m 0 = ∫ _, M.m 0 ∂P := by simp
    _ ≤ ∫ v, M.m v ∂P :=
        integral_mono_ae (integrable_const _) (hM.integrable_m hP.1)
          (hP.1.ae_mem_Icc.mono fun v hv ↦ hM.monotoneOn_m ⟨le_rfl, zero_le_one⟩ hv hv.1)

/-- **Lemma 2 (`Lm_optimalmechanism`) — Optimality of `roOptimalMech`**:
for every reference distribution `P₀` supported on `[0, 1]` and ambiguity radius
`0 < r < distMean P₀`:
1. `roOptimalMech P₀ r` is feasible (and zero-normalized);
2. its worst-case expected revenue over `wassersteinBall P₀ r` equals `roMaxPostedRev P₀ r`;
3. `roOptimalRev P₀ r = roMaxPostedRev P₀ r`, attained by `roOptimalMech P₀ r` as the greatest
   worst-case expected revenue over all feasible direct mechanisms. -/
theorem roOptimalRev_eq_roMaxPostedRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀) :
    (roOptimalMech P₀ r).IsZeroNormalized ∧
    roWorstCaseRev P₀ r (roOptimalMech P₀ r) = roMaxPostedRev P₀ r ∧
    roOptimalRev P₀ r = roMaxPostedRev P₀ r ∧
    IsGreatest (roWorstCaseRev P₀ r '' {M | M.IsFeasible}) (roMaxPostedRev P₀ r) := by
  have := hP₀.isProbabilityMeasure
  set pi := roMaxPostedRev P₀ r
  have hpi := roMaxPostedRev_mem_Ioo hP₀ hr0 hrmu
  have hmax : 0 < maxPostedRevenue P₀ := hpi.1.trans hpi.2
  have hα := roOptimalAlpha_pos hP₀ hr0 hrmu
  have hpi_star : piStar P₀ (roOptimalAlpha P₀ r) = pi := piStar_roOptimalAlpha_eq hP₀ hr0 hrmu
  have hzn : (roOptimalMech P₀ r).IsZeroNormalized := by
    rw [roOptimalMech_def]
    exact isZeroNormalized_optimalDirectMech hP₀ hα hmax
  have hPpi_ball : isoRevMeasure P₀ pi ∈ wassersteinBall P₀ r := by
    refine ⟨isUnitDist_isoRevMeasure P₀ hpi.1.le, ?_⟩
    rw [wassersteinDist_isoRevMeasure P₀ hpi.1.le, isoRevDist_roMaxPostedRev_eq hP₀ hr0.le hrmu.le]
  have hPpi_rev : maxPostedRevenue (isoRevMeasure P₀ pi) = pi :=
    maxPostedRevenue_isoRevMeasure P₀ hpi.1.le hpi.2.le
  have hub_all : ∀ M : DirectMechanism, M.IsFeasible → roWorstCaseRev P₀ r M ≤ pi := fun M hM ↦ by
    rw [roWorstCaseRev_def]
    refine (csInf_le (bddBelow_expectedRevenue_ball hM)
      ⟨isoRevMeasure P₀ pi, hPpi_ball, rfl⟩).trans ?_
    exact (DirectMechanism.expectedRevenue_le_maxPostedRevenue hM hPpi_ball.1).trans hPpi_rev.le
  have hlb_opt : pi ≤ roWorstCaseRev P₀ r (roOptimalMech P₀ r) := by
    rw [roWorstCaseRev_def]
    refine le_csInf ⟨_, isoRevMeasure P₀ pi, hPpi_ball, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [roOptimalMech_def]
    have hge := expectedRevenue_optimalDirectMech_add_ge hP₀ hP.1 hα hmax
    rw [← fragilityAdjRev_piStar hP₀ (roOptimalAlpha P₀ r), fragilityAdjRev_def, hpi_star,
      isoRevDist_roMaxPostedRev_eq hP₀ hr0.le hrmu.le] at hge
    nlinarith [hP.2]
  have hwc_eq : roWorstCaseRev P₀ r (roOptimalMech P₀ r) = pi :=
    le_antisymm (hub_all _ hzn.1) hlb_opt
  have hgr : IsGreatest (roWorstCaseRev P₀ r '' {M | M.IsFeasible}) pi := by
    refine ⟨⟨roOptimalMech P₀ r, hzn.1, hwc_eq⟩, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact hub_all M hM
  refine ⟨hzn, hwc_eq, ?_, hgr⟩
  rw [roOptimalRev_def]
  exact hgr.csSup_eq

/-- Piecewise explicit formula for the optimal RO mechanism (`Lm_optimalmechanism`) under a
`DisjointIsoIntervals` decomposition `D` at `roOptimalRev P₀ r`:
$\alpha = (\sum_j \ln(w_j / u_j))^{-1}$ and `(q_{RO}^*, m_{RO}^*)` agrees with the piecewise
logarithmic-allocation / linear-payment formula on every interval. -/
theorem roOptimalMech_closed_form {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀)
    (D : DisjointIsoIntervals P₀ (roOptimalRev P₀ r)) :
    let α := roOptimalAlpha P₀ r
    let M := roOptimalMech P₀ r
    α = 1 / ∑ j : Fin D.J, Real.log (D.w j / D.u j) ∧
    (∀ v, M.q v = α * ∑ j : Fin D.J, Real.log (min (D.w j) (max (D.u j) v) / D.u j) ∧
      M.m v = α * ∑ j : Fin D.J, (min (D.w j) (max (D.u j) v) - D.u j)) ∧
    (∀ v, (∀ i : Fin D.J, v ≤ D.u i) → M.q v = 0 ∧ M.m v = 0) ∧
    (M.q 1 = 1 ∧ M.m 1 = α * ∑ i : Fin D.J, (D.w i - D.u i)) := by
  have hpi := roMaxPostedRev_mem_Ioo hP₀ hr0 hrmu
  have hmax : 0 < maxPostedRevenue P₀ := hpi.1.trans hpi.2
  have hα := roOptimalAlpha_pos hP₀ hr0 hrmu
  have hro_eq := (roOptimalRev_eq_roMaxPostedRev hP₀ hr0 hrmu).2.2.1
  have hpi_star : piStar P₀ (roOptimalAlpha P₀ r) = roOptimalRev P₀ r := by
    rw [hro_eq]
    exact piStar_roOptimalAlpha_eq hP₀ hr0 hrmu
  have hα_eq : roOptimalAlpha P₀ r = 1 / ∑ j : Fin D.J, Real.log (D.w j / D.u j) := by
    rw [roOptimalAlpha_def, ← hro_eq, (disjointIsoIntervals_integrals D).1]
  have hclamped_aux : ∀ (D0 : DisjointIsoIntervals P₀ (piStar P₀ (roOptimalAlpha P₀ r))) (v : ℝ),
      (roOptimalMech P₀ r).q v =
        roOptimalAlpha P₀ r * ∑ j : Fin D0.J, Real.log (min (D0.w j) (max (D0.u j) v) / D0.u j) ∧
      (roOptimalMech P₀ r).m v =
        roOptimalAlpha P₀ r * ∑ j : Fin D0.J, (min (D0.w j) (max (D0.u j) v) - D0.u j) :=
    fun D0 v ↦ by
      rw [roOptimalMech_def]
      exact optimalDirectMech_eq_sum_clamped hP₀ hα hmax D0 v
  have hclamped : ∀ v, (roOptimalMech P₀ r).q v =
        roOptimalAlpha P₀ r * ∑ j : Fin D.J, Real.log (min (D.w j) (max (D.u j) v) / D.u j) ∧
      (roOptimalMech P₀ r).m v =
        roOptimalAlpha P₀ r * ∑ j : Fin D.J, (min (D.w j) (max (D.u j) v) - D.u j) := by
    revert D hα_eq
    rw [← hpi_star]
    exact fun D _ v ↦ hclamped_aux D v
  refine ⟨hα_eq, hclamped, fun v hv ↦ ?_, ?_⟩
  · obtain ⟨hq, hm⟩ := hclamped v
    refine ⟨?_, ?_⟩
    · rw [hq]
      have h0 : ∑ i : Fin D.J, Real.log (min (D.w i) (max (D.u i) v) / D.u i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [max_eq_left (hv i), min_eq_right (D.u_lt_w i).le,
            div_self (D.u_pos i).ne', Real.log_one]
      rw [h0, mul_zero]
    · rw [hm]
      have h0 : ∑ i : Fin D.J, (min (D.w i) (max (D.u i) v) - D.u i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [max_eq_left (hv i), min_eq_right (D.u_lt_w i).le, sub_self]
      rw [h0, mul_zero]
  · obtain ⟨hq1, hm1⟩ := hclamped 1
    have hsum_pos : 0 < ∑ i : Fin D.J, Real.log (D.w i / D.u i) := by
      rw [hα_eq] at hα
      exact one_div_pos.mp hα
    have hclamp1 : ∀ i : Fin D.J, min (D.w i) (max (D.u i) 1) = D.w i := fun i ↦ by
      rw [max_eq_right ((D.u_lt_w i).le.trans (D.w_le_one i)), min_eq_left (D.w_le_one i)]
    refine ⟨?_, ?_⟩
    · rw [hq1]
      simp_rw [hclamp1]
      rw [hα_eq, one_div_mul_cancel hsum_pos.ne']
    · rw [hm1]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hclamp1 i]

/-! ### 2. Uniform reference distribution specialization of Lemma 2 -/

/-- Explicit single-interval `DisjointIsoIntervals` decomposition for `uniformUnitDist` at any
level `pi ∈ (0, 1 / 4)`, with `u 0 = (1 - √(1 - 4π)) / 2` and `w 0 = (1 + √(1 - 4π)) / 2`. -/
noncomputable def uniformDisjointIsoIntervals {pi : ℝ} (hpi : pi ∈ Ioo (0 : ℝ) (1 / 4)) :
    DisjointIsoIntervals uniformUnitDist pi where
  J := 1
  u _ := (1 - Real.sqrt (1 - 4 * pi)) / 2
  w _ := (1 + Real.sqrt (1 - 4 * pi)) / 2
  u_pos _ := by
    have hs_lt : Real.sqrt (1 - 4 * pi) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith [hpi.1]
    linarith
  u_lt_w _ := by
    have hs_pos : 0 < Real.sqrt (1 - 4 * pi) := Real.sqrt_pos.mpr (by linarith [hpi.2])
    linarith
  w_le_one _ := by
    have hs_le : Real.sqrt (1 - 4 * pi) ≤ 1 := by
      rw [Real.sqrt_le_left zero_le_one]; linarith [hpi.1]
    linarith
  w_lt_next_u j h := by omega
  strict_on_Ioo _ x hx := by
    have hs_sq : (Real.sqrt (1 - 4 * pi)) ^ 2 = 1 - 4 * pi := Real.sq_sqrt (by linarith [hpi.2])
    have hs_lt : Real.sqrt (1 - 4 * pi) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith [hpi.1]
    have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_pos : 0 < x := by linarith [hx.1]
    rw [ccdf_uniformUnitDist_of_mem_Icc hx_mem, div_lt_iff₀ hx_pos]
    nlinarith [hx.1, hx.2, hs_sq]
  le_outside x hx hout := by
    have hnot := hout ⟨0, Nat.zero_lt_one⟩
    have hs_sq : (Real.sqrt (1 - 4 * pi)) ^ 2 = 1 - 4 * pi := Real.sq_sqrt (by linarith [hpi.2])
    have hs_nn : 0 ≤ Real.sqrt (1 - 4 * pi) := Real.sqrt_nonneg _
    rw [ccdf_uniformUnitDist_of_mem_Icc ⟨hx.1.le, hx.2.le⟩, lt_div_iff₀ hx.1]
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · nlinarith [sq_pos_of_pos (show 0 < (1 - Real.sqrt (1 - 4 * pi)) / 2 - x by linarith)]
    · nlinarith [sq_pos_of_pos (show 0 < x - (1 + Real.sqrt (1 - 4 * pi)) / 2 by linarith)]

/-- Closed-form iso-revenue Wasserstein distance for `uniformUnitDist`:
$d(\pi) = \frac{\sqrt{1 - 4\pi}}{2} - \pi \ln\frac{1 + \sqrt{1 - 4\pi}}{1 - \sqrt{1 - 4\pi}}$
for all `pi ∈ (0, 1 / 4)`. -/
theorem isoRevDist_uniformUnitDist {pi : ℝ} (hpi : pi ∈ Ioo (0 : ℝ) (1 / 4)) :
    isoRevDist uniformUnitDist pi =
      Real.sqrt (1 - 4 * pi) / 2 -
        pi * Real.log ((1 + Real.sqrt (1 - 4 * pi)) / (1 - Real.sqrt (1 - 4 * pi))) := by
  have hd := (disjointIsoIntervals_integrals (uniformDisjointIsoIntervals hpi)).2.2
  rw [hd]
  change (∑ _ : Fin 1,
      ∫ x in (1 - Real.sqrt (1 - 4 * pi)) / 2..(1 + Real.sqrt (1 - 4 * pi)) / 2,
        ccdf uniformUnitDist x) -
    pi * (∑ _ : Fin 1,
      Real.log (((1 + Real.sqrt (1 - 4 * pi)) / 2) / ((1 - Real.sqrt (1 - 4 * pi)) / 2))) = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  set s := Real.sqrt (1 - 4 * pi)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [hpi.2])
  have hs_lt : s < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith [hpi.1]
  have hdiv : ((1 + s) / 2) / ((1 - s) / 2) = (1 + s) / (1 - s) := by field_simp
  have hint : ∫ x in (1 - s) / 2..(1 + s) / 2, ccdf uniformUnitDist x = s / 2 := by
    have heq : EqOn (ccdf uniformUnitDist) (fun x : ℝ ↦ 1 - x)
        (uIcc ((1 - s) / 2) ((1 + s) / 2)) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      exact ccdf_uniformUnitDist_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume ((1 - s) / 2) ((1 + s) / 2) :=
      Continuous.intervalIntegrable (u := fun x : ℝ ↦ x) continuous_id _ _
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub
      intervalIntegrable_const hid, intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [hint, hdiv]

/-- Uniform specialization of **Lemma 2 (`Lm_optimalmechanism`)**: for `0 < r < 1 / 2`,
`pi = roOptimalRev uniformUnitDist r` is the unique root in `(0, 1 / 4)` of
$r = \frac{\sqrt{1 - 4\pi}}{2} - \pi \ln\frac{1 + \sqrt{1 - 4\pi}}{1 - \sqrt{1 - 4\pi}}$,
and `roOptimalAlpha uniformUnitDist r = 1 / (log (1 + √(1 - 4π)) - log (1 - √(1 - 4π)))`. -/
theorem roOptimalRev_uniformUnitDist {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    let pi := roOptimalRev uniformUnitDist r
    pi ∈ Ioo (0 : ℝ) (1 / 4) ∧
    r = Real.sqrt (1 - 4 * pi) / 2 -
      pi * Real.log ((1 + Real.sqrt (1 - 4 * pi)) / (1 - Real.sqrt (1 - 4 * pi))) ∧
    (∀ pi' ∈ Ioo (0 : ℝ) (1 / 4),
      r = Real.sqrt (1 - 4 * pi') / 2 -
        pi' * Real.log ((1 + Real.sqrt (1 - 4 * pi')) / (1 - Real.sqrt (1 - 4 * pi'))) →
      pi' = pi) ∧
    roOptimalAlpha uniformUnitDist r =
      1 / (Real.log (1 + Real.sqrt (1 - 4 * pi)) - Real.log (1 - Real.sqrt (1 - 4 * pi))) := by
  have hrmu : r < distMean uniformUnitDist := by rw [distMean_uniformUnitDist]; exact hr1
  have hro_eq := (roOptimalRev_eq_roMaxPostedRev isUnitDist_uniformUnitDist hr0 hrmu).2.2.1
  have hmem := roMaxPostedRev_mem_Ioo isUnitDist_uniformUnitDist hr0 hrmu
  rw [maxPostedRevenue_uniformUnitDist, ← hro_eq] at hmem
  have hdist : isoRevDist uniformUnitDist (roOptimalRev uniformUnitDist r) = r := by
    rw [hro_eq]
    exact isoRevDist_roMaxPostedRev_eq isUnitDist_uniformUnitDist hr0.le hrmu.le
  refine ⟨hmem, ?_, ?_, ?_⟩
  · exact hdist.symm.trans (isoRevDist_uniformUnitDist hmem)
  · intro pi' hpi' heq'
    rw [hro_eq]
    refine eq_roMaxPostedRev_of_isoRevDist_eq isUnitDist_uniformUnitDist hr0.le hrmu
      ⟨hpi'.1.le, by rw [maxPostedRevenue_uniformUnitDist]; exact hpi'.2.le⟩ ?_
    rw [isoRevDist_uniformUnitDist hpi', ← heq']
  · have hα := (roOptimalMech_closed_form isUnitDist_uniformUnitDist hr0 hrmu
      (uniformDisjointIsoIntervals hmem)).1
    rw [hα]
    change 1 / (∑ _ : Fin 1,
      Real.log (((1 + Real.sqrt (1 - 4 * roOptimalRev uniformUnitDist r)) / 2) /
        ((1 - Real.sqrt (1 - 4 * roOptimalRev uniformUnitDist r)) / 2))) = _
    rw [Fin.sum_univ_one]
    set s := Real.sqrt (1 - 4 * roOptimalRev uniformUnitDist r)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [hmem.2])
    have hs_lt : s < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith [hmem.1]
    have hdiv : ((1 + s) / 2) / ((1 - s) / 2) = (1 + s) / (1 - s) := by field_simp
    rw [hdiv, Real.log_div (by linarith) (by linarith)]

private lemma roWorstCaseRev_uniformUnitDist_postedPriceMech_ge {p r : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) {P : Measure ℝ}
    (hP : P ∈ wassersteinBall uniformUnitDist r) :
    p * max (1 - p - Real.sqrt (2 * r)) 0 ≤ postedRevenue P p := by
  have := hP.1.isProbabilityMeasure
  rw [postedRevenue_def]
  by_cases hneg : 1 - p - Real.sqrt (2 * r) ≤ 0
  · rw [max_eq_right hneg, mul_zero]
    exact mul_nonneg hp.1 (leftCcdf_nonneg P p)
  · push Not at hneg
    rw [max_eq_left hneg.le]
    refine mul_le_mul_of_nonneg_left ?_ hp.1
    set s := leftCcdf P p
    by_cases hs : 1 - p - s ≤ 0
    · linarith [Real.sqrt_nonneg (2 * r)]
    · push Not at hs
      have hs_nn : 0 ≤ s := leftCcdf_nonneg P p
      have hsub : Ioc p (1 - s) ⊆ Ioc (0 : ℝ) 1 := fun x hx ↦
        ⟨hp.1.trans_lt hx.1, hx.2.trans (by linarith)⟩
      have h_int_w : IntegrableOn (fun x ↦ |ccdf P x - ccdf uniformUnitDist x|) (Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (((antitone_ccdf P).intervalIntegrable.sub
            (antitone_ccdf uniformUnitDist).intervalIntegrable).norm)
      have h_int_lin : IntegrableOn (fun x : ℝ ↦ (1 - x) - s) (Ioc p (1 - s)) volume :=
        ((continuous_const.sub continuous_id).sub continuous_const).integrableOn_Ioc
      have h_pt : ∀ x ∈ Ioc p (1 - s), (1 - x) - s ≤ |ccdf P x - ccdf uniformUnitDist x| := by
        intro x hx
        have hccdf_u : ccdf uniformUnitDist x = 1 - x :=
          ccdf_uniformUnitDist_of_mem_Icc ⟨(hp.1.trans_lt hx.1).le, hx.2.trans (by linarith)⟩
        have hccdf_le : ccdf P x ≤ s := by
          rw [ccdf_eq_measureReal_Ioi, show s = P.real (Ici p) by dsimp [s]; rw [leftCcdf_def]]
          exact measureReal_mono (fun y hy ↦ hx.1.le.trans (le_of_lt hy))
        rw [hccdf_u]
        have := neg_le_abs (ccdf P x - (1 - x))
        linarith
      have h_calc : ∫ x in Ioc p (1 - s), ((1 - x) - s) = (1 - p - s) ^ 2 / 2 := by
        rw [← intervalIntegral.integral_of_le (by linarith)]
        have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume p (1 - s) :=
          Continuous.intervalIntegrable (u := fun x : ℝ ↦ x) continuous_id _ _
        have h1 : ∫ x in p..(1 - s), ((1 - x) - s) =
            (∫ x in p..(1 - s), (1 - s : ℝ)) - ∫ x in p..(1 - s), x := by
          rw [show (fun x : ℝ ↦ (1 - x) - s) = fun x : ℝ ↦ (1 - s) - x by funext x; ring,
            intervalIntegral.integral_sub intervalIntegrable_const hid]
        rw [h1, intervalIntegral.integral_const, integral_id, smul_eq_mul]
        ring
      have h_sq : (1 - p - s) ^ 2 / 2 ≤ r := by
        calc (1 - p - s) ^ 2 / 2
          _ = ∫ x in Ioc p (1 - s), ((1 - x) - s) := h_calc.symm
          _ ≤ ∫ x in Ioc p (1 - s), |ccdf P x - ccdf uniformUnitDist x| :=
              setIntegral_mono_on h_int_lin (h_int_w.mono_set hsub) measurableSet_Ioc h_pt
          _ ≤ ∫ x in Ioc (0 : ℝ) 1, |ccdf P x - ccdf uniformUnitDist x| :=
              setIntegral_mono_set h_int_w
                (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ abs_nonneg _))
                (Eventually.of_forall hsub)
          _ = wassersteinDist P uniformUnitDist := by
              rw [wassersteinDist_def, intervalIntegral.integral_of_le zero_le_one]
          _ ≤ r := hP.2
      have hle_sqrt : 1 - p - s ≤ Real.sqrt (2 * r) := by
        rw [← Real.sqrt_sq hs.le]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith

private lemma exists_ball_postedRevenue_le_uniformUnitDist {p r η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hη : 0 < η) :
    ∃ P ∈ wassersteinBall uniformUnitDist r,
      postedRevenue P p ≤ p * max (1 - p - Real.sqrt (2 * r)) 0 + η := by
  have hs_pos : 0 < Real.sqrt (2 * r) := Real.sqrt_pos.mpr (by linarith)
  set ε := min (p / 2) (min (Real.sqrt (2 * r) / 2) η)
  have hε_pos : 0 < ε := lt_min (half_pos hp0) (lt_min (half_pos hs_pos) hη)
  have hε_lt_p : ε < p := (min_le_left _ _).trans_lt (half_lt_self hp0)
  have hε_lt_s : ε < Real.sqrt (2 * r) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hs_pos)
  have hε_le_η : ε ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  set δ := min (1 - p) (Real.sqrt (2 * r) - ε)
  have hδ_nn : 0 ≤ δ := le_min (by linarith) (by linarith)
  have hδ_le_1 : δ ≤ 1 - p := min_le_left _ _
  have hδ_le_s : δ + ε ≤ Real.sqrt (2 * r) := by
    linarith [min_le_right (1 - p) (Real.sqrt (2 * r) - ε)]
  let a := p - ε
  let b := p + δ
  have ha_pos : 0 < a := by linarith
  have hab : a < b := by linarith
  have hb_le : b ≤ 1 := by linarith
  let S : Set ℝ := Ioo 0 a ∪ Ioo b 1
  have hS_meas : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
  have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ioo b 1) :=
    Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
  have hsub_b1 : Ioo b 1 ⊆ Icc (0 : ℝ) 1 :=
    fun y hy ↦ ⟨(ha_pos.trans (hab.trans hy.1)).le, hy.2.le⟩
  let P : Measure ℝ :=
    uniformUnitDist.restrict S + ENNReal.ofReal (δ + ε) • Measure.dirac a
  have hP_univ : P univ = 1 := by
    have hS_sub : S ⊆ Icc (0 : ℝ) 1 := union_subset
      (fun x hx ↦ ⟨hx.1.le, hx.2.le.trans (hab.le.trans hb_le)⟩) hsub_b1
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, Measure.restrict_apply_univ, uniformUnitDist_def,
      Measure.restrict_apply hS_meas, inter_eq_left.mpr hS_sub, S,
      measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, sub_zero]
    rw [← ENNReal.ofReal_add ha_pos.le (sub_nonneg.mpr hb_le),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    have hsum : a + (1 - b) + (δ + ε) = 1 := by dsimp [a, b]; ring
    rw [hsum, ENNReal.ofReal_one]
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hP_unit : IsUnitDist P := by
    refine ⟨hP_prob, ?_⟩
    have hcomp_S : (Icc (0 : ℝ) 1)ᶜ ∩ S = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_Icc, S, mem_union, mem_Ioo,
        mem_empty_iff_false, iff_false, not_and]
      intro hnot hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot h1.le (h2.le.trans (hab.le.trans hb_le))
      · exact hnot (ha_pos.trans (hab.trans h1)).le h2.le
    have ha_not_compl : a ∉ (Icc (0 : ℝ) 1)ᶜ := by
      simp [mem_Icc, ha_pos.le, hab.le.trans hb_le]
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Icc.compl, hcomp_S, measure_empty,
      Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem ha_not_compl,
      mul_zero, add_zero]
  have hleft : leftCcdf P p = 1 - b := by
    rw [leftCcdf_def, measureReal_def]
    have hIci_S : Ici p ∩ S = Ioo b 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ici, S, mem_union, mem_Ioo]
      constructor
      · rintro ⟨hxp, ⟨_, hxa⟩ | h2⟩
        · linarith
        · exact h2
      · intro h2; exact ⟨by linarith [h2.1], Or.inr h2⟩
    have ha_not : a ∉ Ici p := by simp [a]; linarith
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ici, hIci_S, uniformUnitDist_def,
      Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_b1,
      Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_of_notMem ha_not, mul_zero, add_zero,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hb_le)]
  have hccdf_lo : ∀ x ∈ Ioo (0 : ℝ) a, ccdf P x = 1 - x := fun x hx ↦ by
    rw [ccdf_eq_measureReal_Ioi, measureReal_def]
    have hIoi_S : Ioi x ∩ S = Ioo x a ∪ Ioo b 1 := by
      ext y; simp only [mem_inter_iff, mem_Ioi, S, mem_union, mem_Ioo]
      constructor
      · rintro ⟨hxy, ⟨_, hya⟩ | ⟨hby, hy1⟩⟩
        · exact Or.inl ⟨hxy, hya⟩
        · exact Or.inr ⟨hby, hy1⟩
      · rintro (⟨hxy, hya⟩ | ⟨hby, hy1⟩)
        · exact ⟨hxy, Or.inl ⟨hx.1.trans hxy, hya⟩⟩
        · exact ⟨hx.2.trans (hab.trans hby), Or.inr ⟨hby, hy1⟩⟩
    have hdisj' : Disjoint (Ioo x a) (Ioo b 1) :=
      Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
    have hsub' : Ioo x a ∪ Ioo b 1 ⊆ Icc (0 : ℝ) 1 := union_subset
      (fun y hy ↦ ⟨(hx.1.trans hy.1).le, hy.2.le.trans (hab.le.trans hb_le)⟩) hsub_b1
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioi, hIoi_S, uniformUnitDist_def,
      Measure.restrict_apply (measurableSet_Ioo.union measurableSet_Ioo),
      inter_eq_left.mpr hsub', measure_union hdisj' measurableSet_Ioo, Real.volume_Ioo,
      Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_mem (mem_Ioi.mpr hx.2),
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hb_le),
      ← ENNReal.ofReal_add (by linarith [hx.2]) (by linarith),
      ENNReal.toReal_ofReal (by dsimp [a, b]; linarith [hx.2])]
    dsimp [a, b]; ring
  have hccdf_mid : ∀ x ∈ Ioo a b, ccdf P x = 1 - b := fun x hx ↦ by
    rw [ccdf_eq_measureReal_Ioi, measureReal_def]
    have hIoi_S : Ioi x ∩ S = Ioo b 1 := by
      ext y; simp only [mem_inter_iff, mem_Ioi, S, mem_union, mem_Ioo]
      constructor
      · rintro ⟨hxy, ⟨_, hya⟩ | h2⟩
        · linarith [hx.1]
        · exact h2
      · intro h2; exact ⟨hx.2.trans h2.1, Or.inr h2⟩
    have ha_not : a ∉ Ioi x := not_lt.mpr hx.1.le
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioi, hIoi_S, uniformUnitDist_def,
      Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_b1,
      Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem ha_not, mul_zero, add_zero,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hb_le)]
  have hccdf_hi : ∀ x ∈ Ioo b 1, ccdf P x = 1 - x := fun x hx ↦ by
    rw [ccdf_eq_measureReal_Ioi, measureReal_def]
    have hIoi_S : Ioi x ∩ S = Ioo x 1 := by
      ext y; simp only [mem_inter_iff, mem_Ioi, S, mem_union, mem_Ioo]
      constructor
      · rintro ⟨hxy, ⟨_, hya⟩ | ⟨_, hy1⟩⟩
        · linarith [hx.1]
        · exact ⟨hxy, hy1⟩
      · rintro ⟨hxy, hy1⟩; exact ⟨hxy, Or.inr ⟨hx.1.trans hxy, hy1⟩⟩
    have hsub_x1 : Ioo x 1 ⊆ Icc (0 : ℝ) 1 :=
      fun y hy ↦ ⟨(ha_pos.trans (hab.trans (hx.1.trans hy.1))).le, hy.2.le⟩
    have ha_not : a ∉ Ioi x := not_lt.mpr (hab.le.trans hx.1.le)
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioi, hIoi_S, uniformUnitDist_def,
      Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_x1,
      Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem ha_not, mul_zero, add_zero,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2.le)]
  have hdist : wassersteinDist P uniformUnitDist ≤ r := by
    rw [wassersteinDist_def, intervalIntegral.integral_of_le zero_le_one]
    have hae : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
        |ccdf P x - ccdf uniformUnitDist x| = (Ioo a b).indicator (fun t ↦ b - t) x := by
      have hpts : volume ({a, b, (1 : ℝ)} : Set ℝ) = 0 :=
        (Set.toFinite ({a, b, (1 : ℝ)} : Set ℝ)).measure_zero volume
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hpts)] with x hx hx_not
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx_not
      have hx1 : x < 1 := lt_of_le_of_ne hx.2 hx_not.2.2
      rw [ccdf_uniformUnitDist_of_mem_Icc ⟨hx.1.le, hx.2⟩]
      rcases lt_or_gt_of_ne hx_not.1 with hxa | hax
      · rw [hccdf_lo x ⟨hx.1, hxa⟩, sub_self, abs_zero,
          Set.indicator_of_notMem (fun (h : x ∈ Ioo a b) ↦ hxa.not_gt h.1)]
      · rcases lt_or_gt_of_ne hx_not.2.1 with hxb | hbx
        · rw [hccdf_mid x ⟨hax, hxb⟩, Set.indicator_of_mem (show x ∈ Ioo a b from ⟨hax, hxb⟩),
            show (1 - b) - (1 - x) = -(b - x) by ring, abs_neg, abs_of_pos (sub_pos.mpr hxb)]
        · rw [hccdf_hi x ⟨hbx, hx1⟩, sub_self, abs_zero,
            Set.indicator_of_notMem (fun (h : x ∈ Ioo a b) ↦ hbx.not_gt h.2)]
    have hsub_ab : Ioo a b ⊆ Ioc (0 : ℝ) 1 :=
      fun x hx ↦ ⟨ha_pos.trans hx.1, hx.2.le.trans hb_le⟩
    have hid_ab : IntervalIntegrable (fun x : ℝ ↦ x) volume a b :=
      Continuous.intervalIntegrable (u := fun x : ℝ ↦ x) continuous_id _ _
    rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub_ab,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_sub intervalIntegrable_const hid_ab,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    have hcalc : (b - a) * b - (b ^ 2 - a ^ 2) / 2 = (δ + ε) ^ 2 / 2 := by dsimp [a, b]; ring
    rw [hcalc]
    have hsq : (δ + ε) ^ 2 ≤ 2 * r := by
      calc (δ + ε) ^ 2 ≤ (Real.sqrt (2 * r)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hδ_le_s 2
        _ = 2 * r := Real.sq_sqrt (by linarith)
    linarith
  refine ⟨P, ⟨hP_unit, hdist⟩, ?_⟩
  rw [postedRevenue_def, hleft]
  have h1b : 1 - b ≤ max (1 - p - Real.sqrt (2 * r)) 0 + ε := by
    dsimp [b, δ]
    rcases le_total (1 - p) (Real.sqrt (2 * r) - ε) with hle | hge
    · rw [min_eq_left hle]; linarith [le_max_right (1 - p - Real.sqrt (2 * r)) 0]
    · rw [min_eq_right hge]; linarith [le_max_left (1 - p - Real.sqrt (2 * r)) 0]
  have hmul : p * (1 - b) ≤ p * (max (1 - p - Real.sqrt (2 * r)) 0 + ε) :=
    mul_le_mul_of_nonneg_left h1b hp0.le
  nlinarith

/-- Closed-form worst-case expected revenue of a deterministic posted price `p ∈ [0, 1]` over
`wassersteinBall uniformUnitDist r`:
`roWorstCaseRev uniformUnitDist r (postedPriceMech p) = p * max (1 - p - √(2r)) 0`. -/
theorem roWorstCaseRev_uniformUnitDist_postedPriceMech {p r : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    roWorstCaseRev uniformUnitDist r (postedPriceMech p) =
      p * max (1 - p - Real.sqrt (2 * r)) 0 := by
  have hbdd : BddBelow ((fun P ↦ (postedPriceMech p).expectedRevenue P) ''
      wassersteinBall uniformUnitDist r) :=
    bddBelow_expectedRevenue_ball (isZeroNormalized_postedPriceMech hp).1
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · rw [roWorstCaseRev_def, zero_mul]
      refine (csInf_le hbdd ⟨uniformUnitDist,
        self_mem_wassersteinBall isUnitDist_uniformUnitDist hr, rfl⟩).trans_eq ?_
      dsimp only
      rw [expectedRevenue_postedPriceMech, postedRevenue_def, zero_mul]
    · rcases eq_or_lt_of_le hr with rfl | hr0
      · rw [roWorstCaseRev_def]
        refine (csInf_le hbdd ⟨uniformUnitDist,
          self_mem_wassersteinBall isUnitDist_uniformUnitDist le_rfl, rfl⟩).trans_eq ?_
        dsimp only
        rw [expectedRevenue_postedPriceMech, postedRevenue_def,
          leftCcdf_uniformUnitDist_of_mem_Icc hp, mul_zero, Real.sqrt_zero, sub_zero,
          max_eq_left (sub_nonneg.mpr hp.2)]
      · refine le_of_forall_pos_le_add fun η hη ↦ ?_
        obtain ⟨P, hP, hle⟩ := exists_ball_postedRevenue_le_uniformUnitDist hp0 hp.2 hr0 hη
        rw [roWorstCaseRev_def]
        exact (csInf_le hbdd
          ⟨P, hP, by dsimp only; rw [expectedRevenue_postedPriceMech]⟩).trans hle
  · rw [roWorstCaseRev_def]
    refine le_csInf ⟨_, uniformUnitDist,
      self_mem_wassersteinBall isUnitDist_uniformUnitDist hr, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    rw [expectedRevenue_postedPriceMech]
    exact roWorstCaseRev_uniformUnitDist_postedPriceMech_ge hp hP

/-- **Optimal deterministic posted price under RO for `uniformUnitDist` (Lemma 2)**:
for `0 ≤ r ≤ 1 / 2`, the price $p_{RO}^{PP} = (1 - \sqrt{2r}) / 2 \in [0, 1]$ maximizes
`p ↦ roWorstCaseRev uniformUnitDist r (postedPriceMech p)` over `p ∈ [0, 1]`, with optimal
worst-case posted-price revenue $(1 - \sqrt{2r})^2 / 4$ (and is the unique maximizer whenever
`r < 1 / 2`). -/
theorem roOptimalPP_uniformUnitDist {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    let pRO := (1 - Real.sqrt (2 * r)) / 2
    pRO ∈ Icc (0 : ℝ) 1 ∧
    roWorstCaseRev uniformUnitDist r (postedPriceMech pRO) = (1 - Real.sqrt (2 * r)) ^ 2 / 4 ∧
    (∀ p ∈ Icc (0 : ℝ) 1,
      roWorstCaseRev uniformUnitDist r (postedPriceMech p) ≤ (1 - Real.sqrt (2 * r)) ^ 2 / 4) ∧
    (r < 1 / 2 → ∀ p ∈ Icc (0 : ℝ) 1, p ≠ pRO →
      roWorstCaseRev uniformUnitDist r (postedPriceMech p) < (1 - Real.sqrt (2 * r)) ^ 2 / 4) := by
  set s := Real.sqrt (2 * r)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by rw [Real.sqrt_le_left zero_le_one]; linarith
  have hp_mem : (1 - s) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hval : roWorstCaseRev uniformUnitDist r (postedPriceMech ((1 - s) / 2)) =
      (1 - s) ^ 2 / 4 := by
    rw [roWorstCaseRev_uniformUnitDist_postedPriceMech hp_mem hr0,
      max_eq_left (by linarith)]
    ring
  refine ⟨hp_mem, hval, fun p hp ↦ ?_, fun hr_lt p hp hne ↦ ?_⟩
  · rw [roWorstCaseRev_uniformUnitDist_postedPriceMech hp hr0]
    rcases le_total (1 - p - s) 0 with hle | hge
    · rw [max_eq_right hle, mul_zero]; positivity
    · rw [max_eq_left hge]; nlinarith [sq_nonneg (p - (1 - s) / 2)]
  · have hs_lt : s < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
    rw [roWorstCaseRev_uniformUnitDist_postedPriceMech hp hr0]
    rcases le_total (1 - p - s) 0 with hle | hge
    · rw [max_eq_right hle, mul_zero]; positivity
    · rw [max_eq_left hge]
      have hsq_pos : 0 < (p - (1 - s) / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith

/-! ### 3. Equivalence between RO and RS frameworks (Theorem 4) -/

/-- Equivalent RS revenue target
$\tau^{\sf Equiv}(r) = \Pi_{RO}^*(r) + r \cdot \alpha(P_0, r)$ associated with Wasserstein
ambiguity radius `r`. -/
noncomputable def tauEquiv (P₀ : Measure ℝ) (r : ℝ) : ℝ :=
  roOptimalRev P₀ r + r * roOptimalAlpha P₀ r

/-- Definitional unfolding of `tauEquiv`. -/
theorem tauEquiv_def (P₀ : Measure ℝ) (r : ℝ) :
    tauEquiv P₀ r = roOptimalRev P₀ r + r * roOptimalAlpha P₀ r := by
  rfl

/-- Under a `DisjointIsoIntervals` decomposition at `roOptimalRev P₀ r`,
$\tau^{\sf Equiv}(r) = \Pi_{RO}^*(r) + r / \sum_j \ln(w_j / u_j)$. -/
theorem tauEquiv_eq_closed_form {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀)
    (D : DisjointIsoIntervals P₀ (roOptimalRev P₀ r)) :
    tauEquiv P₀ r = roOptimalRev P₀ r + r / ∑ j : Fin D.J, Real.log (D.w j / D.u j) := by
  have hα := (roOptimalMech_closed_form hP₀ hr0 hrmu D).1
  rw [tauEquiv_def, hα, mul_one_div]

/-- **Theorem 4 (`Prop_Connection`, forward direction) — Equivalence from RO to RS**:
for every reference distribution `P₀` supported on `[0, 1]` and ambiguity radius
`0 < r < distMean P₀`, setting `τ = tauEquiv P₀ r`:
1. `0 < τ < maxPostedRevenue P₀`;
2. the optimal RS fragility satisfies `rsOptimalFragility P₀ τ = roOptimalAlpha P₀ r`;
3. the optimal RS and RO mechanisms coincide:
   `optimalDirectMech P₀ (rsOptimalFragility P₀ τ) = roOptimalMech P₀ r`. -/
theorem thm_ro_rs_equivalence {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀) :
    let τ := tauEquiv P₀ r
    τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) ∧
    rsOptimalFragility P₀ τ = roOptimalAlpha P₀ r ∧
    optimalDirectMech P₀ (rsOptimalFragility P₀ τ) = roOptimalMech P₀ r := by
  have := hP₀.isProbabilityMeasure
  set α := roOptimalAlpha P₀ r
  have hpi := roMaxPostedRev_mem_Ioo hP₀ hr0 hrmu
  have hα := roOptimalAlpha_pos hP₀ hr0 hrmu
  have hro_eq := (roOptimalRev_eq_roMaxPostedRev hP₀ hr0 hrmu).2.2.1
  have hpi_star : piStar P₀ α = roMaxPostedRev P₀ r := piStar_roOptimalAlpha_eq hP₀ hr0 hrmu
  have htau_eq : tauEquiv P₀ r = minFragilityAdjRev P₀ α := by
    rw [tauEquiv_def, hro_eq, ← fragilityAdjRev_piStar hP₀ α, fragilityAdjRev_def, hpi_star,
      isoRevDist_roMaxPostedRev_eq hP₀ hr0.le hrmu.le, mul_comm r α]
  have htau_pos : 0 < tauEquiv P₀ r := by
    rw [tauEquiv_def, hro_eq]
    exact add_pos hpi.1 (mul_pos hr0 hα)
  have htau_lt : tauEquiv P₀ r < maxPostedRevenue P₀ := by
    have hle := minFragilityAdjRev_le_maxPostedRevenue hP₀ α
    rw [← htau_eq] at hle
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hmax_min : IsMinOn (fun pi ↦ fragilityAdjRev P₀ pi α)
        (Icc (0 : ℝ) (maxPostedRevenue P₀)) (maxPostedRevenue P₀) := by
      intro y hy
      change fragilityAdjRev P₀ (maxPostedRevenue P₀) α ≤ fragilityAdjRev P₀ y α
      have htop : fragilityAdjRev P₀ (maxPostedRevenue P₀) α = maxPostedRevenue P₀ := by
        rw [fragilityAdjRev_def, isoRevDist_eq_zero_of_maxPostedRevenue_le hP₀ le_rfl,
          mul_zero, add_zero]
      rw [htop, ← heq, htau_eq, ← fragilityAdjRev_piStar hP₀ α]
      exact isMinOn_piStar hP₀ α hy
    have heq_pi : maxPostedRevenue P₀ = piStar P₀ α :=
      eq_piStar_of_isMinOn hP₀ hα ⟨maxPostedRevenue_nonneg P₀, le_rfl⟩ hmax_min
    rw [hpi_star] at heq_pi
    exact hpi.2.ne heq_pi.symm
  have hk_eq : rsOptimalFragility P₀ (tauEquiv P₀ r) = α := by
    obtain ⟨hk_pos, hk_val, _⟩ := minFragilityAdjRev_rsOptimalFragility hP₀ htau_pos htau_lt
    rcases lt_trichotomy (rsOptimalFragility P₀ (tauEquiv P₀ r)) α with hlt | heq | hgt
    · have hstrict := strictMono_minFragilityAdjRev_of_lt hP₀ hlt (htau_eq ▸ htau_lt)
      linarith
    · exact heq
    · have hstrict := strictMono_minFragilityAdjRev_of_lt hP₀ hgt (by rw [hk_val]; exact htau_lt)
      linarith
  refine ⟨⟨htau_pos, htau_lt⟩, hk_eq, ?_⟩
  rw [hk_eq, roOptimalMech_def]

/-- **Theorem 4 (`Prop_Connection`, converse direction) — Equivalence from RS to RO**:
for any revenue target `τ ∈ (0, maxPostedRevenue P₀)`, setting `k* = rsOptimalFragility P₀ τ` and
`r* = isoRevDist P₀ (piStar P₀ k*)`:
1. `0 < r* < distMean P₀`;
2. `roOptimalRev P₀ r* = piStar P₀ k*` and `optimalDirectMech P₀ k*` achieves the optimal RO
   worst-case revenue at radius `r*`;
3. under any `DisjointIsoIntervals` decomposition at `piStar P₀ k*`,
   `roOptimalAlpha P₀ r* = k*`, `tauEquiv P₀ r* = τ`, and
   `roOptimalMech P₀ r* = optimalDirectMech P₀ k*`. -/
theorem thm_rs_to_ro_equivalence {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ_lt : τ < maxPostedRevenue P₀) :
    let kstar := rsOptimalFragility P₀ τ
    let rstar := isoRevDist P₀ (piStar P₀ kstar)
    rstar ∈ Ioo (0 : ℝ) (distMean P₀) ∧
    roOptimalRev P₀ rstar = piStar P₀ kstar ∧
    roWorstCaseRev P₀ rstar (optimalDirectMech P₀ kstar) = roOptimalRev P₀ rstar ∧
    (Nonempty (DisjointIsoIntervals P₀ (piStar P₀ kstar)) →
      roOptimalAlpha P₀ rstar = kstar ∧
      tauEquiv P₀ rstar = τ ∧
      roOptimalMech P₀ rstar = optimalDirectMech P₀ kstar) := by
  have := hP₀.isProbabilityMeasure
  have hmax : 0 < maxPostedRevenue P₀ := hτ0.trans hτ_lt
  obtain ⟨hk_pos, hk_val, _⟩ := minFragilityAdjRev_rsOptimalFragility hP₀ hτ0 hτ_lt
  set kstar := rsOptimalFragility P₀ τ
  set pi := piStar P₀ kstar
  set rstar := isoRevDist P₀ pi
  have hpi_pos : 0 < pi := (piStar_pos_and_subdiff hP₀ hk_pos hmax).1
  have hpi_mem := piStar_mem_Icc hP₀ kstar
  have hr_pos : 0 < rstar :=
    isoRevDist_piStar_pos_of_lt_maxPostedRevenue hP₀ (by rw [hk_val]; exact hτ_lt)
  have hr_lt : rstar < distMean P₀ := by
    rw [← isoRevDist_zero hP₀]
    exact strictAntiOn_isoRevDist hP₀ ⟨le_rfl, maxPostedRevenue_nonneg P₀⟩ hpi_mem hpi_pos
  have hro_max : roMaxPostedRev P₀ rstar = pi :=
    (eq_roMaxPostedRev_of_isoRevDist_eq hP₀ hr_pos.le hr_lt hpi_mem rfl).symm
  have hro_rev : roOptimalRev P₀ rstar = pi := by
    rw [(roOptimalRev_eq_roMaxPostedRev hP₀ hr_pos hr_lt).2.2.1, hro_max]
  have hwc_eq : roWorstCaseRev P₀ rstar (optimalDirectMech P₀ kstar) = roOptimalRev P₀ rstar := by
    rw [hro_rev]
    have hzn := isZeroNormalized_optimalDirectMech hP₀ hk_pos hmax
    have hle_ub : roWorstCaseRev P₀ rstar (optimalDirectMech P₀ kstar) ≤ pi := by
      have hgr := (roOptimalRev_eq_roMaxPostedRev hP₀ hr_pos hr_lt).2.2.2
      rw [hro_max] at hgr
      exact hgr.2 ⟨optimalDirectMech P₀ kstar, hzn.1, rfl⟩
    refine le_antisymm hle_ub ?_
    rw [roWorstCaseRev_def]
    refine le_csInf ⟨_, P₀, self_mem_wassersteinBall hP₀ hr_pos.le, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    have hge := expectedRevenue_optimalDirectMech_add_ge hP₀ hP.1 hk_pos hmax
    rw [← fragilityAdjRev_piStar hP₀ kstar, fragilityAdjRev_def] at hge
    nlinarith [hP.2]
  refine ⟨⟨hr_pos, hr_lt⟩, hro_rev, hwc_eq, ?_⟩
  rintro ⟨D⟩
  have hα_eq : roOptimalAlpha P₀ rstar = kstar := by
    rw [roOptimalAlpha_def, hro_max, (disjointIsoIntervals_integrals D).1,
      (prop_optimalPi_closed_form hP₀ hk_pos hmax D).1, one_div_one_div]
  have htau_eq : tauEquiv P₀ rstar = τ := by
    rw [tauEquiv_def, hro_rev, hα_eq, ← hk_val, ← fragilityAdjRev_piStar hP₀ kstar,
      fragilityAdjRev_def, mul_comm rstar kstar]
  refine ⟨hα_eq, htau_eq, ?_⟩
  rw [roOptimalMech_def, hα_eq]

/-! ### 4. Low-valuation allocation comparison (Proposition 8) -/

/-- When `τ = roOptimalRev P₀ r` (`0 < r < distMean P₀`), the optimal RS worst-case revenue level
is strictly below the RO level: `piStar P₀ (rsOptimalFragility P₀ τ) < roOptimalRev P₀ r`. -/
theorem piStar_rsOptimalFragility_lt_roOptimalRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀) :
    piStar P₀ (rsOptimalFragility P₀ (roOptimalRev P₀ r)) < roOptimalRev P₀ r := by
  have hro_eq := (roOptimalRev_eq_roMaxPostedRev hP₀ hr0 hrmu).2.2.1
  have hτ := roMaxPostedRev_mem_Ioo hP₀ hr0 hrmu
  rw [← hro_eq] at hτ
  obtain ⟨hk_pos, hk_val, _⟩ := minFragilityAdjRev_rsOptimalFragility hP₀ hτ.1 hτ.2
  have hd_pos : 0 < isoRevDist P₀ (piStar P₀ (rsOptimalFragility P₀ (roOptimalRev P₀ r))) :=
    isoRevDist_piStar_pos_of_lt_maxPostedRevenue hP₀ (by rw [hk_val]; exact hτ.2)
  rw [← fragilityAdjRev_piStar hP₀, fragilityAdjRev_def] at hk_val
  nlinarith

/-- For any `DisjointIsoIntervals P₀ pi` at a level `pi < maxPostedRevenue P₀`, there is at least
one interval (`0 < D.J`). -/
theorem DisjointIsoIntervals.J_pos_of_lt_maxPostedRevenue {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {pi : ℝ} (hpi0 : 0 ≤ pi) (hpi_lt : pi < maxPostedRevenue P₀)
    (D : DisjointIsoIntervals P₀ pi) : 0 < D.J := by
  by_contra h0
  have hJ0 : D.J = 0 := Nat.eq_zero_of_not_pos h0
  have hd := (disjointIsoIntervals_integrals D).2.2
  have hsum0 : (∑ j : Fin D.J, ∫ x in D.u j..D.w j, ccdf P₀ x) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by have := j.2; omega
  have hlog0 : (∑ j : Fin D.J, Real.log (D.w j / D.u j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by have := j.2; omega
  rw [hsum0, hlog0, mul_zero, sub_zero] at hd
  exact (isoRevDist_pos_of_lt_maxPostedRevenue hP₀ hpi0 hpi_lt).ne' hd

/-- Strict monotonicity of the first iso-revenue left endpoint: if `0 < pi₁ < pi₂`, then
`D₁.u 0 < D₂.u 0` for any `DisjointIsoIntervals` decompositions `D₁` at `pi₁` and `D₂` at `pi₂`
with `0 < D₁.J` and `0 < D₂.J`. -/
theorem DisjointIsoIntervals.first_u_strictMono {P₀ : Measure ℝ}
    {pi₁ pi₂ : ℝ} (hpi1 : 0 < pi₁) (hpi_lt : pi₁ < pi₂)
    (D₁ : DisjointIsoIntervals P₀ pi₁) (hJ1 : 0 < D₁.J)
    (D₂ : DisjointIsoIntervals P₀ pi₂) (hJ2 : 0 < D₂.J) :
    D₁.u ⟨0, hJ1⟩ < D₂.u ⟨0, hJ2⟩ := by
  set u₂ := D₂.u ⟨0, hJ2⟩
  have hu₂_pos : 0 < u₂ := D₂.u_pos ⟨0, hJ2⟩
  have hu₂_lt_w₂ : u₂ < D₂.w ⟨0, hJ2⟩ := D₂.u_lt_w ⟨0, hJ2⟩
  have hccdf_u₂ : pi₂ / u₂ ≤ ccdf P₀ u₂ := by
    have htend_lhs : Tendsto (fun x : ℝ ↦ pi₂ / x) (𝓝[>] u₂) (𝓝 (pi₂ / u₂)) :=
      (tendsto_const_nhds.div tendsto_id hu₂_pos.ne').mono_left nhdsWithin_le_nhds
    have htend_rhs : Tendsto (ccdf P₀) (𝓝[>] u₂) (𝓝 (ccdf P₀ u₂)) := by
      have hrc : ContinuousWithinAt (ccdf P₀) (Ici u₂) u₂ := by
        have h := (continuousWithinAt_const (b := (1 : ℝ))).sub
          ((ProbabilityTheory.cdf P₀).right_continuous u₂)
        exact h.congr (fun x _ ↦ ccdf_def P₀ x) (ccdf_def P₀ u₂)
      exact hrc.tendsto.mono_left (nhdsWithin_mono u₂ Ioi_subset_Ici_self)
    have hev : ∀ᶠ x in 𝓝[>] u₂, pi₂ / x ≤ ccdf P₀ x := by
      filter_upwards [Ioo_mem_nhdsGT hu₂_lt_w₂] with x hx
      exact (D₂.strict_on_Ioo ⟨0, hJ2⟩ x hx).le
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hev
  let a := u₂ * (pi₁ / pi₂)
  have ha_pos : 0 < a := mul_pos hu₂_pos (div_pos hpi1 (hpi1.trans hpi_lt))
  have ha_lt_u₂ : a < u₂ := by
    have hrat : pi₁ / pi₂ < 1 := (div_lt_one (hpi1.trans hpi_lt)).mpr hpi_lt
    nlinarith
  let xmid := (a + u₂) / 2
  have hx_pos : 0 < xmid := by dsimp [xmid]; linarith
  have hx_lt_u₂ : xmid < u₂ := by dsimp [xmid]; linarith
  have ha_lt_x : a < xmid := by dsimp [xmid]; linarith
  have hx_lt_one : xmid < 1 := hx_lt_u₂.trans (hu₂_lt_w₂.trans_le (D₂.w_le_one ⟨0, hJ2⟩))
  have hstrict_mid : pi₁ / xmid < ccdf P₀ xmid := by
    have hpi2_div : pi₁ / xmid < pi₂ / u₂ := by
      rw [div_lt_div_iff₀ hx_pos hu₂_pos]
      have : pi₁ * u₂ = pi₂ * a := by
        dsimp [a]; field_simp [(hpi1.trans hpi_lt).ne']
      nlinarith [hpi1.trans hpi_lt]
    exact hpi2_div.trans_le (hccdf_u₂.trans (antitone_ccdf P₀ hx_lt_u₂.le))
  by_contra hge
  have hu1_ge : u₂ ≤ D₁.u ⟨0, hJ1⟩ := not_lt.mp hge
  have hout : ∀ j : Fin D₁.J, xmid ∉ Icc (D₁.u j) (D₁.w j) := by
    intro j hj
    rcases eq_or_lt_of_le (Nat.zero_le j.1) with h0 | hpos
    · have hj0 : j = ⟨0, hJ1⟩ := Fin.ext h0.symm
      rw [hj0] at hj
      linarith [hj.1]
    · have h0lt : (⟨0, hJ1⟩ : Fin D₁.J) < j := hpos
      have := (D₁.u_lt_w ⟨0, hJ1⟩).trans (D₁.w_lt_u_of_lt h0lt)
      linarith [hj.1]
  exact hstrict_mid.not_gt (D₁.le_outside xmid ⟨hx_pos, hx_lt_one⟩ hout)

/-- **Proposition 8 (`Prop_ComparisonU`) — Low-valuation allocation comparison between RS and RO**:
for any reference distribution `P₀` supported on `[0, 1]`, ambiguity radius `0 < r < distMean P₀`,
and target `τ = roOptimalRev P₀ r`, given a `DisjointIsoIntervals` decomposition `D_RO` at
`roOptimalRev P₀ r`:
1. `0 < D_RO.J`;
2. for every low-valuation buyer `v ≤ D_RO.u 0`,
   `(roOptimalMech P₀ r).q v = 0 ≤ (optimalDirectMech P₀ (rsOptimalFragility P₀ τ)).q v`;
3. for any `DisjointIsoIntervals` decomposition `D_RS` at `piStar P₀ (rsOptimalFragility P₀ τ)`,
   `0 < D_RS.J` and `D_RS.u 0 < D_RO.u 0` strictly (so buyers with `v ∈ (D_RS.u 0, D_RO.u 0]`
   receive strictly positive winning probability under RS and zero under RO). -/
theorem prop_comparisonU {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀)
    (D_RO : DisjointIsoIntervals P₀ (roOptimalRev P₀ r)) :
    let τ := roOptimalRev P₀ r
    let kRS := rsOptimalFragility P₀ τ
    ∃ hJ_RO : 0 < D_RO.J,
      (∀ v ≤ D_RO.u ⟨0, hJ_RO⟩,
        (roOptimalMech P₀ r).q v = 0 ∧
        (roOptimalMech P₀ r).q v ≤ (optimalDirectMech P₀ kRS).q v) ∧
      (∀ D_RS : DisjointIsoIntervals P₀ (piStar P₀ kRS),
        ∃ hJ_RS : 0 < D_RS.J, D_RS.u ⟨0, hJ_RS⟩ < D_RO.u ⟨0, hJ_RO⟩) := by
  have := hP₀.isProbabilityMeasure
  have hro_eq := (roOptimalRev_eq_roMaxPostedRev hP₀ hr0 hrmu).2.2.1
  have hτ := roMaxPostedRev_mem_Ioo hP₀ hr0 hrmu
  rw [← hro_eq] at hτ
  have hmax : 0 < maxPostedRevenue P₀ := hτ.1.trans hτ.2
  have hJ_RO : 0 < D_RO.J :=
    D_RO.J_pos_of_lt_maxPostedRevenue hP₀ hτ.1.le hτ.2
  obtain ⟨hk_pos, hk_val, _⟩ := minFragilityAdjRev_rsOptimalFragility hP₀ hτ.1 hτ.2
  have hpiRS_lt : piStar P₀ (rsOptimalFragility P₀ (roOptimalRev P₀ r)) < roOptimalRev P₀ r :=
    piStar_rsOptimalFragility_lt_roOptimalRev hP₀ hr0 hrmu
  have hpiRS_pos : 0 < piStar P₀ (rsOptimalFragility P₀ (roOptimalRev P₀ r)) :=
    (piStar_pos_and_subdiff hP₀ hk_pos hmax).1
  refine ⟨hJ_RO, fun v hv ↦ ?_, fun D_RS ↦ ?_⟩
  · have hv_all : ∀ i : Fin D_RO.J, v ≤ D_RO.u i := by
      intro i
      rcases eq_or_lt_of_le (Nat.zero_le i.1) with h0 | hpos
      · rw [show i = ⟨0, hJ_RO⟩ from Fin.ext h0.symm]; exact hv
      · exact hv.trans ((D_RO.u_lt_w ⟨0, hJ_RO⟩).trans (D_RO.w_lt_u_of_lt hpos)).le
    have hqRO : (roOptimalMech P₀ r).q v = 0 :=
      ((roOptimalMech_closed_form hP₀ hr0 hrmu D_RO).2.2.1 v hv_all).1
    have hqRS_nn : 0 ≤ (optimalDirectMech P₀ (rsOptimalFragility P₀ (roOptimalRev P₀ r))).q v := by
      rw [optimalDirectMech_def, randomizedPriceMech_q]
      exact measureReal_nonneg
    exact ⟨hqRO, hqRO.symm ▸ hqRS_nn⟩
  · have hJ_RS : 0 < D_RS.J :=
      D_RS.J_pos_of_lt_maxPostedRevenue hP₀ hpiRS_pos.le (hpiRS_lt.trans hτ.2)
    exact ⟨hJ_RS, D_RS.first_u_strictMono hpiRS_pos hpiRS_lt hJ_RS D_RO hJ_RO⟩

end Papers.arxiv_2605_17741
