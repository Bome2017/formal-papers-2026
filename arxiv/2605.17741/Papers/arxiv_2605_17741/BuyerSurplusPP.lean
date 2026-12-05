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

public import Papers.arxiv_2605_17741.ROEquivalence
public import PaperLib.Probability.Distributions.TruncatedNormalLimit

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Buyer Surplus Dominance: Optimal RS Mechanism vs. Deterministic Posted Pricing

Formalization of Theorem 3 (`Thm_comparison_opt_pp_bs`) and Example 4 (`exap-exponential-opt-PP`)
of Ma, Long, and Lu, *From Optimization to Satisficing: Robust Screening under Distributional
Ambiguity* (`arXiv:2605.17741`), under standard Lean axioms.

## Main results

- `regularDisjointIsoIntervals`, `rsPPOptPrice`, `existsUnique_isRSPPFeasible_opt`,
  `isRSPPFeasible_opt_characterization`, `optimalRS_regular_characterization`,
  `rsPPOptPrice_div_integral_one_sub_q`: regular-distribution bridge and average-CCDF ratio.
- `thm_buyerSurplus_opt_vs_pp_regular`: **Theorem 3 (Part 1)** — threshold buyer surplus dominance
  on `[0, 1]` (the paper prints `[q_{RS}^{PP}, 1]` for `[p_{RS}^{PP}, 1]`, matching its proof).
- `powerUnitDist`, `isRegularDist_powerUnitDist`, `average_ccdf_powerUnitDist_eq`,
  `thm_buyerSurplus_opt_vs_pp_power`: **Theorem 3 (Part 2)** — universal dominance for
  $P_0(x) = x^\alpha$ ($\alpha \ge 1$).
- `truncExpUnitDist`, `truncExpUnitDist_eq_truncatedExpMeasure`, `isRegularDist_truncExpUnitDist`,
  `strictMonoOn_average_ccdf_truncExpUnitDist`,
  `exap_exponential_pp_higher_buyerSurplus_of_mem_Ioo`,
  `exap_exponential_pp_higher_buyerSurplus`: **Example 4** — strict reversal at $v = 1$ under
  $P_0(x) = (1 - e^{-x}) / (1 - e^{-1})$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2605_17741

/-! ### 1. Regular-distribution bridge: RS and RS-PP identities -/

private lemma isoRev_endpoints_of_regular {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    0 < isoRevLower P₀ c ∧ isoRevLower P₀ c < isoRevUpper P₀ c ∧ isoRevUpper P₀ c < 1 ∧
      isoRevLower P₀ c * ccdf P₀ (isoRevLower P₀ c) = c ∧
      isoRevUpper P₀ c * ccdf P₀ (isoRevUpper P₀ c) = c := by
  have := hreg.choose_spec.isUnitDist.isProbabilityMeasure; have := hreg.choose_spec.noAtoms
  obtain ⟨_, p₀, _, hp₀_eq, _, _, hchar⟩ := isoRev_characterization_of_isRegularDist hreg
  obtain ⟨hu, hw, _, hRu, hRw, -⟩ := hchar c ⟨hc.1.le, hc.2.le⟩
  have hu0 : 0 < isoRevLower P₀ c := lt_of_le_of_ne hu.1 fun h ↦ by
    rw [← h, postedRevenue_def, zero_mul] at hRu; linarith [hc.1]
  have hw1 : isoRevUpper P₀ c < 1 := lt_of_le_of_ne hw.2 fun h ↦ by
    rw [h, postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
      ccdf_eq_zero_of_one_le hreg.choose_spec.isUnitDist le_rfl, mul_zero] at hRw; linarith [hc.1]
  have huw : isoRevLower P₀ c < isoRevUpper P₀ c :=
    (lt_of_le_of_ne hu.2 fun h ↦ by rw [h, hp₀_eq] at hRu; linarith [hc.2]).trans
      (lt_of_le_of_ne hw.1 fun h ↦ by rw [← h, hp₀_eq] at hRw; linarith [hc.2])
  rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms] at hRu hRw
  exact ⟨hu0, huw, hw1, hRu, hRw⟩

private lemma isoRev_monotone_of_regular {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) (hc₂ : c₂ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀))
    (hc12 : c₁ < c₂) :
    isoRevLower P₀ c₁ < isoRevLower P₀ c₂ ∧ isoRevUpper P₀ c₂ < isoRevUpper P₀ c₁ ∧
      isoRevUpper P₀ c₂ / isoRevLower P₀ c₂ < isoRevUpper P₀ c₁ / isoRevLower P₀ c₁ := by
  obtain ⟨_, p₀, hp₀, _, hmono, hanti, hchar⟩ := isoRev_characterization_of_isRegularDist hreg
  have h1 := hchar c₁ ⟨hc₁.1.le, hc₁.2.le⟩; have h2 := hchar c₂ ⟨hc₂.1.le, hc₂.2.le⟩
  have hlt_u : isoRevLower P₀ c₁ < isoRevLower P₀ c₂ := by_contra fun h ↦
    hc12.not_ge (h1.2.2.2.1 ▸ h2.2.2.2.1 ▸ hmono.monotoneOn h2.1 h1.1 (not_lt.mp h))
  have hlt_w : isoRevUpper P₀ c₂ < isoRevUpper P₀ c₁ := by_contra fun h ↦
    hc12.not_ge (h1.2.2.2.2.1 ▸ h2.2.2.2.2.1 ▸ hanti.antitoneOn h1.2.1 h2.2.1 (not_lt.mp h))
  have hu₁ := (isoRev_endpoints_of_regular hreg hc₁).1
  exact ⟨hlt_u, hlt_w, (div_lt_div_iff₀ (hu₁.trans hlt_u) hu₁).mpr
    (by nlinarith [hp₀.1.trans_le h2.2.1.1])⟩

/-- Single-interval `DisjointIsoIntervals` decomposition on `[isoRevLower P₀ pi, isoRevUpper P₀ pi]`
for any Myerson-regular distribution `P₀` and `pi ∈ (0, maxPostedRevenue P₀)`. -/
noncomputable def regularDisjointIsoIntervals {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {pi : ℝ}
    (hpi : pi ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) : DisjointIsoIntervals P₀ pi where
  J := 1; u _ := isoRevLower P₀ pi; w _ := isoRevUpper P₀ pi
  u_pos _ := (isoRev_endpoints_of_regular hreg hpi).1
  u_lt_w _ := (isoRev_endpoints_of_regular hreg hpi).2.1
  w_le_one _ := (isoRev_endpoints_of_regular hreg hpi).2.2.1.le
  w_lt_next_u _ hj := by omega
  strict_on_Ioo _ x hx := by
    have := hreg.choose_spec.isUnitDist.isProbabilityMeasure; have := hreg.choose_spec.noAtoms
    obtain ⟨_, p₀, _, _, hmono, hanti, hchar⟩ := isoRev_characterization_of_isRegularDist hreg
    obtain ⟨hu, hw, _, hRu, hRw, -⟩ := hchar pi ⟨hpi.1.le, hpi.2.le⟩
    have hx0 := (isoRev_endpoints_of_regular hreg hpi).1.trans hx.1
    rw [div_lt_iff₀ hx0, mul_comm, ← leftCcdf_eq_ccdf_of_noAtoms P₀, ← postedRevenue_def]
    exact (le_total x p₀).elim (fun h ↦ hRu ▸ hmono hu ⟨hx0.le, h⟩ hx.1)
      (fun h ↦ hRw ▸ hanti ⟨h, hx.2.le.trans hw.2⟩ hw hx.2)
  le_outside x hx hout := by
    have := hreg.choose_spec.isUnitDist.isProbabilityMeasure; have := hreg.choose_spec.noAtoms
    obtain ⟨_, _, _, _, hmono, hanti, hchar⟩ := isoRev_characterization_of_isRegularDist hreg
    obtain ⟨hu, hw, _, hRu, hRw, -⟩ := hchar pi ⟨hpi.1.le, hpi.2.le⟩
    rw [lt_div_iff₀ hx.1, mul_comm, ← leftCcdf_eq_ccdf_of_noAtoms P₀, ← postedRevenue_def]
    exact (not_and_or.mp (hout ⟨0, Nat.zero_lt_one⟩)).elim
      (fun h ↦ hRu ▸ hmono ⟨hx.1.le, (not_le.mp h).le.trans hu.2⟩ hu (not_le.mp h))
      (fun h ↦ hRw ▸ hanti hw ⟨hw.1.trans (not_le.mp h).le, hx.2.le⟩ (not_le.mp h))

/-- `regularDisjointIsoIntervals` has `J = 1`. -/
@[simp] theorem regularDisjointIsoIntervals_J {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {pi : ℝ}
    (hpi : pi ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    (regularDisjointIsoIntervals hreg hpi).J = 1 := by rfl

/-- The left endpoint of `regularDisjointIsoIntervals` is `isoRevLower P₀ pi`. -/
@[simp] theorem regularDisjointIsoIntervals_u {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {pi : ℝ}
    (hpi : pi ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀))
    (j : Fin (regularDisjointIsoIntervals hreg hpi).J) :
    (regularDisjointIsoIntervals hreg hpi).u j = isoRevLower P₀ pi := by rfl

/-- The right endpoint of `regularDisjointIsoIntervals` is `isoRevUpper P₀ pi`. -/
@[simp] theorem regularDisjointIsoIntervals_w {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {pi : ℝ}
    (hpi : pi ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀))
    (j : Fin (regularDisjointIsoIntervals hreg hpi).J) :
    (regularDisjointIsoIntervals hreg hpi).w j = isoRevUpper P₀ pi := by rfl

/-- Canonical optimal RS-PP posted price $p_{RS}^{PP}(\tau)$. -/
noncomputable def rsPPOptPrice (P₀ : Measure ℝ) (τ : ℝ) : ℝ :=
  sInf {p : ℝ | IsRSPPFeasible P₀ τ p (rsPPOptimalFragility P₀ τ)}

/-- Definitional unfolding of `rsPPOptPrice`. -/
theorem rsPPOptPrice_def (P₀ : Measure ℝ) (τ : ℝ) :
    rsPPOptPrice P₀ τ = sInf {p : ℝ | IsRSPPFeasible P₀ τ p (rsPPOptimalFragility P₀ τ)} := by rfl

/-- Iso-revenue characterization of the optimal RS-PP price under `IsRegularDist P₀`. -/
theorem isRSPPFeasible_opt_characterization {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {τ pPP : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀))
    (hpPP : IsRSPPFeasible P₀ τ pPP (rsPPOptimalFragility P₀ τ)) :
    let kPP := rsPPOptimalFragility P₀ τ
    0 < kPP ∧ ∃ cPP ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀),
      pPP = isoRevLower P₀ cPP ∧ isoRevUpper P₀ cPP / pPP = (kPP + 1) / kPP ∧
      0 < pPP ∧ pPP < isoRevUpper P₀ cPP ∧ isoRevUpper P₀ cPP < 1 ∧
      kPP = pPP / (isoRevUpper P₀ cPP - pPP) ∧
      τ = (pPP / (isoRevUpper P₀ cPP - pPP)) * ∫ x in pPP..isoRevUpper P₀ cPP, ccdf P₀ x := by
  have hP₀ := hreg.choose_spec.isUnitDist; set kPP := rsPPOptimalFragility P₀ τ
  have hkPP : 0 < kPP := hpPP.2.1
  have hτ_eq := ppMaxFragilityAdjRev_rsPPOptimalFragility hP₀ hτ.1 hτ.2
  obtain ⟨cPP, ⟨hcPP, hrat⟩, -⟩ := existsUnique_isoRevRatio_eq hreg hkPP
  obtain ⟨-, hstrict, hsup, hint⟩ :=
    unique_max_ppFragilityAdjRev_of_isRegularDist hreg hkPP hcPP hrat
  have hp_eq : pPP = isoRevLower P₀ cPP := by
    rw [isRSPPFeasible_iff_le_ppFragilityAdjRev hP₀] at hpPP
    exact by_contra fun hne ↦ by linarith [hstrict pPP hpPP.1 hne, hsup, hτ_eq, hpPP.2.2]
  obtain ⟨hu_pos, hu_lt_w, hw_lt1, -, -⟩ := isoRev_endpoints_of_regular hreg hcPP
  have hk_eq : kPP = isoRevLower P₀ cPP / (isoRevUpper P₀ cPP - isoRevLower P₀ cPP) := by
    rw [eq_div_iff (sub_pos.mpr hu_lt_w).ne']
    linarith [(div_eq_div_iff hu_pos.ne' hkPP.ne').mp hrat]
  exact ⟨hkPP, cPP, hcPP, hp_eq, hp_eq ▸ hrat, hp_eq ▸ hu_pos, hp_eq ▸ hu_lt_w, hw_lt1,
    hp_eq ▸ hk_eq, by rw [hp_eq, ← hk_eq, ← hint, hτ_eq]⟩

/-- Uniqueness and existence of the optimal RS-PP posted price under `IsRegularDist P₀`. -/
theorem existsUnique_isRSPPFeasible_opt {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    ∃! p, IsRSPPFeasible P₀ τ p (rsPPOptimalFragility P₀ τ) := by
  obtain ⟨p₀, hp₀⟩ := (isLeast_rsPPOptimalFragility hreg.choose_spec.isUnitDist hτ.1 hτ.2).1
  refine ⟨p₀, hp₀, fun p hp ↦ ?_⟩
  obtain ⟨hkPP, c₁, hc₁, hp₁, hrat₁, -⟩ := isRSPPFeasible_opt_characterization hreg hτ hp
  obtain ⟨-, c₂, hc₂, hp₂, hrat₂, -⟩ := isRSPPFeasible_opt_characterization hreg hτ hp₀
  obtain ⟨_, _, huniq⟩ := existsUnique_isoRevRatio_eq hreg hkPP
  rw [hp₁, hp₂, (huniq c₁ ⟨hc₁, hp₁ ▸ hrat₁⟩).trans (huniq c₂ ⟨hc₂, hp₂ ▸ hrat₂⟩).symm]

/-- `rsPPOptPrice P₀ τ` is RS-PP-feasible at `rsPPOptimalFragility P₀ τ`. -/
theorem isRSPPFeasible_rsPPOptPrice {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    IsRSPPFeasible P₀ τ (rsPPOptPrice P₀ τ) (rsPPOptimalFragility P₀ τ) := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_isRSPPFeasible_opt hreg hτ
  rw [rsPPOptPrice_def, show {q : ℝ | IsRSPPFeasible P₀ τ q (rsPPOptimalFragility P₀ τ)} = {p} from
    Set.ext fun q ↦ ⟨huniq q, fun hq ↦ hq.symm ▸ hp⟩, csInf_singleton]; exact hp

/-- Any optimal RS-PP price under `IsRegularDist P₀` equals `rsPPOptPrice P₀ τ`. -/
theorem eq_rsPPOptPrice_of_isRSPPFeasible {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {τ p : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀))
    (hp : IsRSPPFeasible P₀ τ p (rsPPOptimalFragility P₀ τ)) : p = rsPPOptPrice P₀ τ :=
  ((existsUnique_isRSPPFeasible_opt hreg hτ).unique hp (isRSPPFeasible_rsPPOptPrice hreg hτ))

/-- Closed-form characterization of the optimal RS mechanism `M_RS` under `IsRegularDist P₀`. -/
theorem optimalRS_regular_characterization {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    let kRS := rsOptimalFragility P₀ τ; let M_RS := optimalDirectMech P₀ kRS
    let cRS := piStar P₀ kRS; let uRS := isoRevLower P₀ cRS; let wRS := isoRevUpper P₀ cRS
    0 < kRS ∧ cRS ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) ∧
      0 < uRS ∧ uRS < wRS ∧ wRS < 1 ∧ Real.log (wRS / uRS) = 1 / kRS ∧ M_RS.q 1 = 1 ∧
      (∫ x in (0 : ℝ)..1, (1 - M_RS.q x)) = M_RS.m 1 ∧ M_RS.m 1 = kRS * (wRS - uRS) ∧
      M_RS.m 1 = (wRS - uRS) / Real.log (wRS / uRS) ∧
      τ = (∫ x in uRS..wRS, ccdf P₀ x) / Real.log (wRS / uRS) := by
  intro kRS M_RS cRS uRS wRS
  have hP₀ := hreg.choose_spec.isUnitDist; have hmax : 0 < maxPostedRevenue P₀ := hτ.1.trans hτ.2
  obtain ⟨hkRS, hmin_eq, -⟩ := minFragilityAdjRev_rsOptimalFragility hP₀ hτ.1 hτ.2
  have hcRS : cRS ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) := by
    have hf := fragilityAdjRev_piStar hP₀ kRS; rw [hmin_eq, fragilityAdjRev_def] at hf
    exact ⟨(piStar_pos_and_subdiff hP₀ hkRS hmax).1,
      by linarith [hτ.2, mul_nonneg hkRS.le (isoRevDist_nonneg P₀ cRS)]⟩
  let D := regularDisjointIsoIntervals hreg hcRS
  obtain ⟨hu_pos, hu_lt_w, hw_lt1, -, -⟩ := isoRev_endpoints_of_regular hreg hcRS
  obtain ⟨hlog_s, hrho_s⟩ := prop_optimalPi_closed_form hP₀ hkRS hmax D
  obtain ⟨-, -, -, -, hq1, hm1⟩ := thm_optimalRS_mechanism hP₀ hτ.1 hτ.2 D
  have hlog : Real.log (wRS / uRS) = 1 / kRS := by simpa [D] using hlog_s
  have hrho : τ = kRS * ∫ x in uRS..wRS, ccdf P₀ x := hmin_eq ▸ by simpa [D] using hrho_s
  have hm1' : M_RS.m 1 = kRS * (wRS - uRS) := by simpa [D] using hm1
  have hzn := isZeroNormalized_optimalDirectMech hP₀ hkRS hmax
  have hsurp1 := hzn.buyerSurplus_eq_integral ⟨zero_le_one, le_rfl⟩
  rw [DirectMechanism.buyerSurplus_def, hq1, one_mul] at hsurp1
  have hint : ∫ x in (0 : ℝ)..1, (1 - M_RS.q x) = M_RS.m 1 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
        ((hzn.1.monotoneOn_q.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, ← hsurp1]; ring
  refine ⟨hkRS, hcRS, hu_pos, hu_lt_w, hw_lt1, hlog, hq1, hint, hm1', ?_, ?_⟩ <;>
    (rw [hlog, one_div, div_inv_eq_mul, mul_comm]; first | exact hm1' | exact hrho)

/-- Master average-CCDF ratio identity and strict ordering `cRS < cPP`, `uRS < pPP < wPP < wRS`
under `IsRegularDist P₀`. -/
theorem rsPPOptPrice_div_integral_one_sub_q {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {τ pPP : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀))
    (hpPP : IsRSPPFeasible P₀ τ pPP (rsPPOptimalFragility P₀ τ)) :
    let kRS := rsOptimalFragility P₀ τ; let M_RS := optimalDirectMech P₀ kRS
    let cRS := piStar P₀ kRS; let uRS := isoRevLower P₀ cRS; let wRS := isoRevUpper P₀ cRS
    ∃ cPP ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀),
      cRS < cPP ∧ pPP = isoRevLower P₀ cPP ∧
      uRS < pPP ∧ pPP < isoRevUpper P₀ cPP ∧ isoRevUpper P₀ cPP < wRS ∧
      0 < (∫ x in pPP..isoRevUpper P₀ cPP, ccdf P₀ x) / (isoRevUpper P₀ cPP - pPP) ∧
      pPP / (∫ x in (0 : ℝ)..1, (1 - M_RS.q x)) =
        ((∫ x in uRS..wRS, ccdf P₀ x) / (wRS - uRS)) /
        ((∫ x in pPP..isoRevUpper P₀ cPP, ccdf P₀ x) / (isoRevUpper P₀ cPP - pPP)) := by
  intro kRS M_RS cRS uRS wRS
  obtain ⟨hkRS, hcRS, huRS_pos, huRS_lt_wRS, -, hlog_eq, -, hint_1sub, -, hm1_log, hτ_RS⟩ :=
    optimalRS_regular_characterization hreg hτ
  obtain ⟨hkPP, cPP, hcPP, hpPP_eq, hratPP, hpPP_pos, hpPP_lt_wPP, -, -, hτ_PP⟩ :=
    isRSPPFeasible_opt_characterization hreg hτ hpPP
  have hrat_lt : isoRevUpper P₀ cPP / isoRevLower P₀ cPP < wRS / uRS := by
    rw [← hpPP_eq, hratPP, ← Real.exp_log (div_pos (huRS_pos.trans huRS_lt_wRS) huRS_pos), hlog_eq,
      add_div, div_self hkPP.ne']
    linarith [one_div_le_one_div_of_le hkRS (rsOptimalFragility_le_rsPPOptimalFragility
      ⟨rsPPOptimalFragility P₀ τ, pPP, hpPP⟩), Real.add_one_lt_exp (div_pos one_pos hkRS).ne']
  have hcRS_lt : cRS < cPP := by_contra fun h ↦ (eq_or_lt_of_le (not_lt.mp h)).elim
    (fun heq ↦ lt_irrefl _ (heq ▸ hrat_lt))
    (fun hlt ↦ hrat_lt.not_gt (isoRev_monotone_of_regular hreg hcPP hcRS hlt).2.2)
  obtain ⟨hu_lt, hw_lt, -⟩ := isoRev_monotone_of_regular hreg hcRS hcPP hcRS_lt
  have hlog_pos : 0 < Real.log (wRS / uRS) := by rw [hlog_eq]; positivity
  have hdwRS : 0 < wRS - uRS := sub_pos.mpr huRS_lt_wRS
  have hdwPP : 0 < isoRevUpper P₀ cPP - pPP := sub_pos.mpr hpPP_lt_wPP
  have h1 : ∫ x in uRS..wRS, ccdf P₀ x = τ * Real.log (wRS / uRS) := by
    rw [hτ_RS, div_mul_cancel₀ _ hlog_pos.ne']
  have h2 : ∫ x in pPP..isoRevUpper P₀ cPP, ccdf P₀ x = τ * (isoRevUpper P₀ cPP - pPP) / pPP := by
    rw [hτ_PP]; field_simp [hdwPP.ne', hpPP_pos.ne']
  refine ⟨cPP, hcPP, hcRS_lt, hpPP_eq, hpPP_eq ▸ hu_lt, hpPP_lt_wPP, hw_lt,
    by rw [h2]; exact div_pos (div_pos (mul_pos hτ.1 hdwPP) hpPP_pos) hdwPP, by
      rw [hint_1sub, hm1_log, h1, h2]; dsimp only [uRS, wRS, cRS, kRS] at hdwRS hlog_pos ⊢
      field_simp [hdwRS.ne', hdwPP.ne', hlog_pos.ne', hpPP_pos.ne', hτ.1.ne']⟩

/-! ### 2. Theorem 3 (Part 1): Regular Reference Distributions -/

private lemma optimalDirectMech_q_regular_props {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    let kRS := rsOptimalFragility P₀ τ; let M_RS := optimalDirectMech P₀ kRS
    let uRS := isoRevLower P₀ (piStar P₀ kRS); let wRS := isoRevUpper P₀ (piStar P₀ kRS)
    Continuous M_RS.q ∧ (∀ x, 0 ≤ M_RS.q x) ∧ (∀ x, M_RS.q x ≤ 1) ∧
      (∀ x < wRS, M_RS.q x < 1) ∧ (∀ x, wRS ≤ x → M_RS.q x = 1) ∧
      (∀ x, uRS < x → 0 < M_RS.q x) := by
  intro kRS M_RS uRS wRS
  obtain ⟨hkRS, hcRS, hu_pos, hu_lt_w, -, hlog_eq, -, -, -, -, -⟩ :=
    optimalRS_regular_characterization hreg hτ
  let D := regularDisjointIsoIntervals hreg hcRS
  have hq : ∀ v, M_RS.q v = kRS * Real.log (min wRS (max uRS v) / uRS) := fun v ↦ by
    simpa [D] using (optimalDirectMech_eq_sum_clamped hreg.choose_spec.isUnitDist hkRS
      (hτ.1.trans hτ.2) D v).1
  have hge1 : ∀ v, 1 ≤ min wRS (max uRS v) / uRS := fun v ↦
    (one_le_div hu_pos).mpr (le_min hu_lt_w.le (le_max_left _ _))
  have hk_log : kRS * Real.log (wRS / uRS) = 1 := by rw [hlog_eq, mul_one_div_cancel hkRS.ne']
  refine ⟨?_, fun x ↦ by rw [hq]; exact mul_nonneg hkRS.le (Real.log_nonneg (hge1 x)),
    fun x ↦ ?_, fun x hxw ↦ ?_, fun x hwx ↦ ?_, fun x hux ↦ ?_⟩
  · rw [show M_RS.q = fun v ↦ kRS * Real.log (min wRS (max uRS v) / uRS) from funext hq]
    exact continuous_const.mul (((continuous_const.min
      (continuous_const.max continuous_id)).div_const uRS).log
      fun v ↦ (zero_lt_one.trans_le (hge1 v)).ne')
  · rw [hq, ← hk_log]; exact mul_le_mul_of_nonneg_left (Real.log_le_log
      (zero_lt_one.trans_le (hge1 x)) (div_le_div_of_nonneg_right (min_le_left _ _) hu_pos.le))
      hkRS.le
  · rw [hq, ← hk_log]; exact mul_lt_mul_of_pos_left (Real.log_lt_log (zero_lt_one.trans_le (hge1 x))
      (div_lt_div_of_pos_right (min_lt_iff.mpr (Or.inr (max_lt hu_lt_w hxw))) hu_pos)) hkRS
  · rw [hq, max_eq_right (hu_lt_w.le.trans hwx), min_eq_left hwx, hk_log]
  · rw [hq]; exact mul_pos hkRS
      (Real.log_pos ((one_lt_div hu_pos).mpr (lt_min hu_lt_w (lt_max_of_lt_right hux))))

/-- **Theorem 3 (Buyer Surplus Dominance, Part 1 — Regular Reference Distributions)**:
under `IsRegularDist P₀` and `τ ∈ (0, maxPostedRevenue P₀)`, there exists `v_RS ∈ [pPP, 1]` with
`(postedPriceMech pPP).buyerSurplus v ≤ M_RS.buyerSurplus v ↔ v ≤ v_RS` for all `v ∈ [0, 1]`. -/
theorem thm_buyerSurplus_opt_vs_pp_regular {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {τ pPP : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀))
    (hpPP : IsRSPPFeasible P₀ τ pPP (rsPPOptimalFragility P₀ τ)) :
    let M_RS := optimalDirectMech P₀ (rsOptimalFragility P₀ τ)
    ∃ v_RS ∈ Icc pPP 1, ∀ v ∈ Icc (0 : ℝ) 1,
      (postedPriceMech pPP).buyerSurplus v ≤ M_RS.buyerSurplus v ↔ v ≤ v_RS := by
  intro M_RS
  obtain ⟨hkRS, -, hu_pos, -, hw_lt1, -, -, -, -, -, -⟩ :=
    optimalRS_regular_characterization hreg hτ
  obtain ⟨cPP, -, -, -, hu_lt_pPP, hpPP_lt_wPP, hwPP_lt_wRS, -, -⟩ :=
    rsPPOptPrice_div_integral_one_sub_q hreg hτ hpPP
  set wRS := isoRevUpper P₀ (piStar P₀ (rsOptimalFragility P₀ τ))
  have hp_w : pPP < wRS := hpPP_lt_wPP.trans hwPP_lt_wRS
  have hp0 : 0 < pPP := hu_pos.trans hu_lt_pPP
  obtain ⟨hq_cont, hq_nn, hq_le1, hq_lt1, hq_eq1, -⟩ := optimalDirectMech_q_regular_props hreg hτ
  have h1sub : Continuous fun x : ℝ ↦ 1 - M_RS.q x := continuous_const.sub hq_cont
  have hzn := isZeroNormalized_optimalDirectMech hreg.choose_spec.isUnitDist hkRS (hτ.1.trans hτ.2)
  let diff : ℝ → ℝ := fun v ↦ M_RS.buyerSurplus v - (postedPriceMech pPP).buyerSurplus v
  have hlo : ∀ v ∈ Icc (0 : ℝ) pPP, 0 ≤ diff v := fun v hv ↦ by
    dsimp only [diff]; rw [hzn.buyerSurplus_eq_integral ⟨hv.1, hv.2.trans (hp_w.trans hw_lt1).le⟩,
      buyerSurplus_postedPriceMech, max_eq_right (sub_nonpos.mpr hv.2), sub_zero]
    exact intervalIntegral.integral_nonneg hv.1 fun x _ ↦ hq_nn x
  have hhi : ∀ v ∈ Icc pPP 1, diff v = pPP - ∫ x in (0 : ℝ)..v, (1 - M_RS.q x) := fun v hv ↦ by
    dsimp only [diff]; rw [hzn.buyerSurplus_eq_integral ⟨hp0.le.trans hv.1, hv.2⟩,
      buyerSurplus_postedPriceMech, max_eq_left (sub_nonneg.mpr hv.1),
      intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
        (hq_cont.intervalIntegrable (μ := volume) 0 v),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]; ring
  have hsub : ∀ a b, pPP ≤ a → b ≤ 1 → a ≤ b → diff a - diff b = ∫ x in a..b, (1 - M_RS.q x) :=
    fun a b ha hb hab ↦ by
      rw [hhi a ⟨ha, hab.trans hb⟩, hhi b ⟨ha.trans hab, hb⟩]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (h1sub.intervalIntegrable (μ := volume) 0 a) (h1sub.intervalIntegrable (μ := volume) a b)]
  have hanti : StrictAntiOn diff (Icc pPP wRS) := fun a ha b hb hab ↦ by
    linarith [hsub a b ha.1 (hb.2.trans hw_lt1.le) hab.le,
      intervalIntegral.integral_pos hab h1sub.continuousOn (fun x _ ↦ sub_nonneg.mpr (hq_le1 x))
        ⟨a, left_mem_Icc.mpr hab.le, sub_pos.mpr (hq_lt1 a (hab.trans_le hb.2))⟩]
  have hconst : ∀ v ∈ Icc wRS 1, diff v = diff 1 := fun v hv ↦ by
    have h0 : ∫ x in v..1, (1 - M_RS.q x) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
        rw [uIcc_of_le hv.2] at hx; rw [hq_eq1 x (hv.1.trans hx.1), sub_self],
        intervalIntegral.integral_zero]
    linarith [hsub v 1 (hp_w.le.trans hv.1) le_rfl hv.2]
  rcases le_or_gt 0 (diff 1) with h1_nn | h1_neg
  · refine ⟨1, ⟨(hp_w.trans hw_lt1).le, le_rfl⟩, fun v hv ↦ ?_⟩
    rw [← sub_nonneg]; simp only [hv.2, iff_true]; change 0 ≤ diff v
    exact (le_total v pPP).elim (fun h ↦ hlo v ⟨hv.1, h⟩) fun hpv ↦ (le_total v wRS).elim
      (fun hvw ↦ h1_nn.trans ((hconst wRS ⟨le_rfl, hw_lt1.le⟩) ▸
        hanti.antitoneOn ⟨hpv, hvw⟩ ⟨hp_w.le, le_rfl⟩ hvw))
      (fun hwv ↦ (hconst v ⟨hwv, hv.2⟩).symm ▸ h1_nn)
  · have hcont : ContinuousOn diff (Icc pPP wRS) :=
      (continuous_const.sub (intervalIntegral.continuous_primitive
        (fun a b ↦ h1sub.intervalIntegrable (μ := volume) a b) 0)).continuousOn.congr
        fun v hv ↦ hhi v ⟨hv.1, hv.2.trans hw_lt1.le⟩
    obtain ⟨v_RS, hv_mem, hv_eq⟩ := intermediate_value_Icc' hp_w.le hcont
      ⟨((hconst wRS ⟨le_rfl, hw_lt1.le⟩).symm ▸ h1_neg).le, hlo pPP ⟨hp0.le, le_rfl⟩⟩
    refine ⟨v_RS, ⟨hv_mem.1, hv_mem.2.trans hw_lt1.le⟩, fun v hv ↦ ?_⟩
    rw [← sub_nonneg]; change 0 ≤ diff v ↔ v ≤ v_RS
    refine ⟨fun hnn ↦ by_contra fun hgt ↦ ?_, fun hle ↦ (le_total v pPP).elim
      (fun h ↦ hlo v ⟨hv.1, h⟩) fun hpv ↦ hv_eq ▸
        hanti.antitoneOn ⟨hpv, hle.trans hv_mem.2⟩ hv_mem hle⟩
    push Not at hgt; rcases le_or_gt v wRS with hvw | hwv
    · linarith [hanti hv_mem ⟨hv_mem.1.trans hgt.le, hvw⟩ hgt]
    · linarith [hconst v ⟨hwv.le, hv.2⟩]

/-! ### 3. Theorem 3 (Part 2): Power Reference Distributions -/

private lemma unitDist_of_density {f : ℝ → ℝ} (F : ℝ → ℝ) (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) (hF1 : F 1 = 1)
    (hF_int : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..t, f x = F t) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (if x ∈ Icc (0 : ℝ) 1 then f x else 0)
    IsUnitDist μ ∧ NullSingletonClass μ ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ProbabilityTheory.cdf μ x = F x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ccdf μ x = 1 - F x) := by
  intro μ
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, μ (Icc 0 t) = ENNReal.ofReal (F t) := fun t ht ↦ by
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      ((hf_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
        (μ := volume))
    rw [withDensity_apply _ measurableSet_Icc]
    refine (show (∫⁻ x in Icc 0 t, ENNReal.ofReal (if x ∈ Icc 0 1 then f x else 0)) =
        ∫⁻ x in Icc 0 t, ENNReal.ofReal (f x) from
      setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
        simp only [Icc_subset_Icc_right ht.2 hx, ↓reduceIte]).trans ?_
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hf_nn x ⟨hx.1.le, hx.2.trans ht.2⟩),
      ← intervalIntegral.integral_of_le ht.1, hF_int t ht]
  have hcompl : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    exact (setLIntegral_congr_fun measurableSet_Icc.compl fun x hx ↦ by
      simp only [show x ∉ Icc (0 : ℝ) 1 from hx, ↓reduceIte, ENNReal.ofReal_zero]).trans
      lintegral_zero
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [← union_compl_self (Icc (0 : ℝ) 1), measure_union disjoint_compl_right
      measurableSet_Icc.compl, hcompl, add_zero, hIcc 1 ⟨zero_le_one, le_rfl⟩, hF1,
      ENNReal.ofReal_one]⟩
  have hno : NullSingletonClass μ := ⟨fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x), setLIntegral_measure_zero _ _ (by simp)]⟩
  have hcdf : ∀ x ∈ Icc (0 : ℝ) 1, ProbabilityTheory.cdf μ x = F x := fun x hx ↦ by
    have hsplit : Iic x = Iio 0 ∪ Icc 0 x := Set.ext fun y ↦ by
      simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
      exact ⟨fun hy ↦ (lt_or_ge y 0).imp id fun h0 ↦ ⟨h0, hy⟩,
        fun h ↦ h.elim (fun h0 ↦ h0.le.trans hx.1) And.right⟩
    rw [cdf_eq_real, measureReal_def, hsplit,
      measure_union (disjoint_left.mpr fun _ h1 (h2 : _ ∈ Icc 0 x) ↦ not_lt_of_ge h2.1 h1)
        measurableSet_Icc,
      measure_mono_null (show Iio (0 : ℝ) ⊆ (Icc 0 1)ᶜ from fun _ hy h ↦ not_lt_of_ge h.1 hy)
        hcompl, zero_add, hIcc x hx, ENNReal.toReal_ofReal (hF_int x hx ▸
          intervalIntegral.integral_nonneg hx.1 fun y hy ↦ hf_nn y ⟨hy.1, hy.2.trans hx.2⟩)]
  exact ⟨⟨hprob, hcompl⟩, hno, hcdf, fun x hx ↦ by rw [ccdf_def, hcdf x hx]⟩

/-- Power valuation distribution on `[0, 1]` with CDF $P_0(x) = x^\alpha$ ($\alpha \ge 1$). -/
noncomputable def powerUnitDist (α : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (if x ∈ Icc (0 : ℝ) 1 then α * x ^ (α - 1) else 0)

/-- Definitional unfolding of `powerUnitDist`. -/
theorem powerUnitDist_def (α : ℝ) :
    powerUnitDist α = volume.withDensity fun x ↦
      ENNReal.ofReal (if x ∈ Icc (0 : ℝ) 1 then α * x ^ (α - 1) else 0) := by rfl

private lemma powerUnitDist_props {α : ℝ} (hα : 1 ≤ α) :
    IsUnitDist (powerUnitDist α) ∧ NullSingletonClass (powerUnitDist α) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ProbabilityTheory.cdf (powerUnitDist α) x = x ^ α) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ccdf (powerUnitDist α) x = 1 - x ^ α) :=
  unitDist_of_density (fun x : ℝ ↦ x ^ α)
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
    (fun x hx ↦ mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _)) (Real.one_rpow α) fun t _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow (by linarith), sub_zero]; field_simp [show α ≠ 0 by linarith]

/-- For `1 ≤ α`, `powerUnitDist α` is a unit-interval probability distribution. -/
theorem isUnitDist_powerUnitDist {α : ℝ} (hα : 1 ≤ α) : IsUnitDist (powerUnitDist α) :=
  (powerUnitDist_props hα).1

/-- For `1 ≤ α` and `x ∈ [0, 1]`, `cdf (powerUnitDist α) x = x ^ α`. -/
theorem cdf_powerUnitDist_of_mem_Icc {α x : ℝ} (hα : 1 ≤ α) (hx : x ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf (powerUnitDist α) x = x ^ α := (powerUnitDist_props hα).2.2.1 x hx

/-- For `1 ≤ α` and `x ∈ [0, 1]`, `ccdf (powerUnitDist α) x = 1 - x ^ α`. -/
theorem ccdf_powerUnitDist_of_mem_Icc {α x : ℝ} (hα : 1 ≤ α) (hx : x ∈ Icc (0 : ℝ) 1) :
    ccdf (powerUnitDist α) x = 1 - x ^ α := (powerUnitDist_props hα).2.2.2 x hx

/-- For `1 ≤ α`, `powerUnitDist α` has regular density `x ↦ α * x ^ (α - 1)` on `(0, 1)`. -/
theorem hasRegularDensity_powerUnitDist {α : ℝ} (hα : 1 ≤ α) :
    HasRegularDensity (powerUnitDist α) (fun x ↦ α * x ^ (α - 1)) := by
  obtain ⟨hunit, hno, hcdf, hccdf⟩ := powerUnitDist_props hα
  have : NullSingletonClass (powerUnitDist α) := hno
  refine hasRegularDensity_of_monotoneOn_hazardRate hunit (fun x hx ↦ ?_)
    (fun x hx ↦ mul_pos (by linarith) (Real.rpow_pos_of_pos hx.1 _)) fun x hx y hy hxy ↦ ?_
  · refine ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.1.ne')).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hcdf y ⟨hy.1.le, hy.2.le⟩
  · dsimp only; rw [hccdf x ⟨hx.1.le, hx.2.le⟩, hccdf y ⟨hy.1.le, hy.2.le⟩]
    exact div_le_div₀ (mul_nonneg (by linarith) (Real.rpow_nonneg hy.1.le _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hxy (by linarith)) (by linarith))
      (sub_pos.mpr (Real.rpow_lt_one hy.1.le hy.2 (by linarith)))
      (sub_le_sub_left (Real.rpow_le_rpow hx.1.le hxy (by linarith)) 1)

/-- For `1 ≤ α`, `powerUnitDist α` is Myerson-regular. -/
theorem isRegularDist_powerUnitDist {α : ℝ} (hα : 1 ≤ α) : IsRegularDist (powerUnitDist α) :=
  ⟨_, hasRegularDensity_powerUnitDist hα⟩

/-- Constant iso-revenue average CCDF for power distributions: whenever `0 < u < w < 1` satisfy
`u * (1 - u ^ α) = w * (1 - w ^ α)`, the average CCDF on `[u, w]` equals `α / (α + 1)`
(note: the paper's proof writes `1 / (α + 1)` by dropping `1 -`, which cancels in the ratio). -/
theorem average_ccdf_powerUnitDist_eq {α u w : ℝ} (hα : 1 ≤ α) (hu : 0 < u) (huw : u < w)
    (hw : w < 1) (hiso : u * (1 - u ^ α) = w * (1 - w ^ α)) :
    (∫ x in u..w, ccdf (powerUnitDist α) x) / (w - u) = α / (α + 1) := by
  have hcongr : ∫ x in u..w, ccdf (powerUnitDist α) x = ∫ x in u..w, (1 - x ^ α) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le huw.le] at hx
      exact ccdf_powerUnitDist_of_mem_Icc hα ⟨hu.le.trans hx.1, hx.2.trans hw.le⟩
  have hrpow : IntervalIntegrable (fun x : ℝ ↦ x ^ α) volume u w :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable
  rw [hcongr, intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume)) hrpow,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_rpow (Or.inl (by linarith))]
  have hdiff : w ^ (α + 1) - u ^ (α + 1) = w - u := by
    rw [Real.rpow_add_one (hu.trans huw).ne', Real.rpow_add_one hu.ne']; linarith
  rw [hdiff]; field_simp [(sub_pos.mpr huw).ne', show α + 1 ≠ 0 by linarith]; ring

/-- **Theorem 3 (Buyer Surplus Dominance, Part 2 — Power Reference Distributions)**:
for $P_0(x) = x^\alpha$ ($\alpha \ge 1$) and $\tau \in (0, \Pi_0)$,
$p_{RS}^{PP} = \int_0^1 (1 - q_{RS}^*(x))\,dx$, and the optimal RS mechanism weakly dominates
RS-PP in buyer surplus for every buyer $v \in [0, 1]$. -/
theorem thm_buyerSurplus_opt_vs_pp_power {α τ pPP : ℝ} (hα : 1 ≤ α)
    (hτ : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue (powerUnitDist α)))
    (hpPP : IsRSPPFeasible (powerUnitDist α) τ pPP (rsPPOptimalFragility (powerUnitDist α) τ)) :
    let P₀ := powerUnitDist α; let M_RS := optimalDirectMech P₀ (rsOptimalFragility P₀ τ)
    pPP = ∫ x in (0 : ℝ)..1, (1 - M_RS.q x) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, (postedPriceMech pPP).buyerSurplus v ≤ M_RS.buyerSurplus v := by
  intro P₀ M_RS; have hreg := isRegularDist_powerUnitDist hα
  obtain ⟨-, hcRS, huRS_pos, huRS_lt_wRS, hwRS_lt1, -, hq1, hint_1sub, -, hm1_log, -⟩ :=
    optimalRS_regular_characterization hreg hτ
  obtain ⟨cPP, hcPP, -, hpPP_eq, -, hpPP_lt_wPP, hwPP_lt_wRS, -, hratio⟩ :=
    rsPPOptPrice_div_integral_one_sub_q hreg hτ hpPP
  have hiso : ∀ c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀),
      isoRevLower P₀ c * (1 - isoRevLower P₀ c ^ α) =
        isoRevUpper P₀ c * (1 - isoRevUpper P₀ c ^ α) := fun c hc ↦ by
    obtain ⟨hu, huw, hw, hRu, hRw⟩ := isoRev_endpoints_of_regular hreg hc
    rw [← ccdf_powerUnitDist_of_mem_Icc hα ⟨hu.le, (huw.trans hw).le⟩,
      ← ccdf_powerUnitDist_of_mem_Icc hα ⟨(hu.trans huw).le, hw.le⟩, hRu, hRw]
  obtain ⟨hpPP_pos, -, hwPP_lt1, -, -⟩ := isoRev_endpoints_of_regular hreg hcPP
  rw [average_ccdf_powerUnitDist_eq hα huRS_pos huRS_lt_wRS hwRS_lt1 (hiso _ hcRS),
    average_ccdf_powerUnitDist_eq hα (hpPP_eq ▸ hpPP_pos) hpPP_lt_wPP hwPP_lt1
      (hpPP_eq ▸ hiso cPP hcPP),
    div_self (div_pos (by linarith) (by linarith)).ne'] at hratio
  have hp_eq : pPP = ∫ x in (0 : ℝ)..1, (1 - M_RS.q x) := (div_eq_one_iff_eq (by
    rw [hint_1sub, hm1_log]
    exact (div_pos (sub_pos.mpr huRS_lt_wRS)
      (Real.log_pos ((one_lt_div huRS_pos).mpr huRS_lt_wRS))).ne')).mp hratio
  obtain ⟨v_RS, _, hiff⟩ := thm_buyerSurplus_opt_vs_pp_regular hreg hτ hpPP
  have h1 : (postedPriceMech pPP).buyerSurplus 1 ≤ M_RS.buyerSurplus 1 := by
    rw [buyerSurplus_postedPriceMech,
      max_eq_left (sub_nonneg.mpr (hpPP_lt_wPP.trans (hwPP_lt_wRS.trans hwRS_lt1)).le),
      DirectMechanism.buyerSurplus_def, hq1, one_mul]; linarith [hp_eq, hint_1sub]
  exact ⟨hp_eq, fun v hv ↦ (hiff v hv).mpr (hv.2.trans ((hiff 1 ⟨zero_le_one, le_rfl⟩).mp h1))⟩

/-! ### 4. Example 4: Truncated Exponential Reference Distribution -/

/-- Truncated exponential valuation distribution on `[0, 1]` with CDF
$P_0(x) = (1 - e^{-x}) / (1 - e^{-1})$, reusing `ProbabilityTheory.truncatedExpMeasure`. -/
noncomputable abbrev truncExpUnitDist : Measure ℝ :=
  ProbabilityTheory.truncatedExpMeasure 1 0 (1 : ℝ) (Icc (0 : ℝ) 1)

/-- `truncExpUnitDist` coincides definitionally with `ProbabilityTheory.truncatedExpMeasure`. -/
theorem truncExpUnitDist_eq_truncatedExpMeasure :
    truncExpUnitDist = ProbabilityTheory.truncatedExpMeasure 1 0 (1 : ℝ) (Icc (0 : ℝ) 1) := rfl

/-- Definitional density representation of `truncExpUnitDist`. -/
theorem truncExpUnitDist_def :
    truncExpUnitDist = volume.withDensity fun x ↦
      ENNReal.ofReal (if x ∈ Icc (0 : ℝ) 1 then Real.exp (-x) / (1 - Real.exp (-1)) else 0) := by
  rw [truncExpUnitDist_eq_truncatedExpMeasure, ProbabilityTheory.truncatedExpMeasure_def]
  congr 1; ext x
  rw [ProbabilityTheory.truncatedExpPDF_def,
    ProbabilityTheory.truncatedExpPDFReal_one_coe_eq_indicator (a := (0 : ℝ)) (b := 1)
      zero_lt_one (Icc 0 1) x, Set.indicator_apply]
  simp

private lemma one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

private lemma hasDerivAt_truncExpCdf (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 - Real.exp (-y)) / (1 - Real.exp (-1)))
      (Real.exp (-x) / (1 - Real.exp (-1))) x :=
  (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_neg x).exp)).congr_deriv
    (by ring)).div_const (1 - Real.exp (-1))

private lemma truncExpUnitDist_props :
    IsUnitDist truncExpUnitDist ∧ NullSingletonClass truncExpUnitDist ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        ProbabilityTheory.cdf truncExpUnitDist x = (1 - Real.exp (-x)) / (1 - Real.exp (-1))) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        ccdf truncExpUnitDist x = (Real.exp (-x) - Real.exp (-1)) / (1 - Real.exp (-1))) := by
  have hd := one_sub_exp_neg_one_pos
  have hf : Continuous fun x : ℝ ↦ Real.exp (-x) / (1 - Real.exp (-1)) := by fun_prop
  obtain ⟨hunit, hno, hcdf, hccdf⟩ := unitDist_of_density
    (fun t : ℝ ↦ (1 - Real.exp (-t)) / (1 - Real.exp (-1))) hf.continuousOn
    (fun _ _ ↦ div_nonneg (Real.exp_pos _).le hd.le) (div_self hd.ne') fun t _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_truncExpCdf x)
        (hf.intervalIntegrable 0 t)]; simp
  exact ⟨truncExpUnitDist_def.symm ▸ hunit, truncExpUnitDist_def.symm ▸ hno,
    fun x hx ↦ truncExpUnitDist_def.symm ▸ hcdf x hx,
    fun x hx ↦ by rw [truncExpUnitDist_def, hccdf x hx]; field_simp [hd.ne']; ring⟩

/-- `truncExpUnitDist` is a unit-interval probability distribution. -/
theorem isUnitDist_truncExpUnitDist : IsUnitDist truncExpUnitDist := truncExpUnitDist_props.1

/-- For `x ∈ [0, 1]`, `cdf truncExpUnitDist x = (1 - exp (-x)) / (1 - exp (-1))`. -/
theorem cdf_truncExpUnitDist_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf truncExpUnitDist x = (1 - Real.exp (-x)) / (1 - Real.exp (-1)) :=
  truncExpUnitDist_props.2.2.1 x hx

/-- For `x ∈ [0, 1]`, `ccdf truncExpUnitDist x = (exp (-x) - exp (-1)) / (1 - exp (-1))`. -/
theorem ccdf_truncExpUnitDist_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ccdf truncExpUnitDist x = (Real.exp (-x) - Real.exp (-1)) / (1 - Real.exp (-1)) :=
  truncExpUnitDist_props.2.2.2 x hx

/-- `truncExpUnitDist` has regular density `x ↦ exp (-x) / (1 - exp (-1))` on `(0, 1)`. -/
theorem hasRegularDensity_truncExpUnitDist :
    HasRegularDensity truncExpUnitDist (fun x ↦ Real.exp (-x) / (1 - Real.exp (-1))) := by
  obtain ⟨hunit, hno, hcdf, hccdf⟩ := truncExpUnitDist_props
  have : NullSingletonClass truncExpUnitDist := hno; have hd := one_sub_exp_neg_one_pos
  refine hasRegularDensity_of_monotoneOn_hazardRate hunit (fun x hx ↦ ?_)
    (fun _ _ ↦ div_pos (Real.exp_pos _) hd) fun x hx y hy hxy ↦ ?_
  · refine (hasDerivAt_truncExpCdf x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hcdf y ⟨hy.1.le, hy.2.le⟩
  · dsimp only
    rw [hccdf x ⟨hx.1.le, hx.2.le⟩, hccdf y ⟨hy.1.le, hy.2.le⟩,
      div_div_div_cancel_right₀ hd.ne', div_div_div_cancel_right₀ hd.ne',
      div_le_div_iff₀ (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [hx.2])))
        (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [hy.2])))]
    nlinarith [Real.exp_pos (-1 : ℝ), Real.exp_le_exp.mpr (show -y ≤ -x by linarith)]

/-- `truncExpUnitDist` is Myerson-regular. -/
theorem isRegularDist_truncExpUnitDist : IsRegularDist truncExpUnitDist :=
  ⟨_, hasRegularDensity_truncExpUnitDist⟩

private lemma exp_sub_exp_sq_gt {u w : ℝ} (huw : u < w) :
    0 < (Real.exp (-u) - Real.exp (-w)) ^ 2 - (w - u) ^ 2 * (Real.exp (-u) * Real.exp (-w)) := by
  have hder : ∀ x : ℝ, HasDerivAt (fun z ↦ Real.exp z - Real.exp (-z) - 2 * z)
      (Real.exp x + Real.exp (-x) - 2) x := fun x ↦
    (((Real.hasDerivAt_exp x).fun_sub (hasDerivAt_neg x).exp).fun_sub
      ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
  set t := (w - u) / 2; have ht : 0 < t := half_pos (sub_pos.mpr huw)
  set m := Real.exp (-(u + w) / 2)
  have hgt : 0 < Real.exp t - Real.exp (-t) - 2 * t := by
    simpa using strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hder x).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hder x).deriv]
        linarith [Real.add_one_lt_exp hx.ne', Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')])
      (mem_Ici.mpr le_rfl) ht.le ht
  have hu_eq : Real.exp (-u) = m * Real.exp t := by rw [← Real.exp_add]; congr 1; ring
  have hw_eq : Real.exp (-w) = m * Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-u) * Real.exp (-w) = m ^ 2 := by
    rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
  rw [h1, hu_eq, hw_eq, show (m * Real.exp t - m * Real.exp (-t)) ^ 2 - (w - u) ^ 2 * m ^ 2 =
      m ^ 2 * ((Real.exp t - Real.exp (-t) - 2 * t) * (Real.exp t - Real.exp (-t) + 2 * t)) by
        dsimp only [t]; ring]
  exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) (mul_pos hgt (by linarith))

private lemma truncExp_deriv_alg {u w eu ew e1 d ru rw_ : ℝ}
    (hwu : w - u ≠ 0) (hru : ru ≠ 0) (hrw : rw_ ≠ 0) (hd : d ≠ 0)
    (hiso : u * (eu - e1) = w * (ew - e1))
    (h3 : d * ru = (1 - u) * eu - e1) (h4 : d * rw_ = (1 - w) * ew - e1) :
    ((-eu * ru⁻¹ + ew * rw_⁻¹) * (w - u) - (eu - ew) * (rw_⁻¹ - ru⁻¹)) / (w - u) ^ 2 =
      ((eu - ew) ^ 2 - (w - u) ^ 2 * (eu * ew)) / (d * (ru * (-rw_)) * (w - u) ^ 2) := by
  field_simp [hwu, hru, hrw, hd]
  linear_combination -(eu + ew * u - ew * w - ew) * h3 -
    (-eu * u + eu * w - eu + ew) * h4 + (eu - ew) * hiso

private lemma continuousAt_isoRev_of_regular {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    ContinuousAt (isoRevLower P₀) c ∧ ContinuousAt (isoRevUpper P₀) c := by
  have := hreg.choose_spec.isUnitDist.isProbabilityMeasure; have := hreg.choose_spec.noAtoms
  obtain ⟨_, p₀, hp₀, hp₀_eq, hmono, hanti, hchar⟩ := isoRev_characterization_of_isRegularDist hreg
  obtain ⟨hu, hw, -, hRu, hRw, -⟩ := hchar c ⟨hc.1.le, hc.2.le⟩
  obtain ⟨hu0, -, hw1, -, -⟩ := isoRev_endpoints_of_regular hreg hc
  have hup : isoRevLower P₀ c < p₀ :=
    lt_of_le_of_ne hu.2 fun h ↦ by rw [h, hp₀_eq] at hRu; linarith [hc.2]
  have hpw : p₀ < isoRevUpper P₀ c :=
    lt_of_le_of_ne hw.1 fun h ↦ by rw [← h, hp₀_eq] at hRw; linarith [hc.2]
  have hR0 : postedRevenue P₀ 0 = 0 := by simp [postedRevenue_def]
  have hR1 : postedRevenue P₀ 1 = 0 := by
    rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
      ccdf_eq_zero_of_one_le hreg.choose_spec.isUnitDist le_rfl, mul_zero]
  refine ⟨StrictMonoOn.continuousAt_of_image_mem_nhds
      (fun _ h1 _ h2 h12 ↦ (isoRev_monotone_of_regular hreg h1 h2 h12).1)
      (Ioo_mem_nhds hc.1 hc.2) (Filter.mem_of_superset (Ioo_mem_nhds hu0 hup) fun x hx ↦ ?_),
    (StrictMonoOn.continuousAt_of_image_mem_nhds
      (fun _ h1 _ h2 h12 ↦ neg_lt_neg (isoRev_monotone_of_regular hreg h1 h2 h12).2.1)
      (Ioo_mem_nhds hc.1 hc.2) (Filter.mem_of_superset
        (Ioo_mem_nhds (neg_lt_neg hw1) (neg_lt_neg hpw)) fun x hx ↦ ?_)).neg.congr
      (Eventually.of_forall fun _ ↦ neg_neg _)⟩
  · have h1 := hR0 ▸ hmono ⟨le_rfl, hp₀.1.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have h2 := hp₀_eq ▸ hmono ⟨hx.1.le, hx.2.le⟩ ⟨hp₀.1.le, le_rfl⟩ hx.2
    exact ⟨postedRevenue P₀ x, ⟨h1, h2⟩,
      hmono.injOn (hchar _ ⟨h1.le, h2.le⟩).1 ⟨hx.1.le, hx.2.le⟩ (hchar _ ⟨h1.le, h2.le⟩).2.2.2.1⟩
  · have hmx : -x ∈ Ioo p₀ 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 := hR1 ▸ hanti ⟨hmx.1.le, hmx.2.le⟩ ⟨hp₀.2.le, le_rfl⟩ hmx.2
    have h2 := hp₀_eq ▸ hanti ⟨le_rfl, hp₀.2.le⟩ ⟨hmx.1.le, hmx.2.le⟩ hmx.1
    exact ⟨postedRevenue P₀ (-x), ⟨h1, h2⟩, neg_eq_iff_eq_neg.mpr <|
      hanti.injOn (hchar _ ⟨h1.le, h2.le⟩).2.1 ⟨hmx.1.le, hmx.2.le⟩
        (hchar _ ⟨h1.le, h2.le⟩).2.2.2.2.1⟩

/-- Under `truncExpUnitDist`, the iso-revenue average CCDF
$c \mapsto (\int_{u(c)}^{w(c)} \bar P_0(x)\,dx) / (w(c) - u(c))$ is strictly increasing on
`(0, maxPostedRevenue truncExpUnitDist)`. -/
theorem strictMonoOn_average_ccdf_truncExpUnitDist :
    StrictMonoOn
      (fun c ↦ (∫ x in isoRevLower truncExpUnitDist c..isoRevUpper truncExpUnitDist c,
        ccdf truncExpUnitDist x) /
        (isoRevUpper truncExpUnitDist c - isoRevLower truncExpUnitDist c))
      (Ioo (0 : ℝ) (maxPostedRevenue truncExpUnitDist)) := by
  set P₀ := truncExpUnitDist; set e₁ := Real.exp (-1); set d := 1 - e₁
  have hd := one_sub_exp_neg_one_pos; have hreg := isRegularDist_truncExpUnitDist
  have := isUnitDist_truncExpUnitDist.isProbabilityMeasure; have := truncExpUnitDist_props.2.1
  obtain ⟨_, p₀, hp₀, hp₀_eq, _, _, hchar⟩ := isoRev_characterization_of_isRegularDist hreg
  let R : ℝ → ℝ := fun x ↦ x * (Real.exp (-x) - e₁) / d
  let R' : ℝ → ℝ := fun x ↦ ((1 - x) * Real.exp (-x) - e₁) / d
  have hR_eq : ∀ x ∈ Icc (0 : ℝ) 1, postedRevenue P₀ x = R x := fun x hx ↦ by
    rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms, ccdf_truncExpUnitDist_of_mem_Icc hx]
    dsimp only [R]; ring
  have hR_deriv : ∀ x, HasDerivAt R (R' x) x := fun x ↦
    ((((hasDerivAt_id x).fun_mul (((hasDerivAt_neg x).exp).fun_sub
      (hasDerivAt_const x e₁))).div_const d).congr_deriv (by dsimp only [id_eq, R']; ring))
  have hR'_anti : StrictAntiOn R' (Icc 0 1) := by
    have hder : ∀ x, HasDerivAt R' (-(2 - x) * Real.exp (-x) / d) x := fun x ↦
      (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).fun_mul
        ((hasDerivAt_neg x).exp)).fun_sub (hasDerivAt_const x e₁)).div_const d).congr_deriv
        (by dsimp only [id_eq]; ring)
    exact strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun x _ ↦ (hder x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hder x).deriv]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [hx.2]) (Real.exp_pos _)) hd
  have hR'p₀ : R' p₀ = 0 := (show IsLocalMax R p₀ from Filter.eventually_of_mem
    (Ioo_mem_nhds hp₀.1 hp₀.2) fun x hx ↦ by
      rw [← hR_eq x ⟨hx.1.le, hx.2.le⟩, ← hR_eq p₀ ⟨hp₀.1.le, hp₀.2.le⟩, hp₀_eq]
      exact le_maxPostedRevenue P₀ ⟨hx.1.le, hx.2.le⟩).hasDerivAt_eq_zero (hR_deriv p₀)
  let s : ℝ → ℝ := fun c ↦ (Real.exp (-isoRevLower P₀ c) - Real.exp (-isoRevUpper P₀ c)) /
    (isoRevUpper P₀ c - isoRevLower P₀ c)
  have havg_eq : ∀ c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀),
      (∫ x in isoRevLower P₀ c..isoRevUpper P₀ c, ccdf P₀ x) /
        (isoRevUpper P₀ c - isoRevLower P₀ c) = (s c - e₁) / d := fun c hc ↦ by
    obtain ⟨hu_pos, hu_lt_w, hw_lt1, -, -⟩ := isoRev_endpoints_of_regular hreg hc
    have hcongr : ∫ x in isoRevLower P₀ c..isoRevUpper P₀ c, ccdf P₀ x =
        ∫ x in isoRevLower P₀ c..isoRevUpper P₀ c, (Real.exp (-x) - e₁) / d :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hu_lt_w.le] at hx
        exact ccdf_truncExpUnitDist_of_mem_Icc ⟨hu_pos.le.trans hx.1, hx.2.trans hw_lt1.le⟩
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (((((hasDerivAt_neg x).exp).fun_neg).fun_sub
        ((hasDerivAt_id x).const_mul e₁)).div_const d).congr_deriv (by ring))
      ((by fun_prop : Continuous fun x : ℝ ↦ (Real.exp (-x) - e₁) / d).intervalIntegrable _ _)]
    have hdw_ne : isoRevUpper P₀ c - isoRevLower P₀ c ≠ 0 := (sub_pos.mpr hu_lt_w).ne'
    dsimp only [s, id_eq]; field_simp [hdw_ne, hd.ne']; ring
  have hs_hd : ∀ c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀), ∃ s' > 0, HasDerivAt s s' c := fun c hc ↦ by
    obtain ⟨hu_pos, hu_lt_w, hw_lt1, -, -⟩ := isoRev_endpoints_of_regular hreg hc
    obtain ⟨hu_mem, hw_mem, -, hRu, hRw, -⟩ := hchar c ⟨hc.1.le, hc.2.le⟩
    obtain ⟨hcu, hcw⟩ := continuousAt_isoRev_of_regular hreg hc
    set u := isoRevLower P₀ c; set w := isoRevUpper P₀ c
    have hup : u < p₀ := lt_of_le_of_ne hu_mem.2 fun h ↦ by rw [h, hp₀_eq] at hRu; linarith [hc.2]
    have hpw : p₀ < w := lt_of_le_of_ne hw_mem.1 fun h ↦ by rw [← h, hp₀_eq] at hRw; linarith [hc.2]
    have hR'u : 0 < R' u :=
      hR'p₀ ▸ hR'_anti ⟨hu_pos.le, hup.le.trans hp₀.2.le⟩ ⟨hp₀.1.le, hp₀.2.le⟩ hup
    have hR'w : R' w < 0 :=
      hR'p₀ ▸ hR'_anti ⟨hp₀.1.le, hp₀.2.le⟩ ⟨hp₀.1.le.trans hpw.le, hw_lt1.le⟩ hpw
    have hdu : HasDerivAt (isoRevLower P₀) (R' u)⁻¹ c :=
      HasDerivAt.of_local_left_inverse hcu (hR_deriv u) hR'u.ne' <|
        Filter.eventually_of_mem (Ioo_mem_nhds hc.1 hc.2) fun y hy ↦ by
          have h := hchar y ⟨hy.1.le, hy.2.le⟩
          rw [← hR_eq _ ⟨h.1.1, h.1.2.trans hp₀.2.le⟩, h.2.2.2.1]
    have hdw : HasDerivAt (isoRevUpper P₀) (R' w)⁻¹ c :=
      HasDerivAt.of_local_left_inverse hcw (hR_deriv w) hR'w.ne <|
        Filter.eventually_of_mem (Ioo_mem_nhds hc.1 hc.2) fun y hy ↦ by
          have h := hchar y ⟨hy.1.le, hy.2.le⟩
          rw [← hR_eq _ ⟨hp₀.1.le.trans h.2.1.1, h.2.1.2⟩, h.2.2.2.2.1]
    have hnum : HasDerivAt (fun y ↦ Real.exp (-isoRevLower P₀ y) - Real.exp (-isoRevUpper P₀ y))
        (-Real.exp (-u) * (R' u)⁻¹ + Real.exp (-w) * (R' w)⁻¹) c :=
      ((hdu.fun_neg.exp).fun_sub (hdw.fun_neg.exp)).congr_deriv (by ring)
    have hiso : u * (Real.exp (-u) - e₁) = w * (Real.exp (-w) - e₁) := (div_left_inj₀ hd.ne').mp <|
      by change R u = R w; rw [← hR_eq u ⟨hu_pos.le, (hu_lt_w.trans hw_lt1).le⟩,
        ← hR_eq w ⟨(hu_pos.trans hu_lt_w).le, hw_lt1.le⟩, hRu, hRw]
    refine ⟨_, ?_, hnum.fun_div (hdw.fun_sub hdu) (sub_pos.mpr hu_lt_w).ne'⟩
    rw [truncExp_deriv_alg (sub_pos.mpr hu_lt_w).ne' hR'u.ne' hR'w.ne hd.ne' hiso
      (mul_div_cancel₀ _ hd.ne') (mul_div_cancel₀ _ hd.ne')]
    exact div_pos (exp_sub_exp_sq_gt hu_lt_w)
      (mul_pos (mul_pos hd (mul_pos hR'u (neg_pos.mpr hR'w))) (sq_pos_of_pos (sub_pos.mpr hu_lt_w)))
  have hs_mono : StrictMonoOn s (Ioo 0 (maxPostedRevenue P₀)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 _)
      (fun c hc ↦ (hs_hd c hc).choose_spec.2.continuousAt.continuousWithinAt) fun c hc ↦ by
        rw [isOpen_Ioo.interior_eq] at hc; obtain ⟨s', hs', hhd⟩ := hs_hd c hc; rwa [hhd.deriv]
  intro c₁ hc₁ c₂ hc₂ hc12
  dsimp only; rw [havg_eq c₁ hc₁, havg_eq c₂ hc₂]
  exact div_lt_div_of_pos_right (sub_lt_sub_right (hs_mono hc₁ hc₂ hc12) e₁) hd

/-- **Example 4 (General Target)**: for `truncExpUnitDist` and any target
`τ ∈ (0, maxPostedRevenue truncExpUnitDist)`, RS-PP strictly dominates RS at `v = 1`
(`pPP < M_RS.m 1` while `M_RS.q 1 = (postedPriceMech pPP).q 1 = 1`), whereas RS strictly dominates
RS-PP for low valuations. -/
theorem exap_exponential_pp_higher_buyerSurplus_of_mem_Ioo {τ pPP : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue truncExpUnitDist))
    (hpPP : IsRSPPFeasible truncExpUnitDist τ pPP (rsPPOptimalFragility truncExpUnitDist τ)) :
    let P₀ := truncExpUnitDist; let M_RS := optimalDirectMech P₀ (rsOptimalFragility P₀ τ)
    M_RS.q 1 = 1 ∧ (postedPriceMech pPP).q 1 = 1 ∧ pPP < M_RS.m 1 ∧
      M_RS.buyerSurplus 1 < (postedPriceMech pPP).buyerSurplus 1 ∧
      ∃ v ∈ Ioo (0 : ℝ) pPP, (postedPriceMech pPP).buyerSurplus v < M_RS.buyerSurplus v := by
  intro P₀ M_RS; have hreg := isRegularDist_truncExpUnitDist
  obtain ⟨hkRS, hcRS, huRS_pos, huRS_lt_wRS, hwRS_lt1, -, hq1, hint_1sub, -, hm1_log, -⟩ :=
    optimalRS_regular_characterization hreg hτ
  obtain ⟨cPP, hcPP, hcRS_lt_cPP, hpPP_eq, hu_lt_pPP, hpPP_lt_wPP, hwPP_lt_wRS, hden_pos, hratio⟩ :=
    rsPPOptPrice_div_integral_one_sub_q hreg hτ hpPP
  set uRS := isoRevLower P₀ (piStar P₀ (rsOptimalFragility P₀ τ))
  have havg_lt := strictMonoOn_average_ccdf_truncExpUnitDist hcRS hcPP hcRS_lt_cPP
  dsimp only at havg_lt; rw [← hpPP_eq] at havg_lt
  have hm1_pos : 0 < M_RS.m 1 := by
    dsimp only [M_RS, P₀]; rw [hm1_log]
    exact div_pos (sub_pos.mpr huRS_lt_wRS) (Real.log_pos ((one_lt_div huRS_pos).mpr huRS_lt_wRS))
  have hpPP_lt_m1 : pPP < M_RS.m 1 := (div_lt_one hm1_pos).mp (by
    dsimp only [M_RS, P₀]; rw [← hint_1sub, hratio]; exact (div_lt_one hden_pos).mpr havg_lt)
  have hpPP_le1 : pPP ≤ 1 := (hpPP_lt_wPP.trans (hwPP_lt_wRS.trans hwRS_lt1)).le
  obtain ⟨hq_cont, hq_nn, -, -, -, hq_pos⟩ := optimalDirectMech_q_regular_props hreg hτ
  set v₀ := (uRS + pPP) / 2
  have hv₀_gt : uRS < v₀ := by dsimp only [v₀]; linarith
  have hv₀_lt : v₀ < pPP := by dsimp only [v₀]; linarith
  refine ⟨hq1, by simp [postedPriceMech_q, hpPP_le1], hpPP_lt_m1, by
    rw [DirectMechanism.buyerSurplus_def, hq1, one_mul, buyerSurplus_postedPriceMech,
      max_eq_left (sub_nonneg.mpr hpPP_le1)]; linarith,
    v₀, ⟨huRS_pos.trans hv₀_gt, hv₀_lt⟩, ?_⟩
  rw [buyerSurplus_postedPriceMech, max_eq_right (sub_nonpos.mpr hv₀_lt.le),
    (isZeroNormalized_optimalDirectMech isUnitDist_truncExpUnitDist hkRS
      (hτ.1.trans hτ.2)).buyerSurplus_eq_integral
      ⟨(huRS_pos.trans hv₀_gt).le, hv₀_lt.le.trans hpPP_le1⟩]
  exact intervalIntegral.integral_pos (huRS_pos.trans hv₀_gt) hq_cont.continuousOn
    (fun x _ ↦ hq_nn x) ⟨v₀, right_mem_Icc.mpr (huRS_pos.trans hv₀_gt).le, hq_pos v₀ hv₀_gt⟩

/-- The target `τ = 1 / 10` lies strictly inside `(0, maxPostedRevenue truncExpUnitDist)`. -/
theorem one_tenth_mem_Ioo_maxPostedRevenue_truncExpUnitDist :
    (1 / 10 : ℝ) ∈ Ioo (0 : ℝ) (maxPostedRevenue truncExpUnitDist) := by
  have := isUnitDist_truncExpUnitDist.isProbabilityMeasure; have := truncExpUnitDist_props.2.1
  refine ⟨by norm_num, lt_of_lt_of_le ?_ (le_maxPostedRevenue truncExpUnitDist (x := 1 / 2)
    (by norm_num))⟩
  rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
    ccdf_truncExpUnitDist_of_mem_Icc (by norm_num)]
  set e := Real.exp (-(1 / 2 : ℝ))
  have he : e ^ 2 = Real.exp (-1) := by dsimp only [e]; rw [sq, ← Real.exp_add]; norm_num
  have h1 : (1 / 2 : ℝ) ≤ e := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : e < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [← he, show (1 / 2 : ℝ) * ((e - e ^ 2) / (1 - e ^ 2)) = e / (2 * (1 + e)) by
    field_simp [show 1 - e ^ 2 ≠ 0 by nlinarith, show 1 + e ≠ 0 by linarith]; ring,
    lt_div_iff₀ (by linarith)]; linarith

/-- **Example 4 (`exap-exponential-opt-PP`)**: under `truncExpUnitDist` at $\tau = 1 / 10$,
$\tau \in (0, \Pi_0)$, RS-PP yields strictly higher buyer surplus at $v = 1$
($q_{RS}^*(1) = q_{RS}^{PP}(1) = 1$, $p_{RS}^{PP} < m_{RS}^*(1)$), and RS yields strictly higher
buyer surplus for low valuations ($v \in (0, p_{RS}^{PP})$). -/
theorem exap_exponential_pp_higher_buyerSurplus {pPP : ℝ}
    (hpPP : IsRSPPFeasible truncExpUnitDist (1 / 10) pPP
      (rsPPOptimalFragility truncExpUnitDist (1 / 10))) :
    let P₀ := truncExpUnitDist; let M_RS := optimalDirectMech P₀ (rsOptimalFragility P₀ (1 / 10))
    (1 / 10 : ℝ) ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) ∧
      M_RS.q 1 = 1 ∧ (postedPriceMech pPP).q 1 = 1 ∧ pPP < M_RS.m 1 ∧
      M_RS.buyerSurplus 1 < (postedPriceMech pPP).buyerSurplus 1 ∧
      ∃ v ∈ Ioo (0 : ℝ) pPP, (postedPriceMech pPP).buyerSurplus v < M_RS.buyerSurplus v :=
  ⟨one_tenth_mem_Ioo_maxPostedRevenue_truncExpUnitDist,
    exap_exponential_pp_higher_buyerSurplus_of_mem_Ioo
      one_tenth_mem_Ioo_maxPostedRevenue_truncExpUnitDist hpPP⟩

end Papers.arxiv_2605_17741
