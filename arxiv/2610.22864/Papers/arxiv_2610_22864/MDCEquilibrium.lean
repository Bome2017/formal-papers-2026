module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiao Liu, Lijian Lu, Mingzheng Wang, "The
   Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization",
   arXiv:2610.22864 (v1), https://arxiv.org/abs/2610.22864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22864.EquilibriumDefs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mandatory Data Collection Equilibrium, Fee Regimes, and Stakeholder Effects

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
endogenous Mandatory Data Collection (MDC) sequential contracting and product-market equilibrium,
regime-by-regime data-fee decomposition, nine-region monetization outcome table, and stakeholder
welfare comparisons relative to No Data Collection (NDC) from Hexiao Liu, Lijian Lu, and Mingzheng
Wang, *The Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization*
(`arXiv:2610.22864v1`).

## Main declarations

- **MDC equilibrium & fee regimes**: `mdcFees_f1_eq_sub`, `mdcFees_f2AC_eq_sub`,
  `omegaMDC_eq_Icc_of_provides`, `platformProfitMDC_eq_of_provides`, `swMDC_eq_cs_add_profits`,
  `gamma_lt_one_of_mdcProvides`, `mdcFees_f1_nonneg_of_provides`, `prop_mdc_equilibrium`,
  `ContractMarket.prop_mdc_equilibrium`, `table_mdc_fees`.
- **MDC monetization outcome regions**: `mdc_not_provides_of_le_half`,
  `mdc_not_provides_of_Ico_sqrt`, `table_mdc_outcomes_low_v`, `table_mdc_outcomes_mid_v`,
  `table_mdc_outcomes_high_v`, `table_mdc_outcomes`.
- **MDC vs. NDC stakeholder effects**: `platformProfitNDC_le_platformProfitMDC`,
  `coverageMDC_le_coverageNDC`, `coverageMDC_eq_coverageNDC_iff_of_provides`,
  `coverageMDC_lt_coverageNDC_of_lt_one`, `piMDC_lt_piNDC`, `piMDC_le_piNDC`, `swMDC_lt_swNDC`,
  `swMDC_le_swNDC`, `csNDC_lt_csMDC_iff`, `csNDC_lt_csMDC_iff_provides_and`,
  `prop_mdc_stakeholder_effects`, `ContractMarket.prop_mdc_stakeholder_effects`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Section 3.2 (`\label{sec:no_protection}`, `main.tex:557-567`) &
  Appendix EC.3 (`\label{app:subsec_proof_mdc}`,
  `main.tex:1432-1490`): `prop_mdc_equilibrium`, `ContractMarket.prop_mdc_equilibrium`,
  `table_mdc_fees`.
- Appendix EC.3 (`\label{tab:mandatory_equilibrium}`, `main.tex:1492-1563`):
  `table_mdc_outcomes_low_v`, `table_mdc_outcomes_mid_v`, `table_mdc_outcomes_high_v`,
  `table_mdc_outcomes`, `mdc_not_provides_of_le_half`, `mdc_not_provides_of_Ico_sqrt`.
- Section 3.2 (`\label{prop:profit_campare_M_N}`, `main.tex:572-574`) & Appendix EC.3
  (`main.tex:1566-1574`): `prop_mdc_stakeholder_effects`,
  `ContractMarket.prop_mdc_stakeholder_effects`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

section MDCEquilibrium

/-- First-offeree access fee under MDC equals `(1 - γ) * (rPPM v c - rPNM2 v c)`. -/
theorem mdcFees_f1_eq_sub (v c γ : ℝ) :
    (mdcFees v c γ).f1 = (1 - γ) * (rPPM v c - rPNM2 v c) := by
  rw [mdcFees_f1, gMDC_def, tMDC_def]; ring

/-- Second-offeree post-acceptance fee under MDC equals `(1 - γ) * (rPPM v c - rPNM2 v c)`. -/
theorem mdcFees_f2AC_eq_sub (v c γ : ℝ) :
    (mdcFees v c γ).f2AC = (1 - γ) * (rPPM v c - rPNM2 v c) := by
  rw [mdcFees_f2AC, gMDC_def, tMDC_def]; ring

/-- Conditional on MDC data-service provision, the consumer entry set equals
`[max 0 (1 - v + c), min 1 (v - c)]`. -/
theorem omegaMDC_eq_Icc_of_provides {v c γ : ℝ} (h : mdcProvides v c γ) :
    omegaMDC v c γ = Set.Icc (max 0 (1 - v + c)) (min 1 (v - c)) := by
  rw [omegaMDC_of_provides h, omegaPPM_def, show 1 - (v - c) = 1 - v + c by ring]

/-- Conditional on MDC data-service provision, platform profit equals bilateral gross revenue
`2 * rPPM v c` minus aggregate seller net profits `2 * (1 - γ) * rPNM2 v c`. -/
theorem platformProfitMDC_eq_of_provides {v c γ : ℝ} (h : mdcProvides v c γ) :
    platformProfitMDC v c γ = 2 * rPPM v c - 2 * (1 - γ) * rPNM2 v c := by
  rw [platformProfitMDC_of_provides h, mdcFees_f1_eq_sub, mdcFees_f2AC_eq_sub]; ring

/-- Social-welfare accounting identity under MDC: social welfare equals consumer surplus plus
platform profit and both sellers' net profits across both provision branches. -/
theorem swMDC_eq_cs_add_profits (v c γ : ℝ) :
    swMDC v c γ = csMDC v c γ + platformProfitMDC v c γ + 2 * piMDC v c γ := by
  by_cases h : mdcProvides v c γ
  · rw [swMDC_of_provides h, csMDC_of_provides h, platformProfitMDC_eq_of_provides h,
      piMDC_of_provides h, swPPM_def]; ring
  · rw [swMDC_of_not_provides h, csMDC_of_not_provides h, platformProfitMDC_of_not_provides h,
      piMDC_of_not_provides h]
    exact swNDC_eq_cs_add_profits v γ

/-- Any commission rate `γ` supporting MDC data-service provision for `0 < v` and `0 < c`
satisfies `γ < 1`. -/
theorem gamma_lt_one_of_mdcProvides {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (h : mdcProvides v c γ) : γ < 1 := by
  have hle := (mdcProvides_iff_gamma_le γ hv hc).mp h
  linarith [div_neg_of_neg_of_pos (gMDC_neg hv hc) (tMDC_pos hv hc)]

/-- Equilibrium-path MDC access fees are nonnegative whenever `0 < v`, `0 < c`, `0 ≤ γ`, and the
platform provides the data service. -/
theorem mdcFees_f1_nonneg_of_provides {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hγ0 : 0 ≤ γ)
    (h : mdcProvides v c γ) : 0 ≤ (mdcFees v c γ).f1 := by
  have hγ1 : γ < 1 := gamma_lt_one_of_mdcProvides hv hc h
  have hprov : 0 ≤ gMDC v c + (1 - γ) * tMDC v c := (mdcProvides_iff v c γ).mp h
  rw [mdcFees_f1]
  exact mul_nonneg (by linarith) (by nlinarith [tMDC_pos hv hc])

/-- Complete equilibrium characterization under Mandatory Data Collection for `0 < v`, `0 < c`,
`0 ≤ γ`, and `γ < 1`: full and tight sequential implementation, unique tight fee schedule,
explicit on- and off-path access fees, strict negativity of `gMDC`, strict positivity of `tMDC`,
commission threshold for data-service provision, equilibrium entry set and personalized prices
conditional on monetization, fallback to NDC outcomes when withheld, and unconditional
social-welfare accounting. -/
theorem prop_mdc_equilibrium {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    (IsFullImplementationSchedule (mdcRevenues v c) γ (mdcFees v c γ) ∧
      IsTightImplementationSchedule (mdcRevenues v c) γ (mdcFees v c γ) ∧
      (∀ F : FeeSchedule, IsTightImplementationSchedule (mdcRevenues v c) γ F →
        F = mdcFees v c γ) ∧
      (mdcFees v c γ).f1 = (1 - γ) * (rPPM v c - rPNM2 v c) ∧
      (mdcFees v c γ).f2AC = (1 - γ) * (rPPM v c - rPNM2 v c) ∧
      (mdcFees v c γ).f2RE = (1 - γ) * (rPNM1 v c - rNDC v) ∧
      (mdcProvides v c γ →
        (1 - γ) * rPPM v c - (mdcFees v c γ).f1 = piMDC v c γ ∧
        0 ≤ (mdcFees v c γ).f1)) ∧
    (gMDC v c < 0 ∧ 0 < tMDC v c ∧ (mdcProvides v c γ ↔ γ ≤ 1 + gMDC v c / tMDC v c)) ∧
    ((mdcProvides v c γ →
        omegaMDC v c γ = Set.Icc (max 0 (1 - v + c)) (min 1 (v - c)) ∧
        (∀ x, pMDC1 x = max (1 - 2 * x) 0) ∧ (∀ x, pMDC2 x = max (2 * x - 1) 0) ∧
        rMDC v c γ = rPPM v c ∧ coverageMDC v c γ = coveragePPM v c ∧
        csMDC v c γ = csPPM v c ∧ swMDC v c γ = swPPM v c) ∧
      (¬ mdcProvides v c γ →
        omegaMDC v c γ = Set.Icc 0 1 ∧ rMDC v c γ = rNDC v ∧ piMDC v c γ = piNDC v γ ∧
        platformProfitMDC v c γ = platformProfitNDC v γ ∧
        coverageMDC v c γ = coverageNDC v ∧ csMDC v c γ = csNDC v ∧ swMDC v c γ = swNDC v) ∧
      swMDC v c γ = csMDC v c γ + platformProfitMDC v c γ + 2 * piMDC v c γ) := by
  have hfees := lemma_seller_adoption_fees (mdcRevenues v c) γ
  rw [← mdcFees_def] at hfees
  refine ⟨⟨hfees.1, hfees.2.1, hfees.2.2.1, mdcFees_f1_eq_sub v c γ,
    mdcFees_f2AC_eq_sub v c γ, mdcFees_f2RE v c γ, fun hprov ↦ ⟨?_,
      mdcFees_f1_nonneg_of_provides hv hc hγ0 hprov⟩⟩,
    ⟨gMDC_neg hv hc, tMDC_pos hv hc, mdcProvides_iff_gamma_le γ hv hc⟩,
    ⟨fun hprov ↦ ⟨omegaMDC_eq_Icc_of_provides hprov, pMDC1_def, pMDC2_def,
      rMDC_of_provides hprov, coverageMDC_of_provides hprov, csMDC_of_provides hprov,
      swMDC_of_provides hprov⟩,
      fun hnprov ↦ ⟨omegaMDC_of_not_provides hnprov, rMDC_of_not_provides hnprov,
        piMDC_of_not_provides hnprov, platformProfitMDC_of_not_provides hnprov,
        coverageMDC_of_not_provides hnprov, csMDC_of_not_provides hnprov,
        swMDC_of_not_provides hnprov⟩,
      swMDC_eq_cs_add_profits v c γ⟩⟩
  · have hpos : 0 < 1 - γ := sub_pos.mpr hγ1
    rw [piMDC_of_provides hprov, mdcFees_f1_eq_sub]; ring

/-- Specialization of the MDC equilibrium characterization to any `ContractMarket`, establishing
in addition nonnegativity of equilibrium seller net profit, platform profit, and on-path access
fees under provision. -/
theorem ContractMarket.prop_mdc_equilibrium (m : ContractMarket) :
    IsFullImplementationSchedule (mdcRevenues m.v m.c) m.γ (mdcFees m.v m.c m.γ) ∧
    IsTightImplementationSchedule (mdcRevenues m.v m.c) m.γ (mdcFees m.v m.c m.γ) ∧
    (mdcProvides m.v m.c m.γ ↔ m.γ ≤ 1 + gMDC m.v m.c / tMDC m.v m.c) ∧
    (mdcProvides m.v m.c m.γ → 0 ≤ (mdcFees m.v m.c m.γ).f1) ∧
    0 ≤ piMDC m.v m.c m.γ ∧ 0 ≤ platformProfitMDC m.v m.c m.γ ∧
    swMDC m.v m.c m.γ =
      csMDC m.v m.c m.γ + platformProfitMDC m.v m.c m.γ + 2 * piMDC m.v m.c m.γ := by
  have hmain := Papers.arxiv_2610_22864.prop_mdc_equilibrium m.hv m.hc m.hγ0 m.hγ1
  have hpi : 0 ≤ piMDC m.v m.c m.γ := by
    by_cases h : mdcProvides m.v m.c m.γ
    · rw [piMDC_of_provides h, rPNM2_def]; split_ifs <;> nlinarith [m.one_sub_γ_pos]
    · rw [piMDC_of_not_provides h, piNDC_def]
      exact mul_nonneg m.one_sub_γ_pos.le (rNDC_pos m.hv).le
  have hplat : 0 ≤ platformProfitMDC m.v m.c m.γ := by
    rw [platformProfitMDC_eq_ndc_add_max, platformProfitNDC_def]
    have hr : 0 ≤ 2 * m.γ * rNDC m.v := by nlinarith [m.hγ0, rNDC_pos m.hv]
    linarith [le_max_right (gMDC m.v m.c + (1 - m.γ) * tMDC m.v m.c) 0]
  exact ⟨hmain.1.1, hmain.1.2.1, hmain.2.1.2.2, mdcFees_f1_nonneg_of_provides m.hv m.hc m.hγ0,
    hpi, hplat, hmain.2.2.2.2⟩

/-- Closed-form expressions for the bilateral sales-revenue effect `gMDC`, competition-threat
effect `tMDC`, and equilibrium-path access fee `(mdcFees v c γ).f1` across all four regimes of
effective net valuation `v - c`. -/
theorem table_mdc_fees (v c γ : ℝ) :
    (v - c ≤ 1 / 2 → gMDC v c = -rNDC v ∧ tMDC v c = rNDC v ∧ (mdcFees v c γ).f1 = 0) ∧
    (1 / 2 < v - c → v - c < 3 / 4 →
      gMDC v c = (2 * v - 2 * c - 1) ^ 2 / 4 - rNDC v ∧ tMDC v c = rNDC v ∧
      (mdcFees v c γ).f1 = (1 - γ) * ((2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    (3 / 4 ≤ v - c → v - c ≤ 1 →
      gMDC v c = (2 * v - 2 * c - 1) ^ 2 / 4 - rNDC v ∧ tMDC v c = rNDC v - 1 / 8 ∧
      (mdcFees v c γ).f1 = (1 - γ) * ((2 * v - 2 * c - 1) ^ 2 / 4 - 1 / 8)) ∧
    (1 < v - c →
      gMDC v c = 1 / 4 - rNDC v ∧ tMDC v c = rNDC v - 1 / 8 ∧
      (mdcFees v c γ).f1 = (1 - γ) / 8) := by
  refine ⟨fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [gMDC_def, tMDC_def, mdcFees_f1_eq_sub, rPPM_le_half h1, rPNM2_lt (by linarith)]
    exact ⟨by ring, by ring, by ring⟩
  · rw [gMDC_def, tMDC_def, mdcFees_f1_eq_sub, rPPM_Ioc h1 (by linarith), rPNM2_lt h2]
    exact ⟨rfl, by ring, by ring⟩
  · rw [gMDC_def, tMDC_def, mdcFees_f1_eq_sub, rPPM_Ioc (by linarith) h2, rPNM2_ge h1]
    exact ⟨rfl, rfl, rfl⟩
  · rw [gMDC_def, tMDC_def, mdcFees_f1_eq_sub, rPPM_gt_one h1, rPNM2_ge (by linarith)]
    exact ⟨rfl, rfl, by ring⟩

end MDCEquilibrium

section MDCOutcomeTable

private lemma mdc_threshold_lt_one {v c N D : ℝ} (hv : 0 < v) (hc : 0 < c) (hD : 0 < D)
    (hND : (gMDC v c + tMDC v c) * D = N * tMDC v c) : N / D < 1 := by
  have ht := tMDC_pos hv hc
  have h1 : N / D = 1 + gMDC v c / tMDC v c := by
    rw [one_add_div ht.ne', div_eq_div_iff hD.ne' ht.ne']; linarith
  linarith [div_neg_of_neg_of_pos (gMDC_neg hv hc) ht]

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

private lemma three_fourths_lt_two_add_sqrt_two_div_four :
    (3 / 4 : ℝ) < (2 + Real.sqrt 2) / 4 := by linarith [one_lt_sqrt_two]

private lemma rNDC_le_one {v : ℝ} (hv : v ≤ 1) : rNDC v = v ^ 2 / 4 := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact rNDC_lt_one hlt
  · rw [rNDC_Ico le_rfl (by norm_num)]; norm_num

private lemma two_mul_sq_sub_one_nonneg {v c : ℝ} (hc_hi : c ≤ v - (2 + Real.sqrt 2) / 4) :
    0 ≤ 2 * (2 * v - 2 * c - 1) ^ 2 - 1 := by
  have h1 : Real.sqrt 2 / 2 ≤ 2 * v - 2 * c - 1 := by linarith
  have h2 : 0 ≤ Real.sqrt 2 / 2 := by positivity
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma mdcProvides_iff_of_div {v c N D : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c)
    (hD : 0 < D) (hND : (gMDC v c + tMDC v c) * D = N * tMDC v c) :
    mdcProvides v c γ ↔ γ ≤ N / D := by
  have ht : 0 < tMDC v c := tMDC_pos hv hc
  rw [mdcProvides_iff_gamma_le γ hv hc, show 1 + gMDC v c / tMDC v c = N / D by
    rw [one_add_div ht.ne', div_eq_div_iff ht.ne' hD.ne']; linarith]

private lemma mdc_outcomes_template_I {v c γ : ℝ} (h1 : 1 / 2 < v - c) (h2 : v - c < 3 / 4)
    (hprov : mdcProvides v c γ) :
    piMDC v c γ = 0 ∧ platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 ∧
    csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
    swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4 := by
  have hle1 : v - c ≤ 1 := by linarith
  rw [piMDC_of_provides hprov, platformProfitMDC_eq_of_provides hprov, csMDC_of_provides hprov,
    swMDC_of_provides hprov, rPNM2_lt h2, rPPM_Ioc h1 hle1, csPPM_Ioc h1 hle1, swPPM_Ioc h1 hle1]
  exact ⟨by ring, by ring, rfl, rfl⟩

private lemma mdc_outcomes_template_II {v c γ : ℝ} (h1 : 3 / 4 ≤ v - c) (h2 : v - c ≤ 1)
    (hprov : mdcProvides v c γ) :
    piMDC v c γ = (1 - γ) / 8 ∧
    platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 - (1 - γ) / 4 ∧
    csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
    swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4 := by
  have hgt : 1 / 2 < v - c := by linarith
  rw [piMDC_of_provides hprov, platformProfitMDC_eq_of_provides hprov, csMDC_of_provides hprov,
    swMDC_of_provides hprov, rPNM2_ge h1, rPPM_Ioc hgt h2, csPPM_Ioc hgt h2, swPPM_Ioc hgt h2]
  exact ⟨by ring, by ring, rfl, rfl⟩

private lemma mdc_outcomes_template_III {v c γ : ℝ} (h : 1 < v - c) (hprov : mdcProvides v c γ) :
    piMDC v c γ = (1 - γ) / 8 ∧ platformProfitMDC v c γ = (1 + γ) / 4 ∧
    csMDC v c γ = v - c - 3 / 4 ∧ swMDC v c γ = v - c - 1 / 4 := by
  have hge : 3 / 4 ≤ v - c := by linarith
  rw [piMDC_of_provides hprov, platformProfitMDC_eq_of_provides hprov, csMDC_of_provides hprov,
    swMDC_of_provides hprov, rPNM2_ge hge, rPPM_gt_one h, csPPM_gt_one h, swPPM_gt_one h]
  exact ⟨by ring, by ring, rfl, rfl⟩

/-- For strictly positive commission `0 < γ` and `0 < v`, the platform never provides data under
MDC when `v - c ≤ 1 / 2`. -/
theorem mdc_not_provides_of_le_half {v c γ : ℝ} (hv : 0 < v) (hγ : 0 < γ)
    (hvc : v - c ≤ 1 / 2) : ¬ mdcProvides v c γ := by
  rw [mdcProvides_iff, gMDC_def, tMDC_def, rPPM_le_half hvc, rPNM2_lt (by linarith)]
  nlinarith [rNDC_pos hv]

/-- For nonnegative commission `0 ≤ γ`, `0 < v`, and `0 < c`, the platform never provides data
under MDC in the intermediate gap `3 / 4 ≤ v - c < (2 + √2) / 4`. -/
theorem mdc_not_provides_of_Ico_sqrt {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hγ : 0 ≤ γ)
    (hlo : 3 / 4 ≤ v - c) (hhi : v - c < (2 + Real.sqrt 2) / 4) : ¬ mdcProvides v c γ := by
  have hle1 : v - c ≤ 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [mdcProvides_iff, gMDC_def, tMDC_def, rPPM_Ioc (by linarith) hle1, rPNM2_ge hlo]
  have h1 : 0 < 2 * v - 2 * c - 1 := by linarith
  have h2 : 2 * v - 2 * c - 1 < Real.sqrt 2 / 2 := by linarith
  have hsq : (2 * v - 2 * c - 1) ^ 2 < 1 / 2 := by
    nlinarith [mul_self_lt_mul_self h1.le h2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ht : 0 < rNDC v - 1 / 8 := by
    have := tMDC_pos hv hc; rwa [tMDC_def, rPNM2_ge hlo] at this
  nlinarith

/-- Equilibrium MDC provision thresholds and closed-form outcomes in the low-valuation regime
`v ≤ 1` across all three active `(v, c)` subregions. -/
theorem table_mdc_outcomes_low_v (v c γ : ℝ) :
    (1 / 2 < v → v ≤ 3 / 4 → 0 < c → c < v - 1 / 2 →
      0 < (2 * v - 2 * c - 1) ^ 2 / v ^ 2 ∧
      (2 * v - 2 * c - 1) ^ 2 / v ^ 2 < 1 ∧
      (mdcProvides v c γ ↔ γ ≤ (2 * v - 2 * c - 1) ^ 2 / v ^ 2) ∧
      (γ ≤ (2 * v - 2 * c - 1) ^ 2 / v ^ 2 →
        mdcProvides v c γ ∧ piMDC v c γ = 0 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    ((2 + Real.sqrt 2) / 4 < v → v ≤ 1 → 0 < c → c ≤ v - (2 + Real.sqrt 2) / 4 →
      0 ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (2 * v ^ 2 - 1) ∧
      (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (2 * v ^ 2 - 1) < 1 ∧
      (mdcProvides v c γ ↔ γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (2 * v ^ 2 - 1)) ∧
      (γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (2 * v ^ 2 - 1) →
        mdcProvides v c γ ∧ piMDC v c γ = (1 - γ) / 8 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 - (1 - γ) / 4 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    (3 / 4 < v → v ≤ 1 → v - 3 / 4 < c → c < v - 1 / 2 →
      0 < (2 * v - 2 * c - 1) ^ 2 / v ^ 2 ∧
      (2 * v - 2 * c - 1) ^ 2 / v ^ 2 < 1 ∧
      (mdcProvides v c γ ↔ γ ≤ (2 * v - 2 * c - 1) ^ 2 / v ^ 2) ∧
      (γ ≤ (2 * v - 2 * c - 1) ^ 2 / v ^ 2 →
        mdcProvides v c γ ∧ piMDC v c γ = 0 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) := by
  refine ⟨fun hv1 hv2 hc1 hc2 ↦ ?_, fun hv1 hv2 hc1 hc2 ↦ ?_, fun hv1 hv2 hc1 hc2 ↦ ?_⟩
  · have hv0 : 0 < v := by linarith
    have hvc1 : 1 / 2 < v - c := by linarith
    have hvc2 : v - c < 3 / 4 := by linarith
    have hND : (gMDC v c + tMDC v c) * v ^ 2 = (2 * v - 2 * c - 1) ^ 2 * tMDC v c := by
      rw [gMDC_def, tMDC_def, rPPM_Ioc hvc1 (by linarith), rPNM2_lt hvc2,
        rNDC_le_one (by linarith)]; ring
    have hiff := mdcProvides_iff_of_div γ hv0 hc1 (sq_pos_of_pos hv0) hND
    exact ⟨div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hv0),
      mdc_threshold_lt_one hv0 hc1 (sq_pos_of_pos hv0) hND, hiff,
      fun hγ ↦ ⟨hiff.mpr hγ, mdc_outcomes_template_I hvc1 hvc2 (hiff.mpr hγ)⟩⟩
  · have hv34 : 3 / 4 < v := lt_trans three_fourths_lt_two_add_sqrt_two_div_four hv1
    have hv0 : 0 < v := by linarith
    have hvc1 : 3 / 4 ≤ v - c := by linarith [three_fourths_lt_two_add_sqrt_two_div_four]
    have hvc2 : v - c ≤ 1 := by linarith
    have hD : 0 < 2 * v ^ 2 - 1 := by nlinarith
    have hND : (gMDC v c + tMDC v c) * (2 * v ^ 2 - 1) =
        (2 * (2 * v - 2 * c - 1) ^ 2 - 1) * tMDC v c := by
      rw [gMDC_def, tMDC_def, rPPM_Ioc (by linarith) hvc2, rPNM2_ge hvc1, rNDC_le_one hv2]; ring
    have hiff := mdcProvides_iff_of_div γ hv0 hc1 hD hND
    exact ⟨div_nonneg (two_mul_sq_sub_one_nonneg hc2) hD.le,
      mdc_threshold_lt_one hv0 hc1 hD hND, hiff,
      fun hγ ↦ ⟨hiff.mpr hγ, mdc_outcomes_template_II hvc1 hvc2 (hiff.mpr hγ)⟩⟩
  · have hv0 : 0 < v := by linarith
    have hc0 : 0 < c := by linarith
    have hvc1 : 1 / 2 < v - c := by linarith
    have hvc2 : v - c < 3 / 4 := by linarith
    have hND : (gMDC v c + tMDC v c) * v ^ 2 = (2 * v - 2 * c - 1) ^ 2 * tMDC v c := by
      rw [gMDC_def, tMDC_def, rPPM_Ioc hvc1 (by linarith), rPNM2_lt hvc2, rNDC_le_one hv2]; ring
    have hiff := mdcProvides_iff_of_div γ hv0 hc0 (sq_pos_of_pos hv0) hND
    exact ⟨div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hv0),
      mdc_threshold_lt_one hv0 hc0 (sq_pos_of_pos hv0) hND, hiff,
      fun hγ ↦ ⟨hiff.mpr hγ, mdc_outcomes_template_I hvc1 hvc2 (hiff.mpr hγ)⟩⟩

/-- Equilibrium MDC provision thresholds and closed-form outcomes in the intermediate-valuation
regime `1 < v < 3 / 2` across all three active `(v, c)` subregions. -/
theorem table_mdc_outcomes_mid_v (v c γ : ℝ) :
    (1 < v → v < 3 / 2 → 0 < c → c < v - 1 →
      0 < 1 / (4 * v - 3) ∧ 1 / (4 * v - 3) < 1 ∧
      (mdcProvides v c γ ↔ γ ≤ 1 / (4 * v - 3)) ∧
      (γ ≤ 1 / (4 * v - 3) →
        mdcProvides v c γ ∧ piMDC v c γ = (1 - γ) / 8 ∧ platformProfitMDC v c γ = (1 + γ) / 4 ∧
        csMDC v c γ = v - c - 3 / 4 ∧ swMDC v c γ = v - c - 1 / 4)) ∧
    (1 < v → v < 3 / 2 → v - 3 / 4 < c → c < v - 1 / 2 →
      0 < (2 * v - 2 * c - 1) ^ 2 / (2 * v - 1) ∧
      (2 * v - 2 * c - 1) ^ 2 / (2 * v - 1) < 1 ∧
      (mdcProvides v c γ ↔ γ ≤ (2 * v - 2 * c - 1) ^ 2 / (2 * v - 1)) ∧
      (γ ≤ (2 * v - 2 * c - 1) ^ 2 / (2 * v - 1) →
        mdcProvides v c γ ∧ piMDC v c γ = 0 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    (1 < v → v < 3 / 2 → v - 1 ≤ c → c ≤ v - (2 + Real.sqrt 2) / 4 →
      0 ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (4 * v - 3) ∧
      (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (4 * v - 3) < 1 ∧
      (mdcProvides v c γ ↔ γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (4 * v - 3)) ∧
      (γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (4 * v - 3) →
        mdcProvides v c γ ∧ piMDC v c γ = (1 - γ) / 8 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 - (1 - γ) / 4 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) := by
  refine ⟨fun hv1 hv2 hc1 hc2 ↦ ?_, fun hv1 hv2 hc1 hc2 ↦ ?_, fun hv1 hv2 hc1 hc2 ↦ ?_⟩
  · have hv0 : 0 < v := by linarith
    have hvc : 1 < v - c := by linarith
    have hD : 0 < 4 * v - 3 := by linarith
    have hND : (gMDC v c + tMDC v c) * (4 * v - 3) = 1 * tMDC v c := by
      rw [gMDC_def, tMDC_def, rPPM_gt_one hvc, rPNM2_ge (by linarith), rNDC_Ico hv1.le hv2]; ring
    have hiff := mdcProvides_iff_of_div γ hv0 hc1 hD hND
    exact ⟨div_pos zero_lt_one hD, mdc_threshold_lt_one hv0 hc1 hD hND, hiff,
      fun hγ ↦ ⟨hiff.mpr hγ, mdc_outcomes_template_III hvc (hiff.mpr hγ)⟩⟩
  · have hv0 : 0 < v := by linarith
    have hc0 : 0 < c := by linarith
    have hvc1 : 1 / 2 < v - c := by linarith
    have hvc2 : v - c < 3 / 4 := by linarith
    have hD : 0 < 2 * v - 1 := by linarith
    have hND : (gMDC v c + tMDC v c) * (2 * v - 1) = (2 * v - 2 * c - 1) ^ 2 * tMDC v c := by
      rw [gMDC_def, tMDC_def, rPPM_Ioc hvc1 (by linarith), rPNM2_lt hvc2, rNDC_Ico hv1.le hv2]
      ring
    have hiff := mdcProvides_iff_of_div γ hv0 hc0 hD hND
    exact ⟨div_pos (sq_pos_of_pos (by linarith)) hD, mdc_threshold_lt_one hv0 hc0 hD hND, hiff,
      fun hγ ↦ ⟨hiff.mpr hγ, mdc_outcomes_template_I hvc1 hvc2 (hiff.mpr hγ)⟩⟩
  · have hv0 : 0 < v := by linarith
    have hc0 : 0 < c := by linarith
    have hvc1 : 3 / 4 ≤ v - c := by linarith [three_fourths_lt_two_add_sqrt_two_div_four]
    have hvc2 : v - c ≤ 1 := by linarith
    have hD : 0 < 4 * v - 3 := by linarith
    have hND : (gMDC v c + tMDC v c) * (4 * v - 3) =
        (2 * (2 * v - 2 * c - 1) ^ 2 - 1) * tMDC v c := by
      rw [gMDC_def, tMDC_def, rPPM_Ioc (by linarith) hvc2, rPNM2_ge hvc1, rNDC_Ico hv1.le hv2]
      ring
    have hiff := mdcProvides_iff_of_div γ hv0 hc0 hD hND
    exact ⟨div_nonneg (two_mul_sq_sub_one_nonneg hc2) hD.le, mdc_threshold_lt_one hv0 hc0 hD hND,
      hiff, fun hγ ↦ ⟨hiff.mpr hγ, mdc_outcomes_template_II hvc1 hvc2 (hiff.mpr hγ)⟩⟩

/-- Equilibrium MDC provision thresholds and closed-form outcomes in the high-valuation regime
`3 / 2 ≤ v` across all three active `(v, c)` subregions. -/
theorem table_mdc_outcomes_high_v (v c γ : ℝ) :
    (3 / 2 ≤ v → 0 < c → c < v - 1 →
      (mdcProvides v c γ ↔ γ ≤ 1 / 3) ∧
      (γ ≤ 1 / 3 →
        mdcProvides v c γ ∧ piMDC v c γ = (1 - γ) / 8 ∧ platformProfitMDC v c γ = (1 + γ) / 4 ∧
        csMDC v c γ = v - c - 3 / 4 ∧ swMDC v c γ = v - c - 1 / 4)) ∧
    (3 / 2 ≤ v → v - 1 ≤ c → c ≤ v - (2 + Real.sqrt 2) / 4 →
      0 ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / 3 ∧
      (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / 3 < 1 ∧
      (mdcProvides v c γ ↔ γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / 3) ∧
      (γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / 3 →
        mdcProvides v c γ ∧ piMDC v c γ = (1 - γ) / 8 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 - (1 - γ) / 4 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    (3 / 2 ≤ v → v - 3 / 4 < c → c < v - 1 / 2 →
      0 < (2 * v - 2 * c - 1) ^ 2 / 2 ∧
      (2 * v - 2 * c - 1) ^ 2 / 2 < 1 ∧
      (mdcProvides v c γ ↔ γ ≤ (2 * v - 2 * c - 1) ^ 2 / 2) ∧
      (γ ≤ (2 * v - 2 * c - 1) ^ 2 / 2 →
        mdcProvides v c γ ∧ piMDC v c γ = 0 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) := by
  refine ⟨fun hv hc1 hc2 ↦ ?_, fun hv hc1 hc2 ↦ ?_, fun hv hc1 hc2 ↦ ?_⟩
  · have hvc : 1 < v - c := by linarith
    have hiff : mdcProvides v c γ ↔ γ ≤ 1 / 3 := by
      refine mdcProvides_iff_of_div γ (by linarith) hc1 (by norm_num) ?_
      rw [gMDC_def, tMDC_def, rPPM_gt_one hvc, rPNM2_ge (by linarith), rNDC_ge hv]; ring
    exact ⟨hiff, fun hγ ↦ ⟨hiff.mpr hγ, mdc_outcomes_template_III hvc (hiff.mpr hγ)⟩⟩
  · have hv0 : 0 < v := by linarith
    have hc0 : 0 < c := by linarith
    have hvc1 : 3 / 4 ≤ v - c := by linarith [three_fourths_lt_two_add_sqrt_two_div_four]
    have hvc2 : v - c ≤ 1 := by linarith
    have hND : (gMDC v c + tMDC v c) * 3 = (2 * (2 * v - 2 * c - 1) ^ 2 - 1) * tMDC v c := by
      rw [gMDC_def, tMDC_def, rPPM_Ioc (by linarith) hvc2, rPNM2_ge hvc1, rNDC_ge hv]; ring
    have hiff := mdcProvides_iff_of_div γ hv0 hc0 (by norm_num) hND
    exact ⟨div_nonneg (two_mul_sq_sub_one_nonneg hc2) (by norm_num),
      mdc_threshold_lt_one hv0 hc0 (by norm_num) hND, hiff,
      fun hγ ↦ ⟨hiff.mpr hγ, mdc_outcomes_template_II hvc1 hvc2 (hiff.mpr hγ)⟩⟩
  · have hv0 : 0 < v := by linarith
    have hc0 : 0 < c := by linarith
    have hvc1 : 1 / 2 < v - c := by linarith
    have hvc2 : v - c < 3 / 4 := by linarith
    have hND : (gMDC v c + tMDC v c) * 2 = (2 * v - 2 * c - 1) ^ 2 * tMDC v c := by
      rw [gMDC_def, tMDC_def, rPPM_Ioc hvc1 (by linarith), rPNM2_lt hvc2, rNDC_ge hv]; ring
    have hiff := mdcProvides_iff_of_div γ hv0 hc0 (by norm_num) hND
    exact ⟨div_pos (sq_pos_of_pos (by linarith)) (by norm_num),
      mdc_threshold_lt_one hv0 hc0 (by norm_num) hND, hiff,
      fun hγ ↦ ⟨hiff.mpr hγ, mdc_outcomes_template_I hvc1 hvc2 (hiff.mpr hγ)⟩⟩

/-- Combined nine-region table of MDC data-monetization thresholds and closed-form seller net
profits, platform profits, consumer surplus, and social welfare across low, intermediate, and high
consumer valuations `v`. -/
theorem table_mdc_outcomes (v c γ : ℝ) :
    (1 / 2 < v → v ≤ 3 / 4 → 0 < c → c < v - 1 / 2 →
      (mdcProvides v c γ ↔ γ ≤ (2 * v - 2 * c - 1) ^ 2 / v ^ 2) ∧
      (γ ≤ (2 * v - 2 * c - 1) ^ 2 / v ^ 2 →
        mdcProvides v c γ ∧ piMDC v c γ = 0 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    ((2 + Real.sqrt 2) / 4 < v → v ≤ 1 → 0 < c → c ≤ v - (2 + Real.sqrt 2) / 4 →
      (mdcProvides v c γ ↔ γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (2 * v ^ 2 - 1)) ∧
      (γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (2 * v ^ 2 - 1) →
        mdcProvides v c γ ∧ piMDC v c γ = (1 - γ) / 8 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 - (1 - γ) / 4 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    (3 / 4 < v → v ≤ 1 → v - 3 / 4 < c → c < v - 1 / 2 →
      (mdcProvides v c γ ↔ γ ≤ (2 * v - 2 * c - 1) ^ 2 / v ^ 2) ∧
      (γ ≤ (2 * v - 2 * c - 1) ^ 2 / v ^ 2 →
        mdcProvides v c γ ∧ piMDC v c γ = 0 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    (1 < v → v < 3 / 2 → 0 < c → c < v - 1 →
      (mdcProvides v c γ ↔ γ ≤ 1 / (4 * v - 3)) ∧
      (γ ≤ 1 / (4 * v - 3) →
        mdcProvides v c γ ∧ piMDC v c γ = (1 - γ) / 8 ∧ platformProfitMDC v c γ = (1 + γ) / 4 ∧
        csMDC v c γ = v - c - 3 / 4 ∧ swMDC v c γ = v - c - 1 / 4)) ∧
    (1 < v → v < 3 / 2 → v - 3 / 4 < c → c < v - 1 / 2 →
      (mdcProvides v c γ ↔ γ ≤ (2 * v - 2 * c - 1) ^ 2 / (2 * v - 1)) ∧
      (γ ≤ (2 * v - 2 * c - 1) ^ 2 / (2 * v - 1) →
        mdcProvides v c γ ∧ piMDC v c γ = 0 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    (1 < v → v < 3 / 2 → v - 1 ≤ c → c ≤ v - (2 + Real.sqrt 2) / 4 →
      (mdcProvides v c γ ↔ γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (4 * v - 3)) ∧
      (γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / (4 * v - 3) →
        mdcProvides v c γ ∧ piMDC v c γ = (1 - γ) / 8 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 - (1 - γ) / 4 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    (3 / 2 ≤ v → 0 < c → c < v - 1 →
      (mdcProvides v c γ ↔ γ ≤ 1 / 3) ∧
      (γ ≤ 1 / 3 →
        mdcProvides v c γ ∧ piMDC v c γ = (1 - γ) / 8 ∧ platformProfitMDC v c γ = (1 + γ) / 4 ∧
        csMDC v c γ = v - c - 3 / 4 ∧ swMDC v c γ = v - c - 1 / 4)) ∧
    (3 / 2 ≤ v → v - 1 ≤ c → c ≤ v - (2 + Real.sqrt 2) / 4 →
      (mdcProvides v c γ ↔ γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / 3) ∧
      (γ ≤ (2 * (2 * v - 2 * c - 1) ^ 2 - 1) / 3 →
        mdcProvides v c γ ∧ piMDC v c γ = (1 - γ) / 8 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 - (1 - γ) / 4 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) ∧
    (3 / 2 ≤ v → v - 3 / 4 < c → c < v - 1 / 2 →
      (mdcProvides v c γ ↔ γ ≤ (2 * v - 2 * c - 1) ^ 2 / 2) ∧
      (γ ≤ (2 * v - 2 * c - 1) ^ 2 / 2 →
        mdcProvides v c γ ∧ piMDC v c γ = 0 ∧
        platformProfitMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 2 ∧
        csMDC v c γ = (2 * v - 2 * c - 1) ^ 2 / 4 ∧
        swMDC v c γ = 3 * (2 * v - 2 * c - 1) ^ 2 / 4)) := by
  have hlo := table_mdc_outcomes_low_v v c γ
  have hmid := table_mdc_outcomes_mid_v v c γ
  have hhi := table_mdc_outcomes_high_v v c γ
  exact ⟨fun a b d e ↦ (hlo.1 a b d e).2.2, fun a b d e ↦ (hlo.2.1 a b d e).2.2,
    fun a b d e ↦ (hlo.2.2 a b d e).2.2, fun a b d e ↦ (hmid.1 a b d e).2.2,
    fun a b d e ↦ (hmid.2.1 a b d e).2.2, fun a b d e ↦ (hmid.2.2 a b d e).2.2,
    hhi.1, fun a b d ↦ (hhi.2.1 a b d).2.2, fun a b d ↦ (hhi.2.2 a b d).2.2⟩

end MDCOutcomeTable

section MDCStakeholderEffects

private lemma coveragePPM_lt_of_lt_one {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (hv1 : v < 1) :
    coveragePPM v c < coverageNDC v := by
  rw [coveragePPM_def, coverageNDC_lt_one hv1]
  exact max_lt hv (lt_of_le_of_lt (min_le_left _ 1) (by linarith))

private lemma coveragePPM_le_coverageNDC {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    coveragePPM v c ≤ coverageNDC v := by
  rcases lt_or_ge v 1 with hv1 | hv1
  · exact (coveragePPM_lt_of_lt_one hv hc hv1).le
  · rw [coveragePPM_def, coverageNDC_ge_one hv1]; exact max_le (by norm_num) (min_le_right _ 1)

private lemma coveragePPM_eq_coverageNDC_iff {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    coveragePPM v c = coverageNDC v ↔ 1 ≤ v - c := by
  rcases lt_or_ge v 1 with hv1 | hv1
  · exact ⟨fun heq ↦ False.elim ((coveragePPM_lt_of_lt_one hv hc hv1).ne heq),
      fun hle ↦ by linarith⟩
  · rw [coveragePPM_def, coverageNDC_ge_one hv1]
    refine ⟨fun heq ↦ ?_, fun hle ↦ by rw [min_eq_right (by linarith), max_eq_right zero_le_one]⟩
    by_contra hlt
    exact (max_lt zero_lt_one (lt_of_le_of_lt (min_le_left _ 1) (by linarith))).ne heq

private lemma swPPM_lt_swNDC {v c : ℝ} (hv : 0 < v) (hc : 0 < c) : swPPM v c < swNDC v := by
  rcases lt_or_ge v 1 with hv1 | hv1
  · rw [swNDC_lt_one hv1]
    rcases le_or_gt (v - c) (1 / 2) with hvc | hvc
    · rw [swPPM_le_half hvc]; positivity
    · rw [swPPM_Ioc hvc (by linarith)]
      have hpos : 0 < 2 * v - 2 * c - 1 := by linarith
      nlinarith [mul_self_lt_mul_self hpos.le (by linarith : 2 * v - 2 * c - 1 < v)]
  · rw [swNDC_ge_one hv1]
    rcases le_or_gt (v - c) (1 / 2) with hvc1 | hvc1
    · rw [swPPM_le_half hvc1]; linarith
    · rcases le_or_gt (v - c) 1 with hvc2 | hvc2
      · rw [swPPM_Ioc hvc1 hvc2]
        rcases eq_or_lt_of_le hv1 with rfl | hv_gt
        · have hpos : 0 < 2 * (1 : ℝ) - 2 * c - 1 := by linarith
          nlinarith [mul_self_lt_mul_self hpos.le (by linarith : 2 * (1 : ℝ) - 2 * c - 1 < 1)]
        · nlinarith
      · rw [swPPM_gt_one hvc2]; linarith

private lemma csNDC_lt_csPPM_iff {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    csNDC v < csPPM v c ↔ (1 < v ∧ v < 3 / 2 ∧ 1 < v - c) ∨ (3 / 2 ≤ v ∧ c < 1 / 2) := by
  rcases lt_or_ge v 1 with hv1 | hv1
  · rw [csNDC_lt_one hv1]
    refine iff_of_false ?_ (by rintro (⟨h, _, _⟩ | ⟨h, _⟩) <;> linarith)
    rcases le_or_gt (v - c) (1 / 2) with hvc | hvc
    · rw [csPPM_le_half hvc]; intro h; nlinarith [sq_pos_of_pos hv]
    · rw [csPPM_Ioc hvc (by linarith)]
      have hpos : 0 < 2 * v - 2 * c - 1 := by linarith
      intro h; nlinarith [mul_self_lt_mul_self hpos.le (by linarith : 2 * v - 2 * c - 1 < v)]
  · rcases eq_or_lt_of_le hv1 with rfl | hv1_gt
    · rw [csNDC_Ico le_rfl (by norm_num)]
      refine iff_of_false ?_ (by rintro (⟨h, _, _⟩ | ⟨h, _⟩) <;> linarith)
      rcases le_or_gt (1 - c) (1 / 2) with hvc | hvc
      · rw [csPPM_le_half hvc]; norm_num
      · rw [csPPM_Ioc hvc (by linarith)]
        have hpos : 0 < 2 * (1 : ℝ) - 2 * c - 1 := by linarith
        intro h
        nlinarith [mul_self_lt_mul_self hpos.le (by linarith : 2 * (1 : ℝ) - 2 * c - 1 < 1)]
    · rcases lt_or_ge v (3 / 2) with hv2 | hv2
      · rw [csNDC_Ico hv1 hv2]
        rcases le_or_gt (v - c) 1 with hvc2 | hvc2
        · refine iff_of_false ?_ (by rintro (⟨_, _, h⟩ | ⟨h, _⟩) <;> linarith)
          rcases le_or_gt (v - c) (1 / 2) with hvc1 | hvc1
          · rw [csPPM_le_half hvc1]; norm_num
          · rw [csPPM_Ioc hvc1 hvc2]; intro h; nlinarith
        · rw [csPPM_gt_one hvc2]; exact iff_of_true (by linarith) (Or.inl ⟨hv1_gt, hv2, hvc2⟩)
      · rw [csNDC_ge hv2]
        rcases lt_or_ge c (1 / 2) with hc2 | hc2
        · rw [csPPM_gt_one (by linarith)]; exact iff_of_true (by linarith) (Or.inr ⟨hv2, hc2⟩)
        · refine iff_of_false ?_ (by rintro (⟨_, h, _⟩ | ⟨_, h⟩) <;> linarith)
          rcases le_or_gt (v - c) (1 / 2) with hvc1 | hvc1
          · rw [csPPM_le_half hvc1]; linarith
          · rcases le_or_gt (v - c) 1 with hvc2 | hvc2
            · rw [csPPM_Ioc hvc1 hvc2]; intro h; nlinarith
            · rw [csPPM_gt_one hvc2]; linarith

/-- Platform profit under MDC weakly exceeds platform profit under NDC for all `(v, c, γ)`. -/
theorem platformProfitNDC_le_platformProfitMDC (v c γ : ℝ) :
    platformProfitNDC v γ ≤ platformProfitMDC v c γ := by
  rw [platformProfitMDC_eq_ndc_add_max]; linarith [le_max_right (gMDC v c + (1 - γ) * tMDC v c) 0]

/-- Market coverage under MDC never exceeds market coverage under NDC for `0 < v` and `0 < c`. -/
theorem coverageMDC_le_coverageNDC {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c) :
    coverageMDC v c γ ≤ coverageNDC v := by
  by_cases h : mdcProvides v c γ
  · rw [coverageMDC_of_provides h]; exact coveragePPM_le_coverageNDC hv hc
  · rw [coverageMDC_of_not_provides h]

/-- Conditional on MDC data-service provision, market coverage equals NDC coverage if and only if
`1 ≤ v - c`. -/
theorem coverageMDC_eq_coverageNDC_iff_of_provides {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hprov : mdcProvides v c γ) : coverageMDC v c γ = coverageNDC v ↔ 1 ≤ v - c := by
  rw [coverageMDC_of_provides hprov]; exact coveragePPM_eq_coverageNDC_iff hv hc

/-- Conditional on MDC data-service provision with `v < 1`, market coverage strictly contracts
relative to NDC. -/
theorem coverageMDC_lt_coverageNDC_of_lt_one {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hprov : mdcProvides v c γ) (hv1 : v < 1) : coverageMDC v c γ < coverageNDC v := by
  rw [coverageMDC_of_provides hprov]; exact coveragePPM_lt_of_lt_one hv hc hv1

/-- Conditional on MDC data-service provision, each seller's net profit is strictly lower than
under NDC for `0 < v` and `0 < c`. -/
theorem piMDC_lt_piNDC {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hprov : mdcProvides v c γ) :
    piMDC v c γ < piNDC v γ := by
  have hγ1 : γ < 1 := gamma_lt_one_of_mdcProvides hv hc hprov
  rw [piMDC_of_provides hprov, piNDC_def]
  have hdiff : (1 - γ) * rNDC v - (1 - γ) * rPNM2 v c = (1 - γ) * tMDC v c := by
    rw [tMDC_def]; ring
  linarith [mul_pos (sub_pos.mpr hγ1) (tMDC_pos hv hc)]

/-- Seller net profit under MDC never exceeds seller net profit under NDC for `0 < v`, `0 < c`. -/
theorem piMDC_le_piNDC {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c) :
    piMDC v c γ ≤ piNDC v γ := by
  by_cases h : mdcProvides v c γ
  · exact (piMDC_lt_piNDC hv hc h).le
  · rw [piMDC_of_not_provides h]

/-- Conditional on MDC data-service provision, social welfare is strictly lower than under NDC for
`0 < v` and `0 < c`. -/
theorem swMDC_lt_swNDC {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hprov : mdcProvides v c γ) :
    swMDC v c γ < swNDC v := by
  rw [swMDC_of_provides hprov]; exact swPPM_lt_swNDC hv hc

/-- Social welfare under MDC never exceeds social welfare under NDC for `0 < v` and `0 < c`. -/
theorem swMDC_le_swNDC {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c) :
    swMDC v c γ ≤ swNDC v := by
  by_cases h : mdcProvides v c γ
  · exact (swMDC_lt_swNDC hv hc h).le
  · rw [swMDC_of_not_provides h]

/-- Conditional on MDC data-service provision, aggregate consumer surplus strictly exceeds NDC
consumer surplus if and only if `(1 < v ∧ v < 3 / 2 ∧ 1 < v - c) ∨ (3 / 2 ≤ v ∧ c < 1 / 2)`. -/
theorem csNDC_lt_csMDC_iff {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hprov : mdcProvides v c γ) :
    csNDC v < csMDC v c γ ↔
      (1 < v ∧ v < 3 / 2 ∧ 1 < v - c) ∨ (3 / 2 ≤ v ∧ c < 1 / 2) := by
  rw [csMDC_of_provides hprov]; exact csNDC_lt_csPPM_iff hv hc

/-- Unconditional characterization of strict consumer-surplus improvement under MDC relative to
NDC for `0 < v` and `0 < c`. -/
theorem csNDC_lt_csMDC_iff_provides_and {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c) :
    csNDC v < csMDC v c γ ↔
      mdcProvides v c γ ∧ ((1 < v ∧ v < 3 / 2 ∧ 1 < v - c) ∨ (3 / 2 ≤ v ∧ c < 1 / 2)) := by
  by_cases h : mdcProvides v c γ
  · exact ⟨fun hlt ↦ ⟨h, (csNDC_lt_csMDC_iff hv hc h).mp hlt⟩,
      fun ⟨_, hrhs⟩ ↦ (csNDC_lt_csMDC_iff hv hc h).mpr hrhs⟩
  · rw [csMDC_of_not_provides h]
    exact ⟨fun hlt ↦ False.elim (lt_irrefl _ hlt), fun ⟨hp, _⟩ ↦ False.elim (h hp)⟩

/-- Stakeholder effects of data monetization under Mandatory Data Collection relative to No Data
Collection for `0 < v`, `0 < c`, `0 ≤ γ`, and `γ < 1` conditional on `mdcProvides v c γ`: platform
profit weakly increases (and is nonnegative), market coverage weakly contracts (strictly when
`v < 1`, and with equality iff `1 ≤ v - c`), seller net profit (nonnegative) and social welfare
strictly decrease, and consumer surplus strictly rises if and only if
`(1 < v ∧ v < 3 / 2 ∧ 1 < v - c) ∨ (3 / 2 ≤ v ∧ c < 1 / 2)`. -/
theorem prop_mdc_stakeholder_effects {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hprov : mdcProvides v c γ) :
    0 ≤ platformProfitNDC v γ ∧
    platformProfitNDC v γ ≤ platformProfitMDC v c γ ∧
    coverageMDC v c γ ≤ coverageNDC v ∧ (coverageMDC v c γ = coverageNDC v ↔ 1 ≤ v - c) ∧
    (v < 1 → coverageMDC v c γ < coverageNDC v) ∧
    0 ≤ piMDC v c γ ∧ piMDC v c γ < piNDC v γ ∧ piMDC v c γ ≤ piNDC v γ ∧
    swMDC v c γ < swNDC v ∧ swMDC v c γ ≤ swNDC v ∧
    (csNDC v < csMDC v c γ ↔
      (1 < v ∧ v < 3 / 2 ∧ 1 < v - c) ∨ (3 / 2 ≤ v ∧ c < 1 / 2)) := by
  have hplat0 : 0 ≤ platformProfitNDC v γ := by
    rw [platformProfitNDC_def]
    exact mul_nonneg (mul_nonneg (by norm_num) hγ0) (rNDC_pos hv).le
  have hpi0 : 0 ≤ piMDC v c γ := by
    rw [piMDC_of_provides hprov, rPNM2_def]
    split_ifs <;> nlinarith [sub_pos.mpr hγ1]
  exact ⟨hplat0, platformProfitNDC_le_platformProfitMDC v c γ, coverageMDC_le_coverageNDC γ hv hc,
    coverageMDC_eq_coverageNDC_iff_of_provides hv hc hprov,
    coverageMDC_lt_coverageNDC_of_lt_one hv hc hprov, hpi0, piMDC_lt_piNDC hv hc hprov,
    piMDC_le_piNDC γ hv hc, swMDC_lt_swNDC hv hc hprov, swMDC_le_swNDC γ hv hc,
    csNDC_lt_csMDC_iff hv hc hprov⟩

/-- Specialization of MDC stakeholder effects relative to NDC on any `ContractMarket` conditional
on data-service provision. -/
theorem ContractMarket.prop_mdc_stakeholder_effects (m : ContractMarket)
    (hprov : mdcProvides m.v m.c m.γ) :
    platformProfitNDC m.v m.γ ≤ platformProfitMDC m.v m.c m.γ ∧
    coverageMDC m.v m.c m.γ ≤ coverageNDC m.v ∧
    (coverageMDC m.v m.c m.γ = coverageNDC m.v ↔ 1 ≤ m.v - m.c) ∧
    piMDC m.v m.c m.γ < piNDC m.v m.γ ∧ swMDC m.v m.c m.γ < swNDC m.v ∧
    (csNDC m.v < csMDC m.v m.c m.γ ↔
      (1 < m.v ∧ m.v < 3 / 2 ∧ 1 < m.v - m.c) ∨ (3 / 2 ≤ m.v ∧ m.c < 1 / 2)) := by
  have h := Papers.arxiv_2610_22864.prop_mdc_stakeholder_effects m.hv m.hc m.hγ0 m.hγ1 hprov
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2⟩

end MDCStakeholderEffects

end Papers.arxiv_2610_22864

end
