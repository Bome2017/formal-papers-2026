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
# Endogenous Voluntary Data Disclosure Equilibrium, Price-Coverage, and Profit Comparisons

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
endogenous product-market and data-contracting equilibrium under Voluntary Data Disclosure (VDD),
regime-by-regime equilibrium payoff and market-coverage closed forms, price and coverage
comparisons across VDD, Mandatory Data Collection (MDC), and No Data Collection (NDC), and seller
and platform profit comparisons from Hexiao Liu, Lijian Lu, and Mingzheng Wang, *The Source of
Data Value: Consumer Disclosure, Access Design, and Platform Monetization* (`arXiv:2610.22864v1`).

## Main declarations

- **VDD equilibrium & threat elimination**: `vddProvides_of_inRegionP1`,
  `vddProvides_of_inRegionP2`, `vddProvides_of_inRegionP3`, `pVDDUniform_of_P1_or_P3`,
  `omegaVDD_of_P1_or_P3`, `pVDDUniform_of_inRegionP2`, `omegaVDD_of_inRegionP2`,
  `pVDD_lt_pVDDUniform_of_mem`, `swVDD_eq_cs_add_revenue`, `swVDD_eq_cs_add_profits`,
  `prop_vdd_equilibrium`, `ContractMarket.prop_vdd_equilibrium`.
- **VDD outcome and market-coverage closed forms**: `coverageVDD_of_provides_eq`,
  `table_vdd_outcomes`, `table_market_coverage`.
- **Price and market-coverage comparisons**: `pNDC_le_pVDDUniform`, `pNDC_lt_pVDDUniform_iff`,
  `prop_vdd_ndc_price_comparison`, `coverageVDD_eq_min_ndc_add_mdc`,
  `prop_price_coverage_comparison`.
- **Seller and platform profit comparisons**: `gVDD_pos_iff`, `piMDC_le_piVDD`,
  `piMDC_lt_piVDD_of_provides`, `platformProfitNDC_le_platformProfitVDD`,
  `platformProfitMDC_le_platformProfitVDD_iff`, `prop_profit_comparison_vdd`.
- **Concrete scenario and region witnesses**: `fig3Market_vdd_equilibrium_outcomes`,
  `vdd_regionP2_and_P3_witnesses`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Section 3.3 (`\label{sec:vdd}`, `main.tex:582-608`) & Appendix
  EC.3 (`\label{app:subsec_equilibrium_vdd_proof}`, `main.tex:1577-1602`):
  `vddProvides_of_inRegionP1`, `vddProvides_of_inRegionP2`, `vddProvides_of_inRegionP3`,
  `pVDDUniform_of_P1_or_P3`, `omegaVDD_of_P1_or_P3`, `pVDDUniform_of_inRegionP2`,
  `omegaVDD_of_inRegionP2`, `pVDD_lt_pVDDUniform_of_mem`, `swVDD_eq_cs_add_revenue`,
  `swVDD_eq_cs_add_profits`, `prop_vdd_equilibrium`, `ContractMarket.prop_vdd_equilibrium`.
- Appendix EC.3 (`\label{tab:voluntary_equilibrium}`, `main.tex:1612-1650`, and
  `\label{tab:market_coverage}`, `main.tex:1667-1689`): `coverageVDD_of_provides_eq`,
  `table_vdd_outcomes`, `table_market_coverage`.
- Section 3.3 (`\label{prop:price_coverage_cmp}`, `main.tex:634-643`) & Appendix EC.3
  (`main.tex:1654-1660`): `pNDC_le_pVDDUniform`, `pNDC_lt_pVDDUniform_iff`,
  `prop_vdd_ndc_price_comparison`, `coverageVDD_eq_min_ndc_add_mdc`,
  `prop_price_coverage_comparison`.
- Section 3.3 (`\label{prop:profit_campare_vdd}`, `main.tex:678-685`, `main.tex:650`) & Appendix
  EC.3
  (`\label{app:proof_cmp_profit}`, `main.tex:1710-1718`): `gVDD_pos_iff`, `piMDC_le_piVDD`,
  `piMDC_lt_piVDD_of_provides`, `platformProfitNDC_le_platformProfitVDD`,
  `platformProfitMDC_le_platformProfitVDD_iff`, `prop_profit_comparison_vdd`,
  `fig3Market_vdd_equilibrium_outcomes`, `vdd_regionP2_and_P3_witnesses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

section VDDEquilibriumCharacterization

private lemma pNDC_of_le_one {v : ℝ} (hv : v ≤ 1) : pNDC v = v / 2 := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact pNDC_lt_one hlt
  · rw [pNDC_Ico le_rfl (by norm_num)]; norm_num

private lemma rNDC_of_le_one {v : ℝ} (hv : v ≤ 1) : rNDC v = v ^ 2 / 4 := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact rNDC_lt_one hlt
  · rw [rNDC_Ico le_rfl (by norm_num)]; norm_num

private lemma csNDC_of_le_one {v : ℝ} (hv : v ≤ 1) : csNDC v = v ^ 2 / 4 := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact csNDC_lt_one hlt
  · rw [csNDC_Ico le_rfl (by norm_num)]; norm_num

private lemma swNDC_of_le_one {v : ℝ} (hv : v ≤ 1) : swNDC v = 3 * v ^ 2 / 4 := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact swNDC_lt_one hlt
  · rw [swNDC_ge_one le_rfl]; norm_num

private lemma inVDDPPRegionA_of_inRegionP2 {v c : ℝ} (h : inRegionP2 v c) :
    inVDDPPRegionA v c := by
  have hp2 := (inRegionP2_iff v c).1 h
  exact (inVDDPPRegionA_iff v c).2
    (Or.inr ⟨by linarith [hp2.1], hp2.2.symm.le, not_inRegionP3_of_inRegionP2 h⟩)

private lemma not_regionA_of_P3 {v c : ℝ} (hp3 : inRegionP3 v c) : ¬ inVDDPPRegionA v c :=
  (inVDDPPRegionB_iff_not_regionA v c).1 ((inVDDPPRegionB_iff v c).2 (Or.inr hp3))

private lemma eq_sub_half_of_P1_regionA {v c : ℝ} (hp1 : inRegionP1 v c)
    (hA : inVDDPPRegionA v c) : c = v - 1 / 2 := by
  rcases (inRegionP1_iff v c).1 hp1 with ⟨hv1, hv2, _, hcv⟩
  rcases (inVDDPPRegionA_iff v c).1 hA with hvle | ⟨_, hcm, _⟩
  · linarith
  · rw [min_eq_left (by linarith)] at hcm; exact le_antisymm hcv hcm

private lemma p1_or_p3_bounds {v c : ℝ} (h : inRegionP1 v c ∨ inRegionP3 v c) :
    1 / 2 < v ∧ 0 < c ∧ 0 < 1 - v + c ∧ c ≤ v - 1 / 2 := by
  rcases h with hp1 | hp3
  · rcases (inRegionP1_iff v c).1 hp1 with ⟨hv1, hv2, hc0, hcv⟩
    exact ⟨hv1, hc0, by linarith, hcv⟩
  · have hb := inRegionP3_bounds hp3
    have hinv : 0 < 1 / (4 * (v - 1)) := div_pos (by norm_num) (by linarith [hb.1])
    exact ⟨by linarith [hb.1], by linarith [hb.2.2.1], by linarith [hb.2.2.2.1], hb.2.2.2.2.1.le⟩

/-- Every parameter pair in `inRegionP1` induces data-service provision under VDD. -/
theorem vddProvides_of_inRegionP1 {v c : ℝ} (h : inRegionP1 v c) : vddProvides v c := by
  rcases (inRegionP1_iff v c).1 h with ⟨hv1, _, hc0, _⟩
  exact (vddProvides_iff_inVDDProvisionRegion (by linarith) hc0).2
    ((inVDDProvisionRegion_iff v c).2 (Or.inl h))

/-- Every parameter pair in `inRegionP2` induces data-service provision under VDD. -/
theorem vddProvides_of_inRegionP2 {v c : ℝ} (h : inRegionP2 v c) : vddProvides v c := by
  rcases (inRegionP2_iff v c).1 h with ⟨hv1, hceq⟩
  have hc0 : 0 < c := by rw [hceq]; exact lt_min (by linarith) (by norm_num)
  exact (vddProvides_iff_inVDDProvisionRegion (by linarith) hc0).2
    ((inVDDProvisionRegion_iff v c).2 (Or.inr (Or.inl h)))

/-- Every parameter pair in `inRegionP3` induces data-service provision under VDD. -/
theorem vddProvides_of_inRegionP3 {v c : ℝ} (h : inRegionP3 v c) : vddProvides v c := by
  have hb := inRegionP3_bounds h
  exact (vddProvides_iff_inVDDProvisionRegion (by linarith [hb.1]) (by linarith [hb.2.2.1])).2
    ((inVDDProvisionRegion_iff v c).2 (Or.inr (Or.inr h)))

/-- Equilibrium symmetric uniform anonymous price on `inRegionP1 v c ∨ inRegionP3 v c`. -/
theorem pVDDUniform_of_P1_or_P3 {v c : ℝ} (h : inRegionP1 v c ∨ inRegionP3 v c) :
    pVDDUniform v c = max (v / 2) (2 * v - c - 1) := by
  have hprov : vddProvides v c := h.elim vddProvides_of_inRegionP1 vddProvides_of_inRegionP3
  have hb := p1_or_p3_bounds h
  rw [pVDDUniform_of_provides hprov]
  by_cases hA : inVDDPPRegionA v c
  · rcases h with hp1 | hp3
    · have hv2 := ((inRegionP1_iff v c).1 hp1).2.1
      rw [pPPVUniform_of_regionA hA, pNDC_of_le_one hv2, eq_sub_half_of_P1_regionA hp1 hA,
        max_eq_left (by linarith)]
    · exact absurd hA (not_regionA_of_P3 hp3)
  · have hvc : v - c < 1 := by linarith [hb.2.2.1]
    rw [pPPVUniform_of_not_regionA hA]; simp only [hvc, ↓reduceIte]

/-- Equilibrium consumer opt-in set on `inRegionP1 v c ∨ inRegionP3 v c`. -/
theorem omegaVDD_of_P1_or_P3 {v c : ℝ} (h : inRegionP1 v c ∨ inRegionP3 v c) :
    omegaVDD v c = Set.Icc (max 0 (1 - v + c)) (min 1 (v - c)) := by
  have hprov : vddProvides v c := h.elim vddProvides_of_inRegionP1 vddProvides_of_inRegionP3
  rw [omegaVDD_of_provides hprov]
  by_cases hA : inVDDPPRegionA v c
  · rcases h with hp1 | hp3
    · rcases (inRegionP1_iff v c).1 hp1 with ⟨hv1, hv2, _, _⟩
      have hceq := eq_sub_half_of_P1_regionA hp1 hA
      have hsing : 1 / 2 < v ∧ c = min (v - 1 / 2) 1 :=
        ⟨hv1, hceq.trans (min_eq_left (by linarith)).symm⟩
      rw [omegaPPV_of_regionA hA, ite_eq_left_iff.mpr fun hnot ↦ absurd hsing hnot, hceq,
        show 1 - v + (v - 1 / 2) = (1 / 2 : ℝ) by ring,
        show v - (v - 1 / 2) = (1 / 2 : ℝ) by ring,
        max_eq_right (by norm_num), min_eq_right (by norm_num), Set.Icc_self]
    · exact absurd hA (not_regionA_of_P3 hp3)
  · exact omegaPPV_of_not_regionA hA

private lemma omegaVDD_eq_Icc_of_P1_or_P3 {v c : ℝ} (h : inRegionP1 v c ∨ inRegionP3 v c) :
    omegaVDD v c = Set.Icc (1 - v + c) (v - c) := by
  have hb := p1_or_p3_bounds h
  rw [omegaVDD_of_P1_or_P3 h, max_eq_right hb.2.2.1.le, min_eq_right (by linarith [hb.2.2.1])]

/-- Equilibrium symmetric uniform anonymous price on `inRegionP2 v c`. -/
theorem pVDDUniform_of_inRegionP2 {v c : ℝ} (h : inRegionP2 v c) :
    pVDDUniform v c = pNDC v := by
  rw [pVDDUniform_of_provides (vddProvides_of_inRegionP2 h),
    pPPVUniform_of_regionA (inVDDPPRegionA_of_inRegionP2 h)]

/-- Singleton midpoint equilibrium opt-in set `{1 / 2}` on `inRegionP2 v c`. -/
theorem omegaVDD_of_inRegionP2 {v c : ℝ} (h : inRegionP2 v c) :
    omegaVDD v c = {1 / 2} := by
  rcases (inRegionP2_iff v c).1 h with ⟨hv1, hceq⟩
  have hsing : 1 / 2 < v ∧ c = min (v - 1 / 2) 1 := ⟨by linarith, hceq⟩
  rw [omegaVDD_of_provides (vddProvides_of_inRegionP2 h),
    omegaPPV_of_regionA (inVDDPPRegionA_of_inRegionP2 h),
    ite_eq_left_iff.mpr fun hnot ↦ absurd hsing hnot]

private lemma pVDD_lt_pVDDUniform_of_provides {v c x : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hprov : vddProvides v c) (hx : x ∈ omegaVDD v c) :
    pVDD1 x < pVDDUniform v c ∧ pVDD2 x < pVDDUniform v c := by
  have h13_or_2 : (inRegionP1 v c ∨ inRegionP3 v c) ∨ inRegionP2 v c := by
    rcases (inVDDProvisionRegion_iff v c).1
      ((vddProvides_iff_inVDDProvisionRegion hv hc).1 hprov) with hp1 | hp2 | hp3
    · exact Or.inl (Or.inl hp1)
    · exact Or.inr hp2
    · exact Or.inl (Or.inr hp3)
  rcases h13_or_2 with hp13 | hp2
  · rw [omegaVDD_eq_Icc_of_P1_or_P3 hp13] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [pVDDUniform_of_P1_or_P3 hp13, pVDD1_def, pVDD2_def]
    have hp_pos : 0 < max (v / 2) (2 * v - c - 1) :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hp_ge : 2 * v - c - 1 ≤ max (v / 2) (2 * v - c - 1) := le_max_right _ _
    exact ⟨max_lt (by linarith) hp_pos, max_lt (by linarith) hp_pos⟩
  · rw [omegaVDD_of_inRegionP2 hp2, Set.mem_singleton_iff] at hx
    subst hx; rw [pVDDUniform_of_inRegionP2 hp2, pVDD1_def, pVDD2_def]
    norm_num; exact pNDC_pos hv

/-- Every opt-in consumer `x ∈ omegaVDD v c` receives personalized prices from both sellers that
are strictly below the anonymous uniform price `pVDDUniform v c` for `0 < v` and `0 < c`. -/
theorem pVDD_lt_pVDDUniform_of_mem {v c x : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hx : x ∈ omegaVDD v c) : pVDD1 x < pVDDUniform v c ∧ pVDD2 x < pVDDUniform v c := by
  have hprov : vddProvides v c := by
    by_contra hnot; rw [omegaVDD_of_not_provides hnot] at hx; exact hx
  exact pVDD_lt_pVDDUniform_of_provides hv hc hprov hx

/-- Social welfare under VDD equals aggregate consumer surplus plus total gross seller revenue. -/
theorem swVDD_eq_cs_add_revenue (v c : ℝ) : swVDD v c = csVDD v c + 2 * rVDD v c := by
  by_cases h : vddProvides v c
  · rw [swVDD_of_provides h, csVDD_of_provides h, rVDD_of_provides h, swPPV_def]
  · rw [swVDD_of_not_provides h, csVDD_of_not_provides h, rVDD_of_not_provides h,
      swNDC_eq_cs_add_revenue]

/-- Social welfare under VDD equals consumer surplus plus platform and seller net profits. -/
theorem swVDD_eq_cs_add_profits (v c γ : ℝ) :
    swVDD v c = csVDD v c + platformProfitVDD v c γ + 2 * piVDD v c γ := by
  rw [piVDD_eq_piNDC]
  by_cases h : vddProvides v c
  · rw [swVDD_of_provides h, csVDD_of_provides h, platformProfitVDD_eq_ndc_add_two_gVDD γ h,
      swPPV_def, platformProfitNDC_def, piNDC_def, gVDD_def]; ring
  · rw [swVDD_of_not_provides h, csVDD_of_not_provides h, platformProfitVDD_of_not_provides h,
      swNDC_eq_cs_add_profits]

/-- Complete characterization of the endogenous Voluntary Data Disclosure equilibrium and threat
elimination for `0 < v` and `0 < c`: full-implementation and unique tight sequential access fees,
vanishing threat effect `tVDD v c = 0`, commission-independent platform data value `2 * gVDD v c`,
service-provision equivalence with `inRegionP1 v c ∨ inRegionP2 v c ∨ inRegionP3 v c`, equilibrium
uniform and personalized prices, opt-in sets, strict personalized markdown on `omegaVDD v c`, and
exact social-welfare accounting. -/
theorem prop_vdd_equilibrium {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c) :
    (IsFullImplementationSchedule (vddRevenues v c) γ (vddFees v c γ) ∧
      IsTightImplementationSchedule (vddRevenues v c) γ (vddFees v c γ) ∧
      (∀ F : FeeSchedule,
        IsTightImplementationSchedule (vddRevenues v c) γ F → F = vddFees v c γ) ∧
      (vddFees v c γ).f1 = (1 - γ) * (rPPV v c - rNDC v) ∧
      (vddFees v c γ).f2AC = (1 - γ) * (rPPV v c - rNDC v) ∧
      (vddFees v c γ).f2RE = 0) ∧
    (tVDD v c = 0 ∧
      platformDataValue (vddRevenues v c) γ = 2 * gVDD v c ∧
      (vddProvides v c ↔ (omegaPPV v c).Nonempty ∧ 0 ≤ gVDD v c) ∧
      (vddProvides v c ↔ inRegionP1 v c ∨ inRegionP2 v c ∨ inRegionP3 v c)) ∧
    (vddProvides v c →
      (inRegionP1 v c ∨ inRegionP3 v c →
        pVDDUniform v c = max (v / 2) (2 * v - c - 1) ∧
        omegaVDD v c = Set.Icc (max 0 (1 - v + c)) (min 1 (v - c))) ∧
      (inRegionP2 v c → pVDDUniform v c = pNDC v ∧ omegaVDD v c = {1 / 2}) ∧
      (∀ x : ℝ, pVDD1 x = max (1 - 2 * x) 0 ∧ pVDD2 x = max (2 * x - 1) 0) ∧
      (∀ x ∈ omegaVDD v c, pVDD1 x < pVDDUniform v c ∧ pVDD2 x < pVDDUniform v c)) ∧
    swVDD v c = csVDD v c + platformProfitVDD v c γ + 2 * piVDD v c γ := by
  have hfees := lemma_seller_adoption_fees (vddRevenues v c) γ
  rw [← vddFees_def] at hfees
  refine ⟨⟨hfees.1, hfees.2.1, hfees.2.2.1, by rw [vddFees_f1, gVDD_def],
      by rw [vddFees_f2AC, gVDD_def], vddFees_f2RE v c γ⟩,
    ⟨tVDD_eq_zero v c, platformDataValue_vddRevenues v c γ, vddProvides_iff v c,
      (vddProvides_iff_inVDDProvisionRegion hv hc).trans (inVDDProvisionRegion_iff v c)⟩,
    fun hprov ↦ ⟨fun hp13 ↦ ⟨pVDDUniform_of_P1_or_P3 hp13, omegaVDD_of_P1_or_P3 hp13⟩,
      fun hp2 ↦ ⟨pVDDUniform_of_inRegionP2 hp2, omegaVDD_of_inRegionP2 hp2⟩,
      fun x ↦ ⟨pVDD1_def x, pVDD2_def x⟩,
      fun x hx ↦ pVDD_lt_pVDDUniform_of_provides hv hc hprov hx⟩,
    swVDD_eq_cs_add_profits v c γ⟩

/-- Specialization of the endogenous VDD equilibrium characterization to any `ContractMarket`,
additionally establishing strict positivity of seller net profits, nonnegativity of platform
profit, and nonnegativity of equilibrium-path access fees conditional on provision. -/
theorem ContractMarket.prop_vdd_equilibrium (m : ContractMarket) :
    (vddProvides m.v m.c ↔ inRegionP1 m.v m.c ∨ inRegionP2 m.v m.c ∨ inRegionP3 m.v m.c) ∧
    0 < piVDD m.v m.c m.γ ∧
    0 ≤ platformProfitVDD m.v m.c m.γ ∧
    (vddProvides m.v m.c →
      0 ≤ (vddFees m.v m.c m.γ).f1 ∧ 0 ≤ (vddFees m.v m.c m.γ).f2AC) := by
  have hmain := Papers.arxiv_2610_22864.prop_vdd_equilibrium m.γ m.hv m.hc
  have hpi : 0 < piVDD m.v m.c m.γ := by
    rw [piVDD_eq_piNDC, piNDC_def]; exact mul_pos m.one_sub_γ_pos (rNDC_pos m.hv)
  have hndc0 : 0 ≤ platformProfitNDC m.v m.γ := by
    rw [platformProfitNDC_def]
    exact mul_nonneg (mul_nonneg (by norm_num) m.hγ0) (rNDC_pos m.hv).le
  have hplat : 0 ≤ platformProfitVDD m.v m.c m.γ := by
    by_cases hp : vddProvides m.v m.c
    · rw [platformProfitVDD_eq_ndc_add_two_gVDD m.γ hp]
      linarith [((vddProvides_iff m.v m.c).1 hp).2]
    · rw [platformProfitVDD_of_not_provides hp]; exact hndc0
  refine ⟨hmain.2.1.2.2.2, hpi, hplat, fun hp ↦ ?_⟩
  have hf : 0 ≤ (1 - m.γ) * gVDD m.v m.c :=
    mul_nonneg m.one_sub_γ_pos.le ((vddProvides_iff m.v m.c).1 hp).2
  exact ⟨by rw [vddFees_f1]; exact hf, by rw [vddFees_f2AC]; exact hf⟩

end VDDEquilibriumCharacterization

section VDDOutcomesAndCoverageTables

/-- Closed-form seller net profits, platform profits, consumer surplus, and social welfare across
all four parameter subregimes of the VDD service-provision region (`inRegionP1` with
`3 * v / 2 - 1 ≤ c`, `inRegionP1` with `c < 3 * v / 2 - 1`, `inRegionP3`, and `inRegionP2`). -/
theorem table_vdd_outcomes (v c γ : ℝ) :
    (inRegionP1 v c ∧ 3 * v / 2 - 1 ≤ c →
      vddProvides v c ∧
      piVDD v c γ = (1 - γ) * (v ^ 2 / 4) ∧
      platformProfitVDD v c γ = (γ * v ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 2 ∧
      csVDD v c = (v ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4 ∧
      swVDD v c = (3 * v ^ 2 + 3 * (2 * v - 2 * c - 1) ^ 2) / 4) ∧
    (inRegionP1 v c ∧ c < 3 * v / 2 - 1 →
      vddProvides v c ∧
      piVDD v c γ = (1 - γ) * (v ^ 2 / 4) ∧
      platformProfitVDD v c γ = (γ * v ^ 2 + (1 - v) * (5 * v - 4 * c - 3)) / 2 ∧
      csVDD v c = (4 * (1 - v + c) ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4 ∧
      swVDD v c = (4 * v ^ 2 + 12 * c ^ 2 - (2 * v - 1 + 2 * c) ^ 2) / 4) ∧
    (inRegionP3 v c →
      vddProvides v c ∧
      piVDD v c γ = (1 - γ) * (1 / 2) ∧
      platformProfitVDD v c γ = γ - 1 / 2 + 2 * (v - 1) * (1 - v + c) ∧
      csVDD v c = (4 * (1 - v + c) ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4 ∧
      swVDD v c = (4 * v ^ 2 + 12 * c ^ 2 - (2 * v - 1 + 2 * c) ^ 2) / 4) ∧
    (inRegionP2 v c →
      vddProvides v c ∧
      piVDD v c γ = (1 - γ) * rNDC v ∧
      platformProfitVDD v c γ = 2 * γ * rNDC v ∧
      csVDD v c = csNDC v ∧
      swVDD v c = swNDC v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hp1, hc3⟩
    have hprov := vddProvides_of_inRegionP1 hp1
    have hv2 := ((inRegionP1_iff v c).1 hp1).2.1
    have hr_ndc : rNDC v = v ^ 2 / 4 := rNDC_of_le_one hv2
    rw [piVDD_eq_piNDC, piNDC_def, hr_ndc, platformProfitVDD_eq_ndc_add_two_gVDD γ hprov,
      platformProfitNDC_def, hr_ndc, gVDD_def, hr_ndc, csVDD_of_provides hprov,
      swVDD_of_provides hprov]
    by_cases hA : inVDDPPRegionA v c
    · have hceq := eq_sub_half_of_P1_regionA hp1 hA
      rw [rPPV_of_regionA hA, hr_ndc, csPPV_of_regionA hA, csNDC_of_le_one hv2,
        (swPPV_closed_forms v c).1 hA, swNDC_of_le_one hv2]
      refine ⟨hprov, rfl, ?_, ?_, ?_⟩ <;> (rw [hceq]; ring)
    · have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff_not_regionA v c).2 hA
      rw [rPPV_of_not_regionA hA, csPPV_of_not_regionA hA, (swPPV_closed_forms v c).2.1 hB hc3]
      refine ⟨hprov, rfl, ?_, ?_, rfl⟩
      · simp only [hc3, ↓reduceIte]; ring
      · simp only [hc3, ↓reduceIte]
  · rintro ⟨hp1, hc3⟩
    have hprov := vddProvides_of_inRegionP1 hp1
    rcases (inRegionP1_iff v c).1 hp1 with ⟨hv1, hv2, hc0, _⟩
    have hB : inVDDPPRegionB v c :=
      (inVDDPPRegionB_iff v c).2 (Or.inl ⟨hv1, lt_min (by linarith) (by linarith)⟩)
    have hA : ¬ inVDDPPRegionA v c := (inVDDPPRegionB_iff_not_regionA v c).1 hB
    have hvc : v - c < 1 := by linarith
    have hr_ndc : rNDC v = v ^ 2 / 4 := rNDC_of_le_one hv2
    rw [piVDD_eq_piNDC, piNDC_def, hr_ndc, platformProfitVDD_eq_ndc_add_two_gVDD γ hprov,
      platformProfitNDC_def, hr_ndc, gVDD_def, hr_ndc, rPPV_of_not_regionA hA,
      csVDD_of_provides hprov, csPPV_of_not_regionA hA, swVDD_of_provides hprov,
      (swPPV_closed_forms v c).2.2.1 hB hc3 hvc]
    refine ⟨hprov, rfl, ?_, ?_, rfl⟩
    · simp only [not_le.mpr hc3, ↓reduceIte, max_eq_right (by linarith : 0 ≤ 1 - v + c)]; ring
    · simp only [not_le.mpr hc3, hvc, ↓reduceIte]
  · intro hp3
    have hprov := vddProvides_of_inRegionP3 hp3
    have hb := inRegionP3_bounds hp3
    have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff v c).2 (Or.inr hp3)
    have hA : ¬ inVDDPPRegionA v c := not_regionA_of_P3 hp3
    have hc3 : c < 3 * v / 2 - 1 := by linarith [hb.1, hb.2.2.2.2.1]
    have hinv : 0 < 1 / (4 * (v - 1)) := div_pos (by norm_num) (by linarith [hb.1])
    have hvc : v - c < 1 := by linarith [hb.2.2.2.1]
    have hr_ndc : rNDC v = 1 / 2 := rNDC_ge hb.1.le
    rw [piVDD_eq_piNDC, piNDC_def, hr_ndc, platformProfitVDD_eq_ndc_add_two_gVDD γ hprov,
      platformProfitNDC_def, hr_ndc, gVDD_def, hr_ndc, rPPV_of_not_regionA hA,
      csVDD_of_provides hprov, csPPV_of_not_regionA hA, swVDD_of_provides hprov,
      (swPPV_closed_forms v c).2.2.1 hB hc3 hvc]
    refine ⟨hprov, rfl, ?_, ?_, rfl⟩
    · simp only [not_le.mpr hc3, ↓reduceIte, max_eq_right (by linarith : 0 ≤ 1 - v + c)]; ring
    · simp only [not_le.mpr hc3, hvc, ↓reduceIte]
  · intro hp2
    have hprov := vddProvides_of_inRegionP2 hp2
    have hA := inVDDPPRegionA_of_inRegionP2 hp2
    rw [piVDD_eq_piNDC, piNDC_def, platformProfitVDD_eq_ndc_add_two_gVDD γ hprov,
      platformProfitNDC_def, gVDD_def, rPPV_of_regionA hA, csVDD_of_provides hprov,
      csPPV_of_regionA hA, swVDD_of_provides hprov, (swPPV_closed_forms v c).1 hA]
    exact ⟨hprov, rfl, by ring, rfl, rfl⟩

/-- Conditional on VDD data-service provision, equilibrium market coverage equals
`min 1 (v + max 0 (2 * v - 2 * c - 1))` across all `0 < v` and `0 < c`. -/
theorem coverageVDD_of_provides_eq {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (h : vddProvides v c) :
    coverageVDD v c = min 1 (v + max 0 (2 * v - 2 * c - 1)) := by
  rw [coverageVDD_of_provides h]; exact (coveragePPV_eq_subgame_demand hv hc).2

/-- Closed-form equilibrium market coverage across NDC, MDC (provided and withheld), and VDD
(provided and withheld) for `0 < v` and `0 < c`. -/
theorem table_market_coverage {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c) :
    coverageNDC v = min v 1 ∧
    (mdcProvides v c γ → coverageMDC v c γ = max 0 (min (2 * v - 2 * c - 1) 1)) ∧
    (¬ mdcProvides v c γ → coverageMDC v c γ = min v 1) ∧
    (vddProvides v c → coverageVDD v c = min 1 (v + max 0 (2 * v - 2 * c - 1))) ∧
    (¬ vddProvides v c → coverageVDD v c = min v 1) :=
  ⟨coverageNDC_def v,
    fun hm ↦ by rw [coverageMDC_of_provides hm, coveragePPM_def],
    fun hm ↦ by rw [coverageMDC_of_not_provides hm, coverageNDC_def],
    fun hvdd ↦ coverageVDD_of_provides_eq hv hc hvdd,
    fun hvdd ↦ by rw [coverageVDD_of_not_provides hvdd, coverageNDC_def]⟩

end VDDOutcomesAndCoverageTables

section VDDPriceAndCoverageComparisons

/-- Relative to NDC, the equilibrium uniform anonymous price under VDD satisfies
`pNDC v ≤ pVDDUniform v c` across all `0 < v` and `0 < c`. -/
theorem pNDC_le_pVDDUniform {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    pNDC v ≤ pVDDUniform v c := by
  by_cases hvdd : vddProvides v c
  · rcases (inVDDProvisionRegion_iff v c).1
      ((vddProvides_iff_inVDDProvisionRegion hv hc).1 hvdd) with hp1 | hp2 | hp3
    · rw [pVDDUniform_of_P1_or_P3 (Or.inl hp1), pNDC_of_le_one ((inRegionP1_iff v c).1 hp1).2.1]
      exact le_max_left _ _
    · rw [pVDDUniform_of_inRegionP2 hp2]
    · have hb := inRegionP3_bounds hp3
      rw [pVDDUniform_of_P1_or_P3 (Or.inr hp3), pNDC_ge hb.1.le]
      exact le_trans (by linarith [hb.1, hb.2.2.2.2.1]) (le_max_right _ _)
  · rw [pVDDUniform_of_not_provides hvdd]

/-- Strict uniform-price increase `pNDC v < pVDDUniform v c` occurs for `0 < v` and `0 < c` if and
only if `(2 / 3 < v ∧ v ≤ 1 ∧ c < 3 * v / 2 - 1) ∨ inRegionP3 v c`. -/
theorem pNDC_lt_pVDDUniform_iff {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    pNDC v < pVDDUniform v c ↔ (2 / 3 < v ∧ v ≤ 1 ∧ c < 3 * v / 2 - 1) ∨ inRegionP3 v c := by
  constructor
  · intro hlt
    have hvdd : vddProvides v c := by
      by_contra hnot; rw [pVDDUniform_of_not_provides hnot] at hlt; exact lt_irrefl _ hlt
    rcases (inVDDProvisionRegion_iff v c).1
      ((vddProvides_iff_inVDDProvisionRegion hv hc).1 hvdd) with hp1 | hp2 | hp3
    · have hv2 := ((inRegionP1_iff v c).1 hp1).2.1
      rw [pVDDUniform_of_P1_or_P3 (Or.inl hp1), pNDC_of_le_one hv2, lt_max_iff] at hlt
      rcases hlt with h | h
      · exact absurd h (lt_irrefl _)
      · exact Or.inl ⟨by linarith, hv2, by linarith⟩
    · rw [pVDDUniform_of_inRegionP2 hp2] at hlt; exact absurd hlt (lt_irrefl _)
    · exact Or.inr hp3
  · rintro (⟨hv23, hv1, hc3⟩ | hp3)
    · have hp1 : inRegionP1 v c := (inRegionP1_iff v c).2 ⟨by linarith, hv1, hc, by linarith⟩
      rw [pVDDUniform_of_P1_or_P3 (Or.inl hp1), pNDC_of_le_one hv1]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · have hb := inRegionP3_bounds hp3
      rw [pVDDUniform_of_P1_or_P3 (Or.inr hp3), pNDC_ge hb.1.le]
      exact lt_of_lt_of_le (by linarith [hb.1, hb.2.2.2.2.1]) (le_max_right _ _)

/-- Comparison of VDD uniform and personalized prices against the NDC uniform price conditional on
`vddProvides v c`: weak uniform-price increase with exact strict-increase locus, weak personalized
markdown relative to `pNDC v` outside `2 / 3 < v ≤ 1 ∧ c < 3 * v / 4 - 1 / 2`, and exact
sub-intervals `[1 - (v - c), (2 - v) / 4)` and `((2 + v) / 4, v - c]` inside `omegaVDD v c` on
which personalized prices strictly exceed `pNDC v`. -/
theorem prop_vdd_ndc_price_comparison {v c : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hvdd : vddProvides v c) :
    pNDC v ≤ pVDDUniform v c ∧
    (pNDC v < pVDDUniform v c ↔ (2 / 3 < v ∧ v ≤ 1 ∧ c < 3 * v / 2 - 1) ∨ inRegionP3 v c) ∧
    (¬ (2 / 3 < v ∧ v ≤ 1 ∧ c < 3 * v / 4 - 1 / 2) →
      ∀ x ∈ omegaVDD v c, pVDD1 x ≤ pNDC v ∧ pVDD2 x ≤ pNDC v) ∧
    (2 / 3 < v ∧ v ≤ 1 ∧ c < 3 * v / 4 - 1 / 2 →
      Set.Ico (1 - (v - c)) ((2 - v) / 4) ⊆ omegaVDD v c ∧
      Set.Ioc ((2 + v) / 4) (v - c) ⊆ omegaVDD v c ∧
      ∀ x ∈ omegaVDD v c,
        (pNDC v < pVDD1 x ↔ x ∈ Set.Ico (1 - (v - c)) ((2 - v) / 4)) ∧
        (pNDC v < pVDD2 x ↔ x ∈ Set.Ioc ((2 + v) / 4) (v - c)) ∧
        (x ∉ Set.Ico (1 - (v - c)) ((2 - v) / 4) → pVDD1 x ≤ pNDC v) ∧
        (x ∉ Set.Ioc ((2 + v) / 4) (v - c) → pVDD2 x ≤ pNDC v)) := by
  refine ⟨pNDC_le_pVDDUniform hv hc, pNDC_lt_pVDDUniform_iff hv hc, ?_, ?_⟩
  · intro hnot x hx
    rcases (inVDDProvisionRegion_iff v c).1
      ((vddProvides_iff_inVDDProvisionRegion hv hc).1 hvdd) with hp1 | hp2 | hp3
    · have hv1 := ((inRegionP1_iff v c).1 hp1).2.1
      have hc_ge : 3 * v / 4 - 1 / 2 ≤ c := by
        by_contra hlt; push Not at hlt; exact hnot ⟨by linarith, hv1, hlt⟩
      rw [omegaVDD_eq_Icc_of_P1_or_P3 (Or.inl hp1)] at hx
      rcases hx with ⟨hx1, hx2⟩
      rw [pNDC_of_le_one hv1, pVDD1_def, pVDD2_def]
      exact ⟨max_le (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩
    · rw [omegaVDD_of_inRegionP2 hp2, Set.mem_singleton_iff] at hx
      subst hx; rw [pVDD1_def, pVDD2_def]; norm_num; exact pNDC_nonneg hv
    · have hb := inRegionP3_bounds hp3
      have hinv : 0 < 1 / (4 * (v - 1)) := div_pos (by norm_num) (by linarith [hb.1])
      rw [omegaVDD_eq_Icc_of_P1_or_P3 (Or.inr hp3)] at hx
      rcases hx with ⟨hx1, hx2⟩
      rw [pNDC_ge hb.1.le, pVDD1_def, pVDD2_def]
      exact ⟨max_le (by linarith [hb.2.2.2.1]) (by norm_num),
        max_le (by linarith [hb.2.2.2.1]) (by norm_num)⟩
  · rintro ⟨hv23, hv1, hc4⟩
    have hp1 : inRegionP1 v c := (inRegionP1_iff v c).2 ⟨by linarith, hv1, hc, by linarith⟩
    have hω : omegaVDD v c = Set.Icc (1 - (v - c)) (v - c) := by
      rw [omegaVDD_eq_Icc_of_P1_or_P3 (Or.inl hp1)]; congr 1; ring
    refine ⟨fun y ⟨hy1, hy2⟩ ↦ hω ▸ ⟨hy1, by linarith⟩,
      fun y ⟨hy1, hy2⟩ ↦ hω ▸ ⟨by linarith, hy2⟩, fun x hx ↦ ?_⟩
    rw [hω] at hx
    rcases hx with ⟨hx1, hx2⟩
    have hiff1 : pNDC v < pVDD1 x ↔ x ∈ Set.Ico (1 - (v - c)) ((2 - v) / 4) := by
      rw [pNDC_of_le_one hv1, pVDD1_def, lt_max_iff, Set.mem_Ico]
      exact ⟨fun h ↦ ⟨hx1, by rcases h with h | h <;> linarith⟩,
        fun ⟨_, hlt⟩ ↦ Or.inl (by linarith)⟩
    have hiff2 : pNDC v < pVDD2 x ↔ x ∈ Set.Ioc ((2 + v) / 4) (v - c) := by
      rw [pNDC_of_le_one hv1, pVDD2_def, lt_max_iff, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨by rcases h with h | h <;> linarith, hx2⟩,
        fun ⟨hlt, _⟩ ↦ Or.inl (by linarith)⟩
    exact ⟨hiff1, hiff2, fun hn1 ↦ le_of_not_gt (mt hiff1.1 hn1),
      fun hn2 ↦ le_of_not_gt (mt hiff2.1 hn2)⟩

/-- Conditional on data-service provision under both VDD and MDC, market coverage satisfies
`coverageVDD v c = min (coverageNDC v + coverageMDC v c γ) 1` for `0 < v` and `0 < c`. -/
theorem coverageVDD_eq_min_ndc_add_mdc {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hvdd : vddProvides v c) (hmdc : mdcProvides v c γ) :
    coverageVDD v c = min (coverageNDC v + coverageMDC v c γ) 1 := by
  rw [coverageVDD_of_provides_eq hv hc hvdd, coverageNDC_def, coverageMDC_of_provides hmdc,
    coveragePPM_def]
  rcases lt_or_ge v 1 with hv1 | hv1
  · rw [min_eq_left hv1.le, min_eq_left (by linarith : 2 * v - 2 * c - 1 ≤ 1), min_comm]
  · rw [min_eq_right hv1, min_eq_left (by linarith [le_max_left 0 (2 * v - 2 * c - 1)]),
      min_eq_right (by linarith [le_max_left 0 (min (2 * v - 2 * c - 1) 1)])]

/-- Complete price and market-coverage comparison across VDD, MDC, and NDC conditional on
`vddProvides v c` and `mdcProvides v c γ` for `0 < v` and `0 < c`: identical personalized price
schedules `pVDD1 = pMDC1` and `pVDD2 = pMDC2`, coincidence of `omegaVDD v c` and `omegaMDC v c γ`
(hence zero MDC entry among VDD opt-out consumers) outside `3 / 2 < v ∧ c = 1`, singleton
`omegaVDD v c = {1 / 2}` versus interval `omegaMDC v c γ` on `3 / 2 < v ∧ c = 1`, uniform and
personalized price comparisons between VDD and NDC, and additive coverage complementarity
`coverageVDD v c = min (coverageNDC v + coverageMDC v c γ) 1`. -/
theorem prop_price_coverage_comparison {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hvdd : vddProvides v c) (hmdc : mdcProvides v c γ) :
    (∀ x : ℝ, pVDD1 x = pMDC1 x ∧ pVDD2 x = pMDC2 x) ∧
    (¬ (3 / 2 < v ∧ c = 1) →
      omegaVDD v c = omegaMDC v c γ ∧
      (Set.Icc 0 1 \ omegaVDD v c) ∩ omegaMDC v c γ = ∅) ∧
    (3 / 2 < v ∧ c = 1 →
      omegaVDD v c = {1 / 2} ∧
      omegaMDC v c γ = Set.Icc (max 0 (2 - v)) (min 1 (v - 1))) ∧
    (pNDC v ≤ pVDDUniform v c ∧
      (pNDC v < pVDDUniform v c ↔
        (2 / 3 < v ∧ v ≤ 1 ∧ c < 3 * v / 2 - 1) ∨ inRegionP3 v c) ∧
      (¬ (2 / 3 < v ∧ v ≤ 1 ∧ c < 3 * v / 4 - 1 / 2) →
        ∀ x ∈ omegaVDD v c, pVDD1 x ≤ pNDC v ∧ pVDD2 x ≤ pNDC v) ∧
      (2 / 3 < v ∧ v ≤ 1 ∧ c < 3 * v / 4 - 1 / 2 →
        Set.Ico (1 - (v - c)) ((2 - v) / 4) ⊆ omegaVDD v c ∧
        Set.Ioc ((2 + v) / 4) (v - c) ⊆ omegaVDD v c ∧
        ∀ x ∈ omegaVDD v c,
          (pNDC v < pVDD1 x ↔ x ∈ Set.Ico (1 - (v - c)) ((2 - v) / 4)) ∧
          (pNDC v < pVDD2 x ↔ x ∈ Set.Ioc ((2 + v) / 4) (v - c)))) ∧
    coverageVDD v c = min (coverageNDC v + coverageMDC v c γ) 1 := by
  have hp_ndc := prop_vdd_ndc_price_comparison hv hc hvdd
  refine ⟨fun x ↦ ⟨by rw [pVDD1_def, pMDC1_def], by rw [pVDD2_def, pMDC2_def]⟩, ?_, ?_,
    ⟨hp_ndc.1, hp_ndc.2.1, hp_ndc.2.2.1, fun hsub ↦ ⟨(hp_ndc.2.2.2 hsub).1,
      (hp_ndc.2.2.2 hsub).2.1, fun x hx ↦ ⟨((hp_ndc.2.2.2 hsub).2.2 x hx).1,
        ((hp_ndc.2.2.2 hsub).2.2 x hx).2.1⟩⟩⟩,
    coverageVDD_eq_min_ndc_add_mdc hv hc hvdd hmdc⟩
  · intro hnot
    have heq : omegaVDD v c = omegaMDC v c γ := by
      rw [omegaMDC_of_provides hmdc]
      rcases (inVDDProvisionRegion_iff v c).1
        ((vddProvides_iff_inVDDProvisionRegion hv hc).1 hvdd) with hp1 | hp2 | hp3
      · rw [omegaVDD_of_P1_or_P3 (Or.inl hp1), omegaPPM_def]; congr 2; ring
      · rcases (inRegionP2_iff v c).1 hp2 with ⟨_, hceq⟩
        have hv32 : v ≤ 3 / 2 := by
          by_contra hgt; push Not at hgt
          exact hnot ⟨hgt, hceq.trans (min_eq_right (by linarith))⟩
        rw [omegaVDD_of_inRegionP2 hp2, hceq.trans (min_eq_left (by linarith)),
          omegaPPM_self_half]
      · rw [omegaVDD_of_P1_or_P3 (Or.inr hp3), omegaPPM_def]; congr 2; ring
    refine ⟨heq, ?_⟩
    rw [heq]; ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 ↦ h1.2 h2
  · rintro ⟨hv32, rfl⟩
    have hp2 : inRegionP2 v 1 :=
      (inRegionP2_iff v 1).2 ⟨by linarith, (min_eq_right (by linarith)).symm⟩
    refine ⟨omegaVDD_of_inRegionP2 hp2, ?_⟩
    rw [omegaMDC_of_provides hmdc, omegaPPM_def, show 1 - (v - 1) = 2 - v by ring]

end VDDPriceAndCoverageComparisons

section VDDProfitComparisons

/-- Strict positivity of the bilateral VDD sales-revenue effect `gVDD v c` for `0 < v` and `0 < c`
holds if and only if `(inRegionP1 v c ∧ v < 1 ∧ c < v - 1 / 2)` or
`(inRegionP3 v c ∧ v - 1 + 1 / (4 * (v - 1)) < c)`. -/
theorem gVDD_pos_iff {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    0 < gVDD v c ↔
      (inRegionP1 v c ∧ v < 1 ∧ c < v - 1 / 2) ∨
        (inRegionP3 v c ∧ v - 1 + 1 / (4 * (v - 1)) < c) := by
  constructor
  · intro hg
    have hA : ¬ inVDDPPRegionA v c := fun hA ↦ by
      rw [gVDD_def, rPPV_of_regionA hA, sub_self] at hg; exact lt_irrefl 0 hg
    have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff_not_regionA v c).2 hA
    have hsub : c < v - 1 / 2 := by
      rcases (inVDDPPRegionB_iff v c).1 hB with ⟨_, hclt⟩ | hp3
      · exact lt_of_lt_of_le hclt (min_le_left _ _)
      · exact (inRegionP3_bounds hp3).2.2.2.2.1
    have hne : (omegaPPV v c).Nonempty := by
      rw [omegaPPV_of_not_regionA hA]
      exact ⟨1 / 2, max_le (by norm_num) (by linarith), le_min (by norm_num) (by linarith)⟩
    have hvdd : vddProvides v c := (vddProvides_iff v c).2 ⟨hne, hg.le⟩
    rcases (inVDDProvisionRegion_iff v c).1
      ((vddProvides_iff_inVDDProvisionRegion hv hc).1 hvdd) with hp1 | hp2 | hp3
    · have hv2 := ((inRegionP1_iff v c).1 hp1).2.1
      have hvlt1 : v < 1 := by
        rcases lt_or_eq_of_le hv2 with hlt | rfl
        · exact hlt
        · exfalso
          rw [gVDD_def, rPPV_of_not_regionA hA, rNDC_of_le_one le_rfl] at hg
          have hc3 : ¬ (3 * (1 : ℝ) / 2 - 1 ≤ c) := by linarith
          simp only [hc3, ↓reduceIte] at hg; linarith
      exact Or.inl ⟨hp1, hvlt1, hsub⟩
    · exact absurd (inVDDPPRegionA_of_inRegionP2 hp2) hA
    · have hb := inRegionP3_bounds hp3
      have hc3 : ¬ (3 * v / 2 - 1 ≤ c) := by linarith [hb.1, hb.2.2.2.2.1]
      have hinv : 0 < 1 / (4 * (v - 1)) := div_pos (by norm_num) (by linarith [hb.1])
      rw [gVDD_def, rPPV_of_not_regionA hA, rNDC_ge hb.1.le] at hg
      simp only [hc3, ↓reduceIte, max_eq_right (by linarith [hb.2.2.2.1] : 0 ≤ 1 - v + c)] at hg
      have hdiv : 1 / (4 * (v - 1)) < 1 - v + c := by
        rw [div_lt_iff₀ (by linarith [hb.1])]; linarith
      exact Or.inr ⟨hp3, by linarith⟩
  · rintro (⟨hp1, hvlt1, hclt⟩ | ⟨hp3, hclt⟩)
    · rcases (inRegionP1_iff v c).1 hp1 with ⟨hv1, _, _, _⟩
      have hB : inVDDPPRegionB v c :=
        (inVDDPPRegionB_iff v c).2 (Or.inl ⟨hv1, lt_min hclt (by linarith)⟩)
      have hA : ¬ inVDDPPRegionA v c := (inVDDPPRegionB_iff_not_regionA v c).1 hB
      rw [gVDD_def, rPPV_of_not_regionA hA, rNDC_lt_one hvlt1]
      rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
      · simp only [hc3, ↓reduceIte]; linarith [sq_pos_of_pos (by linarith : 0 < v - c - 1 / 2)]
      · simp only [not_le.mpr hc3, ↓reduceIte, max_eq_right (by linarith : 0 ≤ 1 - v + c)]
        have hpos : 0 < (5 * v - 4 * c - 3) * (1 - v) / 4 :=
          div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
        linarith [show 1 / 4 + (v - 1) * (1 - v + c) - v ^ 2 / 4 =
          (5 * v - 4 * c - 3) * (1 - v) / 4 by ring]
    · have hb := inRegionP3_bounds hp3
      have hA : ¬ inVDDPPRegionA v c := not_regionA_of_P3 hp3
      have hc3 : ¬ (3 * v / 2 - 1 ≤ c) := by linarith [hb.1, hb.2.2.2.2.1]
      have hinv : 0 < 1 / (4 * (v - 1)) := div_pos (by norm_num) (by linarith [hb.1])
      rw [gVDD_def, rPPV_of_not_regionA hA, rNDC_ge hb.1.le]
      simp only [hc3, ↓reduceIte, max_eq_right (by linarith : 0 ≤ 1 - v + c)]
      have h2 := mul_lt_mul_of_pos_left (by linarith : 1 / (4 * (v - 1)) < 1 - v + c)
        (by linarith [hb.1] : 0 < v - 1)
      have hv_ne : v - 1 ≠ 0 := by linarith [hb.1]
      have heq : (v - 1) * (1 / (4 * (v - 1))) = 1 / 4 := by field_simp
      linarith

/-- Seller net profit under MDC is weakly below seller net profit under VDD for `0 < v`, `0 < c`,
and `γ < 1`. -/
theorem piMDC_le_piVDD {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hγ1 : γ < 1) :
    piMDC v c γ ≤ piVDD v c γ := by
  rw [piVDD_eq_piNDC]
  by_cases hmdc : mdcProvides v c γ
  · rw [piMDC_of_provides hmdc, piNDC_def]
    exact mul_le_mul_of_nonneg_left (rPNM2_lt_rNDC hv hc).le (by linarith)
  · rw [piMDC_of_not_provides hmdc]

/-- Conditional on MDC data-service provision, seller net profit under MDC is strictly below
seller net profit under VDD for `0 < v`, `0 < c`, and `γ < 1`. -/
theorem piMDC_lt_piVDD_of_provides {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hγ1 : γ < 1)
    (hmdc : mdcProvides v c γ) : piMDC v c γ < piVDD v c γ := by
  rw [piVDD_eq_piNDC, piMDC_of_provides hmdc, piNDC_def]
  exact mul_lt_mul_of_pos_left (rPNM2_lt_rNDC hv hc) (by linarith)

/-- Platform profit under VDD is weakly above platform profit under NDC for all `(v, c, γ)`. -/
theorem platformProfitNDC_le_platformProfitVDD (v c γ : ℝ) :
    platformProfitNDC v γ ≤ platformProfitVDD v c γ := by
  by_cases hvdd : vddProvides v c
  · rw [platformProfitVDD_eq_ndc_add_two_gVDD γ hvdd]
    linarith [((vddProvides_iff v c).1 hvdd).2]
  · rw [platformProfitVDD_of_not_provides hvdd]

/-- Conditional on VDD data-service provision, platform profit under VDD weakly exceeds platform
profit under MDC if and only if `gammaVM v c ≤ γ` for `0 < v`, `0 < c`, and `0 ≤ γ`. -/
theorem platformProfitMDC_le_platformProfitVDD_iff {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hγ0 : 0 ≤ γ) (hvdd : vddProvides v c) :
    platformProfitMDC v c γ ≤ platformProfitVDD v c γ ↔ gammaVM v c ≤ γ := by
  have ht : 0 < tMDC v c := tMDC_pos hv hc
  have hg : 0 ≤ gVDD v c := ((vddProvides_iff v c).1 hvdd).2
  rw [platformProfitVDD_eq_ndc_add_two_gVDD γ hvdd, platformProfitMDC_eq_ndc_add_max, gammaVM_def]
  have hmax_lhs :
      platformProfitNDC v γ + 2 * max (gMDC v c + (1 - γ) * tMDC v c) 0 ≤
        platformProfitNDC v γ + 2 * gVDD v c ↔
          gMDC v c + (1 - γ) * tMDC v c ≤ gVDD v c :=
    ⟨fun h ↦ (le_max_left _ _).trans (by linarith),
      fun h ↦ by linarith [max_le h hg]⟩
  rw [hmax_lhs, gVDD_def, gMDC_def]
  have hdiff :
      rPPM v c - rNDC v + (1 - γ) * tMDC v c ≤ rPPV v c - rNDC v ↔
        (1 - γ) * tMDC v c ≤ rPPV v c - rPPM v c :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hdiff, ← le_div_iff₀ ht]
  exact ⟨fun h ↦ max_le hγ0 (by linarith),
    fun h ↦ by linarith [(le_max_right 0 _).trans h]⟩

/-- Complete seller and platform profit comparison across VDD, NDC, and MDC conditional on
`vddProvides v c` for `0 < v`, `0 < c`, `0 ≤ γ`, and `γ < 1`: seller net profits satisfy
`piVDD v c γ = piNDC v γ ≥ piMDC v c γ` (strictly when `mdcProvides v c γ`), platform profit
satisfies `platformProfitNDC v γ ≤ platformProfitVDD v c γ` (strictly iff `0 < gVDD v c`,
characterized explicitly across `inRegionP1` and `inRegionP3`), and
`platformProfitMDC v c γ ≤ platformProfitVDD v c γ ↔ gammaVM v c ≤ γ`. -/
theorem prop_profit_comparison_vdd {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hvdd : vddProvides v c) :
    (piVDD v c γ = piNDC v γ ∧ piMDC v c γ ≤ piVDD v c γ ∧
      (mdcProvides v c γ → piMDC v c γ < piVDD v c γ)) ∧
    (platformProfitNDC v γ ≤ platformProfitVDD v c γ ∧
      (platformProfitNDC v γ < platformProfitVDD v c γ ↔ 0 < gVDD v c) ∧
      (0 < gVDD v c ↔
        (inRegionP1 v c ∧ v < 1 ∧ c < v - 1 / 2) ∨
          (inRegionP3 v c ∧ v - 1 + 1 / (4 * (v - 1)) < c))) ∧
    (platformProfitMDC v c γ ≤ platformProfitVDD v c γ ↔ gammaVM v c ≤ γ) := by
  have hstrict_ndc : platformProfitNDC v γ < platformProfitVDD v c γ ↔ 0 < gVDD v c := by
    rw [platformProfitVDD_eq_ndc_add_two_gVDD γ hvdd]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨⟨piVDD_eq_piNDC v c γ, piMDC_le_piVDD hv hc hγ1,
      fun hmdc ↦ piMDC_lt_piVDD_of_provides hv hc hγ1 hmdc⟩,
    ⟨platformProfitNDC_le_platformProfitVDD v c γ, hstrict_ndc, gVDD_pos_iff hv hc⟩,
    platformProfitMDC_le_platformProfitVDD_iff hv hc hγ0 hvdd⟩

end VDDProfitComparisons

section VDDScenarioVerification

/-- Concrete verification on `fig3Market` (`v = 4 / 5`, `c = 3 / 50`, `γ = 15 / 100`) confirming
joint satisfiability of `vddProvides` and `mdcProvides`, strict uniform-price increase above NDC,
nonempty opt-in sub-interval with `pNDC < pVDD1 x < pVDDUniform`, full market coverage, interior
threshold `gammaVM = 49 / 400`, strict seller and platform profit gains at `γ = 15 / 100`, and
strict platform profit reversal at `γ = 1 / 10 < gammaVM`. -/
theorem fig3Market_vdd_equilibrium_outcomes :
    inRegionP1 fig3Market.v fig3Market.c ∧
    vddProvides fig3Market.v fig3Market.c ∧
    mdcProvides fig3Market.v fig3Market.c fig3Market.γ ∧
    (2 / 3 < fig3Market.v ∧ fig3Market.v ≤ 1 ∧
      fig3Market.c < 3 * fig3Market.v / 4 - 1 / 2) ∧
    pNDC fig3Market.v = 2 / 5 ∧
    pVDDUniform fig3Market.v fig3Market.c = 27 / 50 ∧
    omegaVDD fig3Market.v fig3Market.c = Set.Icc (13 / 50) (37 / 50) ∧
    ((7 / 25 : ℝ) ∈ omegaVDD fig3Market.v fig3Market.c ∧
      pNDC fig3Market.v < pVDD1 (7 / 25) ∧
      pVDD1 (7 / 25) < pVDDUniform fig3Market.v fig3Market.c) ∧
    coverageVDD fig3Market.v fig3Market.c = 1 ∧
    gammaVM fig3Market.v fig3Market.c = 49 / 400 ∧
    piMDC fig3Market.v fig3Market.c fig3Market.γ <
      piVDD fig3Market.v fig3Market.c fig3Market.γ ∧
    platformProfitNDC fig3Market.v fig3Market.γ <
      platformProfitVDD fig3Market.v fig3Market.c fig3Market.γ ∧
    platformProfitMDC fig3Market.v fig3Market.c fig3Market.γ <
      platformProfitVDD fig3Market.v fig3Market.c fig3Market.γ ∧
    platformProfitVDD fig3Market.v fig3Market.c (1 / 10) <
      platformProfitMDC fig3Market.v fig3Market.c (1 / 10) := by
  have hp1 : inRegionP1 fig3Market.v fig3Market.c := by
    rw [inRegionP1_iff, fig3Market_v, fig3Market_c]; norm_num
  have hvdd : vddProvides fig3Market.v fig3Market.c := vddProvides_of_inRegionP1 hp1
  have hr_ndc : rNDC (4 / 5) = 4 / 25 := by rw [rNDC_lt_one (by norm_num)]; norm_num
  have hr_ppm : rPPM (4 / 5) (3 / 50) = 36 / 625 := by
    rw [rPPM_Ioc (by norm_num) (by norm_num)]; norm_num
  have ht_mdc : tMDC (4 / 5) (3 / 50) = 4 / 25 := by
    rw [tMDC_def, hr_ndc, rPNM2_lt (by norm_num)]; norm_num
  have hg_mdc : gMDC (4 / 5) (3 / 50) = -64 / 625 := by
    rw [gMDC_def, hr_ppm, hr_ndc]; norm_num
  have hmdc : mdcProvides fig3Market.v fig3Market.c fig3Market.γ := by
    rw [mdcProvides_iff, fig3Market_v, fig3Market_c, fig3Market_γ, hg_mdc, ht_mdc]; norm_num
  have hA : ¬ inVDDPPRegionA (4 / 5) (3 / 50) :=
    (inVDDPPRegionB_iff_not_regionA (4 / 5) (3 / 50)).1
      ((inVDDPPRegionB_iff (4 / 5) (3 / 50)).2 (Or.inl ⟨by norm_num, by norm_num⟩))
  have hr_ppv : rPPV (4 / 5) (3 / 50) = 99 / 500 := by
    rw [rPPV_of_not_regionA hA]; norm_num
  have hp_ndc : pNDC fig3Market.v = 2 / 5 := by
    rw [fig3Market_v, pNDC_lt_one (by norm_num)]; norm_num
  have hp_vdd : pVDDUniform fig3Market.v fig3Market.c = 27 / 50 := by
    rw [pVDDUniform_of_P1_or_P3 (Or.inl hp1), fig3Market_v, fig3Market_c]; norm_num
  have hω : omegaVDD fig3Market.v fig3Market.c = Set.Icc (13 / 50) (37 / 50) := by
    rw [omegaVDD_of_P1_or_P3 (Or.inl hp1), fig3Market_v, fig3Market_c]; congr 1 <;> norm_num
  have hcov : coverageVDD fig3Market.v fig3Market.c = 1 := by
    rw [coverageVDD_of_provides_eq fig3Market.hv fig3Market.hc hvdd, fig3Market_v, fig3Market_c]
    norm_num
  have hgvm : gammaVM fig3Market.v fig3Market.c = 49 / 400 := by
    rw [gammaVM_def, fig3Market_v, fig3Market_c, hr_ppv, hr_ppm, ht_mdc]; norm_num
  have hplat_lt_15 :
      platformProfitMDC fig3Market.v fig3Market.c fig3Market.γ <
        platformProfitVDD fig3Market.v fig3Market.c fig3Market.γ := by
    rw [platformProfitVDD_eq_ndc_add_two_gVDD _ hvdd, platformProfitMDC_eq_ndc_add_max,
      fig3Market_v, fig3Market_c, fig3Market_γ, gVDD_def, hr_ppv, hr_ndc, hg_mdc, ht_mdc]
    norm_num
  have hplat_rev :
      platformProfitVDD fig3Market.v fig3Market.c (1 / 10) <
        platformProfitMDC fig3Market.v fig3Market.c (1 / 10) := by
    have hiff := platformProfitMDC_le_platformProfitVDD_iff fig3Market.hv fig3Market.hc
      (by norm_num : (0 : ℝ) ≤ 1 / 10) hvdd
    exact lt_of_not_ge fun hle ↦ by linarith [hiff.1 hle, hgvm]
  have hp_ndc_lt_vdd :
      platformProfitNDC fig3Market.v fig3Market.γ <
        platformProfitVDD fig3Market.v fig3Market.c fig3Market.γ := by
    rw [platformProfitVDD_eq_ndc_add_two_gVDD _ hvdd, fig3Market_v, fig3Market_c, gVDD_def,
      hr_ppv, hr_ndc]; linarith
  refine ⟨hp1, hvdd, hmdc, by rw [fig3Market_v, fig3Market_c]; norm_num, hp_ndc, hp_vdd, hω,
    ⟨by rw [hω]; norm_num, by rw [hp_ndc, pVDD1_def]; norm_num,
      by rw [hp_vdd, pVDD1_def]; norm_num⟩,
    hcov, hgvm, piMDC_lt_piVDD_of_provides fig3Market.hv fig3Market.hc fig3Market.hγ1 hmdc,
    hp_ndc_lt_vdd, hplat_lt_15, hplat_rev⟩

/-- Concrete non-vacuity witnesses for `inRegionP2` with joint VDD and MDC provision on
`3 / 2 < v ∧ c = 1` at `(v, c, γ) = (2, 1, 15 / 100)`, and for `inRegionP3` with strictly positive
`gVDD` at `(v, c) = (2, 13 / 10)`. -/
theorem vdd_regionP2_and_P3_witnesses :
    (inRegionP2 2 1 ∧ vddProvides 2 1 ∧ mdcProvides 2 1 (15 / 100) ∧
      omegaVDD 2 1 = {1 / 2} ∧ omegaMDC 2 1 (15 / 100) = Set.Icc 0 1) ∧
    (inRegionP3 2 (13 / 10) ∧ vddProvides 2 (13 / 10) ∧ 0 < gVDD 2 (13 / 10)) := by
  have hp2 : inRegionP2 2 1 := (inRegionP2_iff 2 1).2 ⟨by norm_num, by norm_num⟩
  have hvdd2 : vddProvides 2 1 := vddProvides_of_inRegionP2 hp2
  have hmdc2 : mdcProvides 2 1 (15 / 100) := by
    rw [mdcProvides_iff, gMDC_def, tMDC_def, rPPM_Ioc (by norm_num) (by norm_num),
      rNDC_ge (by norm_num), rPNM2_ge (by norm_num)]; norm_num
  have hω_mdc2 : omegaMDC 2 1 (15 / 100) = Set.Icc 0 1 := by
    rw [omegaMDC_of_provides hmdc2, omegaPPM_def]; congr 1 <;> norm_num
  have hp3 : inRegionP3 2 (13 / 10) := by
    rw [inRegionP3_iff]
    refine Or.inl ⟨by norm_num, ?_, by norm_num, ?_⟩
    · rw [vddBarV1_def]
      have hs2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · rw [vddHPlus_def, show (-16 * (2 : ℝ) ^ 2 + 40 * 2 - 8 : ℝ) = 8 by norm_num]
      have hs8 : (2 : ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
  have hg3 : 0 < gVDD 2 (13 / 10) :=
    (gVDD_pos_iff (by norm_num) (by norm_num)).2 (Or.inr ⟨hp3, by norm_num⟩)
  exact ⟨⟨hp2, hvdd2, hmdc2, omegaVDD_of_inRegionP2 hp2, hω_mdc2⟩,
    ⟨hp3, vddProvides_of_inRegionP3 hp3, hg3⟩⟩

end VDDScenarioVerification

end Papers.arxiv_2610_22864

end
