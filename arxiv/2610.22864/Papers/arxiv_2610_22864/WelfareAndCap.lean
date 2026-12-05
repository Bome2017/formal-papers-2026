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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Welfare Comparisons, Pareto Improvement, and Anonymous-Price Protection

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
consumer-surplus and social-welfare comparisons under Voluntary Data Disclosure (VDD), the
four-stakeholder Pareto-improvement region over both No Data Collection (NDC) and Mandatory Data
Collection (MDC), and the Anonymous-Price Protection (`UP`) capped uniform-pricing benchmark from
Hexiao Liu, Lijian Lu, and Mingzheng Wang, *The Source of Data Value: Consumer Disclosure, Access
Design, and Platform Monetization* (`arXiv:2610.22864v1`).

## Main declarations

- **Welfare comparisons**: `Papers.arxiv_2610_22864.inVDDCSGainRegion`,
  `Papers.arxiv_2610_22864.inVDDSWGainRegion`,
  `Papers.arxiv_2610_22864.prop_cs_sw_comparison`.
- **Pareto improvement**: `Papers.arxiv_2610_22864.inVDDParetoVCRegion`,
  `Papers.arxiv_2610_22864.gammaWin`,
  `Papers.arxiv_2610_22864.ndcStakeholderPayoffs`,
  `Papers.arxiv_2610_22864.mdcStakeholderPayoffs`,
  `Papers.arxiv_2610_22864.vddStakeholderPayoffs`,
  `Papers.arxiv_2610_22864.prop_vdd_pareto_improvement`.
- **Anonymous-price protection (`UP`)**:
  `Papers.arxiv_2610_22864.IsUPStage3Equilibrium`,
  `Papers.arxiv_2610_22864.xHatUP`, `Papers.arxiv_2610_22864.omegaUP_pp`,
  `Papers.arxiv_2610_22864.rUP_pp`, `Papers.arxiv_2610_22864.upRevenues`,
  `Papers.arxiv_2610_22864.gUP`, `Papers.arxiv_2610_22864.tUP`,
  `Papers.arxiv_2610_22864.upFees`, `Papers.arxiv_2610_22864.upProvides`,
  `Papers.arxiv_2610_22864.omegaUP`, `Papers.arxiv_2610_22864.pUPUniform`,
  `Papers.arxiv_2610_22864.rUP`, `Papers.arxiv_2610_22864.piUP`,
  `Papers.arxiv_2610_22864.platformProfitUP`,
  `Papers.arxiv_2610_22864.consumerUtilUP`, `Papers.arxiv_2610_22864.csUP`,
  `Papers.arxiv_2610_22864.swUP`, `Papers.arxiv_2610_22864.upStakeholderPayoffs`,
  `Papers.arxiv_2610_22864.gammaUM`,
  `Papers.arxiv_2610_22864.prop_anonymous_price_protection`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Section 3.3 (`\label{prop:cs_sw_cmp}`, `main.tex:691-698`) & Appendix EC.3
  (`main.tex:1744-1784`): `inVDDCSGainRegion`, `inVDDSWGainRegion`, `prop_cs_sw_comparison`.
- Section 3.3 (`\label{prop:3win}`, `main.tex:706-719`) & Appendix EC.3 (`main.tex:1787-1813`):
  `inVDDParetoVCRegion`, `gammaWin`, `ndcStakeholderPayoffs`, `mdcStakeholderPayoffs`,
  `vddStakeholderPayoffs`, `prop_vdd_pareto_improvement`.
- Section 3.3 (`\label{cor:up}`, `main.tex:723-736`) & Appendix EC.3 (`main.tex:1816-1824`):
  `IsUPStage3Equilibrium`, `xHatUP`, `omegaUP_pp`, `isUPStage3Equilibrium_pNDC`,
  `eq_pNDC_of_isUPStage3Equilibrium`, `rUP_pp`, `upRevenues`, `gUP`, `tUP`, `upFees`,
  `upProvides`, `omegaUP`, `pUPUniform`, `rUP`, `piUP`, `platformProfitUP`, `consumerUtilUP`,
  `csUP`, `swUP`, `upStakeholderPayoffs`, `gammaUM`, `prop_anonymous_price_protection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

open MeasureTheory

section WelfareComparison

/-- Parameter region within VDD provision where aggregate consumer surplus weakly exceeds NDC. -/
def inVDDCSGainRegion (v c : ℝ) : Prop :=
  (1 / 2 < v ∧ v ≤ Real.sqrt 2 / 2 ∧ 0 < c ∧ c ≤ v - 1 / 2) ∨
  (Real.sqrt 2 / 2 < v ∧ v ≤ 1 ∧
    v - 3 / 4 + Real.sqrt (2 * v ^ 2 - 1) / 4 ≤ c ∧ c ≤ v - 1 / 2) ∨
  inRegionP2 v c

/-- Definitional characterization of `inVDDCSGainRegion`. -/
theorem inVDDCSGainRegion_iff (v c : ℝ) :
    inVDDCSGainRegion v c ↔
      (1 / 2 < v ∧ v ≤ Real.sqrt 2 / 2 ∧ 0 < c ∧ c ≤ v - 1 / 2) ∨
      (Real.sqrt 2 / 2 < v ∧ v ≤ 1 ∧
        v - 3 / 4 + Real.sqrt (2 * v ^ 2 - 1) / 4 ≤ c ∧ c ≤ v - 1 / 2) ∨
      inRegionP2 v c := by rfl

/-- Parameter region within VDD provision where social welfare weakly exceeds NDC. -/
def inVDDSWGainRegion (v c : ℝ) : Prop :=
  (1 / 2 < v ∧ v ≤ (6 + Real.sqrt 6) / 10 ∧ 0 < c ∧ c ≤ v - 1 / 2) ∨
  ((6 + Real.sqrt 6) / 10 < v ∧ v ≤ 1 ∧
    ((0 < c ∧ c ≤ (2 * v - 1 - Real.sqrt (10 * v ^ 2 - 12 * v + 3)) / 4) ∨
      ((2 * v - 1 + Real.sqrt (10 * v ^ 2 - 12 * v + 3)) / 4 ≤ c ∧ c ≤ v - 1 / 2))) ∨
  inRegionP2 v c

/-- Definitional characterization of `inVDDSWGainRegion`. -/
theorem inVDDSWGainRegion_iff (v c : ℝ) :
    inVDDSWGainRegion v c ↔
      (1 / 2 < v ∧ v ≤ (6 + Real.sqrt 6) / 10 ∧ 0 < c ∧ c ≤ v - 1 / 2) ∨
      ((6 + Real.sqrt 6) / 10 < v ∧ v ≤ 1 ∧
        ((0 < c ∧ c ≤ (2 * v - 1 - Real.sqrt (10 * v ^ 2 - 12 * v + 3)) / 4) ∨
          ((2 * v - 1 + Real.sqrt (10 * v ^ 2 - 12 * v + 3)) / 4 ≤ c ∧ c ≤ v - 1 / 2))) ∨
      inRegionP2 v c := by rfl

private lemma csNDC_of_le_one {v : ℝ} (hv : v ≤ 1) : csNDC v = v ^ 2 / 4 := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact csNDC_lt_one hlt
  · rw [csNDC_Ico le_rfl (by norm_num)]; norm_num

private lemma swNDC_of_le_one {v : ℝ} (hv : v ≤ 1) : swNDC v = 3 * v ^ 2 / 4 := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact swNDC_lt_one hlt
  · rw [swNDC_ge_one le_rfl]; norm_num

private lemma rNDC_of_le_one {v : ℝ} (hv : v ≤ 1) : rNDC v = v ^ 2 / 4 := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact rNDC_lt_one hlt
  · rw [rNDC_Ico le_rfl (by norm_num)]; norm_num

private lemma sqrt_two_div_two_bounds :
    1 / 2 < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 3 / 4 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

private lemma sw_v_threshold_bounds :
    4 / 5 < (6 + Real.sqrt 6) / 10 ∧ (6 + Real.sqrt 6) / 10 < 9 / 10 := by
  have h1 : (2 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 6 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

private lemma cs_gain_on_P1 {v c : ℝ} (hp1 : inRegionP1 v c) :
    csNDC v ≤ csPPV v c ↔ inVDDCSGainRegion v c := by
  rcases (inRegionP1_iff v c).1 hp1 with ⟨hv_lo, hv_hi, hc_pos, hc_hi⟩
  have hnp2 : ¬ inRegionP2 v c := not_inRegionP2_of_inRegionP1 hp1
  rw [csNDC_of_le_one hv_hi]
  rcases eq_or_lt_of_le hc_hi with hceq | hc_lt
  · have hA : inVDDPPRegionA v c := (inVDDPPRegionA_iff v c).2
      (Or.inr ⟨hv_lo, by rw [min_eq_left (by linarith), hceq], not_inRegionP3_of_inRegionP1 hp1⟩)
    rw [csPPV_of_regionA hA, csNDC_of_le_one hv_hi]
    simp only [le_refl, true_iff, inVDDCSGainRegion_iff]
    rcases le_or_gt v (Real.sqrt 2 / 2) with hv_sq | hv_sq
    · exact Or.inl ⟨hv_lo, hv_sq, hc_pos, hc_hi⟩
    · refine Or.inr (Or.inl ⟨hv_sq, hv_hi, ?_, hc_hi⟩)
      have hsq : Real.sqrt (2 * v ^ 2 - 1) ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith
      linarith
  · have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff v c).2
      (Or.inl ⟨hv_lo, by rw [min_eq_left (by linarith)]; exact hc_lt⟩)
    have hA : ¬ inVDDPPRegionA v c := (inVDDPPRegionB_iff_not_regionA v c).1 hB
    rw [csPPV_of_not_regionA hA]
    rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
    · simp only [hc3, ↓reduceIte]
      have hge : v ^ 2 / 4 ≤ (v ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4 := by
        nlinarith [sq_nonneg (2 * v - 2 * c - 1)]
      simp only [hge, true_iff, inVDDCSGainRegion_iff]
      rcases le_or_gt v (Real.sqrt 2 / 2) with hv_sq | hv_sq
      · exact Or.inl ⟨hv_lo, hv_sq, hc_pos, hc_hi⟩
      · refine Or.inr (Or.inl ⟨hv_sq, hv_hi, ?_, hc_hi⟩)
        have hsb := sqrt_two_div_two_bounds
        have hsq : Real.sqrt (2 * v ^ 2 - 1) ≤ 2 * v - 1 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by linarith, by nlinarith [sq_nonneg (v - 1)]⟩
        linarith
    · have hvc : v - c < 1 := by linarith
      simp only [not_le.mpr hc3, hvc, ↓reduceIte]
      have hid : 8 * ((4 * (1 - v + c) ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4 - v ^ 2 / 4) =
          (4 * c - (4 * v - 3)) ^ 2 - (2 * v ^ 2 - 1) := by ring
      rcases le_or_gt v (Real.sqrt 2 / 2) with hv_sq | hv_sq
      · have h2v : 2 * v ^ 2 - 1 ≤ 0 := by
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hm := mul_self_le_mul_self (by linarith : 0 ≤ v) hv_sq
          nlinarith
        have hge : v ^ 2 / 4 ≤ (4 * (1 - v + c) ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4 := by
          nlinarith [sq_nonneg (4 * c - (4 * v - 3))]
        simp only [hge, true_iff, inVDDCSGainRegion_iff]
        exact Or.inl ⟨hv_lo, hv_sq, hc_pos, hc_hi⟩
      · have h2v_pos : 0 < 2 * v ^ 2 - 1 := by
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hm := mul_self_lt_mul_self (by positivity) hv_sq
          nlinarith
        have hsq_rt : Real.sqrt (2 * v ^ 2 - 1) ^ 2 = 2 * v ^ 2 - 1 := Real.sq_sqrt h2v_pos.le
        have hrt_pos : 0 < Real.sqrt (2 * v ^ 2 - 1) := Real.sqrt_pos.mpr h2v_pos
        have hsum_pos : 0 < (4 * c - (4 * v - 3)) + Real.sqrt (2 * v ^ 2 - 1) := by
          rcases le_or_gt (4 * v - 3) 0 with hv34 | hv34
          · linarith
          · have hlt_rt : 4 * v - 3 ≤ Real.sqrt (2 * v ^ 2 - 1) := by
              rw [Real.le_sqrt (by linarith) h2v_pos.le]
              have hm : (v - 1) * (7 * v - 5) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              nlinarith
            linarith
        have hfac : (4 * c - (4 * v - 3)) ^ 2 - (2 * v ^ 2 - 1) =
            ((4 * c - (4 * v - 3)) + Real.sqrt (2 * v ^ 2 - 1)) *
              ((4 * c - (4 * v - 3)) - Real.sqrt (2 * v ^ 2 - 1)) := by
          linear_combination hsq_rt
        rw [inVDDCSGainRegion_iff]
        constructor
        · intro hle
          have hnn : 0 ≤ (4 * c - (4 * v - 3)) ^ 2 - (2 * v ^ 2 - 1) := by linarith
          rw [hfac] at hnn
          have hsub_nn : 0 ≤ (4 * c - (4 * v - 3)) - Real.sqrt (2 * v ^ 2 - 1) :=
            nonneg_of_mul_nonneg_right hnn hsum_pos
          exact Or.inr (Or.inl ⟨hv_sq, hv_hi, by linarith, hc_hi⟩)
        · rintro (h1 | h2 | hp2)
          · linarith [h1.2.1]
          · have hsub_nn : 0 ≤ (4 * c - (4 * v - 3)) - Real.sqrt (2 * v ^ 2 - 1) := by
              linarith [h2.2.2.1]
            have hnn : 0 ≤ (4 * c - (4 * v - 3)) ^ 2 - (2 * v ^ 2 - 1) := by
              rw [hfac]; exact mul_nonneg hsum_pos.le hsub_nn
            linarith
          · exact False.elim (hnp2 hp2)

private lemma sw_gain_on_P1 {v c : ℝ} (hp1 : inRegionP1 v c) :
    swNDC v ≤ swPPV v c ↔ inVDDSWGainRegion v c := by
  rcases (inRegionP1_iff v c).1 hp1 with ⟨hv_lo, hv_hi, hc_pos, hc_hi⟩
  have hnp2 : ¬ inRegionP2 v c := not_inRegionP2_of_inRegionP1 hp1
  rw [swNDC_of_le_one hv_hi]
  rcases eq_or_lt_of_le hc_hi with hceq | hc_lt
  · have hA : inVDDPPRegionA v c := (inVDDPPRegionA_iff v c).2
      (Or.inr ⟨hv_lo, by rw [min_eq_left (by linarith), hceq], not_inRegionP3_of_inRegionP1 hp1⟩)
    rw [(swPPV_closed_forms v c).1 hA, swNDC_of_le_one hv_hi]
    simp only [le_refl, true_iff, inVDDSWGainRegion_iff]
    rcases le_or_gt v ((6 + Real.sqrt 6) / 10) with hv_sw | hv_sw
    · exact Or.inl ⟨hv_lo, hv_sw, hc_pos, hc_hi⟩
    · refine Or.inr (Or.inl ⟨hv_sw, hv_hi, Or.inr ⟨?_, hc_hi⟩⟩)
      have hm : 0 ≤ (1 - v) * (3 * v - 1) := mul_nonneg (by linarith) (by linarith)
      have hsq : Real.sqrt (10 * v ^ 2 - 12 * v + 3) ≤ 2 * v - 1 := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      linarith
  · have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff v c).2
      (Or.inl ⟨hv_lo, by rw [min_eq_left (by linarith)]; exact hc_lt⟩)
    rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
    · rw [(swPPV_closed_forms v c).2.1 hB hc3]
      have hge : 3 * v ^ 2 / 4 ≤ (3 * v ^ 2 + 3 * (2 * v - 2 * c - 1) ^ 2) / 4 := by
        nlinarith [sq_nonneg (2 * v - 2 * c - 1)]
      simp only [hge, true_iff, inVDDSWGainRegion_iff]
      rcases le_or_gt v ((6 + Real.sqrt 6) / 10) with hv_sw | hv_sw
      · exact Or.inl ⟨hv_lo, hv_sw, hc_pos, hc_hi⟩
      · refine Or.inr (Or.inl ⟨hv_sw, hv_hi, Or.inr ⟨?_, hc_hi⟩⟩)
        have htb := sw_v_threshold_bounds
        have hsq : Real.sqrt (10 * v ^ 2 - 12 * v + 3) ≤ 4 * v - 3 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by linarith, by nlinarith [sq_nonneg (v - 1)]⟩
        linarith
    · have hvc : v - c < 1 := by linarith
      rw [(swPPV_closed_forms v c).2.2.1 hB hc3 hvc]
      have hid : 8 * ((4 * v ^ 2 + 12 * c ^ 2 - (2 * v - 1 + 2 * c) ^ 2) / 4 - 3 * v ^ 2 / 4) =
          (4 * c - (2 * v - 1)) ^ 2 - (10 * v ^ 2 - 12 * v + 3) := by ring
      rcases le_or_gt v ((6 + Real.sqrt 6) / 10) with hv_sw | hv_sw
      · have hdisc : 10 * v ^ 2 - 12 * v + 3 ≤ 0 := by
          have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
          have hv23 : 2 / 3 < v := by linarith
          have hm := mul_self_le_mul_self (by linarith : 0 ≤ 10 * v - 6)
            (by linarith : 10 * v - 6 ≤ Real.sqrt 6)
          nlinarith
        have hge : 3 * v ^ 2 / 4 ≤ (4 * v ^ 2 + 12 * c ^ 2 - (2 * v - 1 + 2 * c) ^ 2) / 4 := by
          nlinarith [sq_nonneg (4 * c - (2 * v - 1))]
        simp only [hge, true_iff, inVDDSWGainRegion_iff]
        exact Or.inl ⟨hv_lo, hv_sw, hc_pos, hc_hi⟩
      · have hdisc_pos : 0 < 10 * v ^ 2 - 12 * v + 3 := by
          have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
          have hrt6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
          have hm := mul_self_lt_mul_self hrt6 (by linarith : Real.sqrt 6 < 10 * v - 6)
          nlinarith
        have hsq_rt : Real.sqrt (10 * v ^ 2 - 12 * v + 3) ^ 2 = 10 * v ^ 2 - 12 * v + 3 :=
          Real.sq_sqrt hdisc_pos.le
        have hrt_pos : 0 < Real.sqrt (10 * v ^ 2 - 12 * v + 3) := Real.sqrt_pos.mpr hdisc_pos
        have hfac : (4 * c - (2 * v - 1)) ^ 2 - (10 * v ^ 2 - 12 * v + 3) =
            (4 * c - (2 * v - 1) + Real.sqrt (10 * v ^ 2 - 12 * v + 3)) *
              (4 * c - (2 * v - 1) - Real.sqrt (10 * v ^ 2 - 12 * v + 3)) := by
          linear_combination hsq_rt
        rw [inVDDSWGainRegion_iff]
        constructor
        · intro hle
          have hnn : 0 ≤ (4 * c - (2 * v - 1)) ^ 2 - (10 * v ^ 2 - 12 * v + 3) := by linarith
          rw [hfac] at hnn
          refine Or.inr (Or.inl ⟨hv_sw, hv_hi, ?_⟩)
          rcases le_or_gt (4 * c - (2 * v - 1) + Real.sqrt (10 * v ^ 2 - 12 * v + 3)) 0 with
            hneg | hpos
          · exact Or.inl ⟨hc_pos, by linarith⟩
          · have hsub_nn : 0 ≤ 4 * c - (2 * v - 1) - Real.sqrt (10 * v ^ 2 - 12 * v + 3) :=
              nonneg_of_mul_nonneg_right hnn hpos
            exact Or.inr ⟨by linarith, hc_hi⟩
        · rintro (h1 | ⟨_, _, hlo | hhi⟩ | hp2)
          · linarith [h1.2.1]
          · have hnn : 0 ≤ (4 * c - (2 * v - 1)) ^ 2 - (10 * v ^ 2 - 12 * v + 3) := by
              rw [hfac]
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hlo.2]) (by linarith [hlo.2])
            linarith
          · have hnn : 0 ≤ (4 * c - (2 * v - 1)) ^ 2 - (10 * v ^ 2 - 12 * v + 3) := by
              rw [hfac]
              exact mul_nonneg (by linarith [hhi.1]) (by linarith [hhi.1])
            linarith
          · exact False.elim (hnp2 hp2)

private lemma ppm_lt_ppv_of_provision {v c : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hprov : inVDDProvisionRegion v c) :
    csPPM v c < csPPV v c ∧ swPPM v c < swPPV v c := by
  have hppm_pos_ndc : v - c ≤ 1 / 2 → csPPM v c < csNDC v ∧ swPPM v c < swNDC v := by
    intro hvc
    rw [csPPM_le_half hvc, swPPM_le_half hvc]
    rcases lt_or_ge v 1 with hv1 | hv1
    · rw [csNDC_lt_one hv1, swNDC_lt_one hv1]; exact ⟨by positivity, by positivity⟩
    · rcases lt_or_ge v (3 / 2) with hv3 | hv3
      · rw [csNDC_Ico hv1 hv3, swNDC_ge_one hv1]; exact ⟨by norm_num, by linarith⟩
      · rw [csNDC_ge hv3, swNDC_ge_one hv1]; exact ⟨by linarith, by linarith⟩
  rcases (inVDDProvisionRegion_iff v c).1 hprov with hp1 | hp2 | hp3
  · rcases (inRegionP1_iff v c).1 hp1 with ⟨hv_lo, hv_hi, _, hc_hi⟩
    rcases eq_or_lt_of_le hc_hi with hceq | hc_lt
    · have hA : inVDDPPRegionA v c := (inVDDPPRegionA_iff v c).2
        (Or.inr ⟨hv_lo, by rw [min_eq_left (by linarith), hceq], not_inRegionP3_of_inRegionP1 hp1⟩)
      rw [csPPV_of_regionA hA, (swPPV_closed_forms v c).1 hA]
      exact hppm_pos_ndc (by linarith)
    · have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff v c).2
        (Or.inl ⟨hv_lo, by rw [min_eq_left (by linarith)]; exact hc_lt⟩)
      have hA : ¬ inVDDPPRegionA v c := (inVDDPPRegionB_iff_not_regionA v c).1 hB
      have hvc_lo : 1 / 2 < v - c := by linarith
      have hvc_hi : v - c ≤ 1 := by linarith
      rw [csPPM_Ioc hvc_lo hvc_hi, swPPM_Ioc hvc_lo hvc_hi, csPPV_of_not_regionA hA]
      rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
      · rw [(swPPV_closed_forms v c).2.1 hB hc3]
        simp only [hc3, ↓reduceIte]
        exact ⟨by nlinarith [sq_pos_of_pos hv], by nlinarith [sq_pos_of_pos hv]⟩
      · have hvc_lt : v - c < 1 := by linarith
        rw [(swPPV_closed_forms v c).2.2.1 hB hc3 hvc_lt]
        simp only [not_le.mpr hc3, hvc_lt, ↓reduceIte]
        have hy : 0 < 1 - v + c := by linarith
        have h2vy : 0 < 3 * v - c - 1 := by linarith
        have hsw_id : (4 * v ^ 2 + 12 * c ^ 2 - (2 * v - 1 + 2 * c) ^ 2) / 4 -
            3 * (2 * v - 2 * c - 1) ^ 2 / 4 = (1 - v + c) * (3 * v - c - 1) := by ring
        exact ⟨by nlinarith [sq_pos_of_pos hy], by linarith [mul_pos hy h2vy]⟩
  · rcases (inRegionP2_iff v c).1 hp2 with ⟨hv1, hceq⟩
    have hA : inVDDPPRegionA v c := (inVDDPPRegionA_iff v c).2
      (Or.inr ⟨by linarith, hceq.symm.le, not_inRegionP3_of_inRegionP2 hp2⟩)
    rw [csPPV_of_regionA hA, (swPPV_closed_forms v c).1 hA]
    rcases le_or_gt v (3 / 2) with hv3 | hv3
    · have hc_val : c = v - 1 / 2 := by rw [hceq, min_eq_left (by linarith)]
      exact hppm_pos_ndc (by linarith)
    · have hc_val : c = 1 := by rw [hceq, min_eq_right (by linarith)]
      subst hc_val
      rw [csNDC_ge hv3.le, swNDC_ge_one (by linarith)]
      rcases le_or_gt (v - 1) 1 with hv2 | hv2
      · rw [csPPM_Ioc (by linarith) hv2, swPPM_Ioc (by linarith) hv2]
        have hcs_pos : 0 < 2 - 4 * (v - 2) ^ 2 := by nlinarith
        have hsw_pos : 0 < 4 * (v - 1) * (7 - 3 * v) :=
          mul_pos (by linarith) (by linarith)
        exact ⟨by linarith [show 4 * ((v - 5 / 4) - (2 * v - 2 * 1 - 1) ^ 2 / 4) =
          2 - 4 * (v - 2) ^ 2 by ring],
          by linarith [show 4 * ((v - 1 / 4) - 3 * (2 * v - 2 * 1 - 1) ^ 2 / 4) =
            4 * (v - 1) * (7 - 3 * v) by ring]⟩
      · rw [csPPM_gt_one hv2, swPPM_gt_one hv2]
        exact ⟨by linarith, by linarith⟩
  · have hb := inRegionP3_bounds hp3
    have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff v c).2 (Or.inr hp3)
    have hA : ¬ inVDDPPRegionA v c := (inVDDPPRegionB_iff_not_regionA v c).1 hB
    have hinv_pos : 0 < 1 / (4 * (v - 1)) := div_pos (by norm_num) (by linarith [hb.1])
    have hy : 0 < 1 - v + c := by linarith [hb.2.2.2.1]
    have hvc_lt : v - c < 1 := by linarith
    have hvc_lo : 1 / 2 < v - c := by linarith [hb.2.2.2.2.1]
    have hc3 : c < 3 * v / 2 - 1 := by linarith [hb.1, hb.2.2.2.2.1]
    rw [csPPM_Ioc hvc_lo hvc_lt.le, swPPM_Ioc hvc_lo hvc_lt.le, csPPV_of_not_regionA hA,
      (swPPV_closed_forms v c).2.2.1 hB hc3 hvc_lt]
    simp only [not_le.mpr hc3, hvc_lt, ↓reduceIte]
    have h2vy : 0 < 3 * v - c - 1 := by linarith [hb.1, hb.2.2.2.2.1]
    have hsw_id : (4 * v ^ 2 + 12 * c ^ 2 - (2 * v - 1 + 2 * c) ^ 2) / 4 -
        3 * (2 * v - 2 * c - 1) ^ 2 / 4 = (1 - v + c) * (3 * v - c - 1) := by ring
    exact ⟨by nlinarith [sq_pos_of_pos hy], by linarith [mul_pos hy h2vy]⟩

/-- Conditional on VDD data-service provision for `0 < v` and `0 < c`, aggregate consumer surplus
and social welfare weakly exceed their NDC benchmarks on `inVDDCSGainRegion v c` and
`inVDDSWGainRegion v c`, respectively (and fall strictly below NDC otherwise), while both strictly
exceed their MDC counterparts whenever MDC also provides the service. -/
theorem prop_cs_sw_comparison {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c)
    (hprov : vddProvides v c) :
    ((csNDC v ≤ csVDD v c ↔ inVDDCSGainRegion v c) ∧
      (csVDD v c < csNDC v ↔ ¬ inVDDCSGainRegion v c) ∧
      (swNDC v ≤ swVDD v c ↔ inVDDSWGainRegion v c) ∧
      (swVDD v c < swNDC v ↔ ¬ inVDDSWGainRegion v c)) ∧
    (mdcProvides v c γ → csMDC v c γ < csVDD v c ∧ swMDC v c γ < swVDD v c) := by
  have hreg : inVDDProvisionRegion v c := (vddProvides_iff_inVDDProvisionRegion hv hc).1 hprov
  rw [csVDD_of_provides hprov, swVDD_of_provides hprov]
  have hcs : csNDC v ≤ csPPV v c ↔ inVDDCSGainRegion v c := by
    rcases (inVDDProvisionRegion_iff v c).1 hreg with hp1 | hp2 | hp3
    · exact cs_gain_on_P1 hp1
    · rcases (inRegionP2_iff v c).1 hp2 with ⟨hp2_1, hp2_2⟩
      have hA : inVDDPPRegionA v c := (inVDDPPRegionA_iff v c).2
        (Or.inr ⟨by linarith, hp2_2.symm.le, not_inRegionP3_of_inRegionP2 hp2⟩)
      rw [csPPV_of_regionA hA]
      exact ⟨fun _ ↦ (inVDDCSGainRegion_iff v c).2 (Or.inr (Or.inr hp2)), fun _ ↦ le_rfl⟩
    · have hlt := ((remark_vdd_pp_alternatives v c 0).2.1 hp3).2.2.2.2.2.2.2.1
      have hb := inRegionP3_bounds hp3
      have hsb := sqrt_two_div_two_bounds
      refine ⟨fun hle ↦ absurd hle hlt.not_ge, ?_⟩
      rw [inVDDCSGainRegion_iff]
      rintro (h1 | h2 | hp2)
      · linarith [hb.1, h1.2.1]
      · linarith [hb.1, h2.2.1]
      · exact False.elim (not_inRegionP3_of_inRegionP2 hp2 hp3)
  have hsw : swNDC v ≤ swPPV v c ↔ inVDDSWGainRegion v c := by
    rcases (inVDDProvisionRegion_iff v c).1 hreg with hp1 | hp2 | hp3
    · exact sw_gain_on_P1 hp1
    · rcases (inRegionP2_iff v c).1 hp2 with ⟨hp2_1, hp2_2⟩
      have hA : inVDDPPRegionA v c := (inVDDPPRegionA_iff v c).2
        (Or.inr ⟨by linarith, hp2_2.symm.le, not_inRegionP3_of_inRegionP2 hp2⟩)
      rw [(swPPV_closed_forms v c).1 hA]
      exact ⟨fun _ ↦ (inVDDSWGainRegion_iff v c).2 (Or.inr (Or.inr hp2)), fun _ ↦ le_rfl⟩
    · have hlt := ((remark_vdd_pp_alternatives v c 0).2.1 hp3).2.2.2.2.2.2.2.2.2
      have hb := inRegionP3_bounds hp3
      have htb := sw_v_threshold_bounds
      refine ⟨fun hle ↦ absurd hle hlt.not_ge, ?_⟩
      rw [inVDDSWGainRegion_iff]
      rintro (h1 | h2 | hp2)
      · linarith [hb.1, h1.2.1]
      · linarith [hb.1, h2.2.1]
      · exact False.elim (not_inRegionP3_of_inRegionP2 hp2 hp3)
  refine ⟨⟨hcs, not_le.symm.trans (not_congr hcs), hsw, not_le.symm.trans (not_congr hsw)⟩,
    fun hmdc ↦ ?_⟩
  rw [csMDC_of_provides hmdc, swMDC_of_provides hmdc]
  exact ppm_lt_ppv_of_provision hv hc hreg

end WelfareComparison

section ParetoImprovement

/-- `(v, c)` parameter region in which VDD yields a four-stakeholder Pareto improvement over
both NDC and MDC when `γ ≥ gammaWin v c`. -/
def inVDDParetoVCRegion (v c : ℝ) : Prop :=
  (1 / 2 < v ∧ v ≤ Real.sqrt 2 / 2 ∧ 0 < c ∧ c < v - 1 / 2) ∨
  (Real.sqrt 2 / 2 < v ∧ v < 1 ∧
    v - 3 / 4 + Real.sqrt (2 * v ^ 2 - 1) / 4 ≤ c ∧ c < v - 1 / 2)

/-- Definitional characterization of `inVDDParetoVCRegion`. -/
theorem inVDDParetoVCRegion_iff (v c : ℝ) :
    inVDDParetoVCRegion v c ↔
      (1 / 2 < v ∧ v ≤ Real.sqrt 2 / 2 ∧ 0 < c ∧ c < v - 1 / 2) ∨
      (Real.sqrt 2 / 2 < v ∧ v < 1 ∧
        v - 3 / 4 + Real.sqrt (2 * v ^ 2 - 1) / 4 ≤ c ∧ c < v - 1 / 2) := by rfl

/-- Minimum commission threshold `γ^{win}(v, c)` required for VDD platform profit to weakly
exceed MDC platform profit within `inVDDParetoVCRegion`. -/
noncomputable def gammaWin (v c : ℝ) : ℝ :=
  if 2 / 3 < v ∧ v < 1 ∧ c ≤ 3 * v / 2 - 1 then (3 * v - 2 * c - 2) ^ 2 / v ^ 2 else 0

/-- Definitional equality for `gammaWin`. -/
theorem gammaWin_def (v c : ℝ) :
    gammaWin v c =
      if 2 / 3 < v ∧ v < 1 ∧ c ≤ 3 * v / 2 - 1 then (3 * v - 2 * c - 2) ^ 2 / v ^ 2 else 0 := by
  rfl

/-- Four-stakeholder payoff vector `(Π_p, π_1, π_2, CS)` under NDC. -/
noncomputable def ndcStakeholderPayoffs (v γ : ℝ) : Fin 4 → ℝ :=
  ![platformProfitNDC v γ, piNDC v γ, piNDC v γ, csNDC v]

/-- Definitional equality for `ndcStakeholderPayoffs`. -/
theorem ndcStakeholderPayoffs_def (v γ : ℝ) :
    ndcStakeholderPayoffs v γ = ![platformProfitNDC v γ, piNDC v γ, piNDC v γ, csNDC v] := by
  rfl

/-- Four-stakeholder payoff vector `(Π_p, π_1, π_2, CS)` under MDC. -/
noncomputable def mdcStakeholderPayoffs (v c γ : ℝ) : Fin 4 → ℝ :=
  ![platformProfitMDC v c γ, piMDC v c γ, piMDC v c γ, csMDC v c γ]

/-- Definitional equality for `mdcStakeholderPayoffs`. -/
theorem mdcStakeholderPayoffs_def (v c γ : ℝ) :
    mdcStakeholderPayoffs v c γ =
      ![platformProfitMDC v c γ, piMDC v c γ, piMDC v c γ, csMDC v c γ] := by
  rfl

/-- Four-stakeholder payoff vector `(Π_p, π_1, π_2, CS)` under VDD. -/
noncomputable def vddStakeholderPayoffs (v c γ : ℝ) : Fin 4 → ℝ :=
  ![platformProfitVDD v c γ, piVDD v c γ, piVDD v c γ, csVDD v c]

/-- Definitional equality for `vddStakeholderPayoffs`. -/
theorem vddStakeholderPayoffs_def (v c γ : ℝ) :
    vddStakeholderPayoffs v c γ =
      ![platformProfitVDD v c γ, piVDD v c γ, piVDD v c γ, csVDD v c] := by
  rfl

private lemma vddParetoVC_bounds {v c : ℝ} (hc : 0 < c) (hpar : inVDDParetoVCRegion v c) :
    inRegionP1 v c ∧ v < 1 ∧ c < v - 1 / 2 ∧ v - c < 3 / 4 ∧ inVDDCSGainRegion v c := by
  have hsb := sqrt_two_div_two_bounds
  rcases (inVDDParetoVCRegion_iff v c).1 hpar with
    ⟨hv_lo, hv_sq, hc_pos, hc_lt⟩ | ⟨hv_sq, hv_lt1, hc_ge, hc_lt⟩
  · refine ⟨(inRegionP1_iff v c).2 ⟨hv_lo, by linarith, hc_pos, hc_lt.le⟩,
      by linarith, hc_lt, by linarith, (inVDDCSGainRegion_iff v c).2
      (Or.inl ⟨hv_lo, hv_sq, hc_pos, hc_lt.le⟩)⟩
  · have h2v_pos : 0 < 2 * v ^ 2 - 1 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hm := mul_self_lt_mul_self (by positivity) hv_sq
      nlinarith
    have hrt_pos : 0 < Real.sqrt (2 * v ^ 2 - 1) := Real.sqrt_pos.mpr h2v_pos
    refine ⟨(inRegionP1_iff v c).2 ⟨by linarith, hv_lt1.le, hc, hc_lt.le⟩,
      hv_lt1, hc_lt, by linarith, (inVDDCSGainRegion_iff v c).2
      (Or.inr (Or.inl ⟨hv_sq, hv_lt1.le, hc_ge, hc_lt.le⟩))⟩

private lemma gVDD_pos_of_paretoVC {v c : ℝ} (hc : 0 < c) (hpar : inVDDParetoVCRegion v c) :
    0 < gVDD v c := by
  obtain ⟨hp1, hv1, hclt, _, _⟩ := vddParetoVC_bounds hc hpar
  rcases (inRegionP1_iff v c).1 hp1 with ⟨hv_lo, _, _, _⟩
  have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff v c).2
    (Or.inl ⟨hv_lo, by rw [min_eq_left (by linarith)]; exact hclt⟩)
  have hA : ¬ inVDDPPRegionA v c := (inVDDPPRegionB_iff_not_regionA v c).1 hB
  rw [gVDD_def, rPPV_of_not_regionA hA, rNDC_lt_one hv1]
  rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
  · simp only [hc3, ↓reduceIte]
    have hpos : 0 < (v - c - 1 / 2) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  · simp only [not_le.mpr hc3, ↓reduceIte, max_eq_right (by linarith : 0 ≤ 1 - v + c)]
    have hpos : 0 < (5 * v - 4 * c - 3) * (1 - v) / 4 :=
      div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    linarith [show 1 / 4 + (v - 1) * (1 - v + c) - v ^ 2 / 4 =
      (5 * v - 4 * c - 3) * (1 - v) / 4 by ring]

private lemma gammaWin_le_iff_of_paretoVC {v c : ℝ} (γ : ℝ) (hc : 0 < c) (hγ0 : 0 ≤ γ)
    (hpar : inVDDParetoVCRegion v c) :
    gammaWin v c ≤ γ ↔ gMDC v c + (1 - γ) * tMDC v c ≤ gVDD v c := by
  obtain ⟨hp1, hv1, hclt, hvc34, _⟩ := vddParetoVC_bounds hc hpar
  rcases (inRegionP1_iff v c).1 hp1 with ⟨hv_lo, _, _, _⟩
  have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff v c).2
    (Or.inl ⟨hv_lo, by rw [min_eq_left (by linarith)]; exact hclt⟩)
  have hA : ¬ inVDDPPRegionA v c := (inVDDPPRegionB_iff_not_regionA v c).1 hB
  rw [gMDC_def, tMDC_def, gVDD_def, rPNM2_lt hvc34, sub_zero, rNDC_lt_one hv1,
    rPPM_Ioc (by linarith : 1 / 2 < v - c) (by linarith : v - c ≤ 1)]
  have hiff_le : (2 * v - 2 * c - 1) ^ 2 / 4 - v ^ 2 / 4 + (1 - γ) * (v ^ 2 / 4) ≤
      rPPV v c - v ^ 2 / 4 ↔
      (1 - γ) * (v ^ 2 / 4) ≤
        (if 3 * v / 2 - 1 ≤ c then v ^ 2 / 4 + (v - c - 1 / 2) ^ 2
         else 1 / 4 + (v - 1) * max 0 (1 - v + c)) - (2 * v - 2 * c - 1) ^ 2 / 4 := by
    rw [rPPV_of_not_regionA hA]; constructor <;> intro h <;> linarith
  rw [hiff_le, gammaWin_def]
  rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
  · simp only [hc3, ↓reduceIte]
    have hid : v ^ 2 / 4 + (v - c - 1 / 2) ^ 2 - (2 * v - 2 * c - 1) ^ 2 / 4 = v ^ 2 / 4 := by
      ring
    rw [hid]
    by_cases hcond : 2 / 3 < v ∧ v < 1 ∧ c ≤ 3 * v / 2 - 1
    · have hceq : c = 3 * v / 2 - 1 := le_antisymm hcond.2.2 hc3
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hceq,
        show 3 * v - 2 * (3 * v / 2 - 1) - 2 = 0 by ring, zero_pow (by norm_num), zero_div]
      constructor
      · intro _; nlinarith [sq_nonneg v]
      · intro _; exact hγ0
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      constructor
      · intro _; nlinarith [sq_nonneg v]
      · intro _; exact hγ0
  · have hv23 : 2 / 3 < v := by linarith
    have hcond : 2 / 3 < v ∧ v < 1 ∧ c ≤ 3 * v / 2 - 1 := ⟨hv23, hv1, hc3.le⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hc3)),
      max_eq_right (by linarith : 0 ≤ 1 - v + c)]
    have hid : (1 - γ) * (v ^ 2 / 4) - (1 / 4 + (v - 1) * (1 - v + c) -
        (2 * v - 2 * c - 1) ^ 2 / 4) = ((3 * v - 2 * c - 2) ^ 2 - γ * v ^ 2) / 4 := by
      ring
    have hvsq : 0 < v ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_le_iff₀ hvsq]
    constructor <;> intro h <;> linarith

/-- VDD yields a four-stakeholder Pareto improvement over both NDC and MDC (for platform profit,
each seller's net profit, and aggregate consumer surplus) when `0 < v`, `0 < c`, and `0 ≤ γ < 1`
if and only if `(v, c) ∈ inVDDParetoVCRegion v c` and `gammaWin v c ≤ γ`. -/
theorem prop_vdd_pareto_improvement {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (ParetoImproves (vddStakeholderPayoffs v c γ) (ndcStakeholderPayoffs v γ) ∧
      ParetoImproves (vddStakeholderPayoffs v c γ) (mdcStakeholderPayoffs v c γ)) ↔
    inVDDParetoVCRegion v c ∧ gammaWin v c ≤ γ := by
  constructor
  · rintro ⟨hndc, hmdc⟩
    rw [paretoImproves_iff] at hndc hmdc
    have hprov : vddProvides v c := by
      by_contra hn
      rcases hndc.2 with ⟨i, hi⟩
      rw [vddStakeholderPayoffs_def, ndcStakeholderPayoffs_def] at hi
      fin_cases i <;>
        simp [platformProfitVDD_of_not_provides hn, csVDD_of_not_provides hn] at hi
    have hreg : inVDDProvisionRegion v c := (vddProvides_iff_inVDDProvisionRegion hv hc).1 hprov
    have hcs_ge : csNDC v ≤ csVDD v c := by
      simpa [vddStakeholderPayoffs_def, ndcStakeholderPayoffs_def] using hndc.1 3
    have hcs_gain : inVDDCSGainRegion v c :=
      ((prop_cs_sw_comparison γ hv hc hprov).1.1).1 hcs_ge
    have hne_ndc : ¬ (inRegionP2 v c ∨ c = v - 1 / 2) := by
      rintro (hp2 | hceq)
      · have hA : inVDDPPRegionA v c := (inVDDPPRegionA_iff v c).2
          (Or.inr ⟨by linarith [(inRegionP2_iff v c).1 hp2 |>.1],
            (inRegionP2_iff v c).1 hp2 |>.2.symm.le, not_inRegionP3_of_inRegionP2 hp2⟩)
        rcases hndc.2 with ⟨i, hi⟩
        rw [vddStakeholderPayoffs_def, ndcStakeholderPayoffs_def] at hi
        fin_cases i <;> simp [platformProfitVDD_of_provides hprov, platformProfitNDC_def,
          gVDD_def, rPPV_of_regionA hA, csVDD_of_provides hprov, csPPV_of_regionA hA] at hi
      · have hnp3 : ¬ inRegionP3 v c := fun hp3 ↦ by linarith [(inRegionP3_bounds hp3).2.2.2.2.1]
        have hvc : ¬ v ≤ 1 / 2 := fun hvle ↦ by linarith
        have hgt : 1 / 2 < v := lt_of_not_ge hvc
        have hA : inVDDPPRegionA v c := by
          rcases le_or_gt v (3 / 2) with hv3 | hv3
          · exact (inVDDPPRegionA_iff v c).2
              (Or.inr ⟨hgt, by rw [min_eq_left (by linarith), hceq], hnp3⟩)
          · exfalso
            have hsb := sqrt_two_div_two_bounds
            rcases (inVDDCSGainRegion_iff v c).1 hcs_gain with h1 | h2 | hp2
            · linarith [h1.2.1]
            · linarith [h2.2.1]
            · have hc1 : c = 1 := by
                rw [(inRegionP2_iff v c).1 hp2 |>.2, min_eq_right (by linarith)]
              linarith
        rcases hndc.2 with ⟨i, hi⟩
        rw [vddStakeholderPayoffs_def, ndcStakeholderPayoffs_def] at hi
        fin_cases i <;> simp [platformProfitVDD_of_provides hprov, platformProfitNDC_def,
          gVDD_def, rPPV_of_regionA hA, csVDD_of_provides hprov, csPPV_of_regionA hA] at hi
    have hpar : inVDDParetoVCRegion v c := by
      rcases (inVDDCSGainRegion_iff v c).1 hcs_gain with
        ⟨hv_lo, hv_sq, hc_pos, hc_hi⟩ | ⟨hv_sq, hv_hi, hc_ge, hc_hi⟩ | hp2
      · exact (inVDDParetoVCRegion_iff v c).2 (Or.inl ⟨hv_lo, hv_sq, hc_pos,
          lt_of_le_of_ne hc_hi fun h ↦ hne_ndc (Or.inr h)⟩)
      · have hclt : c < v - 1 / 2 := lt_of_le_of_ne hc_hi fun h ↦ hne_ndc (Or.inr h)
        have hv_lt1 : v < 1 := by
          refine lt_of_le_of_ne hv_hi ?_
          rintro rfl
          have hsq1 : Real.sqrt (2 * (1 : ℝ) ^ 2 - 1) = 1 := by norm_num
          rw [hsq1] at hc_ge
          linarith
        exact (inVDDParetoVCRegion_iff v c).2 (Or.inr ⟨hv_sq, hv_lt1, hc_ge, hclt⟩)
      · exact False.elim (hne_ndc (Or.inl hp2))
    refine ⟨hpar, ?_⟩
    by_cases hmdc_p : mdcProvides v c γ
    · have hplat : platformProfitMDC v c γ ≤ platformProfitVDD v c γ := by
        simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hmdc.1 0
      rw [platformProfitVDD_eq_ndc_add_two_gVDD γ hprov, platformProfitMDC_eq_ndc_add_max,
        max_eq_left ((mdcProvides_iff v c γ).1 hmdc_p)] at hplat
      exact (gammaWin_le_iff_of_paretoVC γ hc hγ0 hpar).2 (by linarith)
    · have hlt : gMDC v c + (1 - γ) * tMDC v c < 0 :=
        not_le.mp (mt (mdcProvides_iff v c γ).2 hmdc_p)
      exact (gammaWin_le_iff_of_paretoVC γ hc hγ0 hpar).2
        (lt_of_lt_of_le hlt (gVDD_pos_of_paretoVC hc hpar).le).le
  · rintro ⟨hpar, hgam⟩
    obtain ⟨hp1, _, _, _, hcs_gain⟩ := vddParetoVC_bounds hc hpar
    have hprov : vddProvides v c := (vddProvides_iff_inVDDProvisionRegion hv hc).2
      ((inVDDProvisionRegion_iff v c).2 (Or.inl hp1))
    have hg_pos : 0 < gVDD v c := gVDD_pos_of_paretoVC hc hpar
    have hcs_le : csNDC v ≤ csVDD v c := ((prop_cs_sw_comparison γ hv hc hprov).1.1).2 hcs_gain
    have hplat_ndc : platformProfitNDC v γ < platformProfitVDD v c γ := by
      rw [platformProfitVDD_eq_ndc_add_two_gVDD γ hprov]; linarith
    refine ⟨(paretoImproves_iff).2 ⟨fun i ↦ ?_, ⟨0, by
      simpa [vddStakeholderPayoffs_def, ndcStakeholderPayoffs_def] using hplat_ndc⟩⟩, ?_⟩
    · fin_cases i
      · simpa [vddStakeholderPayoffs_def, ndcStakeholderPayoffs_def] using hplat_ndc.le
      · simp [vddStakeholderPayoffs_def, ndcStakeholderPayoffs_def]
      · simp [vddStakeholderPayoffs_def, ndcStakeholderPayoffs_def]
      · simpa [vddStakeholderPayoffs_def, ndcStakeholderPayoffs_def] using hcs_le
    · rw [paretoImproves_iff]
      by_cases hmdc_p : mdcProvides v c γ
      · have hgm : gMDC v c + (1 - γ) * tMDC v c ≤ gVDD v c :=
          (gammaWin_le_iff_of_paretoVC γ hc hγ0 hpar).1 hgam
        have hplat_mdc : platformProfitMDC v c γ ≤ platformProfitVDD v c γ := by
          rw [platformProfitVDD_eq_ndc_add_two_gVDD γ hprov, platformProfitMDC_eq_ndc_add_max,
            max_eq_left ((mdcProvides_iff v c γ).1 hmdc_p)]
          linarith
        have hpi_lt : piMDC v c γ < piVDD v c γ := by
          rw [piMDC_of_provides hmdc_p, piVDD_eq_piNDC, piNDC_def]
          exact mul_lt_mul_of_pos_left (rPNM2_lt_rNDC hv hc) (sub_pos.mpr hγ1)
        have hcs_lt : csMDC v c γ < csVDD v c :=
          ((prop_cs_sw_comparison γ hv hc hprov).2 hmdc_p).1
        refine ⟨fun i ↦ ?_, ⟨1, by
          simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hpi_lt⟩⟩
        fin_cases i
        · simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hplat_mdc
        · simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hpi_lt.le
        · simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hpi_lt.le
        · simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hcs_lt.le
      · have hpi_eq : piMDC v c γ = piVDD v c γ := by
          rw [piMDC_of_not_provides hmdc_p, piVDD_eq_piNDC]
        have hplat_lt : platformProfitMDC v c γ < platformProfitVDD v c γ := by
          rw [platformProfitMDC_of_not_provides hmdc_p]; exact hplat_ndc
        have hcs_mdc : csMDC v c γ ≤ csVDD v c := by
          rw [csMDC_of_not_provides hmdc_p]; exact hcs_le
        refine ⟨fun i ↦ ?_, ⟨0, by
          simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hplat_lt⟩⟩
        fin_cases i
        · simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hplat_lt.le
        · simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hpi_eq.le
        · simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hpi_eq.le
        · simpa [vddStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hcs_mdc

end ParetoImprovement

section AnonymousPriceProtection

/-- Stage-3 capped Nash equilibrium predicate for Anonymous-Price Protection (`UP`), restricting
anonymous uniform prices to `[0, pNDC v]` while holding the disclosure set `Ω` fixed at
`vddAnticipatedOptInSet v c p`. -/
def IsUPStage3Equilibrium (v c : ℝ) (Ω : Set ℝ) (p : ℝ) : Prop :=
  Ω = vddAnticipatedOptInSet v c p ∧
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (pNDC v))
      (fun i q ↦ if i = 0 then vddStage3AnonRev1 v (min (vddXHat v c p) (1 / 2)) (q 0) (q 1)
        else vddStage3AnonRev2 v (min (vddXHat v c p) (1 / 2)) (q 0) (q 1)) ![p, p]

/-- Definitional equality for `IsUPStage3Equilibrium`. -/
theorem isUPStage3Equilibrium_def (v c : ℝ) (Ω : Set ℝ) (p : ℝ) :
    IsUPStage3Equilibrium v c Ω p = (Ω = vddAnticipatedOptInSet v c p ∧
      GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (pNDC v))
        (fun i q ↦ if i = 0 then vddStage3AnonRev1 v (min (vddXHat v c p) (1 / 2)) (q 0) (q 1)
          else vddStage3AnonRev2 v (min (vddXHat v c p) (1 / 2)) (q 0) (q 1)) ![p, p]) := by rfl

/-- Best-response characterization of `IsUPStage3Equilibrium`. -/
theorem isUPStage3Equilibrium_iff (v c : ℝ) (Ω : Set ℝ) (p : ℝ) :
    IsUPStage3Equilibrium v c Ω p ↔ Ω = vddAnticipatedOptInSet v c p ∧
      0 ≤ p ∧ p ≤ pNDC v ∧
      ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) (pNDC v) →
        vddStage3AnonRev1 v (min (vddXHat v c p) (1 / 2)) z p ≤
          vddStage3AnonRev1 v (min (vddXHat v c p) (1 / 2)) p p := by
  rw [isUPStage3Equilibrium_def, GameTheory.isNashEquilibriumOn_iff, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Set.mem_Icc, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ↓reduceIte, Fin.one_eq_zero_iff,
    Function.update_self, vddStage3AnonRev2_eq_rev1]
  constructor
  · rintro ⟨hΩ, ⟨⟨hp0, hp1⟩, _⟩, h1, _⟩
    exact ⟨hΩ, hp0, hp1, fun z hz ↦ by simpa using h1 z hz⟩
  · rintro ⟨hΩ, hp0, hp1, hbr⟩
    refine ⟨hΩ, ⟨⟨hp0, hp1⟩, ⟨hp0, hp1⟩⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩ <;>
      simpa using hbr z hz

/-- Anticipated opt-in boundary `x̂^{UP} = vddXHat v c (pNDC v)` under the anonymous price cap. -/
noncomputable def xHatUP (v c : ℝ) : ℝ := vddXHat v c (pNDC v)

/-- Definitional equality for `xHatUP`. -/
theorem xHatUP_def (v c : ℝ) : xHatUP v c = vddXHat v c (pNDC v) := by rfl

/-- Bilateral-access anticipated opt-in set `Ω^{UP}_{PP}` at the capped price `pNDC v`. -/
noncomputable def omegaUP_pp (v c : ℝ) : Set ℝ := vddAnticipatedOptInSet v c (pNDC v)

/-- Definitional equality for `omegaUP_pp`. -/
theorem omegaUP_pp_def (v c : ℝ) : omegaUP_pp v c = vddAnticipatedOptInSet v c (pNDC v) := by rfl

private lemma v_sub_pNDC_pos {v : ℝ} (hv : 0 < v) : 0 < v - pNDC v := by
  rcases lt_or_ge v 1 with h1 | h1
  · rw [pNDC_lt_one h1]; linarith
  · rcases lt_or_ge v (3 / 2) with h2 | h2
    · rw [pNDC_Ico h1 h2]; linarith
    · rw [pNDC_ge h2]; linarith

private lemma ndcDemand1_pNDC_self' {v : ℝ} (hv : 0 < v) :
    ndcDemand1 v (pNDC v) (pNDC v) = min (v - pNDC v) (1 / 2) := by
  rw [ndcDemand1_def, show (1 + pNDC v - pNDC v) / 2 = (1 / 2 : ℝ) by ring]
  have h0 : 0 ≤ min (v - pNDC v) (1 / 2) := le_min (v_sub_pNDC_pos hv).le (by norm_num)
  rw [min_eq_right ((min_le_right _ _).trans (by norm_num)), max_eq_right h0]

private lemma vddAnonDemand_pNDC_self {v : ℝ} (hv : 0 < v) {d : ℝ} (hd : d ≤ 1 / 2) :
    vddAnonDemand v d (pNDC v) (pNDC v) = min (min (v - pNDC v) (1 / 2)) d := by
  rw [vddAnonDemand_def, ndcDemand1_pNDC_self' hv,
    max_eq_left (by linarith [min_le_right (v - pNDC v) (1 / 2)]), add_zero, min_comm]

private lemma ndcDemand1_le_right' {v y p : ℝ} (hmy : 0 ≤ 1 + p - y) :
    ndcDemand1 v y p ≤ (1 + p - y) / 2 := by
  rw [ndcDemand1_def]; exact max_le (by linarith) ((min_le_right _ _).trans (min_le_right _ _))

/-- Existence of the Stage-3 capped Nash equilibrium `(omegaUP_pp v c, pNDC v)` under `UP`
for all `0 < v` and `0 < c`. -/
theorem isUPStage3Equilibrium_pNDC {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    IsUPStage3Equilibrium v c (omegaUP_pp v c) (pNDC v) := by
  rw [isUPStage3Equilibrium_iff]
  refine ⟨rfl, pNDC_nonneg hv, le_rfl, fun z ⟨hz0, hz_le⟩ ↦ ?_⟩
  set d : ℝ := min (vddXHat v c (pNDC v)) (1 / 2)
  have hd_half : d ≤ 1 / 2 := min_le_right _ _
  have hd_nonneg : 0 ≤ d := le_min (vddXHat_nonneg _ _ _) (by norm_num)
  rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def, vddAnonDemand_pNDC_self hv hd_half]
  rcases le_or_gt (min (v - pNDC v) (1 / 2)) d with hm | hm
  · rw [min_eq_left hm]
    have hndc := ((isNDCEquilibrium_symm_iff v (pNDC v)).1 (isNDCEquilibrium_pNDC hv)).2 z hz0
    rw [ndcRevenue1_def, ndcRevenue1_def, ndcDemand1_pNDC_self' hv] at hndc
    exact (mul_le_mul_of_nonneg_left (vddAnonDemand_le_ndcDemand1 v z (pNDC v) hd_half)
      hz0).trans hndc
  · rw [min_eq_right hm.le]
    have hd_lt1 : d < 1 / 2 := lt_of_lt_of_le hm (min_le_right _ _)
    have hx_lt : vddXHat v c (pNDC v) < 1 / 2 := by
      by_contra hle; dsimp only [d] at hd_lt1
      rw [min_eq_right (not_lt.mp hle)] at hd_lt1; linarith
    have hd_eq : d = vddXHat v c (pNDC v) := min_eq_left hx_lt.le
    have h1vc : 1 - v + c ≤ d := by
      rw [hd_eq, vddXHat_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hxp : 1 - v + c < (1 + c - pNDC v) / 2 := by
      linarith [lt_of_lt_of_le hm (min_le_left _ _)]
    have hd_val : d = (1 + c - pNDC v) / 2 := by
      rw [hd_eq, vddXHat_def, max_eq_right hxp.le, max_eq_right (by linarith [pNDC_le_one v])]
    have hc_lt_p : c < pNDC v := by linarith
    have hcd2 : c / 2 ≤ d := by linarith [pNDC_le_one v]
    have hdem_le : vddAnonDemand v d z (pNDC v) ≤ d + max 0 (c / 2 - z / 2) := by
      rw [vddAnonDemand_def]
      refine add_le_add (min_le_right _ _) ?_
      rcases le_or_gt (1 + pNDC v - z) 0 with hmy | hmy
      · have hy0 : ndcDemand1 v z (pNDC v) = 0 := by
          rw [ndcDemand1_def]
          exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
        rw [hy0, max_eq_left (by linarith)]; exact le_max_left 0 _
      · have hy_le := ndcDemand1_le_right' (v := v) hmy.le
        exact max_le_max_left 0 (by linarith)
    rcases le_or_gt c z with hcz | hcz
    · rw [max_eq_left (by linarith), add_zero] at hdem_le
      exact (mul_le_mul_of_nonneg_left hdem_le hz0).trans
        (mul_le_mul_of_nonneg_right hz_le hd_nonneg)
    · rw [max_eq_right (by linarith)] at hdem_le
      have hquad : z * (d + (c / 2 - z / 2)) ≤ c * d := by
        have hcz_pos : 0 ≤ (c - z) * (d - z / 2) := mul_nonneg (by linarith) (by linarith)
        linarith [show c * d - z * (d + (c / 2 - z / 2)) = (c - z) * (d - z / 2) by ring]
      exact (mul_le_mul_of_nonneg_left hdem_le hz0).trans
        (hquad.trans (mul_le_mul_of_nonneg_right hc_lt_p.le hd_nonneg))

/-- Uniqueness of the symmetric Stage-3 capped Nash equilibrium price `p = pNDC v` under `UP`
for `0 < v` and `0 < c`. -/
theorem eq_pNDC_of_isUPStage3Equilibrium {v c : ℝ} (hv : 0 < v) (hc : 0 < c)
    {Ω : Set ℝ} {p : ℝ} (heq : IsUPStage3Equilibrium v c Ω p) : p = pNDC v := by
  rw [isUPStage3Equilibrium_iff] at heq
  rcases heq with ⟨_, hp0, hp_le, hbr⟩
  by_contra hne
  have hp_lt : p < pNDC v := lt_of_le_of_ne hp_le hne
  have hp1 : p < 1 := lt_of_lt_of_le hp_lt (pNDC_le_one v)
  have hvp_pos : 0 < v - p := by linarith [v_sub_pNDC_pos hv]
  set d : ℝ := min (vddXHat v c p) (1 / 2)
  have hd_pos : 0 < d := lt_min (by
    rw [vddXHat_def]
    exact lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))) (by norm_num)
  have hd_half : d ≤ 1 / 2 := min_le_right _ _
  have hself_dem : vddAnonDemand v d p p = min (min (v - p) (1 / 2)) d := by
    rw [vddAnonDemand_def, ndcDemand1_def, show (1 + p - p) / 2 = (1 / 2 : ℝ) by ring,
      min_eq_right ((min_le_right (v - p) (1 / 2)).trans (by norm_num)),
      max_eq_right (le_min hvp_pos.le (by norm_num)),
      max_eq_left (by linarith [min_le_right (v - p) (1 / 2)]), add_zero, min_comm]
  have hAnon_lb : ∀ z m : ℝ, 0 ≤ m → m ≤ 1 → m ≤ v - z → m ≤ (1 + p - z) / 2 → m ≤ d →
      m ≤ vddAnonDemand v d z p := fun z m hm0 hm1 hmv hmp hmd ↦ by
    have hm_ndc : m ≤ ndcDemand1 v z p := by
      rw [ndcDemand1_def]; exact le_trans (le_min hm1 (le_min hmv hmp)) (le_max_right 0 _)
    rw [vddAnonDemand_def]
    exact le_trans (le_min hm_ndc hmd) (le_add_of_nonneg_right (le_max_left 0 _))
  rcases lt_or_ge d (min (v - p) (1 / 2)) with hmd | hmd
  · let ε : ℝ := min ((pNDC v - p) / 2) ((min (v - p) (1 / 2) - d) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_p : ε ≤ (pNDC v - p) / 2 := min_le_left _ _
    have hε_g : ε ≤ (min (v - p) (1 / 2) - d) / 2 := min_le_right _ _
    have hdev := hbr (p + ε) ⟨by linarith, by linarith⟩
    rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def, hself_dem, min_eq_right hmd.le] at hdev
    have hlb := hAnon_lb (p + ε) d hd_pos.le (by linarith)
      (by linarith [min_le_left (v - p) (1 / 2)]) (by linarith [min_le_right (v - p) (1 / 2)])
      le_rfl
    nlinarith [mul_le_mul_of_nonneg_left hlb (by linarith : 0 ≤ p + ε), mul_pos hε hd_pos]
  · rcases le_or_gt (v - p) (1 / 2) with hv12 | hv12
    · have hv_lt1 : v < 1 := by
        by_contra h1; have h1' := not_lt.mp h1
        rcases lt_or_ge v (3 / 2) with h2 | h2
        · rw [pNDC_Ico h1' h2] at hp_lt; linarith
        · rw [pNDC_ge h2] at hp_lt; linarith
      rw [pNDC_lt_one hv_lt1] at hp_lt
      let ε : ℝ := min ((v / 2 - p) / 2) ((v - p) / 4)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      have hε_p : ε ≤ (v / 2 - p) / 2 := min_le_left _ _
      have hε_v : ε ≤ (v - p) / 4 := min_le_right _ _
      have hdev := hbr (p + ε) ⟨by linarith, by rw [pNDC_lt_one hv_lt1]; linarith⟩
      rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def, hself_dem, min_eq_left hmd,
        min_eq_left hv12] at hdev
      have hlb := hAnon_lb (p + ε) (v - (p + ε)) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith [min_eq_left hv12 ▸ hmd])
      have hmul := mul_le_mul_of_nonneg_left hlb (by linarith : 0 ≤ p + ε)
      nlinarith [mul_pos hε (by linarith : 0 < v - 2 * p - ε)]
    · let ε : ℝ := min ((pNDC v - p) / 2) (min ((v - p - 1 / 2) / 2) ((1 - p) / 2))
      have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have hε_p : ε ≤ (pNDC v - p) / 2 := min_le_left _ _
      have hε_vp : ε ≤ (v - p - 1 / 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hε_1 : ε ≤ (1 - p) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hdev := hbr (p + ε) ⟨by linarith, by linarith⟩
      rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def, hself_dem, min_eq_left hmd,
        min_eq_right hv12.le] at hdev
      have hlb := hAnon_lb (p + ε) (1 / 2 - ε / 2) (by linarith) (by linarith) (by linarith)
        (by ring_nf; linarith) (by linarith [min_eq_right hv12.le ▸ hmd])
      have hmul := mul_le_mul_of_nonneg_left hlb (by linarith : 0 ≤ p + ε)
      have hpos : 0 < ε * (1 - p - ε) / 2 := div_pos (mul_pos hε (by linarith)) (by norm_num)
      nlinarith [show (p + ε) * (1 / 2 - ε / 2) - p * (1 / 2) = ε * (1 - p - ε) / 2 by ring]

/-- Bilateral per-seller gross revenue `r^{UP}_{PP}` under the anonymous price cap `pNDC v`. -/
noncomputable def rUP_pp (v c : ℝ) : ℝ :=
  pNDC v * min (xHatUP v c) (min (v - pNDC v) (1 / 2)) + (max 0 (1 / 2 - xHatUP v c)) ^ 2

/-- Definitional equality for `rUP_pp`. -/
theorem rUP_pp_def (v c : ℝ) : rUP_pp v c =
    pNDC v * min (xHatUP v c) (min (v - pNDC v) (1 / 2)) + (max 0 (1 / 2 - xHatUP v c)) ^ 2 := by
  rfl

/-- Four-state seller gross revenues `(R_N, R_B, R_I, R_U)` under Anonymous-Price Protection (`UP`),
where unilateral access preserves `rPNV1 v = rPNV2 v = rNDC v`. -/
noncomputable def upRevenues (v c : ℝ) : FourStateRevenues :=
  ⟨rNDC v, rUP_pp v c, rPNV1 v, rPNV2 v⟩

@[simp] theorem upRevenues_rN (v c : ℝ) : (upRevenues v c).rN = rNDC v := by rfl
@[simp] theorem upRevenues_rB (v c : ℝ) : (upRevenues v c).rB = rUP_pp v c := by rfl
@[simp] theorem upRevenues_rI (v c : ℝ) : (upRevenues v c).rI = rPNV1 v := by rfl
@[simp] theorem upRevenues_rU (v c : ℝ) : (upRevenues v c).rU = rPNV2 v := by rfl

/-- Bilateral sales-revenue effect `G^{UP} = r^{UP}_{PP} - r^{NDC}` under Anonymous-Price
Protection. -/
noncomputable def gUP (v c : ℝ) : ℝ := salesRevenueEffect (upRevenues v c)

/-- Definitional equality for `gUP`. -/
theorem gUP_def (v c : ℝ) : gUP v c = rUP_pp v c - rNDC v := by simp [gUP]

/-- Competition-threat effect `T^{UP} = r^{NDC} - r^{PNV}_2 = 0` under Anonymous-Price
Protection. -/
noncomputable def tUP (v c : ℝ) : ℝ := competitionThreatEffect (upRevenues v c)

/-- Definitional equality for `tUP`. -/
theorem tUP_def (v c : ℝ) : tUP v c = rNDC v - rPNV2 v := by simp [tUP]

/-- Threat elimination `T^{UP} = 0` under Anonymous-Price Protection. -/
@[simp] theorem tUP_eq_zero (v c : ℝ) : tUP v c = 0 := by rw [tUP_def, rPNV2_def, sub_self]

/-- Sequential full-implementation access-fee schedule `F^{UP}` under `UP`. -/
noncomputable def upFees (v c γ : ℝ) : FeeSchedule := fullImplFees (upRevenues v c) γ

@[simp] theorem upFees_f1 (v c γ : ℝ) : (upFees v c γ).f1 = (1 - γ) * gUP v c := by
  rw [upFees, fullImplFees_f1, ← gUP, ← tUP, tUP_eq_zero, add_zero]

@[simp] theorem upFees_f2AC (v c γ : ℝ) : (upFees v c γ).f2AC = (1 - γ) * gUP v c := by
  rw [upFees, fullImplFees_f2AC, ← gUP, ← tUP, tUP_eq_zero, add_zero]

@[simp] theorem upFees_f2RE (v c γ : ℝ) : (upFees v c γ).f2RE = 0 := by
  simp [upFees]

/-- Platform data-service provision predicate under `UP`: nonempty opt-in set and `0 ≤ G^{UP}`. -/
def upProvides (v c : ℝ) : Prop := (omegaUP_pp v c).Nonempty ∧ 0 ≤ gUP v c

/-- Definitional characterization of `upProvides`. -/
theorem upProvides_iff (v c : ℝ) :
    upProvides v c ↔ (omegaUP_pp v c).Nonempty ∧ 0 ≤ gUP v c := by rfl

/-- Endogenous equilibrium opt-in set `Ω^{UP}` under Anonymous-Price Protection. -/
noncomputable def omegaUP (v c : ℝ) : Set ℝ :=
  by classical exact if upProvides v c then omegaUP_pp v c else ∅

theorem omegaUP_of_provides {v c : ℝ} (h : upProvides v c) : omegaUP v c = omegaUP_pp v c := by
  classical simp only [omegaUP, h, ↓reduceIte]

theorem omegaUP_of_not_provides {v c : ℝ} (h : ¬ upProvides v c) : omegaUP v c = ∅ := by
  classical simp only [omegaUP, h, ↓reduceIte]

/-- Endogenous anonymous uniform price under `UP` (identically `pNDC v`). -/
noncomputable def pUPUniform (v c : ℝ) : ℝ :=
  by classical exact if upProvides v c then pNDC v else pNDC v

@[simp] theorem pUPUniform_eq_pNDC (v c : ℝ) : pUPUniform v c = pNDC v := by
  classical simp only [pUPUniform, ite_self]

/-- Endogenous per-seller gross sales revenue under `UP`. -/
noncomputable def rUP (v c : ℝ) : ℝ :=
  by classical exact if upProvides v c then rUP_pp v c else rNDC v

theorem rUP_of_provides {v c : ℝ} (h : upProvides v c) : rUP v c = rUP_pp v c := by
  classical simp only [rUP, h, ↓reduceIte]

theorem rUP_of_not_provides {v c : ℝ} (h : ¬ upProvides v c) : rUP v c = rNDC v := by
  classical simp only [rUP, h, ↓reduceIte]

/-- Endogenous per-seller net profit under `UP` (identically `piNDC v γ`). -/
noncomputable def piUP (v c γ : ℝ) : ℝ :=
  by classical exact if upProvides v c then (1 - γ) * rPNV2 v else piNDC v γ

@[simp] theorem piUP_eq_piNDC (v c γ : ℝ) : piUP v c γ = piNDC v γ := by
  classical simp only [piUP, rPNV2_def, piNDC_def, ite_self]

/-- Endogenous total platform profit under `UP`. -/
noncomputable def platformProfitUP (v c γ : ℝ) : ℝ :=
  by classical exact
    if upProvides v c then 2 * γ * rUP_pp v c + ((upFees v c γ).f1 + (upFees v c γ).f2AC)
    else platformProfitNDC v γ

theorem platformProfitUP_of_provides {v c γ : ℝ} (h : upProvides v c) :
    platformProfitUP v c γ = 2 * γ * rUP_pp v c + ((upFees v c γ).f1 + (upFees v c γ).f2AC) := by
  classical simp only [platformProfitUP, h, ↓reduceIte]

theorem platformProfitUP_of_not_provides {v c γ : ℝ} (h : ¬ upProvides v c) :
    platformProfitUP v c γ = platformProfitNDC v γ := by
  classical simp only [platformProfitUP, h, ↓reduceIte]

/-- Platform profit under `UP` conditional on provision equals `platformProfitNDC + 2 * gUP`. -/
theorem platformProfitUP_eq_ndc_add_two_gUP {v c : ℝ} (γ : ℝ) (h : upProvides v c) :
    platformProfitUP v c γ = platformProfitNDC v γ + 2 * gUP v c := by
  rw [platformProfitUP_of_provides h, platformProfitNDC_def, upFees_f1, upFees_f2AC, gUP_def]
  ring

/-- Pointwise equilibrium consumer utility `U^{UP}(x)` under Anonymous-Price Protection. -/
noncomputable def consumerUtilUP (v c x : ℝ) : ℝ :=
  by classical exact if x ∈ omegaUP v c then vddOptInUtil v c x else consumerUtilNDC v x

theorem consumerUtilUP_of_mem {v c x : ℝ} (hx : x ∈ omegaUP v c) :
    consumerUtilUP v c x = vddOptInUtil v c x := by
  classical simp only [consumerUtilUP, hx, ↓reduceIte]

theorem consumerUtilUP_of_not_mem {v c x : ℝ} (hx : x ∉ omegaUP v c) :
    consumerUtilUP v c x = consumerUtilNDC v x := by
  classical simp only [consumerUtilUP, hx, ↓reduceIte]

/-- Endogenous aggregate consumer surplus `CS^{UP} = ∫ x in 0..1, consumerUtilUP v c x`. -/
noncomputable def csUP (v c : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, consumerUtilUP v c x

/-- Definitional equality for `csUP`. -/
theorem csUP_def (v c : ℝ) : csUP v c = ∫ x in (0 : ℝ)..1, consumerUtilUP v c x := by rfl

/-- Endogenous social welfare `SW^{UP} = CS^{UP} + 2 * r^{UP}`. -/
noncomputable def swUP (v c : ℝ) : ℝ := csUP v c + 2 * rUP v c

/-- Definitional equality for `swUP`. -/
theorem swUP_def (v c : ℝ) : swUP v c = csUP v c + 2 * rUP v c := by rfl

/-- Four-stakeholder payoff vector `(Π_p, π_1, π_2, CS)` under `UP`. -/
noncomputable def upStakeholderPayoffs (v c γ : ℝ) : Fin 4 → ℝ :=
  ![platformProfitUP v c γ, piUP v c γ, piUP v c γ, csUP v c]

/-- Definitional equality for `upStakeholderPayoffs`. -/
theorem upStakeholderPayoffs_def (v c γ : ℝ) :
    upStakeholderPayoffs v c γ = ![platformProfitUP v c γ, piUP v c γ, piUP v c γ, csUP v c] := by
  rfl

/-- Commission threshold `γ^{UM}(v, c) = max 0 (1 - (r^{UP} - r^{PPM}) / T^{MDC})` above which
platform profit under `UP` weakly exceeds platform profit under MDC. -/
noncomputable def gammaUM (v c : ℝ) : ℝ :=
  max 0 (1 - (rUP v c - rPPM v c) / tMDC v c)

/-- Definitional equality for `gammaUM`. -/
theorem gammaUM_def (v c : ℝ) :
    gammaUM v c = max 0 (1 - (rUP v c - rPPM v c) / tMDC v c) := by rfl

private lemma min_sub_half_pNDC {u : ℝ} (hu : 1 / 2 < u) :
    min (u - 1 / 2) (pNDC u) = min (u - 1 / 2) 1 := by
  rcases lt_or_ge u 1 with h1 | h1
  · rw [pNDC_lt_one h1, min_eq_left (by linarith), min_eq_left (by linarith)]
  · rcases lt_or_ge u (3 / 2) with h2 | h2
    · rw [pNDC_Ico h1 h2, min_self, min_eq_left (by linarith)]
    · rw [pNDC_ge h2]

private lemma ge_one_pNDC_props {v : ℝ} (hv1 : 1 ≤ v) :
    min (v - 1 / 2) 1 = pNDC v ∧ rNDC v = pNDC v / 2 ∧
      1 / 2 ≤ pNDC v ∧ 1 / 2 ≤ v - pNDC v := by
  rcases lt_or_ge v (3 / 2) with hv3 | hv3
  · rw [pNDC_Ico hv1 hv3, rNDC_Ico hv1 hv3, min_eq_left (by linarith)]
    exact ⟨rfl, by ring, by linarith, by linarith⟩
  · rw [pNDC_ge hv3, rNDC_ge hv3, min_eq_right (by linarith)]
    exact ⟨rfl, by ring, by norm_num, by linarith⟩

private lemma xHatUP_eq_half_of_boundary {v c : ℝ}
    (hb : (1 / 2 < v ∧ v ≤ 1 ∧ c = v - 1 / 2) ∨ inRegionP2 v c) :
    xHatUP v c = 1 / 2 ∧ gUP v c = 0 ∧ (omegaUP_pp v c).Nonempty ∧
      vddOptInUtil v c (1 / 2) ≤ consumerUtilNDC v (1 / 2) := by
  have h12 : 1 / 2 < v ∧ c = min (v - 1 / 2) 1 := by
    rcases hb with ⟨hv12, hv1, hc_eq⟩ | hp2
    · exact ⟨hv12, by rw [hc_eq, min_eq_left (by linarith)]⟩
    · rcases (inRegionP2_iff v c).1 hp2 with ⟨hv1, hc_eq⟩
      exact ⟨by linarith, hc_eq⟩
  rcases h12 with ⟨hv12, hc_eq⟩
  have hx_eq : xHatUP v c = 1 / 2 := by
    rw [xHatUP_def, vddXHat_def]
    have h2 : (1 + c - pNDC v) / 2 ≤ 1 / 2 := by
      have : c ≤ pNDC v := by rw [hc_eq, ← min_sub_half_pNDC hv12]; exact min_le_right _ _
      linarith
    have h1 : 1 - v + c ≤ 1 / 2 := by
      have : c ≤ v - 1 / 2 := hc_eq.trans_le (min_le_left _ _)
      linarith
    have hmax : max (1 - v + c) ((1 + c - pNDC v) / 2) = 1 / 2 := by
      rcases le_or_gt v (3 / 2) with hv3 | hv3
      · have hcv : c = v - 1 / 2 := by rw [hc_eq, min_eq_left (by linarith)]
        have : 1 - v + c = 1 / 2 := by linarith
        rw [this]; exact max_eq_left h2
      · have hc1 : c = 1 := by rw [hc_eq, min_eq_right (by linarith)]
        rw [pNDC_ge hv3.le, hc1, max_eq_right (by linarith : 1 - v + 1 ≤ (1 + 1 - 1) / 2)]; norm_num
    rw [hmax, max_eq_right (by norm_num)]
  have hne : (omegaUP_pp v c).Nonempty := by
    rw [omegaUP_pp_def, vddAnticipatedOptInSet_def, ← xHatUP_def, hx_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    exact ⟨1 / 2, by norm_num⟩
  have hg0 : gUP v c = 0 := by
    rw [gUP_def, rUP_pp_def, hx_eq, show (1 / 2 : ℝ) - 1 / 2 = 0 by ring, max_self,
      zero_pow (by norm_num), add_zero]
    rcases lt_or_ge v 1 with hv1 | hv1
    · rw [pNDC_lt_one hv1, rNDC_lt_one hv1, min_eq_left (by linarith : v - v / 2 ≤ 1 / 2),
        min_eq_right (by linarith : v - v / 2 ≤ 1 / 2)]
      ring
    · obtain ⟨_, hr, _, hvp⟩ := ge_one_pNDC_props hv1
      rw [min_eq_right hvp, min_self, hr]; ring
  have hutil : vddOptInUtil v c (1 / 2) ≤ consumerUtilNDC v (1 / 2) := by
    rw [vddOptInUtil_def, consumerUtilNDC_def, purchaseUtil1_def, purchaseUtil2_def,
      max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 2),
      show v - (1 - (1 / 2 : ℝ)) = v - 1 / 2 by ring]
    rcases le_or_gt v (3 / 2) with hv3 | hv3
    · have hcv : c = v - 1 / 2 := by rw [hc_eq, min_eq_left (by linarith)]
      rw [hcv, max_eq_right (by linarith : 0 ≤ v - 1 / 2), sub_self]
      exact le_max_left 0 _
    · have hc1 : c = 1 := by rw [hc_eq, min_eq_right (by linarith)]
      rw [hc1, pNDC_ge hv3.le, max_eq_right (by linarith : 0 ≤ v - 1 / 2)]
      exact le_trans (le_of_eq (by ring)) (le_trans (le_max_left _ _) (le_max_right 0 _))
  exact ⟨hx_eq, hg0, hne, hutil⟩

private lemma up_provides_char {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    upProvides v c ↔
      (1 / 2 < v ∧ v ≤ 1 ∧ c ≤ v - 1 / 2 ∧ 5 * v ^ 2 - 4 * v ≤ 4 * c ^ 2) ∨ inRegionP2 v c := by
  have hne_iff : (omegaUP_pp v c).Nonempty ↔ (1 / 2 < v ∧ c ≤ min (v - 1 / 2) 1) := by
    rw [omegaUP_pp_def, vddAnticipatedOptInSet_def]
    by_cases hh : vddXHat v c (pNDC v) ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hh h)]
      simp only [Set.nonempty_Icc.mpr
        (by linarith : vddXHat v c (pNDC v) ≤ 1 - vddXHat v c (pNDC v)), true_iff]
      rw [vddXHat_def] at hh
      have h1 : 1 - v + c ≤ 1 / 2 := (le_max_left _ _).trans ((le_max_right _ _).trans hh)
      have h2 : (1 + c - pNDC v) / 2 ≤ 1 / 2 :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hh)
      have hv12 : 1 / 2 < v := by linarith
      rw [← min_sub_half_pNDC hv12]
      exact ⟨hv12, le_min (by linarith) (by linarith)⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hh)]
      simp only [Set.not_nonempty_empty, false_iff, not_and, not_le]
      intro hv12; by_contra hle; push Not at hle; rw [← min_sub_half_pNDC hv12] at hle
      have hle_half : vddXHat v c (pNDC v) ≤ 1 / 2 := by
        rw [vddXHat_def]
        exact max_le (by norm_num) (max_le (by linarith [hle.trans (min_le_left _ _)])
          (by linarith [hle.trans (min_le_right _ _)]))
      exact hh hle_half
  have hg_lt_one : ∀ hv12 : 1 / 2 < v, v < 1 → c < v - 1 / 2 →
      (0 ≤ gUP v c ↔ 5 * v ^ 2 - 4 * v ≤ 4 * c ^ 2) := by
    intro hv12 hv1 hc_sub
    have hp : pNDC v = v / 2 := pNDC_lt_one hv1
    have hxhat_eq : xHatUP v c = max (1 - v + c) ((1 + c - v / 2) / 2) := by
      rw [xHatUP_def, vddXHat_def, hp, max_eq_right (le_max_of_le_left (by linarith))]
    have hxhat_lt : xHatUP v c < 1 / 2 := by rw [hxhat_eq]; exact max_lt (by linarith) (by linarith)
    rw [gUP_def, rUP_pp_def, rNDC_lt_one hv1, hp,
      max_eq_right (by linarith : 0 ≤ 1 / 2 - xHatUP v c), sub_nonneg]
    rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
    · have hxhat_val : xHatUP v c = 1 - v + c := by rw [hxhat_eq, max_eq_left (by linarith)]
      have hmin_eq : min (1 - v + c) (min (v - v / 2) (1 / 2)) = v / 2 := by
        rw [show v - v / 2 = v / 2 by ring, min_eq_left (by linarith : v / 2 ≤ 1 / 2),
          min_eq_right (by linarith)]
      rw [hxhat_val, hmin_eq]
      have hge : v ^ 2 / 4 ≤ v / 2 * (v / 2) + (1 / 2 - (1 - v + c)) ^ 2 := by
        nlinarith [sq_nonneg (v - c - 1 / 2)]
      have hq : 5 * v ^ 2 - 4 * v ≤ 4 * c ^ 2 := by
        rcases le_or_gt v (2 / 3) with hv23 | hv23
        · have h5 : 5 * v - 4 ≤ 0 := by linarith
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hv.le h5, sq_nonneg c]
        · have hsq : (3 * v - 2) ^ 2 ≤ (2 * c) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          nlinarith [sq_nonneg (v - 1)]
      exact ⟨fun _ ↦ hq, fun _ ↦ hge⟩
    · have hxhat_val : xHatUP v c = (1 + c - v / 2) / 2 := by
        rw [hxhat_eq, max_eq_right (by linarith)]
      have hmin_eq : min (xHatUP v c) (min (v - v / 2) (1 / 2)) = xHatUP v c := by
        refine min_eq_left (le_min ?_ hxhat_lt.le); rw [hxhat_val]; linarith
      rw [hmin_eq, hxhat_val]
      have hid : 16 * (v / 2 * ((1 + c - v / 2) / 2) + (1 / 2 - (1 + c - v / 2) / 2) ^ 2 -
          v ^ 2 / 4) = 4 * c ^ 2 - (5 * v ^ 2 - 4 * v) := by ring
      constructor <;> intro h <;> linarith
  rw [upProvides_iff, hne_iff]
  constructor
  · rintro ⟨⟨hv12, hc_min⟩, hg0⟩
    rcases eq_or_lt_of_le hc_min with hceq | hc_lt
    · rcases le_or_gt v 1 with hv1 | hv1
      · have hceq' : c = v - 1 / 2 := by rw [hceq, min_eq_left (by linarith)]
        exact Or.inl ⟨hv12, hv1, hceq'.le, by rw [hceq']; nlinarith [sq_nonneg (v - 1)]⟩
      · exact Or.inr ((inRegionP2_iff v c).2 ⟨hv1, hceq⟩)
    · have hc_sub : c < v - 1 / 2 := lt_of_lt_of_le hc_lt (min_le_left _ _)
      rcases lt_or_ge v 1 with hv1 | hv1
      · exact Or.inl ⟨hv12, hv1.le, hc_sub.le, (hg_lt_one hv12 hv1 hc_sub).1 hg0⟩
      · exfalso
        obtain ⟨hmin_p, hr_p, hp_half, hvp_half⟩ := ge_one_pNDC_props hv1
        have hcp : c < pNDC v := by linarith
        have hx_val : xHatUP v c = (1 + c - pNDC v) / 2 := by
          rw [xHatUP_def, vddXHat_def]
          have h1 : 1 - v + c < (1 + c - pNDC v) / 2 := by linarith
          rw [max_eq_right h1.le, max_eq_right (by linarith [pNDC_le_one v])]
        have hx_lt : xHatUP v c < 1 / 2 := by rw [hx_val]; linarith
        have hmin_eq : min (xHatUP v c) (min (v - pNDC v) (1 / 2)) = xHatUP v c :=
          min_eq_left (le_min (hx_lt.le.trans hvp_half) hx_lt.le)
        rw [gUP_def, rUP_pp_def, hmin_eq, hx_val, max_eq_right (by linarith), hr_p] at hg0
        have hid : 4 * (pNDC v * ((1 + c - pNDC v) / 2) + (1 / 2 - (1 + c - pNDC v) / 2) ^ 2 -
            pNDC v / 2) = c ^ 2 - (pNDC v) ^ 2 := by ring
        nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < c + pNDC v)
          (by linarith : c - pNDC v < 0)]
  · rintro (⟨hv12, hv1, hc_sub, hquad⟩ | hp2)
    · rcases eq_or_lt_of_le hc_sub with hceq | hc_lt
      · obtain ⟨_, hg0, hne, _⟩ := xHatUP_eq_half_of_boundary (Or.inl ⟨hv12, hv1, hceq⟩)
        exact ⟨hne_iff.1 hne, hg0.ge⟩
      · have hv_lt1 : v < 1 := by
          refine lt_of_le_of_ne hv1 ?_; rintro rfl; nlinarith
        exact ⟨⟨hv12, le_min hc_lt.le (by linarith)⟩, (hg_lt_one hv12 hv_lt1 hc_lt).2 hquad⟩
    · obtain ⟨_, hg0, hne, _⟩ := xHatUP_eq_half_of_boundary (Or.inr hp2)
      exact ⟨hne_iff.1 hne, hg0.ge⟩

private lemma consumerUtilNDC_le_up {v c x : ℝ} (hc : 0 < c)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    consumerUtilNDC v x ≤ consumerUtilUP v c x := by
  by_cases hmem : x ∈ omegaUP v c
  · rw [consumerUtilUP_of_mem hmem]
    have hprov : upProvides v c := by
      by_contra hn; rw [omegaUP_of_not_provides hn] at hmem; exact hmem
    rw [omegaUP_of_provides hprov, omegaUP_pp_def] at hmem
    have hle := (vddOptOutUtil_le_vddOptInUtil_iff v (pNDC v) hc hx).2 hmem
    rwa [vddOptOutUtil_def, ← consumerUtilNDC_def] at hle
  · rw [consumerUtilUP_of_not_mem hmem]

private lemma consumerUtilUP_eq_max {v c x : ℝ} (hc : 0 < c)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hp : upProvides v c) :
    consumerUtilUP v c x = max (vddOptInUtil v c x) (consumerUtilNDC v x) := by
  have hiff := vddOptOutUtil_le_vddOptInUtil_iff v (pNDC v) hc hx
  rw [vddOptOutUtil_def, ← consumerUtilNDC_def] at hiff
  by_cases hmem : x ∈ omegaUP v c
  · rw [consumerUtilUP_of_mem hmem]
    rw [omegaUP_of_provides hp, omegaUP_pp_def] at hmem
    exact (max_eq_left (hiff.2 hmem)).symm
  · rw [consumerUtilUP_of_not_mem hmem]
    rw [omegaUP_of_provides hp, omegaUP_pp_def] at hmem
    exact (max_eq_right (not_le.mp (mt hiff.1 hmem)).le).symm

private lemma csUP_eq_integral_max {v c : ℝ} (hc : 0 < c) (hp : upProvides v c) :
    csUP v c = ∫ x in (0 : ℝ)..1, max (vddOptInUtil v c x) (consumerUtilNDC v x) := by
  rw [csUP_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  exact consumerUtilUP_eq_max hc hx hp

private lemma csUP_eq_csNDC_of_not_provides {v c : ℝ} (hv : 0 < v) (hn : ¬ upProvides v c) :
    csUP v c = csNDC v := by
  rw [csUP_def, ← csNDC_eq_integral hv]
  exact intervalIntegral.integral_congr fun x _ ↦
    consumerUtilUP_of_not_mem (by rw [omegaUP_of_not_provides hn]; exact id)

private lemma csNDC_le_csUP {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    csNDC v ≤ csUP v c := by
  by_cases hp : upProvides v c
  · rw [← csNDC_eq_integral hv, csUP_eq_integral_max hc hp]
    have hc1 : Continuous (fun x ↦ consumerUtilNDC v x) := by
      simp only [consumerUtilNDC_def, purchaseUtil1_def, purchaseUtil2_def]; fun_prop
    have hc2 : Continuous (fun x ↦ max (vddOptInUtil v c x) (consumerUtilNDC v x)) := by
      simp only [vddOptInUtil_def, consumerUtilNDC_def, purchaseUtil1_def, purchaseUtil2_def]
      fun_prop
    exact intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable 0 1)
      (hc2.intervalIntegrable 0 1) fun _ _ ↦ le_max_right _ _
  · rw [csUP_eq_csNDC_of_not_provides hv hp]

private lemma csMDC_le_csUP {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (γ : ℝ)
    (hp : upProvides v c) :
    csMDC v c γ ≤ csUP v c := by
  by_cases hmdc : mdcProvides v c γ
  · rw [csMDC_of_provides hmdc, ← csPPM_eq_integral hc, csUP_eq_integral_max hc hp]
    have hc1 : Continuous (fun x ↦ max 0 (mdcPPEntryUtil v c x)) := by
      simp only [mdcPPEntryUtil_def]; fun_prop
    have hc2 : Continuous (fun x ↦ max (vddOptInUtil v c x) (consumerUtilNDC v x)) := by
      simp only [vddOptInUtil_def, consumerUtilNDC_def, purchaseUtil1_def, purchaseUtil2_def]
      fun_prop
    refine intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable 0 1)
      (hc2.intervalIntegrable 0 1) fun x _ ↦ ?_
    rw [le_max_iff]
    rcases le_or_gt 0 (mdcPPEntryUtil v c x) with hpos | hneg
    · rw [max_eq_right hpos, mdcPPEntryUtil_def, vddOptInUtil_def, max_comm 0 _]
      exact Or.inl le_rfl
    · rw [max_eq_left hneg.le]; exact Or.inr (ndc_all_consumers_enter v x)
  · rw [csMDC_of_not_provides hmdc]; exact csNDC_le_csUP hv hc

private lemma volume_omegaUP_pos_iff {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    (upProvides v c ∧ 0 < (volume (omegaUP v c)).toReal) ↔
      (1 / 2 < v ∧ v ≤ 1 ∧ c < v - 1 / 2 ∧ 5 * v ^ 2 - 4 * v ≤ 4 * c ^ 2) := by
  constructor
  · rintro ⟨hp, hvol⟩
    rw [omegaUP_of_provides hp, omegaUP_pp_def, vddAnticipatedOptInSet_def] at hvol
    by_cases hh : vddXHat v c (pNDC v) ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hh h), Real.volume_Icc,
        ENNReal.toReal_ofReal'] at hvol
      have hxlt : xHatUP v c < 1 / 2 := by
        rw [xHatUP_def]
        by_contra hge
        have heq : vddXHat v c (pNDC v) = 1 / 2 := le_antisymm hh (not_lt.mp hge)
        rw [heq] at hvol; norm_num at hvol
      rcases (up_provides_char hv hc).1 hp with h1 | hp2
      · refine ⟨h1.1, h1.2.1, ?_, h1.2.2.2⟩
        have : 1 - v + c ≤ xHatUP v c := by
          rw [xHatUP_def, vddXHat_def]; exact (le_max_left _ _).trans (le_max_right _ _)
        linarith
      · exfalso
        rw [(xHatUP_eq_half_of_boundary (Or.inr hp2)).1] at hxlt
        exact lt_irrefl _ hxlt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hh), measure_empty, ENNReal.toReal_zero] at hvol
      exact False.elim (lt_irrefl _ hvol)
  · rintro ⟨hv12, hv1, hc_lt, hquad⟩
    have hp : upProvides v c := (up_provides_char hv hc).2 (Or.inl ⟨hv12, hv1, hc_lt.le, hquad⟩)
    refine ⟨hp, ?_⟩
    have hv_lt1 : v < 1 := by refine lt_of_le_of_ne hv1 ?_; rintro rfl; nlinarith
    have hx_lt : vddXHat v c (pNDC v) < 1 / 2 := by
      rw [vddXHat_def, pNDC_lt_one hv_lt1]
      exact max_lt (by norm_num) (max_lt (by linarith) (by linarith))
    rw [omegaUP_of_provides hp, omegaUP_pp_def, vddAnticipatedOptInSet_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hx_lt.le h), Real.volume_Icc, ENNReal.toReal_ofReal']
    exact lt_max_of_lt_left (by linarith)

private lemma zero_mass_up_eq_ndc {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (hp : upProvides v c)
    (h0 : ¬ (1 / 2 < v ∧ v ≤ 1 ∧ c < v - 1 / 2 ∧ 5 * v ^ 2 - 4 * v ≤ 4 * c ^ 2)) :
    gUP v c = 0 ∧ csUP v c = csNDC v := by
  have hb : (1 / 2 < v ∧ v ≤ 1 ∧ c = v - 1 / 2) ∨ inRegionP2 v c := by
    rcases (up_provides_char hv hc).1 hp with ⟨hv12, hv1, hc_sub, hquad⟩ | hp2
    · exact Or.inl ⟨hv12, hv1, le_antisymm hc_sub (by
        by_contra hlt; exact h0 ⟨hv12, hv1, not_le.mp hlt, hquad⟩)⟩
    · exact Or.inr hp2
  obtain ⟨hx_eq, hg0, _, hutil⟩ := xHatUP_eq_half_of_boundary hb
  have hω : omegaUP v c = {(1 / 2 : ℝ)} := by
    rw [omegaUP_of_provides hp, omegaUP_pp_def, vddAnticipatedOptInSet_def, ← xHatUP_def, hx_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), show 1 - (1 / 2 : ℝ) = 1 / 2 by ring,
      Set.Icc_self]
  refine ⟨hg0, ?_⟩
  rw [csUP_def, ← csNDC_eq_integral hv]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  by_cases hx_half : x = 1 / 2
  · subst hx_half
    have hmem : (1 / 2 : ℝ) ∈ omegaUP v c := by rw [hω]; exact Set.mem_singleton _
    have hge := (vddOptOutUtil_le_vddOptInUtil_iff v (pNDC v) hc hx).2
      (by rwa [← omegaUP_pp_def, ← omegaUP_of_provides hp])
    rw [vddOptOutUtil_def, ← consumerUtilNDC_def] at hge
    rw [consumerUtilUP_of_mem hmem]
    exact le_antisymm hutil hge
  · exact consumerUtilUP_of_not_mem (by rw [hω]; exact hx_half)

private lemma csNDC_lt_csUP_of_pos_mass {v c : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hp : upProvides v c) (hvol : 0 < (volume (omegaUP v c)).toReal) :
    csNDC v < csUP v c := by
  obtain ⟨hv12, hv1, hc_lt, hquad⟩ := (volume_omegaUP_pos_iff hv hc).1 ⟨hp, hvol⟩
  have hv_lt1 : v < 1 := by refine lt_of_le_of_ne hv1 ?_; rintro rfl; nlinarith
  let a : ℝ := max (v / 2) (xHatUP v c)
  have hx_lt : xHatUP v c < 1 / 2 := by
    rw [xHatUP_def, vddXHat_def, pNDC_lt_one hv_lt1]
    exact max_lt (by norm_num) (max_lt (by linarith) (by linarith))
  have ha_lt : a < 1 / 2 := max_lt (by linarith) hx_lt
  let f : ℝ → ℝ := fun x ↦ consumerUtilNDC v x
  let g : ℝ → ℝ := fun x ↦ max (vddOptInUtil v c x) (consumerUtilNDC v x)
  have hf_cont : Continuous f := by
    dsimp only [f]; simp only [consumerUtilNDC_def, purchaseUtil1_def, purchaseUtil2_def]; fun_prop
  have hg_cont : Continuous g := by
    dsimp only [g]
    simp only [vddOptInUtil_def, consumerUtilNDC_def, purchaseUtil1_def, purchaseUtil2_def]
    fun_prop
  rw [← csNDC_eq_integral hv, csUP_eq_integral_max hc hp]
  let m : ℝ := (a + 1 / 2) / 2
  have ha_ge : 0 ≤ a := le_max_of_le_left (by linarith)
  have hmid : m ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hstrict : f m < g m := by
    have hm_gt_a : a < m := by dsimp [m]; linarith
    have hm_lt_half : m < 1 / 2 := by dsimp [m]; linarith
    have hva : v / 2 ≤ a := le_max_left _ _
    have hf0 : f m = 0 := by
      dsimp only [f]
      rw [consumerUtilNDC_def, pNDC_lt_one hv_lt1, purchaseUtil1_def, purchaseUtil2_def]
      exact max_eq_left (max_le (by linarith) (by linarith))
    have h1vc : 1 - v + c ≤ xHatUP v c := by
      rw [xHatUP_def, vddXHat_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hgin : 0 < vddOptInUtil v c m := by
      rw [vddOptInUtil_def, max_eq_right (by linarith : m ≤ 1 - m)]
      have hxa : xHatUP v c ≤ a := le_max_right _ _
      have hpos : 0 < v - (1 - m) - c := by linarith
      rw [max_eq_right (by linarith)]; exact hpos
    dsimp only [g]; rw [hf0]; exact lt_max_of_lt_left hgin
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) hf_cont.continuousOn hg_cont.continuousOn (fun _ _ ↦ le_max_right _ _)
    ⟨m, hmid, hstrict⟩

/-- Proposition 11: Anonymous-Price Protection (`UP`), establishing the
Stage-3 equilibrium uniqueness at `pNDC v`, provision region, pointwise consumer dominance and
weak welfare dominance over NDC, and Pareto-improvement characterization over both NDC and MDC. -/
theorem prop_anonymous_price_protection {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (IsUPStage3Equilibrium v c (omegaUP_pp v c) (pNDC v) ∧
      (∀ Ω p, IsUPStage3Equilibrium v c Ω p → p = pNDC v)) ∧
    (upProvides v c ↔
      (1 / 2 < v ∧ v ≤ 1 ∧ c ≤ v - 1 / 2 ∧ 5 * v ^ 2 - 4 * v ≤ 4 * c ^ 2) ∨ inRegionP2 v c) ∧
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, consumerUtilNDC v x ≤ consumerUtilUP v c x) ∧
      csNDC v ≤ csUP v c ∧ swNDC v ≤ swUP v c) ∧
    ((upProvides v c ∧ mdcProvides v c γ →
        max (csNDC v) (csMDC v c γ) ≤ csUP v c ∧
        piUP v c γ = piNDC v γ ∧ piMDC v c γ ≤ piUP v c γ) ∧
      ((ParetoImproves (upStakeholderPayoffs v c γ) (ndcStakeholderPayoffs v γ) ∧
        ParetoImproves (upStakeholderPayoffs v c γ) (mdcStakeholderPayoffs v c γ)) ↔
        upProvides v c ∧ 0 < (volume (omegaUP v c)).toReal ∧ gammaUM v c ≤ γ)) := by
  have hp1 : IsUPStage3Equilibrium v c (omegaUP_pp v c) (pNDC v) ∧
      (∀ Ω p, IsUPStage3Equilibrium v c Ω p → p = pNDC v) :=
    ⟨isUPStage3Equilibrium_pNDC hv hc, fun _ _ heq ↦ eq_pNDC_of_isUPStage3Equilibrium hv hc heq⟩
  have hp2 := up_provides_char hv hc
  have hcs_ndc : csNDC v ≤ csUP v c := csNDC_le_csUP hv hc
  have hsw_ndc : swNDC v ≤ swUP v c := by
    rw [swNDC_eq_cs_add_revenue, swUP_def]
    by_cases hp : upProvides v c
    · rw [rUP_of_provides hp]
      linarith [show 0 ≤ rUP_pp v c - rNDC v from by rw [← gUP_def]; exact hp.2]
    · rw [rUP_of_not_provides hp]; linarith
  have hpi_le : ∀ γ', 0 ≤ 1 - γ' → piMDC v c γ' ≤ piUP v c γ' := by
    intro γ' h1γ; rw [piUP_eq_piNDC]
    by_cases hmdc : mdcProvides v c γ'
    · rw [piMDC_of_provides hmdc, piNDC_def]
      exact mul_le_mul_of_nonneg_left (rPNM2_lt_rNDC hv hc).le h1γ
    · rw [piMDC_of_not_provides hmdc]
  have hgammaUM_iff : upProvides v c →
      (gammaUM v c ≤ γ ↔ platformProfitMDC v c γ ≤ platformProfitUP v c γ) := by
    intro hp; have ht : 0 < tMDC v c := tMDC_pos hv hc
    rw [gammaUM_def, rUP_of_provides hp, platformProfitUP_eq_ndc_add_two_gUP γ hp,
      platformProfitMDC_eq_ndc_add_max, gUP_def]
    by_cases hmdc : mdcProvides v c γ
    · rw [max_eq_left ((mdcProvides_iff v c γ).1 hmdc)]
      have hsub : 1 - (rUP_pp v c - rPPM v c) / tMDC v c ≤ γ ↔
          gMDC v c + (1 - γ) * tMDC v c ≤ rUP_pp v c - rNDC v := by
        have h1 : 1 - (rUP_pp v c - rPPM v c) / tMDC v c ≤ γ ↔
            1 - γ ≤ (rUP_pp v c - rPPM v c) / tMDC v c := by constructor <;> intro h <;> linarith
        rw [h1, le_div_iff₀ ht, gMDC_def]; constructor <;> intro h <;> linarith
      rw [max_le_iff]
      exact ⟨fun ⟨_, hle⟩ ↦ by linarith [hsub.1 hle], fun hle ↦ ⟨hγ0, hsub.2 (by linarith)⟩⟩
    · have hlt : gMDC v c + (1 - γ) * tMDC v c < 0 :=
        not_le.mp (mt (mdcProvides_iff v c γ).2 hmdc)
      have hg_nn : 0 ≤ rUP_pp v c - rNDC v := by rw [← gUP_def]; exact hp.2
      have h1 : gMDC v c + (1 - γ) * tMDC v c ≤ rUP_pp v c - rNDC v := le_trans hlt.le hg_nn
      rw [gMDC_def] at h1
      have hgam_le : 1 - (rUP_pp v c - rPPM v c) / tMDC v c ≤ γ := by
        have := (le_div_iff₀ ht).2 (by linarith : (1 - γ) * tMDC v c ≤ rUP_pp v c - rPPM v c)
        linarith
      rw [max_eq_right hlt.le, mul_zero, add_zero, max_le_iff]
      exact ⟨fun _ ↦ by linarith, fun _ ↦ ⟨hγ0, hgam_le⟩⟩
  refine ⟨hp1, hp2, ⟨fun _ hx ↦ consumerUtilNDC_le_up hc hx, hcs_ndc, hsw_ndc⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨hp, _⟩
    exact ⟨max_le hcs_ndc (csMDC_le_csUP hv hc γ hp), piUP_eq_piNDC v c γ,
      hpi_le γ (sub_nonneg.mpr hγ1.le)⟩
  · constructor
    · rintro ⟨hndc, hmdc⟩; rw [paretoImproves_iff] at hndc hmdc
      have hp : upProvides v c := by
        by_contra hn; rcases hndc.2 with ⟨i, hi⟩
        rw [upStakeholderPayoffs_def, ndcStakeholderPayoffs_def] at hi
        fin_cases i <;>
          simp [platformProfitUP_of_not_provides hn, csUP_eq_csNDC_of_not_provides hv hn] at hi
      have hvol : 0 < (volume (omegaUP v c)).toReal := by
        by_contra hle
        have hneq : ¬ (1 / 2 < v ∧ v ≤ 1 ∧ c < v - 1 / 2 ∧ 5 * v ^ 2 - 4 * v ≤ 4 * c ^ 2) :=
          fun hcond ↦ hle ((volume_omegaUP_pos_iff hv hc).2 hcond).2
        obtain ⟨hg0, hcs_eq⟩ := zero_mass_up_eq_ndc hv hc hp hneq
        rcases hndc.2 with ⟨i, hi⟩
        rw [upStakeholderPayoffs_def, ndcStakeholderPayoffs_def] at hi
        fin_cases i <;> simp [platformProfitUP_eq_ndc_add_two_gUP γ hp, hg0, hcs_eq] at hi
      have hplat_mdc : platformProfitMDC v c γ ≤ platformProfitUP v c γ := by
        simpa [upStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hmdc.1 0
      exact ⟨hp, hvol, (hgammaUM_iff hp).2 hplat_mdc⟩
    · rintro ⟨hp, hvol, hgam⟩
      have hcs_lt : csNDC v < csUP v c := csNDC_lt_csUP_of_pos_mass hv hc hp hvol
      have hplat_ndc : platformProfitNDC v γ ≤ platformProfitUP v c γ := by
        rw [platformProfitUP_eq_ndc_add_two_gUP γ hp]; linarith [hp.2]
      have hplat_mdc : platformProfitMDC v c γ ≤ platformProfitUP v c γ := (hgammaUM_iff hp).1 hgam
      have hcs_mdc : csMDC v c γ ≤ csUP v c := csMDC_le_csUP hv hc γ hp
      have hpi_mdc : piMDC v c γ ≤ piUP v c γ := hpi_le γ (sub_nonneg.mpr hγ1.le)
      refine ⟨(paretoImproves_iff).2 ⟨fun i ↦ ?_, ⟨3, by
        simpa [upStakeholderPayoffs_def, ndcStakeholderPayoffs_def] using hcs_lt⟩⟩,
        (paretoImproves_iff).2 ⟨fun i ↦ ?_, ?_⟩⟩
      · fin_cases i
        · simpa [upStakeholderPayoffs_def, ndcStakeholderPayoffs_def] using hplat_ndc
        · simp [upStakeholderPayoffs_def, ndcStakeholderPayoffs_def]
        · simp [upStakeholderPayoffs_def, ndcStakeholderPayoffs_def]
        · simpa [upStakeholderPayoffs_def, ndcStakeholderPayoffs_def] using hcs_lt.le
      · fin_cases i
        · simpa [upStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hplat_mdc
        · simpa [upStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hpi_mdc
        · simpa [upStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hpi_mdc
        · simpa [upStakeholderPayoffs_def, mdcStakeholderPayoffs_def] using hcs_mdc
      · by_cases hmdc : mdcProvides v c γ
        · exact ⟨1, by simpa [upStakeholderPayoffs_def, mdcStakeholderPayoffs_def, piUP_eq_piNDC,
            piMDC_of_provides hmdc, piNDC_def] using
            mul_lt_mul_of_pos_left (rPNM2_lt_rNDC hv hc) (sub_pos.mpr hγ1)⟩
        · exact ⟨3, by simpa [upStakeholderPayoffs_def, mdcStakeholderPayoffs_def,
            csMDC_of_not_provides hmdc] using hcs_lt⟩

end AnonymousPriceProtection

end Papers.arxiv_2610_22864

end
