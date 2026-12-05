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
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endogenous Platform Access Structure and Heterogeneous Privacy Costs

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
platform's endogenous access-structure choice (no access, bilateral access, or exclusive access)
and robustness of Mandatory Data Collection (MDC) and Voluntary Data Disclosure (VDD) to
heterogeneous consumer privacy costs from Hexiao Liu, Lijian Lu, and Mingzheng Wang,
*The Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization*
(`arXiv:2610.22864v1`).

## Main declarations

- **Access structure choice**: `platformProfitNoAccess`, `platformProfitBilateral`,
  `exclusiveImplFees`, `IsExclusiveImplementationSchedule`, `platformProfitExclusive1`,
  `platformProfitExclusive2`, `swPNM`, `exclusiveImplFees_isExclusive`,
  `platformProfitExclusive1_sub_platformProfitExclusive2`, `bilateral_access_optimal_iff`,
  `exclusive_access_optimal_iff`, `rPNM1_add_rPNM2_lt_two_rNDC`, `two_rPPM_lt_two_rNDC`,
  `two_rPPM_lt_rPNM1_add_rPNM2_iff`, `exclusive_mdc_pi_lt_piNDC`, `swPNM_lt_swNDC`,
  `csNDC_lt_csPNM_iff_of_exclusive`, `vdd_no_exclusive_access`, `prop_optimal_access_structure`,
  `ContractMarket.prop_optimal_access_structure`.
- **Heterogeneous privacy costs**: `HeterogeneousMarket`, `exampleHeteroMarket`,
  `pnmRev2Hetero`, `IsHeteroMDCPNContinuationEq`, `vddHeteroAnonRev1`, `vddHeteroAnonRev2`,
  `IsHeteroVDDPPContinuationEq`, `rPPMHetero`, `gMDCHetero`, `tMDCHetero`, `mdcHeteroProvides`,
  `coverageMDCHetero`, `csMDCHeteroType`, `csMDCHetero`, `swMDCHetero`, `piMDCHetero`,
  `platformProfitMDCHetero`, `rhoPrimeHetero`, `omegaVDDHetero`, `rPPVHeteroType`, `rPPVHetero`,
  `gVDDHetero`, `tVDDHetero`, `vddHeteroRevenues`, `vddHeteroProvides`, `coverageVDDHeteroType`,
  `coverageVDDHetero`, `csVDDHeteroType`, `csVDDHetero`, `swVDDHetero`, `piVDDHetero`,
  `platformProfitVDDHetero`, `prop_heterogeneous_privacy`,
  `exampleHeteroMarket_continuation_eq_witness`, `joint_hetero_provision_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Section 4.1 (`\label{sec:endogenous_exclusive_access}`, `main.tex:741-760`) & Appendix EC.3
  (`main.tex:1826-1837`): `prop_optimal_access_structure` and
  `ContractMarket.prop_optimal_access_structure`.
- Section 4.2 (`\label{sec:hete_cost}`,
  `main.tex:764-782`) & Appendix EC.3 (`main.tex:1840-1858`): `HeterogeneousMarket`,
  `IsHeteroMDCPNContinuationEq`, `IsHeteroVDDPPContinuationEq`, `rhoPrimeHetero`,
  `prop_heterogeneous_privacy`, `exampleHeteroMarket_continuation_eq_witness`, and
  `joint_hetero_provision_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

open MeasureTheory

section EndogenousAccessStructure
/-- Platform profit under no data access (`2 * γ * R_N`). -/
def platformProfitNoAccess (R : FourStateRevenues) (γ : ℝ) : ℝ := 2 * γ * R.rN
theorem platformProfitNoAccess_def (R : FourStateRevenues) (γ : ℝ) :
    platformProfitNoAccess R γ = 2 * γ * R.rN := by rfl
/-- Platform profit under bilateral data access implemented by `fullImplFees R γ`. -/
def platformProfitBilateral (R : FourStateRevenues) (γ : ℝ) : ℝ :=
  2 * γ * R.rB + ((fullImplFees R γ).f1 + (fullImplFees R γ).f2AC)
theorem platformProfitBilateral_def (R : FourStateRevenues) (γ : ℝ) :
    platformProfitBilateral R γ =
      2 * γ * R.rB + ((fullImplFees R γ).f1 + (fullImplFees R γ).f2AC) := by rfl
/-- Sequential fee schedule implementing exclusive data access for seller 1. -/
def exclusiveImplFees (R : FourStateRevenues) (γ f2AC : ℝ) : FeeSchedule :=
  ⟨(1 - γ) * (R.rI - R.rU), f2AC, (1 - γ) * (R.rI - R.rN)⟩
@[simp] theorem exclusiveImplFees_f1 (R : FourStateRevenues) (γ f2AC : ℝ) :
    (exclusiveImplFees R γ f2AC).f1 = (1 - γ) * (R.rI - R.rU) := by rfl
@[simp] theorem exclusiveImplFees_f2AC (R : FourStateRevenues) (γ f2AC : ℝ) :
    (exclusiveImplFees R γ f2AC).f2AC = f2AC := by rfl
@[simp] theorem exclusiveImplFees_f2RE (R : FourStateRevenues) (γ f2AC : ℝ) :
    (exclusiveImplFees R γ f2AC).f2RE = (1 - γ) * (R.rI - R.rN) := by rfl
/-- Sequential participation predicate for exclusive adoption by seller 1. -/
def IsExclusiveImplementationSchedule (R : FourStateRevenues) (γ : ℝ) (F : FeeSchedule) : Prop :=
  seller1Accepts R γ F ∧ ¬ seller2AcceptsAfterAccept R γ F.f2AC ∧
    seller2AcceptsAfterReject R γ F.f2RE
theorem isExclusiveImplementationSchedule_iff (R : FourStateRevenues) (γ : ℝ) (F : FeeSchedule) :
    IsExclusiveImplementationSchedule R γ F ↔
      seller1Accepts R γ F ∧ ¬ seller2AcceptsAfterAccept R γ F.f2AC ∧
        seller2AcceptsAfterReject R γ F.f2RE := by rfl
/-- Platform profit under exclusive data access granted to seller 1. -/
def platformProfitExclusive1 (R : FourStateRevenues) (γ : ℝ) : ℝ :=
  γ * (R.rI + R.rU) + (1 - γ) * (R.rI - R.rU)
theorem platformProfitExclusive1_def (R : FourStateRevenues) (γ : ℝ) :
    platformProfitExclusive1 R γ = γ * (R.rI + R.rU) + (1 - γ) * (R.rI - R.rU) := by rfl
/-- Platform profit under exclusive data access granted to seller 2. -/
def platformProfitExclusive2 (R : FourStateRevenues) (γ : ℝ) : ℝ :=
  γ * (R.rI + R.rU) + (1 - γ) * (R.rI - R.rN)
theorem platformProfitExclusive2_def (R : FourStateRevenues) (γ : ℝ) :
    platformProfitExclusive2 R γ = γ * (R.rI + R.rU) + (1 - γ) * (R.rI - R.rN) := by rfl
/-- Social welfare `CS^{PNM} + r_1^{PNM} + r_2^{PNM}` under exclusive MDC access. -/
noncomputable def swPNM (v c : ℝ) : ℝ := csPNM v c + rPNM1 v c + rPNM2 v c
theorem swPNM_def (v c : ℝ) : swPNM v c = csPNM v c + rPNM1 v c + rPNM2 v c := by rfl

/-- Whenever `f2AC` exceeds `(1 - γ) * (G + T)`, `exclusiveImplFees R γ f2AC` implements exclusive
access for seller 1, leaves both sellers net profit `(1 - γ) * R.rU`, and earns platform profit
`R.rI + (2 * γ - 1) * R.rU`. -/
theorem exclusiveImplFees_isExclusive (R : FourStateRevenues) (γ f2AC : ℝ)
    (hf2 : (1 - γ) * (salesRevenueEffect R + competitionThreatEffect R) < f2AC) :
    IsExclusiveImplementationSchedule R γ (exclusiveImplFees R γ f2AC) ∧
      (1 - γ) * R.rI - (exclusiveImplFees R γ f2AC).f1 = (1 - γ) * R.rU ∧
      platformProfitExclusive1 R γ = R.rI + (2 * γ - 1) * R.rU := by
  have h2ac : ¬ seller2AcceptsAfterAccept R γ (exclusiveImplFees R γ f2AC).f2AC := by
    rw [seller2AcceptsAfterAccept_iff, exclusiveImplFees_f2AC]
    rw [salesRevenueEffect_def, competitionThreatEffect_def] at hf2; linarith
  have h2re : seller2AcceptsAfterReject R γ (exclusiveImplFees R γ f2AC).f2RE := by
    rw [seller2AcceptsAfterReject_iff, exclusiveImplFees_f2RE]; exact le_of_eq (by ring)
  have h1 : seller1Accepts R γ (exclusiveImplFees R γ f2AC) := by
    rw [seller1Accepts_of_reject R γ _ h2ac, seller1RejectionPayoff_of_accept R γ _ h2re,
      exclusiveImplFees_f1]
    exact le_of_eq (by ring)
  refine ⟨⟨h1, h2ac, h2re⟩, ?_, ?_⟩
  · rw [exclusiveImplFees_f1]; ring
  · rw [platformProfitExclusive1_def]; ring

/-- Platform profit under exclusive access for seller 1 exceeds that for seller 2 by
`(1 - γ) * competitionThreatEffect R`. -/
theorem platformProfitExclusive1_sub_platformProfitExclusive2 (R : FourStateRevenues) (γ : ℝ) :
    platformProfitExclusive1 R γ - platformProfitExclusive2 R γ =
      (1 - γ) * competitionThreatEffect R := by
  rw [platformProfitExclusive1_def, platformProfitExclusive2_def, competitionThreatEffect_def]
  ring

/-- Characterization of when bilateral data access weakly dominates both no access and exclusive
access. -/
theorem bilateral_access_optimal_iff (R : FourStateRevenues) (γ : ℝ) :
    0 ≤ salesRevenueEffect R + (1 - γ) * competitionThreatEffect R ∧
        R.rI + R.rU ≤ 2 * R.rB ↔
      max (platformProfitNoAccess R γ) (platformProfitExclusive1 R γ) ≤
        platformProfitBilateral R γ := by
  have h1 : platformProfitBilateral R γ - platformProfitNoAccess R γ =
      2 * (salesRevenueEffect R + (1 - γ) * competitionThreatEffect R) := by
    rw [platformProfitBilateral_def, platformProfitNoAccess_def, fullImplFees_f1,
      fullImplFees_f2AC, salesRevenueEffect_def, competitionThreatEffect_def]; ring
  have h2 : platformProfitBilateral R γ - platformProfitExclusive1 R γ =
      2 * R.rB - (R.rI + R.rU) := by
    rw [platformProfitBilateral_def, platformProfitExclusive1_def, fullImplFees_f1,
      fullImplFees_f2AC, salesRevenueEffect_def, competitionThreatEffect_def]; ring
  rw [max_le_iff]; exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Characterization of when exclusive data access weakly dominates no access and strictly
dominates bilateral access. -/
theorem exclusive_access_optimal_iff (R : FourStateRevenues) (γ : ℝ) :
    2 * γ * competitionThreatEffect R ≤ R.rI - R.rU ∧ 2 * R.rB < R.rI + R.rU ↔
      platformProfitNoAccess R γ ≤ platformProfitExclusive1 R γ ∧
        platformProfitBilateral R γ < platformProfitExclusive1 R γ := by
  have h1 : platformProfitExclusive1 R γ - platformProfitNoAccess R γ =
      (R.rI - R.rU) - 2 * γ * competitionThreatEffect R := by
    rw [platformProfitExclusive1_def, platformProfitNoAccess_def, competitionThreatEffect_def]
    ring
  have h2 : platformProfitExclusive1 R γ - platformProfitBilateral R γ =
      (R.rI + R.rU) - 2 * R.rB := by
    rw [platformProfitExclusive1_def, platformProfitBilateral_def, fullImplFees_f1,
      fullImplFees_f2AC, salesRevenueEffect_def, competitionThreatEffect_def]; ring
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Under MDC, total seller gross revenue under exclusive access is strictly below NDC revenue. -/
theorem rPNM1_add_rPNM2_lt_two_rNDC {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    rPNM1 v c + rPNM2 v c < 2 * rNDC v := by
  rcases lt_or_ge (v - c) (3 / 4) with hlt | hge
  · rw [rPNM1_lt hlt, rPNM2_lt hlt, add_zero]; linarith [rNDC_pos hv]
  · rcases lt_or_ge (v - c) (3 / 2) with hmid | hhi
    · rw [rPNM1_ge hge, rPNM2_ge hge, max_eq_right (by linarith : 0 ≤ 3 / 2 - (v - c))]
      have hid : (3 / 4 - (3 / 2 - (v - c))) ^ 2 + 1 / 8 = (v - c - 3 / 4) ^ 2 + 1 / 8 := by ring
      rw [hid]
      rcases le_or_gt v 1 with hv1 | hv1
      · have hr : rNDC v = v ^ 2 / 4 := by
          rcases lt_or_eq_of_le hv1 with h | rfl
          · exact rNDC_lt_one h
          · rw [rNDC_Ico le_rfl (by norm_num)]; norm_num
        rw [hr]
        nlinarith [mul_self_lt_mul_self (by linarith : 0 ≤ v - c - 3 / 4)
          (by linarith : v - c - 3 / 4 < 1 / 4), show (3 / 4 : ℝ) < v by linarith]
      · rcases lt_or_ge v (3 / 2) with hv3 | hv3
        · rw [rNDC_Ico hv1.le hv3]
          have hsq := mul_self_lt_mul_self (by linarith : 0 ≤ v - c - 3 / 4)
            (by linarith : v - c - 3 / 4 < v - 3 / 4)
          have hsq2 : (v - 5 / 4) ^ 2 ≤ 1 / 16 := by nlinarith
          nlinarith [show 2 * ((2 * v - 1) / 4) - ((v - 3 / 4) ^ 2 + 1 / 8) =
            3 / 8 - (v - 5 / 4) ^ 2 by ring]
        · rw [rNDC_ge hv3]
          nlinarith [mul_self_lt_mul_self (by linarith : 0 ≤ v - c - 3 / 4)
            (by linarith : v - c - 3 / 4 < 3 / 4)]
    · rw [rPNM1_ge hge, rPNM2_ge hge, max_eq_left (by linarith), rNDC_ge (by linarith)]; norm_num

/-- Under MDC, total bilateral seller gross revenue is strictly below NDC revenue. -/
theorem two_rPPM_lt_two_rNDC {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    2 * rPPM v c < 2 * rNDC v := by
  have hg := gMDC_neg hv hc; rw [gMDC_def] at hg; linarith

/-- Under MDC, total seller gross revenue under exclusive access strictly exceeds bilateral access
if and only if `(3 + Real.sqrt 6) / 4 < v - c`. -/
theorem two_rPPM_lt_rPNM1_add_rPNM2_iff (v c : ℝ) :
    2 * rPPM v c < rPNM1 v c + rPNM2 v c ↔ (3 + Real.sqrt 6) / 4 < v - c := by
  have hsr_lo : 1 < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsr_hi : Real.sqrt 6 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rcases le_or_gt (v - c) (1 / 2) with h1 | h1
  · rw [rPPM_le_half h1, rPNM1_lt (by linarith), rPNM2_lt (by linarith)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rcases lt_or_ge (v - c) (3 / 4) with h2 | h2
    · rw [rPPM_Ioc h1 (by linarith), rPNM1_lt h2, rPNM2_lt h2, add_zero]
      have hpos : 0 < 2 * ((2 * (v - c) - 1) ^ 2 / 4) := by
        have hlin : 0 < 2 * (v - c) - 1 := by linarith
        positivity
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rcases le_or_gt (v - c) 1 with h3 | h3
      · rw [rPPM_Ioc (by linarith) h3, rPNM1_ge h2, rPNM2_ge h2,
          max_eq_right (by linarith : 0 ≤ 3 / 2 - (v - c))]
        have hdif : (3 / 4 - (3 / 2 - (v - c))) ^ 2 + 1 / 8 - 2 * ((2 * v - 2 * c - 1) ^ 2 / 4) =
            -(v - c - 3 / 4) * (v - c + 1 / 4) := by ring
        have hle := mul_nonpos_of_nonpos_of_nonneg (by linarith : -(v - c - 3 / 4) ≤ 0)
          (by linarith : 0 ≤ v - c + 1 / 4)
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · rcases lt_or_ge (v - c) (3 / 2) with h4 | h4
        · rw [rPPM_gt_one h3, rPNM1_ge h2, rPNM2_ge h2,
            max_eq_right (by linarith : 0 ≤ 3 / 2 - (v - c))]
          have hid : (3 / 4 - (3 / 2 - (v - c))) ^ 2 + 1 / 8 - 2 * (1 / 4 : ℝ) =
              (v - c - 3 / 4) ^ 2 - (Real.sqrt 6 / 4) ^ 2 := by linarith [hsq6]
          have hsum : 0 < (v - c - 3 / 4) + Real.sqrt 6 / 4 := by linarith
          constructor <;> intro h
          · have hmul : 0 < ((v - c - 3 / 4) - Real.sqrt 6 / 4) *
                ((v - c - 3 / 4) + Real.sqrt 6 / 4) := by linarith
            linarith [(mul_pos_iff_of_pos_right hsum).mp hmul]
          · have hmul := mul_pos (by linarith : 0 < (v - c - 3 / 4) - Real.sqrt 6 / 4) hsum
            linarith
        · rw [rPPM_gt_one h3, rPNM1_ge h2, rPNM2_ge h2, max_eq_left (by linarith)]
          exact ⟨fun _ ↦ by linarith, fun _ ↦ by norm_num⟩

/-- Under exclusive MDC access with `γ < 1`, seller net profit is strictly below NDC net
profit. -/
theorem exclusive_mdc_pi_lt_piNDC {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hγ1 : γ < 1) :
    (1 - γ) * rPNM2 v c < piNDC v γ := by
  rw [piNDC_def]; exact mul_lt_mul_of_pos_left (rPNM2_lt_rNDC hv hc) (sub_pos.mpr hγ1)

/-- Under exclusive MDC access, social welfare is strictly below NDC social welfare. -/
theorem swPNM_lt_swNDC {v c : ℝ} (hv : 0 < v) (hc : 0 < c) : swPNM v c < swNDC v := by
  rw [swPNM_def]
  rcases lt_or_ge (v - c) (3 / 4) with h1 | h1
  · rw [csPNM_lt h1, rPNM1_lt h1, rPNM2_lt h1, add_zero, add_zero]
    rcases lt_or_ge v 1 with hv1 | hv1
    · rw [swNDC_lt_one hv1]; positivity
    · rw [swNDC_ge_one hv1]; linarith
  · rcases lt_or_ge (v - c) (3 / 2) with h2 | h2
    · rw [csPNM_Ico h1 h2, rPNM1_ge h1, rPNM2_ge h1,
        max_eq_right (by linarith : 0 ≤ 3 / 2 - (v - c))]
      have hid : (v - c - 1 / 2) ^ 2 / 2 + (3 / 4 - (3 / 2 - (v - c))) ^ 2 + 1 / 8 =
          3 / 2 * (v - c) ^ 2 - 2 * (v - c) + 13 / 16 := by ring
      rw [hid]
      rcases lt_or_ge v 1 with hv1 | hv1
      · rw [swNDC_lt_one hv1]
        have hu1 := mul_self_lt_mul_self (by linarith : 0 ≤ v - c) (by linarith : v - c < v)
        nlinarith [mul_nonneg (by linarith : 0 ≤ (v - c) - 3 / 4)
          (by linarith : 0 ≤ 1 - (v - c))]
      · rcases lt_or_ge v (3 / 2) with hv3 | hv3
        · rw [swNDC_ge_one hv1]
          have hsq : (v - c - 1) ^ 2 < 1 / 4 := by nlinarith
          linarith [show (v - c - 1 / 4) - (3 / 2 * (v - c) ^ 2 - 2 * (v - c) + 13 / 16) =
            7 / 16 - 3 / 2 * (v - c - 1) ^ 2 by ring]
        · rw [swNDC_ge_one (by linarith)]
          nlinarith [mul_nonneg (by linarith : 0 ≤ 3 / 2 - (v - c))
            (by linarith : 0 ≤ 3 / 2 * (v - c) + 1 / 4)]
    · rw [csPNM_ge h2, rPNM1_ge h1, rPNM2_ge h1, max_eq_left (by linarith),
        swNDC_ge_one (by linarith)]
      linarith

/-- Conditional on `0 < c` and `(3 + Real.sqrt 6) / 4 < v - c`, consumer surplus under exclusive
MDC access strictly exceeds NDC consumer surplus across the exact three valuation-cost regions. -/
theorem csNDC_lt_csPNM_iff_of_exclusive {v c : ℝ} (hc : 0 < c)
    (hgt : (3 + Real.sqrt 6) / 4 < v - c) :
    csNDC v < csPNM v c ↔
      (1 < v ∧ v < 3 / 2) ∨
        (3 / 2 ≤ v ∧ v ≤ 7 / 4 ∧ c < v - 1 / 2 - Real.sqrt (2 * v - 5 / 2)) ∨
        (7 / 4 < v ∧ c < 1 / 4) := by
  have hsr2 : 2 < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h54 : 5 / 4 < v - c := by linarith
  have hv1 : 1 < v := by linarith
  rcases lt_or_ge v (3 / 2) with hv3 | hv3
  · rw [csNDC_Ico hv1.le hv3, csPNM_Ico (by linarith) (by linarith)]
    have hsq := mul_self_lt_mul_self (by norm_num) (by linarith : (3 / 4 : ℝ) < v - c - 1 / 2)
    exact iff_of_true (by linarith) (Or.inl ⟨hv1, hv3⟩)
  · rw [csNDC_ge hv3]
    rcases le_or_gt v (7 / 4) with hv7 | hv7
    · have hdisc : 0 < 2 * v - 5 / 2 := by linarith
      have hsr_le : Real.sqrt (2 * v - 5 / 2) ≤ v - 3 / 4 :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by linarith [sq_nonneg (v - 7 / 4)]⟩
      rcases lt_or_ge (v - c) (3 / 2) with hmid | hhi
      · rw [csPNM_Ico (by linarith) hmid]
        have hrhs : ((1 < v ∧ v < 3 / 2) ∨
            (3 / 2 ≤ v ∧ v ≤ 7 / 4 ∧ c < v - 1 / 2 - Real.sqrt (2 * v - 5 / 2)) ∨
            (7 / 4 < v ∧ c < 1 / 4)) ↔
            c < v - 1 / 2 - Real.sqrt (2 * v - 5 / 2) :=
          ⟨by
            rintro (⟨_, h⟩ | h | ⟨h, _⟩)
            · linarith
            · exact h.2.2
            · linarith,
            fun h ↦ Or.inr (Or.inl ⟨hv3, hv7, h⟩)⟩
        rw [hrhs]
        have hpos_vc : 0 < v - c - 1 / 2 := by linarith
        have hpos_sr : 0 < Real.sqrt (2 * v - 5 / 2) := Real.sqrt_pos.mpr hdisc
        have hsq_sr : Real.sqrt (2 * v - 5 / 2) ^ 2 = 2 * v - 5 / 2 := Real.sq_sqrt hdisc.le
        constructor <;> intro h
        · have hsq : Real.sqrt (2 * v - 5 / 2) ^ 2 < (v - c - 1 / 2) ^ 2 := by linarith
          linarith [(sq_lt_sq₀ hpos_sr.le hpos_vc.le).mp hsq]
        · have hsq : Real.sqrt (2 * v - 5 / 2) ^ 2 < (v - c - 1 / 2) ^ 2 :=
            (sq_lt_sq₀ hpos_sr.le hpos_vc.le).mpr (by linarith)
          linarith
      · rw [csPNM_ge hhi]
        constructor
        · intro hlt; exact Or.inr (Or.inl ⟨hv3, hv7, by linarith⟩)
        · rintro (⟨_, h⟩ | ⟨_, _, hlt⟩ | ⟨h, _⟩)
          · linarith
          · rcases lt_or_eq_of_le (by linarith : c ≤ 1 / 4) with hc4 | rfl
            · linarith
            · have hv_eq : v = 7 / 4 := by linarith
              rw [hv_eq] at hlt
              have hsq1 : Real.sqrt (2 * (7 / 4 : ℝ) - 5 / 2) = 1 := by norm_num
              rw [hsq1] at hlt; linarith
          · linarith
    · rcases lt_or_ge (v - c) (3 / 2) with hmid | hhi
      · rw [csPNM_Ico (by linarith) hmid]
        have hsq : (v - c - 1 / 2) ^ 2 < 1 := by nlinarith [h54]
        exact ⟨fun h ↦ by linarith, by rintro (⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h⟩) <;> linarith⟩
      · rw [csPNM_ge hhi]
        exact ⟨fun h ↦ Or.inr (Or.inr ⟨hv7, by linarith⟩),
          by rintro (⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h⟩) <;> linarith⟩

/-- Under VDD (`0 < v`, `0 < c`), exclusive access yields the exact same platform profit as no
access, induces an empty unilateral opt-in set (`omegaPNV = ∅`), and never strictly outperforms
bilateral access whenever `vddProvides v c` holds. -/
theorem vdd_no_exclusive_access {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c) :
    platformProfitExclusive1 (vddRevenues v c) γ = platformProfitNoAccess (vddRevenues v c) γ ∧
      platformProfitExclusive2 (vddRevenues v c) γ = platformProfitNoAccess (vddRevenues v c) γ ∧
      (vddProvides v c → ¬ (2 * (vddRevenues v c).rB <
        (vddRevenues v c).rI + (vddRevenues v c).rU)) ∧
      (∀ p₁ p₂ : ℝ,
        {x ∈ Set.Icc (0 : ℝ) 1 | vddUnilateralOptOutUtil v p₁ p₂ x ≤ vddPNOptInUtil v c p₂ x} =
          omegaPNV ∧ omegaPNV = ∅) := by
  have hpn := lemma_vdd_pn_subgame hv hc
  refine ⟨?_, ?_, ?_, fun p₁ p₂ ↦ ⟨(hpn.2.1 p₁ p₂).1, omegaPNV_def⟩⟩
  · rw [platformProfitExclusive1_def, platformProfitNoAccess_def, vddRevenues_rI, vddRevenues_rU,
      vddRevenues_rN, rPNV1_def, rPNV2_def]; ring
  · rw [platformProfitExclusive2_def, platformProfitNoAccess_def, vddRevenues_rI, vddRevenues_rU,
      vddRevenues_rN, rPNV1_def, rPNV2_def]; ring
  · intro hprov
    have hg : 0 ≤ gVDD v c := ((vddProvides_iff v c).1 hprov).2
    rw [gVDD_def] at hg; rw [vddRevenues_rB, vddRevenues_rI, vddRevenues_rU, rPNV1_def, rPNV2_def]
    linarith

/-- Optimal platform access structure across general four-state revenues, MDC, and VDD. -/
theorem prop_optimal_access_structure {v c γ : ℝ} (hv : 0 < v) (hc : 0 < c) (hγ1 : γ < 1) :
    (∀ R : FourStateRevenues,
      (∀ f2AC : ℝ, (1 - γ) * (salesRevenueEffect R + competitionThreatEffect R) < f2AC →
        IsExclusiveImplementationSchedule R γ (exclusiveImplFees R γ f2AC) ∧
          (1 - γ) * R.rI - (exclusiveImplFees R γ f2AC).f1 = (1 - γ) * R.rU ∧
          platformProfitExclusive1 R γ = R.rI + (2 * γ - 1) * R.rU) ∧
      platformProfitExclusive1 R γ - platformProfitExclusive2 R γ =
        (1 - γ) * competitionThreatEffect R ∧
      (0 ≤ salesRevenueEffect R + (1 - γ) * competitionThreatEffect R ∧
          R.rI + R.rU ≤ 2 * R.rB ↔
        max (platformProfitNoAccess R γ) (platformProfitExclusive1 R γ) ≤
          platformProfitBilateral R γ) ∧
      (2 * γ * competitionThreatEffect R ≤ R.rI - R.rU ∧ 2 * R.rB < R.rI + R.rU ↔
        platformProfitNoAccess R γ ≤ platformProfitExclusive1 R γ ∧
          platformProfitBilateral R γ < platformProfitExclusive1 R γ)) ∧
    (rPNM1 v c + rPNM2 v c < 2 * rNDC v ∧ 2 * rPPM v c < 2 * rNDC v ∧
      (2 * rPPM v c < rPNM1 v c + rPNM2 v c ↔ (3 + Real.sqrt 6) / 4 < v - c) ∧
      (1 - γ) * rPNM2 v c < piNDC v γ ∧ swPNM v c < swNDC v ∧
      ((3 + Real.sqrt 6) / 4 < v - c →
        (csNDC v < csPNM v c ↔
          (1 < v ∧ v < 3 / 2) ∨
            (3 / 2 ≤ v ∧ v ≤ 7 / 4 ∧ c < v - 1 / 2 - Real.sqrt (2 * v - 5 / 2)) ∨
            (7 / 4 < v ∧ c < 1 / 4)))) ∧
    (platformProfitExclusive1 (vddRevenues v c) γ =
        platformProfitNoAccess (vddRevenues v c) γ ∧
      platformProfitExclusive2 (vddRevenues v c) γ =
        platformProfitNoAccess (vddRevenues v c) γ ∧
      (vddProvides v c → ¬ (2 * (vddRevenues v c).rB <
        (vddRevenues v c).rI + (vddRevenues v c).rU)) ∧
      (∀ p₁ p₂ : ℝ,
        {x ∈ Set.Icc (0 : ℝ) 1 | vddUnilateralOptOutUtil v p₁ p₂ x ≤ vddPNOptInUtil v c p₂ x} =
          omegaPNV ∧ omegaPNV = ∅)) :=
  ⟨fun R ↦ ⟨fun f2AC hf2 ↦ exclusiveImplFees_isExclusive R γ f2AC hf2,
      platformProfitExclusive1_sub_platformProfitExclusive2 R γ,
      bilateral_access_optimal_iff R γ, exclusive_access_optimal_iff R γ⟩,
    ⟨rPNM1_add_rPNM2_lt_two_rNDC hv hc, two_rPPM_lt_two_rNDC hv hc,
      two_rPPM_lt_rPNM1_add_rPNM2_iff v c, exclusive_mdc_pi_lt_piNDC hv hc hγ1,
      swPNM_lt_swNDC hv hc, fun hgt ↦ csNDC_lt_csPNM_iff_of_exclusive hc hgt⟩,
    vdd_no_exclusive_access γ hv hc⟩

/-- Specialization of `prop_optimal_access_structure` to any `ContractMarket`. -/
theorem ContractMarket.prop_optimal_access_structure (m : ContractMarket) :
    (rPNM1 m.v m.c + rPNM2 m.v m.c < 2 * rNDC m.v ∧
      (1 - m.γ) * rPNM2 m.v m.c < piNDC m.v m.γ ∧ swPNM m.v m.c < swNDC m.v) ∧
    platformProfitExclusive1 (vddRevenues m.v m.c) m.γ =
      platformProfitNoAccess (vddRevenues m.v m.c) m.γ := by
  have h := Papers.arxiv_2610_22864.prop_optimal_access_structure m.hv m.hc m.hγ1
  exact ⟨⟨h.2.1.1, h.2.1.2.2.2.1, h.2.1.2.2.2.2.1⟩, h.2.2.1⟩

end EndogenousAccessStructure

section HeterogeneousPrivacyPrimitives

/-- Hotelling market with two consumer privacy-cost types `0 < cL ≤ cH`, high-cost population
share `ρ ∈ [0, 1]`, and platform commission `γ ∈ [0, 1)`. -/
@[ext]
structure HeterogeneousMarket where
  /-- Common consumer valuation `v > 0` for either seller's product. -/
  v : ℝ
  /-- Low-cost consumer privacy cost `cL > 0`. -/
  cL : ℝ
  /-- High-cost consumer privacy cost `cH ≥ cL`. -/
  cH : ℝ
  /-- Population share `ρ ∈ [0, 1]` of high-cost consumers. -/
  ρ : ℝ
  /-- Platform commission rate `γ ∈ [0, 1)` on gross product sales. -/
  γ : ℝ
  /-- Positivity of consumer valuation. -/
  hv : 0 < v
  /-- Positivity of the low privacy cost. -/
  hcL : 0 < cL
  /-- Ordering `cL ≤ cH` of the two privacy costs. -/
  hcLH : cL ≤ cH
  /-- Nonnegativity of the high-cost population share. -/
  hρ0 : 0 ≤ ρ
  /-- Upper bound `ρ ≤ 1` on the high-cost population share. -/
  hρ1 : ρ ≤ 1
  /-- Nonnegativity of the platform commission rate. -/
  hγ0 : 0 ≤ γ
  /-- Strict upper bound `γ < 1` leaving sellers a positive revenue share. -/
  hγ1 : γ < 1

theorem HeterogeneousMarket.hcH (m : HeterogeneousMarket) : 0 < m.cH :=
  lt_of_lt_of_le m.hcL m.hcLH
theorem HeterogeneousMarket.one_sub_ρ_nonneg (m : HeterogeneousMarket) : 0 ≤ 1 - m.ρ :=
  sub_nonneg.mpr m.hρ1
theorem HeterogeneousMarket.one_sub_γ_pos (m : HeterogeneousMarket) : 0 < 1 - m.γ :=
  sub_pos.mpr m.hγ1

/-- Concrete non-degenerate `HeterogeneousMarket` instance (`v = 2`, `cL = 1/4`, `cH = 1/2`,
`ρ = 1/2`, `γ = 15/100`). -/
noncomputable def exampleHeteroMarket : HeterogeneousMarket :=
  ⟨2, 1 / 4, 1 / 2, 1 / 2, 15 / 100,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp] theorem exampleHeteroMarket_v : exampleHeteroMarket.v = 2 := by rfl
@[simp] theorem exampleHeteroMarket_cL : exampleHeteroMarket.cL = 1 / 4 := by rfl
@[simp] theorem exampleHeteroMarket_cH : exampleHeteroMarket.cH = 1 / 2 := by rfl
@[simp] theorem exampleHeteroMarket_ρ : exampleHeteroMarket.ρ = 1 / 2 := by rfl
@[simp] theorem exampleHeteroMarket_γ : exampleHeteroMarket.γ = 15 / 100 := by rfl

/-- Uninformed seller 2's aggregate gross revenue across privacy types in unilateral MDC `PN`. -/
noncomputable def pnmRev2Hetero (m : HeterogeneousMarket) (bH bL p : ℝ) : ℝ :=
  m.ρ * pnmRev2 m.v bH p + (1 - m.ρ) * pnmRev2 m.v bL p
theorem pnmRev2Hetero_def (m : HeterogeneousMarket) (bH bL p : ℝ) :
    pnmRev2Hetero m bH bL p = m.ρ * pnmRev2 m.v bH p + (1 - m.ρ) * pnmRev2 m.v bL p := by rfl

/-- Pure-strategy rational-expectations continuation equilibrium predicate in unilateral MDC
`PN`. -/
def IsHeteroMDCPNContinuationEq (m : HeterogeneousMarket) (bH bL p₂ : ℝ) : Prop :=
  bH = xHatPNM m.v m.cH p₂ ∧ bL = xHatPNM m.v m.cL p₂ ∧ 0 ≤ p₂ ∧
    ∀ p : ℝ, 0 ≤ p → pnmRev2Hetero m bH bL p ≤ pnmRev2Hetero m bH bL p₂
theorem isHeteroMDCPNContinuationEq_iff (m : HeterogeneousMarket) (bH bL p₂ : ℝ) :
    IsHeteroMDCPNContinuationEq m bH bL p₂ ↔
      bH = xHatPNM m.v m.cH p₂ ∧ bL = xHatPNM m.v m.cL p₂ ∧ 0 ≤ p₂ ∧
        ∀ p : ℝ, 0 ≤ p → pnmRev2Hetero m bH bL p ≤ pnmRev2Hetero m bH bL p₂ := by rfl

/-- Seller 1's aggregate anonymous gross revenue in bilateral VDD `PP` holding `p` fixed. -/
noncomputable def vddHeteroAnonRev1 (m : HeterogeneousMarket) (p z p₂ : ℝ) : ℝ :=
  m.ρ * vddStage3AnonRev1 m.v (min (vddXHat m.v m.cH p) (1 / 2)) z p₂ +
    (1 - m.ρ) * vddStage3AnonRev1 m.v (min (vddXHat m.v m.cL p) (1 / 2)) z p₂
theorem vddHeteroAnonRev1_def (m : HeterogeneousMarket) (p z p₂ : ℝ) :
    vddHeteroAnonRev1 m p z p₂ =
      m.ρ * vddStage3AnonRev1 m.v (min (vddXHat m.v m.cH p) (1 / 2)) z p₂ +
        (1 - m.ρ) * vddStage3AnonRev1 m.v (min (vddXHat m.v m.cL p) (1 / 2)) z p₂ := by rfl

/-- Seller 2's aggregate anonymous gross revenue in bilateral VDD `PP` holding `p` fixed. -/
noncomputable def vddHeteroAnonRev2 (m : HeterogeneousMarket) (p p₁ z : ℝ) : ℝ :=
  m.ρ * vddStage3AnonRev2 m.v (min (vddXHat m.v m.cH p) (1 / 2)) p₁ z +
    (1 - m.ρ) * vddStage3AnonRev2 m.v (min (vddXHat m.v m.cL p) (1 / 2)) p₁ z
theorem vddHeteroAnonRev2_def (m : HeterogeneousMarket) (p p₁ z : ℝ) :
    vddHeteroAnonRev2 m p p₁ z =
      m.ρ * vddStage3AnonRev2 m.v (min (vddXHat m.v m.cH p) (1 / 2)) p₁ z +
        (1 - m.ρ) * vddStage3AnonRev2 m.v (min (vddXHat m.v m.cL p) (1 / 2)) p₁ z := by rfl
theorem vddHeteroAnonRev2_eq_rev1 (m : HeterogeneousMarket) (p p₁ z : ℝ) :
    vddHeteroAnonRev2 m p p₁ z = vddHeteroAnonRev1 m p z p₁ := by
  rw [vddHeteroAnonRev2_def, vddHeteroAnonRev1_def, vddStage3AnonRev2_eq_rev1,
    vddStage3AnonRev2_eq_rev1]

/-- Symmetric pure-strategy rational-expectations continuation equilibrium predicate in bilateral
VDD `PP` under heterogeneous privacy costs. -/
def IsHeteroVDDPPContinuationEq (m : HeterogeneousMarket) (p : ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
    (fun i q ↦ if i = 0 then vddHeteroAnonRev1 m p (q 0) (q 1)
      else vddHeteroAnonRev2 m p (q 0) (q 1)) ![p, p]
theorem isHeteroVDDPPContinuationEq_def (m : HeterogeneousMarket) (p : ℝ) :
    IsHeteroVDDPPContinuationEq m p =
      GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
        (fun i q ↦ if i = 0 then vddHeteroAnonRev1 m p (q 0) (q 1)
          else vddHeteroAnonRev2 m p (q 0) (q 1)) ![p, p] := by rfl
theorem isHeteroVDDPPContinuationEq_iff (m : HeterogeneousMarket) (p : ℝ) :
    IsHeteroVDDPPContinuationEq m p ↔
      0 ≤ p ∧ ∀ z : ℝ, 0 ≤ z → vddHeteroAnonRev1 m p z p ≤ vddHeteroAnonRev1 m p p p := by
  rw [isHeteroVDDPPContinuationEq_def, GameTheory.isNashEquilibriumOn_iff, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Set.mem_Ici, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ↓reduceIte, Fin.one_eq_zero_iff,
    Function.update_self, vddHeteroAnonRev2_eq_rev1]
  exact ⟨fun ⟨⟨hp0, _⟩, h1, _⟩ ↦ ⟨hp0, fun z hz ↦ by simpa using h1 z hz⟩,
    fun ⟨hp0, hbr⟩ ↦ ⟨⟨hp0, hp0⟩, fun z hz ↦ by simpa using hbr z hz,
      fun z hz ↦ by simpa using hbr z hz⟩⟩

/-- Aggregate bilateral gross revenue `R_B^{MDC-h}` under MDC. -/
noncomputable def rPPMHetero (m : HeterogeneousMarket) : ℝ :=
  m.ρ * rPPM m.v m.cH + (1 - m.ρ) * rPPM m.v m.cL
theorem rPPMHetero_def (m : HeterogeneousMarket) :
    rPPMHetero m = m.ρ * rPPM m.v m.cH + (1 - m.ρ) * rPPM m.v m.cL := by rfl
/-- Aggregate sales-revenue effect `G^{MDC-h} = R_B^{MDC-h} - r^{NDC}` under MDC. -/
noncomputable def gMDCHetero (m : HeterogeneousMarket) : ℝ := rPPMHetero m - rNDC m.v
theorem gMDCHetero_def (m : HeterogeneousMarket) :
    gMDCHetero m = rPPMHetero m - rNDC m.v := by rfl
/-- Aggregate competition-threat effect `T^{MDC-h} = r^{NDC} - R_U^{MDC-h}` under MDC. -/
noncomputable def tMDCHetero (m : HeterogeneousMarket) (bH bL p₂ : ℝ) : ℝ :=
  rNDC m.v - pnmRev2Hetero m bH bL p₂
theorem tMDCHetero_def (m : HeterogeneousMarket) (bH bL p₂ : ℝ) :
    tMDCHetero m bH bL p₂ = rNDC m.v - pnmRev2Hetero m bH bL p₂ := by rfl
/-- Platform data-service provision predicate under heterogeneous MDC. -/
def mdcHeteroProvides (m : HeterogeneousMarket) (bH bL p₂ : ℝ) : Prop :=
  0 ≤ gMDCHetero m + (1 - m.γ) * tMDCHetero m bH bL p₂
theorem mdcHeteroProvides_iff (m : HeterogeneousMarket) (bH bL p₂ : ℝ) :
    mdcHeteroProvides m bH bL p₂ ↔
      0 ≤ gMDCHetero m + (1 - m.γ) * tMDCHetero m bH bL p₂ := by rfl
/-- Endogenous aggregate market coverage `D^{MDC-h}` under heterogeneous MDC. -/
noncomputable def coverageMDCHetero (m : HeterogeneousMarket) (bH bL p₂ : ℝ) : ℝ :=
  by classical exact if mdcHeteroProvides m bH bL p₂ then
    m.ρ * coveragePPM m.v m.cH + (1 - m.ρ) * coveragePPM m.v m.cL else coverageNDC m.v
theorem coverageMDCHetero_of_provides {m : HeterogeneousMarket} {bH bL p₂ : ℝ}
    (h : mdcHeteroProvides m bH bL p₂) : coverageMDCHetero m bH bL p₂ =
      m.ρ * coveragePPM m.v m.cH + (1 - m.ρ) * coveragePPM m.v m.cL := by
  classical simp only [coverageMDCHetero, h, ↓reduceIte]
theorem coverageMDCHetero_of_not_provides {m : HeterogeneousMarket} {bH bL p₂ : ℝ}
    (h : ¬ mdcHeteroProvides m bH bL p₂) : coverageMDCHetero m bH bL p₂ = coverageNDC m.v := by
  classical simp only [coverageMDCHetero, h, ↓reduceIte]
/-- Consumer surplus per unit mass of privacy-cost type `c` under bilateral MDC provision. -/
noncomputable def csMDCHeteroType (m : HeterogeneousMarket) (c : ℝ) : ℝ := csPPM m.v c
theorem csMDCHeteroType_def (m : HeterogeneousMarket) (c : ℝ) :
    csMDCHeteroType m c = csPPM m.v c := by rfl
/-- Endogenous aggregate consumer surplus `CS^{MDC-h}` under heterogeneous MDC. -/
noncomputable def csMDCHetero (m : HeterogeneousMarket) (bH bL p₂ : ℝ) : ℝ :=
  by classical exact if mdcHeteroProvides m bH bL p₂ then
    m.ρ * csMDCHeteroType m m.cH + (1 - m.ρ) * csMDCHeteroType m m.cL else csNDC m.v
theorem csMDCHetero_of_provides {m : HeterogeneousMarket} {bH bL p₂ : ℝ}
    (h : mdcHeteroProvides m bH bL p₂) : csMDCHetero m bH bL p₂ =
      m.ρ * csMDCHeteroType m m.cH + (1 - m.ρ) * csMDCHeteroType m m.cL := by
  classical simp only [csMDCHetero, h, ↓reduceIte]
theorem csMDCHetero_of_not_provides {m : HeterogeneousMarket} {bH bL p₂ : ℝ}
    (h : ¬ mdcHeteroProvides m bH bL p₂) : csMDCHetero m bH bL p₂ = csNDC m.v := by
  classical simp only [csMDCHetero, h, ↓reduceIte]
/-- Endogenous aggregate social welfare `SW^{MDC-h}` under heterogeneous MDC. -/
noncomputable def swMDCHetero (m : HeterogeneousMarket) (bH bL p₂ : ℝ) : ℝ :=
  by classical exact if mdcHeteroProvides m bH bL p₂ then
    m.ρ * swPPM m.v m.cH + (1 - m.ρ) * swPPM m.v m.cL else swNDC m.v
theorem swMDCHetero_of_provides {m : HeterogeneousMarket} {bH bL p₂ : ℝ}
    (h : mdcHeteroProvides m bH bL p₂) :
    swMDCHetero m bH bL p₂ = m.ρ * swPPM m.v m.cH + (1 - m.ρ) * swPPM m.v m.cL := by
  classical simp only [swMDCHetero, h, ↓reduceIte]
theorem swMDCHetero_of_not_provides {m : HeterogeneousMarket} {bH bL p₂ : ℝ}
    (h : ¬ mdcHeteroProvides m bH bL p₂) : swMDCHetero m bH bL p₂ = swNDC m.v := by
  classical simp only [swMDCHetero, h, ↓reduceIte]
/-- Endogenous per-seller net profit `π_i^{MDC-h}` under heterogeneous MDC. -/
noncomputable def piMDCHetero (m : HeterogeneousMarket) (bH bL p₂ : ℝ) : ℝ :=
  by classical exact if mdcHeteroProvides m bH bL p₂ then
    (1 - m.γ) * pnmRev2Hetero m bH bL p₂ else piNDC m.v m.γ
theorem piMDCHetero_of_provides {m : HeterogeneousMarket} {bH bL p₂ : ℝ}
    (h : mdcHeteroProvides m bH bL p₂) :
    piMDCHetero m bH bL p₂ = (1 - m.γ) * pnmRev2Hetero m bH bL p₂ := by
  classical simp only [piMDCHetero, h, ↓reduceIte]
theorem piMDCHetero_of_not_provides {m : HeterogeneousMarket} {bH bL p₂ : ℝ}
    (h : ¬ mdcHeteroProvides m bH bL p₂) : piMDCHetero m bH bL p₂ = piNDC m.v m.γ := by
  classical simp only [piMDCHetero, h, ↓reduceIte]
/-- Endogenous total platform profit `Π_p^{MDC-h}` under heterogeneous MDC. -/
noncomputable def platformProfitMDCHetero (m : HeterogeneousMarket) (bH bL p₂ : ℝ) : ℝ :=
  by classical exact if mdcHeteroProvides m bH bL p₂ then
    2 * m.γ * rPPMHetero m + 2 * (1 - m.γ) * (rPPMHetero m - pnmRev2Hetero m bH bL p₂)
    else platformProfitNDC m.v m.γ
theorem platformProfitMDCHetero_of_provides {m : HeterogeneousMarket} {bH bL p₂ : ℝ}
    (h : mdcHeteroProvides m bH bL p₂) : platformProfitMDCHetero m bH bL p₂ =
      2 * m.γ * rPPMHetero m + 2 * (1 - m.γ) * (rPPMHetero m - pnmRev2Hetero m bH bL p₂) := by
  classical simp only [platformProfitMDCHetero, h, ↓reduceIte]
theorem platformProfitMDCHetero_of_not_provides {m : HeterogeneousMarket} {bH bL p₂ : ℝ}
    (h : ¬ mdcHeteroProvides m bH bL p₂) :
    platformProfitMDCHetero m bH bL p₂ = platformProfitNDC m.v m.γ := by
  classical simp only [platformProfitMDCHetero, h, ↓reduceIte]
/-- Threshold share `ρ'` of high-cost consumers below which bilateral MDC increases CS. -/
noncomputable def rhoPrimeHetero (m : HeterogeneousMarket) : ℝ :=
  if csNDC m.v ≤ csPPM m.v m.cH then 1 else if csPPM m.v m.cL < csNDC m.v then 0
  else (csPPM m.v m.cL - csNDC m.v) / (csPPM m.v m.cL - csPPM m.v m.cH)
theorem rhoPrimeHetero_def (m : HeterogeneousMarket) : rhoPrimeHetero m =
    if csNDC m.v ≤ csPPM m.v m.cH then 1 else if csPPM m.v m.cL < csNDC m.v then 0
    else (csPPM m.v m.cL - csNDC m.v) / (csPPM m.v m.cL - csPPM m.v m.cH) := by rfl
/-- Union opt-in disclosure set across privacy types under bilateral VDD at uniform price `p`. -/
noncomputable def omegaVDDHetero (m : HeterogeneousMarket) (p : ℝ) : Set ℝ :=
  vddAnticipatedOptInSet m.v m.cH p ∪ vddAnticipatedOptInSet m.v m.cL p
theorem omegaVDDHetero_def (m : HeterogeneousMarket) (p : ℝ) : omegaVDDHetero m p =
    vddAnticipatedOptInSet m.v m.cH p ∪ vddAnticipatedOptInSet m.v m.cL p := by rfl
/-- Per-seller bilateral VDD gross revenue per unit mass of privacy type `c` at price `p`. -/
noncomputable def rPPVHeteroType (m : HeterogeneousMarket) (c p : ℝ) : ℝ :=
  vddStage3AnonRev1 m.v (min (vddXHat m.v c p) (1 / 2)) p p +
    (1 / 2 - min (vddXHat m.v c p) (1 / 2)) ^ 2
theorem rPPVHeteroType_def (m : HeterogeneousMarket) (c p : ℝ) : rPPVHeteroType m c p =
    vddStage3AnonRev1 m.v (min (vddXHat m.v c p) (1 / 2)) p p +
      (1 / 2 - min (vddXHat m.v c p) (1 / 2)) ^ 2 := by rfl
/-- Aggregate per-seller bilateral gross revenue `R_B^{VDD-h}` under heterogeneous VDD. -/
noncomputable def rPPVHetero (m : HeterogeneousMarket) (p : ℝ) : ℝ :=
  m.ρ * rPPVHeteroType m m.cH p + (1 - m.ρ) * rPPVHeteroType m m.cL p
theorem rPPVHetero_def (m : HeterogeneousMarket) (p : ℝ) : rPPVHetero m p =
    m.ρ * rPPVHeteroType m m.cH p + (1 - m.ρ) * rPPVHeteroType m m.cL p := by rfl
/-- Aggregate sales-revenue effect `G^{VDD-h} = R_B^{VDD-h} - r^{NDC}` under heterogeneous VDD. -/
noncomputable def gVDDHetero (m : HeterogeneousMarket) (p : ℝ) : ℝ := rPPVHetero m p - rNDC m.v
theorem gVDDHetero_def (m : HeterogeneousMarket) (p : ℝ) :
    gVDDHetero m p = rPPVHetero m p - rNDC m.v := by rfl
/-- Aggregate competition-threat effect `T^{VDD-h} = r^{NDC} - R_U^{VDD-h}` under VDD. -/
noncomputable def tVDDHetero (m : HeterogeneousMarket) : ℝ :=
  rNDC m.v - (m.ρ * rPNV2 m.v + (1 - m.ρ) * rPNV2 m.v)
theorem tVDDHetero_def (m : HeterogeneousMarket) :
    tVDDHetero m = rNDC m.v - (m.ρ * rPNV2 m.v + (1 - m.ρ) * rPNV2 m.v) := by rfl
@[simp] theorem tVDDHetero_eq_zero (m : HeterogeneousMarket) : tVDDHetero m = 0 := by
  rw [tVDDHetero_def, rPNV2_def]; ring
/-- Four-state revenue profile under heterogeneous VDD at symmetric continuation price `p`. -/
noncomputable def vddHeteroRevenues (m : HeterogeneousMarket) (p : ℝ) : FourStateRevenues :=
  ⟨rNDC m.v, rPPVHetero m p, rPNV1 m.v, rPNV2 m.v⟩
@[simp] theorem vddHeteroRevenues_rN (m : HeterogeneousMarket) (p : ℝ) :
    (vddHeteroRevenues m p).rN = rNDC m.v := by rfl
@[simp] theorem vddHeteroRevenues_rB (m : HeterogeneousMarket) (p : ℝ) :
    (vddHeteroRevenues m p).rB = rPPVHetero m p := by rfl
@[simp] theorem vddHeteroRevenues_rI (m : HeterogeneousMarket) (p : ℝ) :
    (vddHeteroRevenues m p).rI = rPNV1 m.v := by rfl
@[simp] theorem vddHeteroRevenues_rU (m : HeterogeneousMarket) (p : ℝ) :
    (vddHeteroRevenues m p).rU = rPNV2 m.v := by rfl
/-- Platform data-service provision predicate under heterogeneous VDD. -/
def vddHeteroProvides (m : HeterogeneousMarket) (p : ℝ) : Prop :=
  (omegaVDDHetero m p).Nonempty ∧ 0 ≤ gVDDHetero m p
theorem vddHeteroProvides_iff (m : HeterogeneousMarket) (p : ℝ) :
    vddHeteroProvides m p ↔ (omegaVDDHetero m p).Nonempty ∧ 0 ≤ gVDDHetero m p := by rfl
/-- Bilateral VDD market coverage per unit mass of privacy type `c` at uniform price `p`. -/
noncomputable def coverageVDDHeteroType (m : HeterogeneousMarket) (c p : ℝ) : ℝ :=
  2 * vddAnonDemand m.v (min (vddXHat m.v c p) (1 / 2)) p p +
    (1 - 2 * min (vddXHat m.v c p) (1 / 2))
theorem coverageVDDHeteroType_def (m : HeterogeneousMarket) (c p : ℝ) :
    coverageVDDHeteroType m c p = 2 * vddAnonDemand m.v (min (vddXHat m.v c p) (1 / 2)) p p +
      (1 - 2 * min (vddXHat m.v c p) (1 / 2)) := by rfl
/-- Endogenous aggregate market coverage `D^{VDD-h}` under heterogeneous VDD. -/
noncomputable def coverageVDDHetero (m : HeterogeneousMarket) (p : ℝ) : ℝ :=
  by classical exact if vddHeteroProvides m p then
    m.ρ * coverageVDDHeteroType m m.cH p + (1 - m.ρ) * coverageVDDHeteroType m m.cL p
    else coverageNDC m.v
theorem coverageVDDHetero_of_provides {m : HeterogeneousMarket} {p : ℝ}
    (h : vddHeteroProvides m p) : coverageVDDHetero m p =
      m.ρ * coverageVDDHeteroType m m.cH p + (1 - m.ρ) * coverageVDDHeteroType m m.cL p := by
  classical simp only [coverageVDDHetero, h, ↓reduceIte]
theorem coverageVDDHetero_of_not_provides {m : HeterogeneousMarket} {p : ℝ}
    (h : ¬ vddHeteroProvides m p) : coverageVDDHetero m p = coverageNDC m.v := by
  classical simp only [coverageVDDHetero, h, ↓reduceIte]
/-- Bilateral VDD consumer surplus per unit mass of privacy type `c` at uniform price `p`. -/
noncomputable def csVDDHeteroType (m : HeterogeneousMarket) (c p : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, max (vddOptInUtil m.v c x) (vddOptOutUtil m.v p x)
theorem csVDDHeteroType_def (m : HeterogeneousMarket) (c p : ℝ) : csVDDHeteroType m c p =
    ∫ x in (0 : ℝ)..1, max (vddOptInUtil m.v c x) (vddOptOutUtil m.v p x) := by rfl
/-- Endogenous aggregate consumer surplus `CS^{VDD-h}` under heterogeneous VDD. -/
noncomputable def csVDDHetero (m : HeterogeneousMarket) (p : ℝ) : ℝ :=
  by classical exact if vddHeteroProvides m p then
    m.ρ * csVDDHeteroType m m.cH p + (1 - m.ρ) * csVDDHeteroType m m.cL p else csNDC m.v
theorem csVDDHetero_of_provides {m : HeterogeneousMarket} {p : ℝ} (h : vddHeteroProvides m p) :
    csVDDHetero m p =
      m.ρ * csVDDHeteroType m m.cH p + (1 - m.ρ) * csVDDHeteroType m m.cL p := by
  classical simp only [csVDDHetero, h, ↓reduceIte]
theorem csVDDHetero_of_not_provides {m : HeterogeneousMarket} {p : ℝ}
    (h : ¬ vddHeteroProvides m p) : csVDDHetero m p = csNDC m.v := by
  classical simp only [csVDDHetero, h, ↓reduceIte]
/-- Endogenous aggregate social welfare `SW^{VDD-h}` under heterogeneous VDD. -/
noncomputable def swVDDHetero (m : HeterogeneousMarket) (p : ℝ) : ℝ :=
  by classical exact
    if vddHeteroProvides m p then csVDDHetero m p + 2 * rPPVHetero m p else swNDC m.v
theorem swVDDHetero_of_provides {m : HeterogeneousMarket} {p : ℝ} (h : vddHeteroProvides m p) :
    swVDDHetero m p = csVDDHetero m p + 2 * rPPVHetero m p := by
  classical simp only [swVDDHetero, h, ↓reduceIte]
theorem swVDDHetero_of_not_provides {m : HeterogeneousMarket} {p : ℝ}
    (h : ¬ vddHeteroProvides m p) : swVDDHetero m p = swNDC m.v := by
  classical simp only [swVDDHetero, h, ↓reduceIte]
/-- Endogenous per-seller net profit `π_i^{VDD-h}` under heterogeneous VDD. -/
noncomputable def piVDDHetero (m : HeterogeneousMarket) (p : ℝ) : ℝ :=
  by classical exact
    if vddHeteroProvides m p then (1 - m.γ) * rPNV2 m.v else piNDC m.v m.γ
@[simp] theorem piVDDHetero_eq_piNDC (m : HeterogeneousMarket) (p : ℝ) :
    piVDDHetero m p = piNDC m.v m.γ := by
  classical simp only [piVDDHetero, rPNV2_def, piNDC_def, ite_self]
/-- Endogenous total platform profit `Π_p^{VDD-h}` under heterogeneous VDD. -/
noncomputable def platformProfitVDDHetero (m : HeterogeneousMarket) (p : ℝ) : ℝ :=
  by classical exact if vddHeteroProvides m p then
    2 * m.γ * rPPVHetero m p + 2 * (1 - m.γ) * gVDDHetero m p else platformProfitNDC m.v m.γ
theorem platformProfitVDDHetero_of_provides {m : HeterogeneousMarket} {p : ℝ}
    (h : vddHeteroProvides m p) : platformProfitVDDHetero m p =
      2 * m.γ * rPPVHetero m p + 2 * (1 - m.γ) * gVDDHetero m p := by
  classical simp only [platformProfitVDDHetero, h, ↓reduceIte]
theorem platformProfitVDDHetero_of_not_provides {m : HeterogeneousMarket} {p : ℝ}
    (h : ¬ vddHeteroProvides m p) :
    platformProfitVDDHetero m p = platformProfitNDC m.v m.γ := by
  classical simp only [platformProfitVDDHetero, h, ↓reduceIte]

end HeterogeneousPrivacyPrimitives

section HeterogeneousPrivacyTheorems

/-- Strict negativity `G^{MDC-h} < 0` under heterogeneous privacy costs. -/
theorem gMDCHetero_neg (m : HeterogeneousMarket) : gMDCHetero m < 0 := by
  have hH : rPPM m.v m.cH < rNDC m.v := by
    have hg := gMDC_neg m.hv m.hcH; rw [gMDC_def] at hg; linarith
  have hL : rPPM m.v m.cL < rNDC m.v := by
    have hg := gMDC_neg m.hv m.hcL; rw [gMDC_def] at hg; linarith
  have hpos : 0 < m.ρ * (rNDC m.v - rPPM m.v m.cH) + (1 - m.ρ) * (rNDC m.v - rPPM m.v m.cL) := by
    rcases eq_or_lt_of_le m.hρ0 with h0 | hpos_ρ
    · rw [← h0, zero_mul, zero_add, sub_zero, one_mul]; linarith
    · linarith [mul_pos hpos_ρ (sub_pos.mpr hH),
        mul_nonneg m.one_sub_ρ_nonneg (sub_pos.mpr hL).le]
  rw [gMDCHetero_def, rPPMHetero_def]; linarith

private lemma pnmRev2_lt_rNDC_of_xHatPNM {v c p : ℝ} (hv : 0 < v) (hc : 0 < c) (hp : 0 ≤ p) :
    pnmRev2 v (xHatPNM v c p) p < rNDC v := by
  rcases lt_or_ge v 1 with hv1 | hv1
  · rw [rNDC_lt_one hv1, pnmRev2_def, pnmDemand2_def, xHatPNM_def]
    rcases le_or_gt 1 (max 0 (1 - (v - c - p))) with hm | hm
    · rw [min_eq_left hm]
      have hmax1 : 1 - max 1 (max ((1 + p) / 2) (1 - v + p)) ≤ 0 := by
        linarith [le_max_left (1 : ℝ) (max ((1 + p) / 2) (1 - v + p))]
      rw [max_eq_left hmax1, mul_zero]
      positivity
    · rw [min_eq_right hm.le]
      have hxb : 1 - (v - c - p) ≤ max (max 0 (1 - (v - c - p)))
          (max ((1 + p) / 2) (1 - v + p)) := (le_max_right _ _).trans (le_max_left _ _)
      rcases le_or_gt (v - c - p) 0 with hvp | hvp
      · rw [max_eq_left (by linarith), mul_zero]; positivity
      · have hd_le : max 0 (1 - max (max 0 (1 - (v - c - p)))
            (max ((1 + p) / 2) (1 - v + p))) ≤ v - c - p := max_le hvp.le (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hd_le hp
        have hsq : 0 ≤ (p - (v - c) / 2) ^ 2 := sq_nonneg _
        have hvc_lt : (v - c) ^ 2 < v ^ 2 := by
          rcases le_or_gt (v - c) 0 with h0 | h0
          · nlinarith
          · exact (sq_lt_sq₀ h0.le hv.le).mpr (by linarith)
        nlinarith
  · have h8 := pnmRev2_le_one_eighth v (xHatPNM v c p) hp
    rcases lt_or_ge v (3 / 2) with hv3 | hv3
    · rw [rNDC_Ico hv1 hv3]; linarith
    · rw [rNDC_ge hv3]; linarith

/-- Strict positivity `0 < T^{MDC-h}` at any `IsHeteroMDCPNContinuationEq`. -/
theorem tMDCHetero_pos (m : HeterogeneousMarket) {bH bL p₂ : ℝ}
    (heq : IsHeteroMDCPNContinuationEq m bH bL p₂) : 0 < tMDCHetero m bH bL p₂ := by
  rcases (isHeteroMDCPNContinuationEq_iff m bH bL p₂).1 heq with ⟨hbH, hbL, hp₂, _⟩
  have hH : pnmRev2 m.v bH p₂ < rNDC m.v := hbH ▸ pnmRev2_lt_rNDC_of_xHatPNM m.hv m.hcH hp₂
  have hL : pnmRev2 m.v bL p₂ < rNDC m.v := hbL ▸ pnmRev2_lt_rNDC_of_xHatPNM m.hv m.hcL hp₂
  have hpos : 0 < m.ρ * (rNDC m.v - pnmRev2 m.v bH p₂) +
      (1 - m.ρ) * (rNDC m.v - pnmRev2 m.v bL p₂) := by
    rcases eq_or_lt_of_le m.hρ0 with h0 | hpos_ρ
    · rw [← h0, zero_mul, zero_add, sub_zero, one_mul]; linarith
    · linarith [mul_pos hpos_ρ (sub_pos.mpr hH),
        mul_nonneg m.one_sub_ρ_nonneg (sub_pos.mpr hL).le]
  rw [tMDCHetero_def, pnmRev2Hetero_def]; linarith

private lemma coveragePPM_le_coverageNDC_local {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    coveragePPM v c ≤ coverageNDC v := by
  rw [coveragePPM_def, coverageNDC_def]; simp only [max_def, min_def]; split_ifs <;> linarith

/-- Aggregate market coverage under heterogeneous MDC never exceeds NDC coverage. -/
theorem coverageMDCHetero_le_coverageNDC (m : HeterogeneousMarket) (bH bL p₂ : ℝ) :
    coverageMDCHetero m bH bL p₂ ≤ coverageNDC m.v := by
  by_cases h : mdcHeteroProvides m bH bL p₂
  · rw [coverageMDCHetero_of_provides h]
    have hH := coveragePPM_le_coverageNDC_local m.hv m.hcH
    have hL := coveragePPM_le_coverageNDC_local m.hv m.hcL
    nlinarith [mul_le_mul_of_nonneg_left hH m.hρ0,
      mul_le_mul_of_nonneg_left hL m.one_sub_ρ_nonneg]
  · rw [coverageMDCHetero_of_not_provides h]

private lemma swPPM_lt_swNDC_local {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    swPPM v c < swNDC v := by
  rcases le_or_gt (v - c) (1 / 2) with h1 | h1
  · rw [swPPM_le_half h1]
    rcases lt_or_ge v 1 with hv1 | hv1
    · rw [swNDC_lt_one hv1]; positivity
    · rw [swNDC_ge_one hv1]; linarith
  · rcases le_or_gt (v - c) 1 with h2 | h2
    · rw [swPPM_Ioc h1 h2]
      rcases lt_or_ge v 1 with hv1 | hv1
      · rw [swNDC_lt_one hv1]
        nlinarith [mul_self_lt_mul_self (by linarith : 0 ≤ 2 * v - 2 * c - 1)
          (by linarith : 2 * v - 2 * c - 1 < v)]
      · rw [swNDC_ge_one hv1]; nlinarith [show 0 < 2 * v - 2 * c - 1 by linarith,
          show 2 * v - 2 * c - 1 ≤ 1 by linarith]
    · rw [swPPM_gt_one h2, swNDC_ge_one (by linarith)]; linarith

/-- Conditional on heterogeneous MDC provision, aggregate social welfare is strictly below NDC. -/
theorem swMDCHetero_lt_swNDC (m : HeterogeneousMarket) {bH bL p₂ : ℝ}
    (hprov : mdcHeteroProvides m bH bL p₂) : swMDCHetero m bH bL p₂ < swNDC m.v := by
  rw [swMDCHetero_of_provides hprov]
  have hH := swPPM_lt_swNDC_local m.hv m.hcH
  have hL := swPPM_lt_swNDC_local m.hv m.hcL
  rcases eq_or_lt_of_le m.hρ0 with h0 | hpos_ρ
  · rw [← h0, zero_mul, zero_add, sub_zero, one_mul]; exact hL
  · nlinarith [mul_lt_mul_of_pos_left hH hpos_ρ,
      mul_le_mul_of_nonneg_left hL.le m.one_sub_ρ_nonneg]

private lemma csPPM_antitone_c {v c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) : csPPM v c₂ ≤ csPPM v c₁ := by
  rcases le_or_gt (v - c₂) (1 / 2) with h2 | h2
  · rw [csPPM_le_half h2, csPPM_def]; split_ifs <;> first | positivity | linarith
  · rcases le_or_gt (v - c₂) 1 with h2' | h2'
    · rw [csPPM_Ioc h2 h2']
      rcases le_or_gt (v - c₁) 1 with h1' | h1'
      · rw [csPPM_Ioc (by linarith) h1']
        nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 2 * v - 2 * c₂ - 1)
          (by linarith : 2 * v - 2 * c₂ - 1 ≤ 2 * v - 2 * c₁ - 1)]
      · rw [csPPM_gt_one h1']; have hsq : (2 * v - 2 * c₂ - 1) ^ 2 ≤ 1 := by nlinarith
        linarith
    · rw [csPPM_gt_one h2', csPPM_gt_one (by linarith)]; linarith

/-- Conditional on heterogeneous MDC provision, aggregate consumer surplus weakly exceeds NDC if
and only if low-cost consumer surplus weakly exceeds NDC and `m.ρ ≤ rhoPrimeHetero m`. -/
theorem csNDC_le_csMDCHetero_iff (m : HeterogeneousMarket) {bH bL p₂ : ℝ}
    (hprov : mdcHeteroProvides m bH bL p₂) :
    csNDC m.v ≤ csMDCHetero m bH bL p₂ ↔
      csNDC m.v ≤ csMDCHeteroType m m.cL ∧ m.ρ ≤ rhoPrimeHetero m := by
  rw [csMDCHetero_of_provides hprov, csMDCHeteroType_def, csMDCHeteroType_def, rhoPrimeHetero_def]
  have hHL : csPPM m.v m.cH ≤ csPPM m.v m.cL := csPPM_antitone_c m.hcLH
  by_cases hH : csNDC m.v ≤ csPPM m.v m.cH
  · simp only [hH, ↓reduceIte]
    have hL := hH.trans hHL
    exact ⟨fun _ ↦ ⟨hL, m.hρ1⟩, fun _ ↦ by
      nlinarith [mul_le_mul_of_nonneg_left hH m.hρ0,
        mul_le_mul_of_nonneg_left hL m.one_sub_ρ_nonneg]⟩
  · simp only [hH, ↓reduceIte]
    have hH_lt : csPPM m.v m.cH < csNDC m.v := lt_of_not_ge hH
    by_cases hL : csPPM m.v m.cL < csNDC m.v
    · simp only [hL, ↓reduceIte]
      have hlt : m.ρ * csPPM m.v m.cH + (1 - m.ρ) * csPPM m.v m.cL < csNDC m.v := by
        nlinarith [mul_le_mul_of_nonneg_left hH_lt.le m.hρ0,
          mul_le_mul_of_nonneg_left hL.le m.one_sub_ρ_nonneg]
      exact ⟨fun h ↦ False.elim (not_le_of_gt hlt h), fun h ↦ False.elim (not_le_of_gt hL h.1)⟩
    · simp only [hL, ↓reduceIte]
      have hL_ge : csNDC m.v ≤ csPPM m.v m.cL := not_lt.mp hL
      have hden : 0 < csPPM m.v m.cL - csPPM m.v m.cH := by linarith
      have hid : csPPM m.v m.cL - (m.ρ * csPPM m.v m.cH + (1 - m.ρ) * csPPM m.v m.cL) =
          m.ρ * (csPPM m.v m.cL - csPPM m.v m.cH) := by ring
      exact ⟨fun h ↦ ⟨hL_ge, (le_div_iff₀ hden).2 (by linarith)⟩,
        fun ⟨_, hρ⟩ ↦ by have hmul := (le_div_iff₀ hden).1 hρ; linarith⟩

/-- Under unilateral VDD access, neither privacy-cost type discloses for any anticipated uniform
prices `(p₁, p₂)` and any consumer location `x ∈ [0, 1]`. -/
theorem vdd_hetero_unilateral_nondisclosure (m : HeterogeneousMarket) (p₁ p₂ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    vddPNOptInUtil m.v m.cH p₂ x < vddUnilateralOptOutUtil m.v p₁ p₂ x ∧
      vddPNOptInUtil m.v m.cL p₂ x < vddUnilateralOptOutUtil m.v p₁ p₂ x :=
  ⟨((lemma_vdd_pn_subgame m.hv m.hcH).1 p₁ p₂ x hx).2.1,
    ((lemma_vdd_pn_subgame m.hv m.hcL).1 p₁ p₂ x hx).2.1⟩

/-- Platform data value under heterogeneous VDD equals `2 * gVDDHetero m p` independently of
`m.γ`. -/
theorem platformDataValue_vddHeteroRevenues (m : HeterogeneousMarket) (p : ℝ) :
    platformDataValue (vddHeteroRevenues m p) m.γ = 2 * gVDDHetero m p := by
  rw [platformDataValue_def, salesRevenueEffect_def, competitionThreatEffect_def,
    vddHeteroRevenues_rB, vddHeteroRevenues_rN, vddHeteroRevenues_rU, rPNV2_def, sub_self,
    mul_zero, add_zero, ← gVDDHetero_def]

private lemma exists_vddStage3AnonRev1_lt_add {v d p : ℝ} (hv : 0 < v) (hp0 : 0 ≤ p)
    (hp_lt : p < pNDC v) (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      vddStage3AnonRev1 v d p p < vddStage3AnonRev1 v d (p + ε) p := by
  have hvp_pos : 0 < v - p := by
    rcases lt_or_ge v 1 with hv1 | hv1
    · rw [pNDC_lt_one hv1] at hp_lt; linarith
    · rcases lt_or_ge v (3 / 2) with hv3 | hv3
      · rw [pNDC_Ico hv1 hv3] at hp_lt; linarith
      · rw [pNDC_ge hv3] at hp_lt; linarith
  have hp_lt1 : p < 1 := lt_of_lt_of_le hp_lt (pNDC_le_one v)
  have hd_ndc_self : ndcDemand1 v p p = min (v - p) (1 / 2) := by
    rw [ndcDemand1_def, show (1 + p - p) / 2 = (1 / 2 : ℝ) by ring,
      min_eq_right (le_trans (min_le_right _ _) (by norm_num)),
      max_eq_right (le_min hvp_pos.le (by norm_num))]
  rcases lt_or_ge d (min (v - p) (1 / 2)) with hd_lt | hd_ge
  · have hd_vp := lt_of_lt_of_le hd_lt (min_le_left _ _)
    have hd_half := lt_of_lt_of_le hd_lt (min_le_right _ _)
    have hd_anon_self : vddAnonDemand v d p p = d := by
      rw [vddAnonDemand_def, hd_ndc_self, min_eq_right hd_lt.le,
        max_eq_left (by linarith [min_le_right (v - p) (1 / 2)]), add_zero]
    refine ⟨min (v - p - d) (1 - 2 * d), lt_min (by linarith) (by linarith), fun ε hε0 hε ↦ ?_⟩
    have hε1 := lt_of_lt_of_le hε (min_le_left _ _)
    have hε2 := lt_of_lt_of_le hε (min_le_right _ _)
    have hndc_dev : ndcDemand1 v (p + ε) p = min (v - (p + ε)) ((1 - ε) / 2) := by
      rw [ndcDemand1_def, show (1 + p - (p + ε)) / 2 = (1 - ε) / 2 by ring,
        min_eq_right ((min_le_right _ _).trans (by linarith)),
        max_eq_right (le_min (by linarith) (by linarith))]
    have hd_le_dev : d ≤ ndcDemand1 v (p + ε) p := by
      rw [hndc_dev]; exact le_min (by linarith) (by linarith)
    have hdev_le_half : ndcDemand1 v (p + ε) p ≤ 1 - d := by
      rw [hndc_dev]; exact (min_le_right _ _).trans (by linarith)
    rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def, hd_anon_self, vddAnonDemand_def,
      min_eq_right hd_le_dev, max_eq_left (by linarith), add_zero]
    nlinarith [mul_pos hε0 hd0]
  · have hAnon_eq : ∀ z, p ≤ z → vddAnonDemand v d z p = ndcDemand1 v z p := fun z hz ↦ by
      have hndc_le : ndcDemand1 v z p ≤ min (v - p) (1 / 2) := by
        rw [ndcDemand1_def]; exact max_le (le_min hvp_pos.le (by norm_num))
          ((min_le_right _ _).trans (min_le_min (by linarith) (by linarith)))
      rw [vddAnonDemand_def, min_eq_left (hndc_le.trans hd_ge),
        max_eq_left (by linarith [min_le_right (v - p) (1 / 2)]), add_zero]
    rcases lt_trichotomy (v - p) (1 / 2) with hvp | hvp | hvp
    · have hv1 : v < 1 := by
        by_contra hge; push Not at hge
        rcases lt_or_ge v (3 / 2) with hv3 | hv3
        · rw [pNDC_Ico hge hv3] at hp_lt; linarith
        · rw [pNDC_ge hv3] at hp_lt; linarith
      have hp_lt_half : p < v / 2 := by rwa [pNDC_lt_one hv1] at hp_lt
      refine ⟨min (v - 2 * p) (v - p), lt_min (by linarith) hvp_pos, fun ε hε0 hε ↦ ?_⟩
      have hε1 := lt_of_lt_of_le hε (min_le_left _ _)
      have hε2 := lt_of_lt_of_le hε (min_le_right _ _)
      have hd_dev : ndcDemand1 v (p + ε) p = v - (p + ε) := by
        rw [ndcDemand1_def, show (1 + p - (p + ε)) / 2 = (1 - ε) / 2 by ring,
          min_eq_left (by linarith : v - (p + ε) ≤ (1 - ε) / 2),
          min_eq_right (by linarith : v - (p + ε) ≤ 1), max_eq_right (by linarith)]
      rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def, hAnon_eq p le_rfl,
        hAnon_eq (p + ε) (by linarith), hd_ndc_self, min_eq_left hvp.le, hd_dev]
      nlinarith [mul_pos hε0 (by linarith : 0 < v - 2 * p - ε)]
    · have hp_lt_half : p < 1 / 2 := by
        rcases lt_or_ge v 1 with hv1 | hv1
        · rw [pNDC_lt_one hv1] at hp_lt; linarith
        · rcases lt_or_ge v (3 / 2) with hv3 | hv3
          · rw [pNDC_Ico hv1 hv3] at hp_lt; linarith
          · rw [pNDC_ge hv3] at hp_lt; linarith
      refine ⟨1 / 2 - p, by linarith, fun ε hε0 hε ↦ ?_⟩
      have hd_dev : ndcDemand1 v (p + ε) p = 1 / 2 - ε := by
        rw [ndcDemand1_def, show (1 + p - (p + ε)) / 2 = (1 - ε) / 2 by ring,
          show v - (p + ε) = 1 / 2 - ε by linarith,
          min_eq_left (by linarith : 1 / 2 - ε ≤ (1 - ε) / 2),
          min_eq_right (by linarith : 1 / 2 - ε ≤ 1), max_eq_right (by linarith)]
      rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def, hAnon_eq p le_rfl,
        hAnon_eq (p + ε) (by linarith), hd_ndc_self, hvp, min_self, hd_dev]
      nlinarith [mul_pos hε0 (by linarith : 0 < 1 / 2 - p - ε)]
    · refine ⟨min (1 - p) (2 * (v - p) - 1), lt_min (by linarith) (by linarith),
        fun ε hε0 hε ↦ ?_⟩
      have hε1 := lt_of_lt_of_le hε (min_le_left _ _)
      have hε2 := lt_of_lt_of_le hε (min_le_right _ _)
      have hd_dev : ndcDemand1 v (p + ε) p = (1 - ε) / 2 := by
        rw [ndcDemand1_def, show (1 + p - (p + ε)) / 2 = (1 - ε) / 2 by ring,
          min_eq_right (by linarith : (1 - ε) / 2 ≤ v - (p + ε)),
          min_eq_right (by linarith : (1 - ε) / 2 ≤ 1), max_eq_right (by linarith)]
      rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def, hAnon_eq p le_rfl,
        hAnon_eq (p + ε) (by linarith), hd_ndc_self, min_eq_right hvp.le, hd_dev]
      nlinarith [mul_pos hε0 (by linarith : 0 < 1 - p - ε)]

/-- Every symmetric bilateral VDD continuation equilibrium price satisfies `pNDC m.v ≤ p`. -/
theorem pNDC_le_of_isHeteroVDDPPContinuationEq (m : HeterogeneousMarket) {p : ℝ}
    (hvdd : IsHeteroVDDPPContinuationEq m p) : pNDC m.v ≤ p := by
  by_contra hlt; push Not at hlt
  rcases (isHeteroVDDPPContinuationEq_iff m p).1 hvdd with ⟨hp0, hbr⟩
  have hp_lt1 : p < 1 := lt_of_lt_of_le hlt (pNDC_le_one m.v)
  have hd_pos : ∀ c : ℝ, 0 < c → 0 < min (vddXHat m.v c p) (1 / 2) := by
    intro c hc
    refine lt_min ?_ (by norm_num)
    rw [vddXHat_def]
    exact lt_of_lt_of_le (by linarith : 0 < (1 + c - p) / 2)
      ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨δH, hδH, hincH⟩ := exists_vddStage3AnonRev1_lt_add m.hv hp0 hlt (hd_pos m.cH m.hcH)
    (min_le_right _ _)
  obtain ⟨δL, hδL, hincL⟩ := exists_vddStage3AnonRev1_lt_add m.hv hp0 hlt (hd_pos m.cL m.hcL)
    (min_le_right _ _)
  let ε : ℝ := min δH δL / 2
  have hε_pos : 0 < ε := by positivity
  have hrevH := hincH ε hε_pos (by dsimp [ε]; linarith [min_le_left δH δL])
  have hrevL := hincL ε hε_pos (by dsimp [ε]; linarith [min_le_right δH δL])
  have hdev := hbr (p + ε) (by linarith)
  rw [vddHeteroAnonRev1_def, vddHeteroAnonRev1_def] at hdev
  rcases eq_or_lt_of_le m.hρ0 with h0 | hpos_ρ
  · rw [← h0, zero_mul, zero_add, sub_zero, one_mul, one_mul] at hdev; linarith
  · nlinarith [mul_lt_mul_of_pos_left hrevH hpos_ρ,
      mul_le_mul_of_nonneg_left hrevL.le m.one_sub_ρ_nonneg]

private lemma vdd_type_a_le_d (v c p : ℝ) :
    min (max 0 (1 - v + c)) (1 / 2) ≤ min (vddXHat v c p) (1 / 2) := by
  rw [vddXHat_def]; exact min_le_min_right _ (max_le_max_left 0 (le_max_left _ _))

private lemma vdd_type_d_le_ndc_of_a_lt_d {v c p : ℝ}
    (hlt : min (max 0 (1 - v + c)) (1 / 2) < min (vddXHat v c p) (1 / 2)) :
    min (vddXHat v c p) (1 / 2) ≤ ndcDemand1 v p p := by
  set d := min (vddXHat v c p) (1 / 2)
  have hmax_lt : max 0 (1 - v + c) < vddXHat v c p := by
    by_contra hge; push Not at hge
    exact not_le_of_gt hlt (min_le_min_right (1 / 2) hge)
  have hxhat_eq : vddXHat v c p = (1 + c - p) / 2 := by
    rw [vddXHat_def] at hmax_lt ⊢
    rcases le_total 0 (max (1 - v + c) ((1 + c - p) / 2)) with hm | hm
    · rw [max_eq_right hm] at hmax_lt ⊢
      rcases le_total (1 - v + c) ((1 + c - p) / 2) with h12 | h12
      · exact max_eq_right h12
      · rw [max_eq_left h12] at hmax_lt
        exact False.elim (not_le_of_gt hmax_lt (le_max_right 0 _))
    · rw [max_eq_left hm] at hmax_lt; exact False.elim (not_le_of_gt hmax_lt (le_max_left 0 _))
  have h1_lt : 1 - v + c < (1 + c - p) / 2 := by
    have : 1 - v + c ≤ max 0 (1 - v + c) := le_max_right 0 _
    linarith [hxhat_eq]
  have hd_half : d ≤ 1 / 2 := min_le_right _ _
  have hd_vp : d ≤ v - p := (min_le_left _ _).trans (hxhat_eq ▸ by linarith)
  rw [ndcDemand1_def, show (1 + p - p) / 2 = (1 / 2 : ℝ) by ring]
  exact le_trans (le_min (hd_half.trans (by norm_num)) (le_min hd_vp hd_half)) (le_max_right 0 _)

private lemma coveragePPM_le_coverageVDDHeteroType (m : HeterogeneousMarket) {c p : ℝ} :
    coveragePPM m.v c ≤ coverageVDDHeteroType m c p := by
  rw [coveragePPM_def, coverageVDDHeteroType_def]
  have hcov : max 0 (min (2 * m.v - 2 * c - 1) 1) =
      1 - 2 * min (max 0 (1 - m.v + c)) (1 / 2) := by
    simp only [max_def, min_def]; split_ifs <;> linarith
  rw [hcov]
  set d := min (vddXHat m.v c p) (1 / 2)
  rcases eq_or_lt_of_le (vdd_type_a_le_d m.v c p) with heq | hlt
  · rw [heq]
    have hvanon : 0 ≤ vddAnonDemand m.v d p p := by
      rw [vddAnonDemand_def]
      exact add_nonneg (le_min (ndcDemand1_nonneg m.v p p)
        (le_min (vddXHat_nonneg m.v c p) (by norm_num))) (le_max_left 0 _)
    linarith
  · rw [vddAnonDemand_def, min_eq_right (vdd_type_d_le_ndc_of_a_lt_d hlt)]
    linarith [le_max_left 0 (ndcDemand1 m.v p p - (1 - d)),
      le_min (le_max_left 0 (1 - m.v + c)) (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Whenever both regimes provide, heterogeneous VDD yields weakly higher market coverage than
heterogeneous MDC. -/
theorem coverageMDCHetero_le_coverageVDDHetero (m : HeterogeneousMarket) {bH bL p₂ p : ℝ}
    (hmdc : mdcHeteroProvides m bH bL p₂) (hvdd : vddHeteroProvides m p) :
    coverageMDCHetero m bH bL p₂ ≤ coverageVDDHetero m p := by
  rw [coverageMDCHetero_of_provides hmdc, coverageVDDHetero_of_provides hvdd]
  have hH := coveragePPM_le_coverageVDDHeteroType m (c := m.cH) (p := p)
  have hL := coveragePPM_le_coverageVDDHeteroType m (c := m.cL) (p := p)
  nlinarith [mul_le_mul_of_nonneg_left hH m.hρ0,
    mul_le_mul_of_nonneg_left hL m.one_sub_ρ_nonneg]

private lemma csPPM_le_csVDDHeteroType (m : HeterogeneousMarket) {c p : ℝ} (hc : 0 < c) :
    csPPM m.v c ≤ csVDDHeteroType m c p := by
  rw [csVDDHeteroType_def, ← csPPM_eq_integral hc]
  have hf : Continuous (fun x : ℝ ↦ max 0 (mdcPPEntryUtil m.v c x)) := by
    simp only [mdcPPEntryUtil_def]; fun_prop
  have hg : Continuous (fun x : ℝ ↦ max (vddOptInUtil m.v c x) (vddOptOutUtil m.v p x)) := by
    simp only [vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def, purchaseUtil2_def]
    fun_prop
  refine intervalIntegral.integral_mono_on (by norm_num) (hf.intervalIntegrable 0 1)
    (hg.intervalIntegrable 0 1) fun x _ ↦ ?_
  rw [show mdcPPEntryUtil m.v c x = vddOptInUtil m.v c x by
    rw [mdcPPEntryUtil_def, vddOptInUtil_def, max_comm 0 (m.v - max x (1 - x))]]
  exact max_le (le_trans (vddOptOutUtil_nonneg m.v p x) (le_max_right _ _)) (le_max_left _ _)

/-- Whenever both regimes provide, heterogeneous VDD yields weakly higher aggregate consumer
surplus than heterogeneous MDC. -/
theorem csMDCHetero_le_csVDDHetero (m : HeterogeneousMarket) {bH bL p₂ p : ℝ}
    (hmdc : mdcHeteroProvides m bH bL p₂) (hvdd : vddHeteroProvides m p) :
    csMDCHetero m bH bL p₂ ≤ csVDDHetero m p := by
  rw [csMDCHetero_of_provides hmdc, csVDDHetero_of_provides hvdd, csMDCHeteroType_def,
    csMDCHeteroType_def]
  nlinarith [mul_le_mul_of_nonneg_left (csPPM_le_csVDDHeteroType m m.hcH (p := p)) m.hρ0,
    mul_le_mul_of_nonneg_left (csPPM_le_csVDDHeteroType m m.hcL (p := p)) m.one_sub_ρ_nonneg]

private lemma csVDDHeteroType_eq (m : HeterogeneousMarket) {c p : ℝ} (hc : 0 < c) :
    let d := min (vddXHat m.v c p) (1 / 2)
    let q := min (ndcDemand1 m.v p p) d
    csVDDHeteroType m c p =
      2 * (m.v - p) * q - q ^ 2 + (m.v - c - 3 / 4) - d ^ 2 - 2 * (m.v - c - 1) * d := by
  intro d q
  rw [csVDDHeteroType_def]
  let f : ℝ → ℝ := fun x ↦ max (vddOptInUtil m.v c x) (vddOptOutUtil m.v p x)
  have hf_cont : Continuous f := by
    simp only [f, vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def, purchaseUtil2_def]
    fun_prop
  have hs : ∀ a b r : ℝ, (∫ x in a..r, f x) = (∫ x in a..b, f x) + ∫ x in b..r, f x :=
    fun a b r ↦ (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable a b) (hf_cont.intervalIntegrable b r)).symm
  have hsplit : (∫ x in (0 : ℝ)..1, f x) = 2 * ∫ x in (0 : ℝ)..(1 / 2), f x := by
    have h1 := hs 0 (1 / 2) 1
    have h2 : (∫ x in (1 / 2 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..(1 / 2), f x := by
      have hc_sub := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := 0) (b := 1 / 2)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, sub_zero] at hc_sub
      rw [← hc_sub]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [f, vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def, purchaseUtil2_def,
        sub_sub_cancel, max_comm (1 - x) x, max_comm (m.v - p - (1 - x))]
    linarith
  have hd0 : 0 ≤ d := le_min (vddXHat_nonneg m.v c p) (by norm_num)
  have hd_half : d ≤ 1 / 2 := min_le_right _ _
  have hq0 : 0 ≤ q := le_min (ndcDemand1_nonneg m.v p p) hd0
  have hqd : q ≤ d := min_le_right _ _
  have h_in_le_out : ∀ x : ℝ, 0 < d → x ≤ d → vddOptInUtil m.v c x ≤ vddOptOutUtil m.v p x := by
    intro x hd_pos hxd
    have hxhat_pos : 0 < vddXHat m.v c p := lt_of_lt_of_le hd_pos (min_le_left _ _)
    have hxhat_eq : vddXHat m.v c p = max (1 - m.v + c) ((1 + c - p) / 2) := by
      rw [vddXHat_def] at hxhat_pos ⊢
      exact max_eq_right (le_of_not_ge fun hle ↦ by rw [max_eq_left hle] at hxhat_pos; linarith)
    have hxd' := hxd.trans ((min_le_left _ _).trans hxhat_eq.le)
    have hxh := hxd.trans hd_half
    have hout0 := vddOptOutUtil_nonneg m.v p x
    have hout1 : m.v - p - x ≤ vddOptOutUtil m.v p x := by
      rw [vddOptOutUtil_def, purchaseUtil1_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [vddOptInUtil_def, max_eq_right (by linarith : x ≤ 1 - x)]
    rcases le_max_iff.mp hxd' with h1 | h2
    · exact (by simp only [max_def]; split_ifs <;> linarith :
        max 0 (m.v - (1 - x)) - c ≤ 0).trans hout0
    · exact (by simp only [max_def]; split_ifs <;> linarith :
        max 0 (m.v - (1 - x)) - c ≤ max 0 (m.v - p - x)).trans (max_le hout0 hout1)
  have hi1 : (∫ x in (0 : ℝ)..q, f x) = (-1 / 2) * q ^ 2 + (m.v - p) * q := by
    rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
    · rw [← hq_zero, intervalIntegral.integral_same]; ring
    · have hd_pos : 0 < d := lt_of_lt_of_le hq_pos hqd
      have hndc_pos : 0 < ndcDemand1 m.v p p := lt_of_lt_of_le hq_pos (min_le_left _ _)
      have hvp_le : q ≤ m.v - p := by
        refine (min_le_left _ _).trans ?_
        rw [ndcDemand1_def] at hndc_pos ⊢
        have hm : 0 < min 1 (min (m.v - p) ((1 + p - p) / 2)) := by
          by_contra hle; rw [max_eq_left (not_lt.mp hle)] at hndc_pos; linarith
        rw [max_eq_right hm.le]; exact (min_le_right _ _).trans (min_le_left _ _)
      have h := intervalIntegral_eq_affine_of_eqOn (f := f) 0 q (-1) (m.v - p) hq0
        fun x ⟨hx0, hxq⟩ ↦ by
          have hxd := hxq.trans hqd; have hxh := hxd.trans hd_half
          rw [show f x = vddOptOutUtil m.v p x from max_eq_right (h_in_le_out x hd_pos hxd),
            vddOptOutUtil_def, purchaseUtil1_def, purchaseUtil2_def,
            max_eq_left (by linarith : m.v - p - (1 - x) ≤ m.v - p - x),
            max_eq_right (by linarith : 0 ≤ m.v - p - x)]; ring
      linarith
  have hi2 : (∫ x in q..d, f x) = 0 := by
    rcases eq_or_lt_of_le hqd with hqd_eq | hqd_lt
    · rw [hqd_eq, intervalIntegral.integral_same]
    · have hd_pos : 0 < d := lt_of_le_of_lt hq0 hqd_lt
      have hndc_lt : ndcDemand1 m.v p p < d := by
        by_contra hge; push Not at hge
        have : q = d := min_eq_right hge
        linarith
      have hq_ndc : q = ndcDemand1 m.v p p := min_eq_left hndc_lt.le
      have hlt_half : m.v - p < 1 / 2 := by
        by_contra hge; push Not at hge
        have : 1 / 2 ≤ ndcDemand1 m.v p p := by
          rw [ndcDemand1_def, show (1 + p - p) / 2 = (1 / 2 : ℝ) by ring]
          exact le_trans (le_min (by norm_num) (le_min hge le_rfl)) (le_max_right 0 _)
        linarith
      have hvp_le : m.v - p ≤ q := by
        rw [hq_ndc, ndcDemand1_def, show (1 + p - p) / 2 = (1 / 2 : ℝ) by ring,
          min_eq_left hlt_half.le, min_eq_right (by linarith)]
        exact le_max_right 0 _
      have h := intervalIntegral_eq_affine_of_eqOn (f := f) q d 0 0 hqd_lt.le
        fun x ⟨hqx, hxd⟩ ↦ by
          have hxh := hxd.trans hd_half
          rw [show f x = vddOptOutUtil m.v p x from max_eq_right (h_in_le_out x hd_pos hxd),
            vddOptOutUtil_def, purchaseUtil1_def, purchaseUtil2_def,
            max_eq_left (by linarith : m.v - p - (1 - x) ≤ m.v - p - x),
            max_eq_left (by linarith : m.v - p - x ≤ 0)]; ring
      linarith
  have hi3 : (∫ x in d..(1 / 2), f x) =
      ((1 / 2) * (1 / 2) ^ 2 + (m.v - c - 1) * (1 / 2)) -
        ((1 / 2) * d ^ 2 + (m.v - c - 1) * d) := by
    rcases eq_or_lt_of_le hd_half with hd_eq | hd_lt
    · rw [hd_eq, intervalIntegral.integral_same]; ring
    · have hxhat_lt : vddXHat m.v c p < 1 / 2 := by
        by_contra hge; push Not at hge
        have : d = 1 / 2 := min_eq_right hge
        linarith
      have hxhat_eq : d = vddXHat m.v c p := min_eq_left hxhat_lt.le
      have h1 : 1 - m.v + c ≤ d := by
        rw [hxhat_eq, vddXHat_def]; exact (le_max_left _ _).trans (le_max_right _ _)
      have h2 : (1 + c - p) / 2 ≤ d := by
        rw [hxhat_eq, vddXHat_def]; exact (le_max_right _ _).trans (le_max_right _ _)
      exact intervalIntegral_eq_affine_of_eqOn (f := f) d (1 / 2) 1 (m.v - c - 1) hd_lt.le
        fun x ⟨hdx, hxh⟩ ↦ by
          have h_in : vddOptInUtil m.v c x = m.v - 1 + x - c := by
            rw [vddOptInUtil_def, max_eq_right (by linarith : x ≤ 1 - x),
              max_eq_right (by linarith : 0 ≤ m.v - (1 - x))]; ring
          have h_out : vddOptOutUtil m.v p x ≤ vddOptInUtil m.v c x := by
            rw [h_in, vddOptOutUtil_def, purchaseUtil1_def, purchaseUtil2_def,
              max_eq_left (by linarith : m.v - p - (1 - x) ≤ m.v - p - x)]
            exact max_le (by linarith) (by linarith)
          rw [show f x = vddOptInUtil m.v c x from max_eq_left h_out, h_in]; ring
  change (∫ x in (0 : ℝ)..1, f x) = _
  rw [hsplit, hs 0 d (1 / 2), hs 0 q d, hi1, hi2, hi3]; ring

private lemma swPPM_eq_unified (v c : ℝ) :
    let a := min (max 0 (1 - v + c)) (1 / 2)
    swPPM v c = v - c - 1 / 4 + a ^ 2 - 2 * (v - c) * a := by
  intro a
  rcases le_or_gt (v - c) (1 / 2) with h1 | h1
  · have ha : a = 1 / 2 := min_eq_right (le_max_of_le_right (by linarith))
    rw [swPPM_le_half h1, ha]; ring
  · rcases le_or_gt (v - c) 1 with h2 | h2
    · have ha : a = 1 - (v - c) := by
        dsimp [a]; rw [show 1 - v + c = 1 - (v - c) by ring,
          max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [swPPM_Ioc h1 h2, ha]; ring
    · have ha : a = 0 := by
        dsimp [a]
        rw [max_eq_left (by linarith : 1 - v + c ≤ 0), min_eq_left (by norm_num)]
      rw [swPPM_gt_one h2, ha]; ring

private lemma swPPM_le_swVDDHeteroType (m : HeterogeneousMarket) {c p : ℝ} (hc : 0 < c)
    (hp0 : 0 ≤ p) :
    swPPM m.v c ≤ csVDDHeteroType m c p + 2 * rPPVHeteroType m c p := by
  set a := min (max 0 (1 - m.v + c)) (1 / 2)
  set d := min (vddXHat m.v c p) (1 / 2)
  set q := min (ndcDemand1 m.v p p) d
  have hcs := csVDDHeteroType_eq m hc (p := p)
  have hd_half : d ≤ 1 / 2 := min_le_right _ _
  have hndc_half : ndcDemand1 m.v p p ≤ 1 / 2 := by
    rw [ndcDemand1_def, show (1 + p - p) / 2 = (1 / 2 : ℝ) by ring]
    exact max_le (by norm_num) ((min_le_right _ _).trans (min_le_right _ _))
  have hanon : vddAnonDemand m.v d p p = q := by
    rw [vddAnonDemand_def, max_eq_left (by linarith : ndcDemand1 m.v p p - (1 - d) ≤ 0), add_zero]
  have hr : rPPVHeteroType m c p = p * q + (1 / 2 - d) ^ 2 := by
    rw [rPPVHeteroType_def, vddStage3AnonRev1_def, hanon]
  have hsw_vdd : csVDDHeteroType m c p + 2 * rPPVHeteroType m c p =
      (2 * m.v * q - q ^ 2) + (m.v - c - 1 / 4 + d ^ 2 - 2 * (m.v - c) * d) := by
    rw [hcs, hr]; ring
  rw [hsw_vdd, swPPM_eq_unified m.v c]
  have hq0 : 0 ≤ q := le_min (ndcDemand1_nonneg m.v p p)
    (le_min (vddXHat_nonneg m.v c p) (by norm_num))
  rcases eq_or_lt_of_le (vdd_type_a_le_d m.v c p) with ha_eq | ha_lt
  · rw [ha_eq]
    have hq_vp : q ≤ m.v := by
      refine (min_le_left _ _).trans ?_
      rcases le_or_gt (m.v - p) 0 with hvp | hvp
      · rw [ndcDemand1_def, max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hvp))]
        exact m.hv.le
      · rw [ndcDemand1_def]
        exact max_le m.hv.le ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    nlinarith [mul_nonneg hq0 (by linarith : 0 ≤ 2 * m.v - q)]
  · have hd_ndc := vdd_type_d_le_ndc_of_a_lt_d ha_lt
    have hqd : q = d := min_eq_right hd_ndc
    have hd_pos : 0 < d := lt_of_le_of_lt (le_min (le_max_left 0 _) (by norm_num)) ha_lt
    have hvc_gt : 1 / 2 < m.v - c := by
      by_contra hle; push Not at hle
      have : a = 1 / 2 := min_eq_right (le_max_of_le_right (by linarith))
      linarith
    have ha0 : 0 ≤ a := le_min (le_max_left 0 _) (by norm_num)
    rw [hqd]
    nlinarith [mul_pos hc hd_pos,
      mul_nonneg ha0 (by linarith [min_le_right (max 0 (1 - m.v + c)) (1 / 2)] :
        0 ≤ 2 * (m.v - c) - a)]

/-- Whenever both regimes provide, heterogeneous VDD yields weakly higher aggregate social welfare
than heterogeneous MDC. -/
theorem swMDCHetero_le_swVDDHetero (m : HeterogeneousMarket) {bH bL p₂ p : ℝ}
    (hvdd_eq : IsHeteroVDDPPContinuationEq m p)
    (hmdc : mdcHeteroProvides m bH bL p₂) (hvdd : vddHeteroProvides m p) :
    swMDCHetero m bH bL p₂ ≤ swVDDHetero m p := by
  have hp0 : 0 ≤ p := ((isHeteroVDDPPContinuationEq_iff m p).1 hvdd_eq).1
  rw [swMDCHetero_of_provides hmdc, swVDDHetero_of_provides hvdd, csVDDHetero_of_provides hvdd,
    rPPVHetero_def]
  nlinarith [mul_le_mul_of_nonneg_left (swPPM_le_swVDDHeteroType m m.hcH hp0) m.hρ0,
    mul_le_mul_of_nonneg_left (swPPM_le_swVDDHeteroType m m.hcL hp0) m.one_sub_ρ_nonneg]

/-- Whenever both regimes provide, each seller's net profit under heterogeneous VDD equals its NDC
profit and weakly exceeds its net profit under heterogeneous MDC. -/
theorem piMDCHetero_le_piVDDHetero (m : HeterogeneousMarket) {bH bL p₂ p : ℝ}
    (heq : IsHeteroMDCPNContinuationEq m bH bL p₂) (hmdc : mdcHeteroProvides m bH bL p₂) :
    piVDDHetero m p = piNDC m.v m.γ ∧ piMDCHetero m bH bL p₂ ≤ piVDDHetero m p := by
  rw [piVDDHetero_eq_piNDC, piMDCHetero_of_provides hmdc, piNDC_def]
  have ht := tMDCHetero_pos m heq; rw [tMDCHetero_def] at ht
  exact ⟨rfl, mul_le_mul_of_nonneg_left (by linarith) m.one_sub_γ_pos.le⟩

/-- Whenever both regimes provide, platform profit under heterogeneous VDD weakly exceeds that
under heterogeneous MDC if and only if `max 0 (1 - (G^{VDD-h} - G^{MDC-h}) / T^{MDC-h}) ≤ γ`. -/
theorem platformProfitMDCHetero_le_platformProfitVDDHetero_iff (m : HeterogeneousMarket)
    {bH bL p₂ p : ℝ} (heq : IsHeteroMDCPNContinuationEq m bH bL p₂)
    (hmdc : mdcHeteroProvides m bH bL p₂) (hvdd : vddHeteroProvides m p) :
    platformProfitMDCHetero m bH bL p₂ ≤ platformProfitVDDHetero m p ↔
      max 0 (1 - (gVDDHetero m p - gMDCHetero m) / tMDCHetero m bH bL p₂) ≤ m.γ := by
  have ht := tMDCHetero_pos m heq
  rw [platformProfitMDCHetero_of_provides hmdc, platformProfitVDDHetero_of_provides hvdd]
  have hid1 : 2 * m.γ * rPPMHetero m + 2 * (1 - m.γ) * (rPPMHetero m - pnmRev2Hetero m bH bL p₂) =
      platformProfitNDC m.v m.γ + 2 * (gMDCHetero m + (1 - m.γ) * tMDCHetero m bH bL p₂) := by
    rw [platformProfitNDC_def, gMDCHetero_def, tMDCHetero_def]; ring
  have hid2 : 2 * m.γ * rPPVHetero m p + 2 * (1 - m.γ) * gVDDHetero m p =
      platformProfitNDC m.v m.γ + 2 * gVDDHetero m p := by
    rw [platformProfitNDC_def, gVDDHetero_def]; ring
  rw [hid1, hid2, max_le_iff]
  constructor
  · intro hle
    refine ⟨m.hγ0, ?_⟩
    have hmul : (1 - m.γ) * tMDCHetero m bH bL p₂ ≤ gVDDHetero m p - gMDCHetero m := by linarith
    have hdiv : 1 - m.γ ≤ (gVDDHetero m p - gMDCHetero m) / tMDCHetero m bH bL p₂ :=
      (le_div_iff₀ ht).2 hmul
    linarith
  · rintro ⟨_, hdiv⟩
    have h1 : 1 - m.γ ≤ (gVDDHetero m p - gMDCHetero m) / tMDCHetero m bH bL p₂ := by linarith
    have hmul : (1 - m.γ) * tMDCHetero m bH bL p₂ ≤ gVDDHetero m p - gMDCHetero m :=
      (le_div_iff₀ ht).1 h1
    linarith

/-- Robustness of MDC and VDD equilibrium characterization and stakeholder comparisons under
heterogeneous consumer privacy costs. -/
theorem prop_heterogeneous_privacy (m : HeterogeneousMarket) {bH bL p₂ p : ℝ}
    (heq : IsHeteroMDCPNContinuationEq m bH bL p₂)
    (hvdd_eq : IsHeteroVDDPPContinuationEq m p) :
    (gMDCHetero m < 0 ∧ 0 < tMDCHetero m bH bL p₂ ∧
      (mdcHeteroProvides m bH bL p₂ ↔ 0 ≤ gMDCHetero m + (1 - m.γ) * tMDCHetero m bH bL p₂) ∧
      (mdcHeteroProvides m bH bL p₂ →
        coverageMDCHetero m bH bL p₂ ≤ coverageNDC m.v ∧
        swMDCHetero m bH bL p₂ < swNDC m.v ∧
        (csNDC m.v ≤ csMDCHetero m bH bL p₂ ↔
          csNDC m.v ≤ csMDCHeteroType m m.cL ∧ m.ρ ≤ rhoPrimeHetero m))) ∧
    ((∀ p₁ p₂' : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        vddPNOptInUtil m.v m.cH p₂' x < vddUnilateralOptOutUtil m.v p₁ p₂' x ∧
        vddPNOptInUtil m.v m.cL p₂' x < vddUnilateralOptOutUtil m.v p₁ p₂' x) ∧
      tVDDHetero m = 0 ∧
      platformDataValue (vddHeteroRevenues m p) m.γ = 2 * gVDDHetero m p ∧
      (vddHeteroProvides m p ↔ (omegaVDDHetero m p).Nonempty ∧ 0 ≤ gVDDHetero m p) ∧
      pNDC m.v ≤ p) ∧
    (mdcHeteroProvides m bH bL p₂ → vddHeteroProvides m p →
      coverageMDCHetero m bH bL p₂ ≤ coverageVDDHetero m p ∧
      csMDCHetero m bH bL p₂ ≤ csVDDHetero m p ∧
      swMDCHetero m bH bL p₂ ≤ swVDDHetero m p ∧
      piVDDHetero m p = piNDC m.v m.γ ∧
      piMDCHetero m bH bL p₂ ≤ piVDDHetero m p ∧
      (platformProfitMDCHetero m bH bL p₂ ≤ platformProfitVDDHetero m p ↔
        max 0 (1 - (gVDDHetero m p - gMDCHetero m) / tMDCHetero m bH bL p₂) ≤ m.γ)) :=
  ⟨⟨gMDCHetero_neg m, tMDCHetero_pos m heq, mdcHeteroProvides_iff m bH bL p₂, fun hprov ↦
      ⟨coverageMDCHetero_le_coverageNDC m bH bL p₂, swMDCHetero_lt_swNDC m hprov,
        csNDC_le_csMDCHetero_iff m hprov⟩⟩,
    ⟨fun p₁ p₂' _ hx ↦ vdd_hetero_unilateral_nondisclosure m p₁ p₂' hx,
      tVDDHetero_eq_zero m, platformDataValue_vddHeteroRevenues m p,
      vddHeteroProvides_iff m p, pNDC_le_of_isHeteroVDDPPContinuationEq m hvdd_eq⟩,
    fun hmdc hvdd ↦ ⟨coverageMDCHetero_le_coverageVDDHetero m hmdc hvdd,
      csMDCHetero_le_csVDDHetero m hmdc hvdd,
      swMDCHetero_le_swVDDHetero m hvdd_eq hmdc hvdd,
      (piMDCHetero_le_piVDDHetero m heq hmdc).1,
      (piMDCHetero_le_piVDDHetero m heq hmdc).2,
      platformProfitMDCHetero_le_platformProfitVDDHetero_iff m heq hmdc hvdd⟩⟩

/-- Concrete non-vacuity witness showing both `IsHeteroMDCPNContinuationEq` (with MDC provision)
and `IsHeteroVDDPPContinuationEq` are inhabited on `exampleHeteroMarket`. -/
theorem exampleHeteroMarket_continuation_eq_witness :
    IsHeteroMDCPNContinuationEq exampleHeteroMarket 0 0 (1 / 2) ∧
      mdcHeteroProvides exampleHeteroMarket 0 0 (1 / 2) ∧
      IsHeteroVDDPPContinuationEq exampleHeteroMarket (3 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isHeteroMDCPNContinuationEq_iff]
    have hxH : xHatPNM exampleHeteroMarket.v exampleHeteroMarket.cH (1 / 2) = 0 := by
      rw [xHatPNM_def]; simp; norm_num
    have hxL : xHatPNM exampleHeteroMarket.v exampleHeteroMarket.cL (1 / 2) = 0 := by
      rw [xHatPNM_def]; simp; norm_num
    have hrev : pnmRev2Hetero exampleHeteroMarket 0 0 (1 / 2) = 1 / 8 := by
      rw [pnmRev2Hetero_def, pnmRev2_def, pnmDemand2_def]; simp; norm_num
    refine ⟨hxH.symm, hxL.symm, by norm_num, fun p hp ↦ ?_⟩
    rw [hrev, pnmRev2Hetero_def]; simp; linarith [pnmRev2_le_one_eighth (2 : ℝ) 0 hp]
  · rw [mdcHeteroProvides_iff, gMDCHetero_def, tMDCHetero_def, rPPMHetero_def,
      pnmRev2Hetero_def, pnmRev2_def, pnmDemand2_def, rPPM_gt_one (by simp; norm_num),
      rPPM_gt_one (by simp; norm_num), rNDC_ge (by simp; norm_num)]
    simp; norm_num
  · rw [isHeteroVDDPPContinuationEq_iff]
    have hdH :
        min (vddXHat exampleHeteroMarket.v exampleHeteroMarket.cH (3 / 2)) (1 / 2) = 0 := by
      rw [vddXHat_def]; simp; norm_num
    have hdL :
        min (vddXHat exampleHeteroMarket.v exampleHeteroMarket.cL (3 / 2)) (1 / 2) = 0 := by
      rw [vddXHat_def]; simp; norm_num
    refine ⟨by norm_num, fun z _ ↦ ?_⟩
    rw [vddHeteroAnonRev1_def, vddHeteroAnonRev1_def, hdH, hdL, vddStage3AnonRev1_def,
      vddStage3AnonRev1_def, vddAnonDemand_zero, vddAnonDemand_zero, mul_zero, mul_zero,
      mul_zero, mul_zero, add_zero]
    linarith

private noncomputable def jointWitnessMarket : HeterogeneousMarket :=
  ⟨73 / 100, 1 / 10, 3 / 20, 1 / 2, 1 / 20,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp] private theorem jointWitnessMarket_v : jointWitnessMarket.v = 73 / 100 := by rfl
@[simp] private theorem jointWitnessMarket_cL : jointWitnessMarket.cL = 1 / 10 := by rfl
@[simp] private theorem jointWitnessMarket_cH : jointWitnessMarket.cH = 3 / 20 := by rfl
@[simp] private theorem jointWitnessMarket_ρ : jointWitnessMarket.ρ = 1 / 2 := by rfl
@[simp] private theorem jointWitnessMarket_γ : jointWitnessMarket.γ = 1 / 20 := by rfl

/-- Joint non-vacuity witness showing both `mdcHeteroProvides` and `vddHeteroProvides` hold
simultaneously on a non-degenerate market with `0 < cL < cH`, `0 < ρ < 1`, and `0 < γ < 1`. -/
theorem joint_hetero_provision_witness :
    ∃ (m : HeterogeneousMarket) (bH bL p₂ p : ℝ),
      m.cL < m.cH ∧ 0 < m.ρ ∧ m.ρ < 1 ∧ 0 < m.γ ∧
        IsHeteroMDCPNContinuationEq m bH bL p₂ ∧ IsHeteroVDDPPContinuationEq m p ∧
        mdcHeteroProvides m bH bL p₂ ∧ vddHeteroProvides m p := by
  have h1 : IsHeteroMDCPNContinuationEq jointWitnessMarket 1 1 1 := by
    rw [isHeteroMDCPNContinuationEq_iff]
    have hxH : xHatPNM jointWitnessMarket.v jointWitnessMarket.cH 1 = 1 := by
      rw [xHatPNM_def, jointWitnessMarket_v, jointWitnessMarket_cH,
        max_eq_right (by norm_num), min_eq_left (by norm_num)]
    have hxL : xHatPNM jointWitnessMarket.v jointWitnessMarket.cL 1 = 1 := by
      rw [xHatPNM_def, jointWitnessMarket_v, jointWitnessMarket_cL,
        max_eq_right (by norm_num), min_eq_left (by norm_num)]
    refine ⟨hxH.symm, hxL.symm, by norm_num, fun p _ ↦ ?_⟩
    simp only [pnmRev2Hetero_def, pnmRev2_def, pnmDemand2_def, jointWitnessMarket_v,
      jointWitnessMarket_ρ]
    have h0 : ∀ q : ℝ, max 0 (1 - max 1 (max ((1 + q) / 2) (1 - 73 / 100 + q))) = 0 := by
      intro q
      exact max_eq_left (by linarith [le_max_left (1 : ℝ) (max ((1 + q) / 2) (1 - 73 / 100 + q))])
    rw [h0 p, h0 1]; norm_num
  have h2 : IsHeteroVDDPPContinuationEq jointWitnessMarket ((73 / 100 : ℝ) / 2) := by
    have hreeH := (isVDDPPSymmetricREE_iff (73 / 100) (3 / 20) _ _).1
      (isVDDPPSymmetricREE_selected (v := 73 / 100) (c := 3 / 20) (by norm_num) (by norm_num))
    have hreeL := (isVDDPPSymmetricREE_iff (73 / 100) (1 / 10) _ _).1
      (isVDDPPSymmetricREE_selected (v := 73 / 100) (c := 1 / 10) (by norm_num) (by norm_num))
    have hBH : inVDDPPRegionB (73 / 100) (3 / 20) :=
      (inVDDPPRegionB_iff _ _).2 (Or.inl ⟨by norm_num, by norm_num⟩)
    have hBL : inVDDPPRegionB (73 / 100) (1 / 10) :=
      (inVDDPPRegionB_iff _ _).2 (Or.inl ⟨by norm_num, by norm_num⟩)
    have hpH : pPPVUniform (73 / 100) (3 / 20) = (73 / 100 : ℝ) / 2 := by
      rw [pPPVUniform_of_not_regionA ((inVDDPPRegionB_iff_not_regionA _ _).1 hBH),
        ite_eq_left_iff.mpr (fun h ↦ by linarith), max_eq_left (by norm_num)]
    have hpL : pPPVUniform (73 / 100) (1 / 10) = (73 / 100 : ℝ) / 2 := by
      rw [pPPVUniform_of_not_regionA ((inVDDPPRegionB_iff_not_regionA _ _).1 hBL),
        ite_eq_left_iff.mpr (fun h ↦ by linarith), max_eq_left (by norm_num)]
    rw [hpH] at hreeH; rw [hpL] at hreeL
    rw [isHeteroVDDPPContinuationEq_iff]
    refine ⟨by norm_num, fun z hz ↦ ?_⟩
    simp only [vddHeteroAnonRev1_def, jointWitnessMarket_v, jointWitnessMarket_cH,
      jointWitnessMarket_cL, jointWitnessMarket_ρ]
    nlinarith [hreeH.2.2 z hz, hreeL.2.2 z hz]
  have h3 : mdcHeteroProvides jointWitnessMarket 1 1 1 := by
    rw [mdcHeteroProvides_iff, gMDCHetero_def, tMDCHetero_def, rPPMHetero_def, pnmRev2Hetero_def]
    simp only [jointWitnessMarket_v, jointWitnessMarket_cH, jointWitnessMarket_cL,
      jointWitnessMarket_ρ, jointWitnessMarket_γ, pnmRev2_def, pnmDemand2_def]
    rw [rPPM_Ioc (by norm_num) (by norm_num), rPPM_Ioc (by norm_num) (by norm_num),
      rNDC_lt_one (by norm_num)]
    have hd : max 0 (1 - max 1 (max ((1 + (1 : ℝ)) / 2) (1 - 73 / 100 + 1))) = 0 :=
      max_eq_left (by linarith [le_max_left (1 : ℝ) (max ((1 + (1 : ℝ)) / 2) (1 - 73 / 100 + 1))])
    rw [hd]; norm_num
  have h4 : vddHeteroProvides jointWitnessMarket ((73 / 100 : ℝ) / 2) := by
    rw [vddHeteroProvides_iff, omegaVDDHetero_def, gVDDHetero_def, rPPVHetero_def,
      rPPVHeteroType_def, rPPVHeteroType_def]
    have hxL : vddXHat (73 / 100) (1 / 10) ((73 / 100 : ℝ) / 2) = 37 / 100 := by
      rw [vddXHat_def]
      rw [max_eq_left (by norm_num : (1 + 1 / 10 - (73 / 100 : ℝ) / 2) / 2 ≤ _)]
      rw [max_eq_right (by norm_num)]; norm_num
    have hxH : vddXHat (73 / 100) (3 / 20) ((73 / 100 : ℝ) / 2) = 42 / 100 := by
      rw [vddXHat_def]
      rw [max_eq_left (by norm_num : (1 + 3 / 20 - (73 / 100 : ℝ) / 2) / 2 ≤ _)]
      rw [max_eq_right (by norm_num)]; norm_num
    have hndc : ndcDemand1 (73 / 100) ((73 / 100 : ℝ) / 2) ((73 / 100 : ℝ) / 2) = 73 / 200 := by
      rw [ndcDemand1_def, show (1 + (73 / 100 : ℝ) / 2 - 73 / 100 / 2) / 2 = 1 / 2 by ring]
      rw [min_eq_left (by norm_num : (73 / 100 : ℝ) - 73 / 100 / 2 ≤ 1 / 2)]
      rw [min_eq_right (by norm_num : (73 / 100 : ℝ) - 73 / 100 / 2 ≤ 1)]
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 73 / 100 - 73 / 100 / 2)]
      norm_num
    refine ⟨⟨1 / 2, Or.inr ?_⟩, ?_⟩
    · rw [vddAnticipatedOptInSet_def, jointWitnessMarket_v, jointWitnessMarket_cL, hxL,
        ite_eq_left_iff.mpr (fun h ↦ by linarith)]
      exact ⟨by norm_num, by norm_num⟩
    · simp only [jointWitnessMarket_v, jointWitnessMarket_cH, jointWitnessMarket_cL,
        jointWitnessMarket_ρ, hxH, hxL, vddStage3AnonRev1_def, vddAnonDemand_def, hndc]
      rw [rNDC_lt_one (by norm_num), min_eq_left (by norm_num : (42 / 100 : ℝ) ≤ 1 / 2),
        min_eq_left (by norm_num : (37 / 100 : ℝ) ≤ 1 / 2),
        min_eq_left (by norm_num : (73 / 200 : ℝ) ≤ 42 / 100),
        min_eq_left (by norm_num : (73 / 200 : ℝ) ≤ 37 / 100),
        max_eq_left (by norm_num : (73 / 200 : ℝ) - (1 - 42 / 100) ≤ 0),
        max_eq_left (by norm_num : (73 / 200 : ℝ) - (1 - 37 / 100) ≤ 0)]
      norm_num
  exact ⟨jointWitnessMarket, 1, 1, 1, (73 / 100 : ℝ) / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, h1, h2, h3, h4⟩
end HeterogeneousPrivacyTheorems
end Papers.arxiv_2610_22864
end
