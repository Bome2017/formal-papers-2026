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

public import Papers.arxiv_2610_22864.Contracting
public import Papers.arxiv_2610_22864.MDCSubgames
public import Papers.arxiv_2610_22864.VDDSubgames

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endogenous MDC and VDD Product-Market Equilibrium Definitions

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
endogenous four-state revenue structures, sequential access-fee schedules, service-provision
predicates, equilibrium prices, seller net profits, platform profits, market coverages, consumer
surplus, and social welfare under Mandatory Data Collection (MDC) and Voluntary Data Disclosure
(VDD) from Hexiao Liu, Lijian Lu, and Mingzheng Wang, *The Source of Data Value: Consumer
Disclosure, Access Design, and Platform Monetization* (`arXiv:2610.22864v1`).

## Main declarations

- **MDC equilibrium primitives**: `mdcRevenues`, `gMDC`, `tMDC`, `mdcFees`, `mdcProvides`,
  `omegaMDC`, `pMDC1`, `pMDC2`, `rMDC`, `piMDC`, `platformProfitMDC`, `coverageMDC`, `csMDC`,
  `swMDC`, `gMDC_neg`, `tMDC_pos`, `mdcProvides_iff_gamma_le`.
- **VDD equilibrium primitives**: `vddRevenues`, `gVDD`, `tVDD`, `vddFees`, `vddProvides`,
  `omegaVDD`, `pVDDUniform`, `pVDD1`, `pVDD2`, `rVDD`, `piVDD`, `platformProfitVDD`, `coverageVDD`,
  `csVDD`, `swVDD`, `gammaVM`, `tVDD_eq_zero`, `vddProvides_iff_inVDDProvisionRegion`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Section 3.2 & Appendix EC.3
  (`main.tex:1432-1490`): MDC four-state revenues, fees, provision rule, and equilibrium outcomes.
- Section 3.3
  & Appendix EC.3 (`main.tex:1577-1602`, `1710-1717`): VDD four-state revenues, fees, provision
  rule, equilibrium outcomes, and commission threshold `gammaVM`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

section MDCEquilibriumDefs

/-- Four-state seller gross revenues under Mandatory Data Collection (`MDC`). -/
noncomputable def mdcRevenues (v c : ℝ) : FourStateRevenues :=
  ⟨rNDC v, rPPM v c, rPNM1 v c, rPNM2 v c⟩

@[simp] theorem mdcRevenues_rN (v c : ℝ) : (mdcRevenues v c).rN = rNDC v := by rfl
@[simp] theorem mdcRevenues_rB (v c : ℝ) : (mdcRevenues v c).rB = rPPM v c := by rfl
@[simp] theorem mdcRevenues_rI (v c : ℝ) : (mdcRevenues v c).rI = rPNM1 v c := by rfl
@[simp] theorem mdcRevenues_rU (v c : ℝ) : (mdcRevenues v c).rU = rPNM2 v c := by rfl

/-- Bilateral sales-revenue effect `G^{MDC} = r^{PPM} - r^{NDC}` under MDC. -/
noncomputable def gMDC (v c : ℝ) : ℝ := salesRevenueEffect (mdcRevenues v c)

theorem gMDC_def (v c : ℝ) : gMDC v c = rPPM v c - rNDC v := by simp [gMDC]

/-- Competition-threat effect `T^{MDC} = r^{NDC} - r_2^{PNM}` under MDC. -/
noncomputable def tMDC (v c : ℝ) : ℝ := competitionThreatEffect (mdcRevenues v c)

theorem tMDC_def (v c : ℝ) : tMDC v c = rNDC v - rPNM2 v c := by simp [tMDC]

/-- Sequential full-implementation access-fee schedule `F^{MDC}` under MDC. -/
noncomputable def mdcFees (v c γ : ℝ) : FeeSchedule := fullImplFees (mdcRevenues v c) γ

theorem mdcFees_def (v c γ : ℝ) : mdcFees v c γ = fullImplFees (mdcRevenues v c) γ := by rfl

@[simp] theorem mdcFees_f1 (v c γ : ℝ) :
    (mdcFees v c γ).f1 = (1 - γ) * (gMDC v c + tMDC v c) := by
  rw [mdcFees_def, fullImplFees_f1, ← gMDC, ← tMDC]

@[simp] theorem mdcFees_f2AC (v c γ : ℝ) :
    (mdcFees v c γ).f2AC = (1 - γ) * (gMDC v c + tMDC v c) := by
  rw [mdcFees_def, fullImplFees_f2AC, ← gMDC, ← tMDC]

@[simp] theorem mdcFees_f2RE (v c γ : ℝ) :
    (mdcFees v c γ).f2RE = (1 - γ) * (rPNM1 v c - rNDC v) := by
  simp [mdcFees_def]

/-- Platform data-service provision predicate under MDC (`0 ≤ V_data^{MDC}`). -/
def mdcProvides (v c γ : ℝ) : Prop := 0 ≤ platformDataValue (mdcRevenues v c) γ

theorem mdcProvides_iff (v c γ : ℝ) :
    mdcProvides v c γ ↔ 0 ≤ gMDC v c + (1 - γ) * tMDC v c :=
  (prop_platform_data_value (mdcRevenues v c) γ).2.2

/-- Strict negativity `G^{MDC} < 0` for `0 < v` and `0 < c`. -/
theorem gMDC_neg {v c : ℝ} (hv : 0 < v) (hc : 0 < c) : gMDC v c < 0 := by
  rw [gMDC_def, sub_neg]
  rcases le_or_gt (v - c) (1 / 2) with h1 | h1
  · rw [rPPM_le_half h1]; exact rNDC_pos hv
  · rcases le_or_gt (v - c) 1 with h2 | h2
    · rw [rPPM_Ioc h1 h2]
      rcases lt_or_ge v 1 with hv1 | hv1
      · rw [rNDC_lt_one hv1]
        have hlt : 2 * v - 2 * c - 1 < v := by linarith
        have hpos : 0 < 2 * v - 2 * c - 1 := by linarith
        nlinarith [mul_self_lt_mul_self hpos.le hlt]
      · rcases lt_or_ge v (3 / 2) with hv2 | hv2
        · rw [rNDC_Ico hv1 hv2]
          have hpos : 0 < 2 * v - 2 * c - 1 := by linarith
          have hle1 : 2 * v - 2 * c - 1 ≤ 1 := by linarith
          nlinarith
        · rw [rNDC_ge hv2]
          have hpos : 0 < 2 * v - 2 * c - 1 := by linarith
          have hle1 : 2 * v - 2 * c - 1 ≤ 1 := by linarith
          nlinarith
    · rw [rPPM_gt_one h2]
      rcases lt_or_ge v (3 / 2) with hv2 | hv2
      · rw [rNDC_Ico (by linarith) hv2]; linarith
      · rw [rNDC_ge hv2]; norm_num

/-- Strict positivity `0 < T^{MDC}` for `0 < v` and `0 < c`. -/
theorem tMDC_pos {v c : ℝ} (hv : 0 < v) (hc : 0 < c) : 0 < tMDC v c := by
  rw [tMDC_def, sub_pos]; exact rPNM2_lt_rNDC hv hc

/-- Threshold characterization `mdcProvides v c γ ↔ γ ≤ 1 + gMDC v c / tMDC v c`. -/
theorem mdcProvides_iff_gamma_le {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c) :
    mdcProvides v c γ ↔ γ ≤ 1 + gMDC v c / tMDC v c := by
  have ht : 0 < tMDC v c := tMDC_pos hv hc
  rw [mdcProvides_iff]
  constructor
  · intro h
    have h1 : (γ - 1) * tMDC v c ≤ gMDC v c := by linarith
    have h2 : γ - 1 ≤ gMDC v c / tMDC v c := (le_div_iff₀ ht).2 h1
    linarith
  · intro h
    have h1 : γ - 1 ≤ gMDC v c / tMDC v c := by linarith
    have h2 : (γ - 1) * tMDC v c ≤ gMDC v c := (le_div_iff₀ ht).1 h1
    linarith

/-- Endogenous consumer entry set under MDC (`omegaPPM v c` when provided, `[0, 1]` otherwise). -/
noncomputable def omegaMDC (v c γ : ℝ) : Set ℝ :=
  by classical exact if mdcProvides v c γ then omegaPPM v c else Set.Icc 0 1

theorem omegaMDC_of_provides {v c γ : ℝ} (h : mdcProvides v c γ) :
    omegaMDC v c γ = omegaPPM v c := by
  classical simp only [omegaMDC, h, ↓reduceIte]

theorem omegaMDC_of_not_provides {v c γ : ℝ} (h : ¬ mdcProvides v c γ) :
    omegaMDC v c γ = Set.Icc 0 1 := by
  classical simp only [omegaMDC, h, ↓reduceIte]

/-- Seller 1's personalized price `max (1 - 2x) 0` conditional on MDC data monetization. -/
def pMDC1 (x : ℝ) : ℝ := pPPM1 x

theorem pMDC1_def (x : ℝ) : pMDC1 x = max (1 - 2 * x) 0 := pPPM1_def x

/-- Seller 2's personalized price `max (2x - 1) 0` conditional on MDC data monetization. -/
def pMDC2 (x : ℝ) : ℝ := pPPM2 x

theorem pMDC2_def (x : ℝ) : pMDC2 x = max (2 * x - 1) 0 := pPPM2_def x

/-- Endogenous per-seller gross sales revenue under MDC. -/
noncomputable def rMDC (v c γ : ℝ) : ℝ :=
  by classical exact if mdcProvides v c γ then rPPM v c else rNDC v

theorem rMDC_of_provides {v c γ : ℝ} (h : mdcProvides v c γ) : rMDC v c γ = rPPM v c := by
  classical simp only [rMDC, h, ↓reduceIte]

theorem rMDC_of_not_provides {v c γ : ℝ} (h : ¬ mdcProvides v c γ) : rMDC v c γ = rNDC v := by
  classical simp only [rMDC, h, ↓reduceIte]

/-- Endogenous per-seller net profit under MDC. -/
noncomputable def piMDC (v c γ : ℝ) : ℝ :=
  by classical exact if mdcProvides v c γ then (1 - γ) * rPNM2 v c else piNDC v γ

theorem piMDC_of_provides {v c γ : ℝ} (h : mdcProvides v c γ) :
    piMDC v c γ = (1 - γ) * rPNM2 v c := by
  classical simp only [piMDC, h, ↓reduceIte]

theorem piMDC_of_not_provides {v c γ : ℝ} (h : ¬ mdcProvides v c γ) :
    piMDC v c γ = piNDC v γ := by
  classical simp only [piMDC, h, ↓reduceIte]

/-- Endogenous total platform profit under MDC. -/
noncomputable def platformProfitMDC (v c γ : ℝ) : ℝ :=
  by classical exact
    if mdcProvides v c γ then 2 * γ * rPPM v c + ((mdcFees v c γ).f1 + (mdcFees v c γ).f2AC)
    else platformProfitNDC v γ

theorem platformProfitMDC_of_provides {v c γ : ℝ} (h : mdcProvides v c γ) :
    platformProfitMDC v c γ = 2 * γ * rPPM v c + ((mdcFees v c γ).f1 + (mdcFees v c γ).f2AC) := by
  classical simp only [platformProfitMDC, h, ↓reduceIte]

theorem platformProfitMDC_of_not_provides {v c γ : ℝ} (h : ¬ mdcProvides v c γ) :
    platformProfitMDC v c γ = platformProfitNDC v γ := by
  classical simp only [platformProfitMDC, h, ↓reduceIte]

/-- Platform profit under MDC equals `platformProfitNDC v γ + 2 * max (gMDC + (1 - γ) * tMDC) 0`. -/
theorem platformProfitMDC_eq_ndc_add_max (v c γ : ℝ) :
    platformProfitMDC v c γ =
      platformProfitNDC v γ + 2 * max (gMDC v c + (1 - γ) * tMDC v c) 0 := by
  by_cases h : mdcProvides v c γ
  · have hge : 0 ≤ gMDC v c + (1 - γ) * tMDC v c := (mdcProvides_iff v c γ).1 h
    rw [platformProfitMDC_of_provides h, max_eq_left hge, platformProfitNDC_def, mdcFees_f1,
      mdcFees_f2AC, gMDC_def, tMDC_def]
    ring
  · have hlt : gMDC v c + (1 - γ) * tMDC v c < 0 := not_le.mp (mt (mdcProvides_iff v c γ).2 h)
    rw [platformProfitMDC_of_not_provides h, max_eq_right hlt.le, mul_zero, add_zero]

/-- Endogenous total market coverage under MDC. -/
noncomputable def coverageMDC (v c γ : ℝ) : ℝ :=
  by classical exact if mdcProvides v c γ then coveragePPM v c else coverageNDC v

theorem coverageMDC_of_provides {v c γ : ℝ} (h : mdcProvides v c γ) :
    coverageMDC v c γ = coveragePPM v c := by
  classical simp only [coverageMDC, h, ↓reduceIte]

theorem coverageMDC_of_not_provides {v c γ : ℝ} (h : ¬ mdcProvides v c γ) :
    coverageMDC v c γ = coverageNDC v := by
  classical simp only [coverageMDC, h, ↓reduceIte]

/-- Endogenous aggregate consumer surplus under MDC. -/
noncomputable def csMDC (v c γ : ℝ) : ℝ :=
  by classical exact if mdcProvides v c γ then csPPM v c else csNDC v

theorem csMDC_of_provides {v c γ : ℝ} (h : mdcProvides v c γ) : csMDC v c γ = csPPM v c := by
  classical simp only [csMDC, h, ↓reduceIte]

theorem csMDC_of_not_provides {v c γ : ℝ} (h : ¬ mdcProvides v c γ) : csMDC v c γ = csNDC v := by
  classical simp only [csMDC, h, ↓reduceIte]

/-- Endogenous social welfare under MDC. -/
noncomputable def swMDC (v c γ : ℝ) : ℝ :=
  by classical exact if mdcProvides v c γ then swPPM v c else swNDC v

theorem swMDC_of_provides {v c γ : ℝ} (h : mdcProvides v c γ) : swMDC v c γ = swPPM v c := by
  classical simp only [swMDC, h, ↓reduceIte]

theorem swMDC_of_not_provides {v c γ : ℝ} (h : ¬ mdcProvides v c γ) : swMDC v c γ = swNDC v := by
  classical simp only [swMDC, h, ↓reduceIte]

end MDCEquilibriumDefs

section VDDEquilibriumDefs

/-- Four-state seller gross revenues under Voluntary Data Disclosure (`VDD`). -/
noncomputable def vddRevenues (v c : ℝ) : FourStateRevenues :=
  ⟨rNDC v, rPPV v c, rPNV1 v, rPNV2 v⟩

@[simp] theorem vddRevenues_rN (v c : ℝ) : (vddRevenues v c).rN = rNDC v := by rfl
@[simp] theorem vddRevenues_rB (v c : ℝ) : (vddRevenues v c).rB = rPPV v c := by rfl
@[simp] theorem vddRevenues_rI (v c : ℝ) : (vddRevenues v c).rI = rPNV1 v := by rfl
@[simp] theorem vddRevenues_rU (v c : ℝ) : (vddRevenues v c).rU = rPNV2 v := by rfl

/-- Bilateral sales-revenue effect `G^{VDD} = r^{PPV} - r^{NDC}` under VDD. -/
noncomputable def gVDD (v c : ℝ) : ℝ := salesRevenueEffect (vddRevenues v c)

theorem gVDD_def (v c : ℝ) : gVDD v c = rPPV v c - rNDC v := by simp [gVDD]

/-- Competition-threat effect `T^{VDD} = r^{NDC} - r_2^{PNV}` under VDD. -/
noncomputable def tVDD (v c : ℝ) : ℝ := competitionThreatEffect (vddRevenues v c)

theorem tVDD_def (v c : ℝ) : tVDD v c = rNDC v - rPNV2 v := by simp [tVDD]

/-- Threat elimination `T^{VDD} = 0` under Voluntary Data Disclosure. -/
@[simp] theorem tVDD_eq_zero (v c : ℝ) : tVDD v c = 0 := by
  rw [tVDD_def, rPNV2_def, sub_self]

/-- Platform data value under VDD equals `2 * gVDD v c` independently of `γ`. -/
theorem platformDataValue_vddRevenues (v c γ : ℝ) :
    platformDataValue (vddRevenues v c) γ = 2 * gVDD v c := by
  rw [platformDataValue_def, ← gVDD, ← tVDD, tVDD_eq_zero, mul_zero, add_zero]

/-- Sequential full-implementation access-fee schedule `F^{VDD}` under VDD. -/
noncomputable def vddFees (v c γ : ℝ) : FeeSchedule := fullImplFees (vddRevenues v c) γ

theorem vddFees_def (v c γ : ℝ) : vddFees v c γ = fullImplFees (vddRevenues v c) γ := by rfl

@[simp] theorem vddFees_f1 (v c γ : ℝ) : (vddFees v c γ).f1 = (1 - γ) * gVDD v c := by
  rw [vddFees_def, fullImplFees_f1, ← gVDD, ← tVDD, tVDD_eq_zero, add_zero]

@[simp] theorem vddFees_f2AC (v c γ : ℝ) : (vddFees v c γ).f2AC = (1 - γ) * gVDD v c := by
  rw [vddFees_def, fullImplFees_f2AC, ← gVDD, ← tVDD, tVDD_eq_zero, add_zero]

@[simp] theorem vddFees_f2RE (v c γ : ℝ) : (vddFees v c γ).f2RE = 0 := by
  simp [vddFees_def]

/-- Platform data-service provision predicate under VDD: nonempty opt-in set and `0 ≤ G^{VDD}`. -/
def vddProvides (v c : ℝ) : Prop := (omegaPPV v c).Nonempty ∧ 0 ≤ gVDD v c

theorem vddProvides_iff (v c : ℝ) :
    vddProvides v c ↔ (omegaPPV v c).Nonempty ∧ 0 ≤ gVDD v c := by rfl

/-- Exact equivalence between `vddProvides v c` and `inVDDProvisionRegion v c` for `v, c > 0`. -/
theorem vddProvides_iff_inVDDProvisionRegion {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    vddProvides v c ↔ inVDDProvisionRegion v c := by
  rw [vddProvides_iff, gVDD_def, sub_nonneg, ← inVDDProvisionRegion_iff_nonempty_and_le hv hc]

/-- Endogenous equilibrium opt-in set under VDD. -/
noncomputable def omegaVDD (v c : ℝ) : Set ℝ :=
  by classical exact if vddProvides v c then omegaPPV v c else ∅

theorem omegaVDD_of_provides {v c : ℝ} (h : vddProvides v c) : omegaVDD v c = omegaPPV v c := by
  classical simp only [omegaVDD, h, ↓reduceIte]

theorem omegaVDD_of_not_provides {v c : ℝ} (h : ¬ vddProvides v c) : omegaVDD v c = ∅ := by
  classical simp only [omegaVDD, h, ↓reduceIte]

/-- Endogenous symmetric uniform anonymous price under VDD. -/
noncomputable def pVDDUniform (v c : ℝ) : ℝ :=
  by classical exact if vddProvides v c then pPPVUniform v c else pNDC v

theorem pVDDUniform_of_provides {v c : ℝ} (h : vddProvides v c) :
    pVDDUniform v c = pPPVUniform v c := by
  classical simp only [pVDDUniform, h, ↓reduceIte]

theorem pVDDUniform_of_not_provides {v c : ℝ} (h : ¬ vddProvides v c) :
    pVDDUniform v c = pNDC v := by
  classical simp only [pVDDUniform, h, ↓reduceIte]

/-- Seller 1's personalized price `max (1 - 2x) 0` on opt-in consumers under VDD. -/
def pVDD1 (x : ℝ) : ℝ := pPPV1 x

theorem pVDD1_def (x : ℝ) : pVDD1 x = max (1 - 2 * x) 0 := pPPV1_def x

/-- Seller 2's personalized price `max (2x - 1) 0` on opt-in consumers under VDD. -/
def pVDD2 (x : ℝ) : ℝ := pPPV2 x

theorem pVDD2_def (x : ℝ) : pVDD2 x = max (2 * x - 1) 0 := pPPV2_def x

/-- Endogenous per-seller gross sales revenue under VDD. -/
noncomputable def rVDD (v c : ℝ) : ℝ :=
  by classical exact if vddProvides v c then rPPV v c else rNDC v

theorem rVDD_of_provides {v c : ℝ} (h : vddProvides v c) : rVDD v c = rPPV v c := by
  classical simp only [rVDD, h, ↓reduceIte]

theorem rVDD_of_not_provides {v c : ℝ} (h : ¬ vddProvides v c) : rVDD v c = rNDC v := by
  classical simp only [rVDD, h, ↓reduceIte]

/-- Endogenous per-seller net profit under VDD. -/
noncomputable def piVDD (v c γ : ℝ) : ℝ :=
  by classical exact if vddProvides v c then (1 - γ) * rPNV2 v else piNDC v γ

/-- Seller net profit under VDD coincides identically with `piNDC v γ`. -/
@[simp] theorem piVDD_eq_piNDC (v c γ : ℝ) : piVDD v c γ = piNDC v γ := by
  classical
  simp only [piVDD, rPNV2_def, piNDC_def, ite_self]

/-- Endogenous total platform profit under VDD. -/
noncomputable def platformProfitVDD (v c γ : ℝ) : ℝ :=
  by classical exact
    if vddProvides v c then 2 * γ * rPPV v c + ((vddFees v c γ).f1 + (vddFees v c γ).f2AC)
    else platformProfitNDC v γ

theorem platformProfitVDD_of_provides {v c γ : ℝ} (h : vddProvides v c) :
    platformProfitVDD v c γ =
      2 * γ * rPPV v c + ((vddFees v c γ).f1 + (vddFees v c γ).f2AC) := by
  classical simp only [platformProfitVDD, h, ↓reduceIte]

theorem platformProfitVDD_of_not_provides {v c γ : ℝ} (h : ¬ vddProvides v c) :
    platformProfitVDD v c γ = platformProfitNDC v γ := by
  classical simp only [platformProfitVDD, h, ↓reduceIte]

/-- Conditional on VDD provision, platform profit equals `platformProfitNDC v γ + 2 * gVDD v c`. -/
theorem platformProfitVDD_eq_ndc_add_two_gVDD {v c : ℝ} (γ : ℝ) (h : vddProvides v c) :
    platformProfitVDD v c γ = platformProfitNDC v γ + 2 * gVDD v c := by
  rw [platformProfitVDD_of_provides h, platformProfitNDC_def, vddFees_f1, vddFees_f2AC, gVDD_def]
  ring

/-- Endogenous total market coverage under VDD. -/
noncomputable def coverageVDD (v c : ℝ) : ℝ :=
  by classical exact if vddProvides v c then coveragePPV v c else coverageNDC v

theorem coverageVDD_of_provides {v c : ℝ} (h : vddProvides v c) :
    coverageVDD v c = coveragePPV v c := by
  classical simp only [coverageVDD, h, ↓reduceIte]

theorem coverageVDD_of_not_provides {v c : ℝ} (h : ¬ vddProvides v c) :
    coverageVDD v c = coverageNDC v := by
  classical simp only [coverageVDD, h, ↓reduceIte]

/-- Endogenous aggregate consumer surplus under VDD. -/
noncomputable def csVDD (v c : ℝ) : ℝ :=
  by classical exact if vddProvides v c then csPPV v c else csNDC v

theorem csVDD_of_provides {v c : ℝ} (h : vddProvides v c) : csVDD v c = csPPV v c := by
  classical simp only [csVDD, h, ↓reduceIte]

theorem csVDD_of_not_provides {v c : ℝ} (h : ¬ vddProvides v c) : csVDD v c = csNDC v := by
  classical simp only [csVDD, h, ↓reduceIte]

/-- Endogenous social welfare under VDD. -/
noncomputable def swVDD (v c : ℝ) : ℝ :=
  by classical exact if vddProvides v c then swPPV v c else swNDC v

theorem swVDD_of_provides {v c : ℝ} (h : vddProvides v c) : swVDD v c = swPPV v c := by
  classical simp only [swVDD, h, ↓reduceIte]

theorem swVDD_of_not_provides {v c : ℝ} (h : ¬ vddProvides v c) : swVDD v c = swNDC v := by
  classical simp only [swVDD, h, ↓reduceIte]

/-- Commission threshold `γ^{VM}(v, c) = max 0 (1 - (r^{PPV} - r^{PPM}) / T^{MDC})` above which
platform profit under VDD weakly exceeds platform profit under MDC. -/
noncomputable def gammaVM (v c : ℝ) : ℝ :=
  max 0 (1 - (rPPV v c - rPPM v c) / tMDC v c)

theorem gammaVM_def (v c : ℝ) :
    gammaVM v c = max 0 (1 - (rPPV v c - rPPM v c) / tMDC v c) := by rfl

end VDDEquilibriumDefs

end Papers.arxiv_2610_22864

end
