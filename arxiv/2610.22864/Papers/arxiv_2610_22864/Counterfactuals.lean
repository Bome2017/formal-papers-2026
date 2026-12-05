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

public import Papers.arxiv_2610_22864.ImperfectQuality
public import Papers.arxiv_2610_22864.MDCEquilibrium
public import Papers.arxiv_2610_22864.VDDEquilibrium

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model-Based Counterfactuals and Sensitivity Diagnostics

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Mandatory Equal Access (`MEA`) governance counterfactual, the baseline numerical counterfactual
table (`v = 0.73`, `c = 0.08`, `γ = 0.15`, and `q = 0.5` for `VDD-IQ`), the conversion-versus-
revenue-lift diagnostic, the threat-availability and commission-rate sensitivity stress test,
and the imperfect-identification (`VDD-IQ`) comparative statics from Hexiao Liu, Lijian Lu, and
Mingzheng Wang, *The Source of Data Value: Consumer Disclosure, Access Design, and Platform
Monetization* (`arXiv:2610.22864v1`).

## Main declarations

- **Mandatory Equal Access (`MEA`)**: `Papers.arxiv_2610_22864.meaRevenues`,
  `Papers.arxiv_2610_22864.gMEA`, `Papers.arxiv_2610_22864.tMEA`,
  `Papers.arxiv_2610_22864.meaFees`, `Papers.arxiv_2610_22864.meaProvides`,
  `Papers.arxiv_2610_22864.rMEA`, `Papers.arxiv_2610_22864.piMEA`,
  `Papers.arxiv_2610_22864.platformProfitMEA`, `Papers.arxiv_2610_22864.coverageMEA`,
  `Papers.arxiv_2610_22864.csMEA`, `Papers.arxiv_2610_22864.swMEA`,
  `Papers.arxiv_2610_22864.prop_mea_equilibrium`.
- **Baseline counterfactual table (`Table 1`)**:
  `Papers.arxiv_2610_22864.disclosureMassMDC`,
  `Papers.arxiv_2610_22864.disclosureMassVDD`,
  `Papers.arxiv_2610_22864.disclosureMassMEA`,
  `Papers.arxiv_2610_22864.disclosureMassVDDIQ`,
  `Papers.arxiv_2610_22864.table_numerical_counterfactual_exact`,
  `Papers.arxiv_2610_22864.table_numerical_counterfactual_rounded`.
- **Conversion vs. revenue lift & threat sensitivity**:
  `Papers.arxiv_2610_22864.promoRevenue`,
  `Papers.arxiv_2610_22864.promoRevenueChange`,
  `Papers.arxiv_2610_22864.breakevenLift`,
  `Papers.arxiv_2610_22864.prop_conversion_vs_revenue_lift`,
  `Papers.arxiv_2610_22864.scaledThreatDataValue`,
  `Papers.arxiv_2610_22864.threatAvailabilityThreshold`,
  `Papers.arxiv_2610_22864.mdcCommissionThreshold`,
  `Papers.arxiv_2610_22864.prop_threat_availability_sensitivity`.
- **`VDD-IQ` identification comparative statics**:
  `Papers.arxiv_2610_22864.prop_vddIQ_nonmonotone_threshold`,
  `Papers.arxiv_2610_22864.prop_vddIQ_platform_vs_cs_divergence`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Section 4.4 (`\label{tab:numerical_counterfactual_results}`, `main.tex:804-840`): Mandatory
  Equal Access (`MEA`) and all ten rows plus commission-based and data-monetization notes of
  Table 1 at `benchmarkMarket` (`v = 0.73`, `c = 0.08`, `γ = 0.15`, `q = 0.5`).
- Section 4.4 (`Conversion versus revenue lift`, `main.tex:845-851`): `promoRevenue`,
  `promoRevenueChange`, `breakevenLift`, and `prop_conversion_vs_revenue_lift`.
- Section 4.4 (`Threat availability and commission rate`,
  `main.tex:853-868`): `scaledThreatDataValue`, `threatAvailabilityThreshold`,
  `mdcCommissionThreshold`, and `prop_threat_availability_sensitivity`.
- Section 4.4 (`Identification probability under VDD`, `main.tex:871-896`):
  `prop_vddIQ_nonmonotone_threshold` and
  `prop_vddIQ_platform_vs_cs_divergence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

section MandatoryEqualAccess

/-- Four-state seller gross revenues under Mandatory Equal Access (`MEA`), where data access is
activated only when both sellers adopt (`rB = rPPM v c`) and reverts to `rNDC v` in all other
adoption states (`rN = rI = rU = rNDC v`). -/
noncomputable def meaRevenues (v c : ℝ) : FourStateRevenues :=
  ⟨rNDC v, rPPM v c, rNDC v, rNDC v⟩

@[simp] theorem meaRevenues_rN (v c : ℝ) : (meaRevenues v c).rN = rNDC v := by rfl
@[simp] theorem meaRevenues_rB (v c : ℝ) : (meaRevenues v c).rB = rPPM v c := by rfl
@[simp] theorem meaRevenues_rI (v c : ℝ) : (meaRevenues v c).rI = rNDC v := by rfl
@[simp] theorem meaRevenues_rU (v c : ℝ) : (meaRevenues v c).rU = rNDC v := by rfl

/-- Bilateral sales-revenue effect `G^{MEA} = r^{PPM} - r^{NDC}` under MEA. -/
noncomputable def gMEA (v c : ℝ) : ℝ := salesRevenueEffect (meaRevenues v c)

theorem gMEA_def (v c : ℝ) : gMEA v c = rPPM v c - rNDC v := by simp [gMEA]

theorem gMEA_eq_gMDC (v c : ℝ) : gMEA v c = gMDC v c := by rw [gMEA_def, gMDC_def]

/-- Competition-threat effect `T^{MEA} = r^{NDC} - r_2^{MEA} = 0` under MEA. -/
noncomputable def tMEA (v c : ℝ) : ℝ := competitionThreatEffect (meaRevenues v c)

theorem tMEA_def (v c : ℝ) : tMEA v c = rNDC v - rNDC v := by simp [tMEA]

@[simp] theorem tMEA_eq_zero (v c : ℝ) : tMEA v c = 0 := by rw [tMEA_def, sub_self]

/-- Platform data value under MEA equals `2 * gMDC v c` independently of `γ`. -/
theorem platformDataValue_meaRevenues (v c γ : ℝ) :
    platformDataValue (meaRevenues v c) γ = 2 * gMDC v c := by
  rw [platformDataValue_def, ← gMEA, ← tMEA, tMEA_eq_zero, mul_zero, add_zero, gMEA_eq_gMDC]

/-- Sequential full-implementation access-fee schedule `F^{MEA}` under MEA. -/
noncomputable def meaFees (v c γ : ℝ) : FeeSchedule := fullImplFees (meaRevenues v c) γ

@[simp] theorem meaFees_f1 (v c γ : ℝ) : (meaFees v c γ).f1 = (1 - γ) * gMDC v c := by
  rw [meaFees, fullImplFees_f1, ← gMEA, ← tMEA, tMEA_eq_zero, add_zero, gMEA_eq_gMDC]

@[simp] theorem meaFees_f2AC (v c γ : ℝ) : (meaFees v c γ).f2AC = (1 - γ) * gMDC v c := by
  rw [meaFees, fullImplFees_f2AC, ← gMEA, ← tMEA, tMEA_eq_zero, add_zero, gMEA_eq_gMDC]

@[simp] theorem meaFees_f2RE (v c γ : ℝ) : (meaFees v c γ).f2RE = 0 := by
  simp [meaFees]

/-- Platform data-service provision predicate under MEA (`0 ≤ V_data^{MEA}`). -/
def meaProvides (v c γ : ℝ) : Prop := 0 ≤ platformDataValue (meaRevenues v c) γ

theorem meaProvides_iff (v c γ : ℝ) : meaProvides v c γ ↔ 0 ≤ gMDC v c := by
  rw [meaProvides, platformDataValue_meaRevenues]
  constructor <;> intro h <;> linarith

/-- Under `0 < v` and `0 < c`, the platform never provides data under MEA because `gMDC < 0`
and MEA eliminates the exclusive-access competition threat. -/
theorem not_meaProvides {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c) : ¬ meaProvides v c γ := by
  rw [meaProvides_iff]
  exact not_le.mpr (gMDC_neg hv hc)

/-- Endogenous per-seller gross sales revenue under MEA. -/
noncomputable def rMEA (v c γ : ℝ) : ℝ :=
  by classical exact if meaProvides v c γ then rPPM v c else rNDC v

/-- Endogenous per-seller net profit under MEA. -/
noncomputable def piMEA (v c γ : ℝ) : ℝ :=
  by classical exact if meaProvides v c γ then (1 - γ) * rNDC v else piNDC v γ

@[simp] theorem piMEA_eq_piNDC (v c γ : ℝ) : piMEA v c γ = piNDC v γ := by
  classical simp only [piMEA, piNDC_def, ite_self]

/-- Endogenous total platform profit under MEA. -/
noncomputable def platformProfitMEA (v c γ : ℝ) : ℝ :=
  by classical exact
    if meaProvides v c γ then 2 * γ * rPPM v c + ((meaFees v c γ).f1 + (meaFees v c γ).f2AC)
    else platformProfitNDC v γ

/-- Endogenous total market coverage under MEA. -/
noncomputable def coverageMEA (v c γ : ℝ) : ℝ :=
  by classical exact if meaProvides v c γ then coveragePPM v c else coverageNDC v

/-- Endogenous aggregate consumer surplus under MEA. -/
noncomputable def csMEA (v c γ : ℝ) : ℝ :=
  by classical exact if meaProvides v c γ then csPPM v c else csNDC v

/-- Endogenous social welfare under MEA. -/
noncomputable def swMEA (v c γ : ℝ) : ℝ :=
  by classical exact if meaProvides v c γ then swPPM v c else swNDC v

/-- Complete characterization of Mandatory Equal Access (`MEA`): full and tight sequential
implementation, unique tight fee schedule, elimination of the exclusive-access threat
(`T^{MEA} = 0`), non-provision for all `v, c > 0`, and collapse of all endogenous market outcomes
to `NDC`. -/
theorem prop_mea_equilibrium {v c : ℝ} (γ : ℝ) (hv : 0 < v) (hc : 0 < c) :
    IsFullImplementationSchedule (meaRevenues v c) γ (meaFees v c γ) ∧
    IsTightImplementationSchedule (meaRevenues v c) γ (meaFees v c γ) ∧
    (∀ F : FeeSchedule, IsTightImplementationSchedule (meaRevenues v c) γ F →
      F = meaFees v c γ) ∧
    tMEA v c = 0 ∧
    platformDataValue (meaRevenues v c) γ = 2 * gMDC v c ∧
    ¬ meaProvides v c γ ∧
    rMEA v c γ = rNDC v ∧
    piMEA v c γ = piNDC v γ ∧
    platformProfitMEA v c γ = platformProfitNDC v γ ∧
    coverageMEA v c γ = coverageNDC v ∧
    csMEA v c γ = csNDC v ∧
    swMEA v c γ = swNDC v := by
  have hfees := lemma_seller_adoption_fees (meaRevenues v c) γ
  have hn := not_meaProvides γ hv hc
  classical
  refine ⟨hfees.1, hfees.2.1, hfees.2.2.1, tMEA_eq_zero v c, platformDataValue_meaRevenues v c γ,
    hn, ?_, piMEA_eq_piNDC v c γ, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rMEA, platformProfitMEA, coverageMEA, csMEA, swMEA, hn, ↓reduceIte]

end MandatoryEqualAccess

section NumericalCounterfactualTable

/-- Endogenous consumer disclosure mass under MDC
(`coveragePPM v c` when provided, `0` otherwise). -/
noncomputable def disclosureMassMDC (v c γ : ℝ) : ℝ :=
  by classical exact if mdcProvides v c γ then coveragePPM v c else 0

/-- Endogenous consumer disclosure mass under VDD (`min 1 (v - c) - max 0 (1 - v + c)` when
provided in `P₁ \ ∂P₁` or `P₃`, and `0` on measure-zero boundary `P₂` or when withheld). -/
noncomputable def disclosureMassVDD (v c : ℝ) : ℝ :=
  by classical exact
    if vddProvides v c ∧ ¬ inVDDPPRegionA v c then min 1 (v - c) - max 0 (1 - v + c) else 0

/-- On `inVDDPPRegionA v c` (including `P₂` and the upper boundary of `P₁`), `disclosureMassVDD`
vanishes. -/
theorem disclosureMassVDD_of_regionA {v c : ℝ} (hA : inVDDPPRegionA v c) :
    disclosureMassVDD v c = 0 := by
  classical simp [disclosureMassVDD, hA]

/-- Endogenous consumer disclosure mass under MEA
(`coveragePPM v c` when provided, `0` otherwise). -/
noncomputable def disclosureMassMEA (v c γ : ℝ) : ℝ :=
  by classical exact if meaProvides v c γ then coveragePPM v c else 0

/-- Endogenous consumer opt-in/disclosure mass under `VDD-IQ` at uniform price `p`
(`1 - 2 * min (vddXHat v c p) (1 / 2)` when provided, and `0` when withheld). -/
noncomputable def disclosureMassVDDIQ (v c q p : ℝ) : ℝ :=
  by classical exact
    if vddIQProvides v c q p then 1 - 2 * min (vddXHat v c p) (1 / 2) else 0

private lemma benchmark_mdc_provides : mdcProvides (73 / 100) (8 / 100) (15 / 100) := by
  rw [mdcProvides_iff, gMDC_def, tMDC_def, rPPM_Ioc (by norm_num) (by norm_num),
    rNDC_lt_one (by norm_num), rPNM2_lt (by norm_num)]
  norm_num

private lemma benchmark_vdd_inP1 : inRegionP1 (73 / 100) (8 / 100) := by
  rw [inRegionP1_iff]; norm_num

private lemma benchmark_vddIQ_values :
    let p := vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)
    vddIQSelectedD (73 / 100) (8 / 100) (1 / 2) = 7 / 20 ∧
    p = 19 / 50 ∧
    vddXHat (73 / 100) (8 / 100) p = 7 / 20 ∧
    vddIQAnonDemand (73 / 100) (7 / 20) (1 / 2) (19 / 50) (19 / 50) = 7 / 20 ∧
    rPPVIQ (73 / 100) (8 / 100) (1 / 2) p = 577 / 4000 ∧
    coveragePPVIQ (73 / 100) (8 / 100) (1 / 2) p = 17 / 20 ∧
    csPPVIQ (73 / 100) (8 / 100) (1 / 2) p = 107 / 800 ∧
    swPPVIQ (73 / 100) (8 / 100) (1 / 2) p = 1689 / 4000 ∧
    gVDDIQ (73 / 100) (8 / 100) (1 / 2) p = 441 / 40000 ∧
    vddIQProvides (73 / 100) (8 / 100) (1 / 2) p := by
  dsimp only
  have hd : vddIQSelectedD (73 / 100) (8 / 100) (1 / 2) = 7 / 20 := by
    rw [vddIQSelectedD_of_ge (by norm_num)]; norm_num
  have hp : vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2) = 19 / 50 := by
    rw [vddIQSelectedPrice_of_Ico (by norm_num) (by norm_num)]; norm_num
  have hxhat : vddXHat (73 / 100) (8 / 100) (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) =
      7 / 20 := by
    rw [hp, vddXHat_def]; norm_num
  have hy : ndcDemand1 (73 / 100) (19 / 50) (19 / 50) = 7 / 20 := by
    rw [ndcDemand1_def]; norm_num
  have hdem : vddIQAnonDemand (73 / 100) (7 / 20) (1 / 2) (19 / 50) (19 / 50) = 7 / 20 := by
    rw [vddIQAnonDemand_def, vddAnonDemand_def, hy, min_self,
      max_eq_left (by norm_num : (7 : ℝ) / 20 - (1 - 7 / 20) ≤ 0)]
    ring
  have hr : rPPVIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) = 577 / 4000 := by
    rw [rPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd, hp, vddIQAnonRev_def, hdem]
    norm_num
  have hcov : coveragePPVIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) = 17 / 20 := by
    rw [coveragePPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hd, hp, hdem]
    norm_num
  have hcs : csPPVIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) = 107 / 800 := by
    rw [csPPVIQ_def]; dsimp only
    rw [hxhat, hp, min_eq_left (by norm_num : (7 : ℝ) / 20 ≤ 1 / 2)]
    norm_num
  have hsw : swPPVIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) = 1689 / 4000 := by
    rw [swPPVIQ_def, hcs, hr]; norm_num
  have hg : gVDDIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) = 441 / 40000 := by
    rw [gVDDIQ_def, hr, rNDC_lt_one (by norm_num)]; norm_num
  have hprov : vddIQProvides (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) := by
    rw [vddIQProvides_iff,
      omegaPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd]
    exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, by rw [hg]; norm_num⟩
  exact ⟨hd, hp, hxhat, hdem, hr, hcov, hcs, hsw, hg, hprov⟩

/-- Exact rational equilibrium outcomes across all five regimes (`NDC`, `MDC`, `VDD`, `MEA`, and
`VDD-IQ` at `q = 1 / 2` and its unique equilibrium price `p = vddIQSelectedPrice v c q`) in the
baseline numerical scenario `benchmarkMarket` (`v = 73 / 100`, `c = 8 / 100`, `γ = 15 / 100`) of
Table 1, covering all ten rows plus the
commission-based (`2 * γ * G`) and data-monetization (`2 * (1 - γ) * (G + T)`) value
decompositions in the table notes. -/
theorem table_numerical_counterfactual_exact :
    let v := benchmarkMarket.v
    let c := benchmarkMarket.c
    let γ := benchmarkMarket.γ
    let q : ℝ := 1 / 2
    let p := vddIQSelectedPrice v c q
    -- Row 1: Service provided
    (mdcProvides v c γ ∧ vddProvides v c ∧ ¬ meaProvides v c γ ∧ vddIQProvides v c q p) ∧
    -- Row 2: Disclosure mass
    (disclosureMassMDC v c γ = 3 / 10 ∧ disclosureMassVDD v c = 3 / 10 ∧
      disclosureMassMEA v c γ = 0 ∧ disclosureMassVDDIQ v c q p = 3 / 10) ∧
    -- Row 3: Market coverage
    (coverageNDC v = 73 / 100 ∧ coverageMDC v c γ = 3 / 10 ∧ coverageVDD v c = 1 ∧
      coverageMEA v c γ = 73 / 100 ∧ coverageVDDIQ v c q p = 17 / 20) ∧
    -- Row 4: Seller revenue (r)
    (rNDC v = 5329 / 40000 ∧ rMDC v c γ = 9 / 400 ∧ rVDD v c = 311 / 2000 ∧
      rMEA v c γ = 5329 / 40000 ∧ rVDDIQ v c q p = 577 / 4000) ∧
    -- Row 5: Seller net profit
    (piNDC v γ = 90593 / 800000 ∧ piMDC v c γ = 0 ∧ piVDD v c γ = 90593 / 800000 ∧
      piMEA v c γ = 90593 / 800000 ∧ piVDDIQ v c q p γ = 90593 / 800000) ∧
    -- Row 6: Platform profit
    (platformProfitNDC v γ = 15987 / 400000 ∧ platformProfitMDC v c γ = 9 / 200 ∧
      platformProfitVDD v c γ = 33807 / 400000 ∧ platformProfitMEA v c γ = 15987 / 400000 ∧
      platformProfitVDDIQ v c q p γ = 24807 / 400000) ∧
    -- Row 7: Consumer surplus (CS)
    (csNDC v = 5329 / 40000 ∧ csMDC v c γ = 9 / 400 ∧ csVDD v c = 29 / 200 ∧
      csMEA v c γ = 5329 / 40000 ∧ csVDDIQ v c q p = 107 / 800) ∧
    -- Row 8: Social welfare (SW)
    (swNDC v = 15987 / 40000 ∧ swMDC v c γ = 27 / 400 ∧ swVDD v c = 57 / 125 ∧
      swMEA v c γ = 15987 / 40000 ∧ swVDDIQ v c q p = 1689 / 4000) ∧
    -- Row 9: Sales-revenue effect (G)
    (gMDC v c = -4429 / 40000 ∧ gVDD v c = 891 / 40000 ∧ gMEA v c = -4429 / 40000 ∧
      gVDDIQ v c q p = 441 / 40000) ∧
    -- Row 10: Competition-threat effect (T)
    (tMDC v c = 5329 / 40000 ∧ tVDD v c = 0 ∧ tMEA v c = 0 ∧ tVDDIQ v c q p = 0) ∧
    -- Table Notes: Commission-based value 2 * γ * G and
    -- data-monetization value 2 * (1 - γ) * (G + T)
    (2 * γ * gMDC v c = -13287 / 400000 ∧ 2 * γ * gVDD v c = 2673 / 400000 ∧
      2 * γ * gMEA v c = -13287 / 400000 ∧ 2 * γ * gVDDIQ v c q p = 1323 / 400000 ∧
      2 * (1 - γ) * (gMDC v c + tMDC v c) = 153 / 4000 ∧
      2 * (1 - γ) * (gVDD v c + tVDD v c) = 15147 / 400000 ∧
      2 * (1 - γ) * (gMEA v c + tMEA v c) = -75293 / 400000 ∧
      2 * (1 - γ) * (gVDDIQ v c q p + tVDDIQ v c q p) = 7497 / 400000) := by
  dsimp only
  simp only [benchmarkMarket_v, benchmarkMarket_c, benchmarkMarket_γ]
  have hmdc := benchmark_mdc_provides
  have hvdd_p1 := benchmark_vdd_inP1
  have hvdd := vddProvides_of_inRegionP1 hvdd_p1
  have hmea := prop_mea_equilibrium (15 / 100) (by norm_num : (0 : ℝ) < 73 / 100)
    (by norm_num : (0 : ℝ) < 8 / 100)
  rcases benchmark_vddIQ_values with
    ⟨_, _, hxhat_iq, _, hr_iq, hcov_iq, hcs_iq, hsw_iq, hg_iq, hprov_iq⟩
  have htab_mdc := (table_mdc_outcomes (73 / 100) (8 / 100) (15 / 100)).1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmdc_out := htab_mdc.2 (htab_mdc.1.1 hmdc)
  have htab_vdd := (table_vdd_outcomes (73 / 100) (8 / 100) (15 / 100)).2.1
    ⟨hvdd_p1, by norm_num⟩
  have hcov_vdd : coverageVDD (73 / 100) (8 / 100) = 1 := by
    rw [(table_market_coverage (15 / 100) (by norm_num) (by norm_num)).2.2.2.1 hvdd]
    norm_num
  have hr_ndc : rNDC (73 / 100) = 5329 / 40000 := by rw [rNDC_lt_one (by norm_num)]; norm_num
  have hpi_ndc : piNDC (73 / 100) (15 / 100) = 90593 / 800000 := by
    rw [piNDC_def, hr_ndc]; norm_num
  have hplat_ndc : platformProfitNDC (73 / 100) (15 / 100) = 15987 / 400000 := by
    rw [platformProfitNDC_def, hr_ndc]; norm_num
  have hcov_ndc : coverageNDC (73 / 100) = 73 / 100 := by
    rw [coverageNDC_lt_one (by norm_num)]
  have hcs_ndc : csNDC (73 / 100) = 5329 / 40000 := by rw [csNDC_lt_one (by norm_num)]; norm_num
  have hsw_ndc : swNDC (73 / 100) = 15987 / 40000 := by rw [swNDC_lt_one (by norm_num)]; norm_num
  have hr_mdc : rMDC (73 / 100) (8 / 100) (15 / 100) = 9 / 400 := by
    rw [rMDC_of_provides hmdc, rPPM_Ioc (by norm_num) (by norm_num)]; norm_num
  have hcov_mdc : coverageMDC (73 / 100) (8 / 100) (15 / 100) = 3 / 10 := by
    rw [coverageMDC_of_provides hmdc, coveragePPM_def]; norm_num
  have hA : ¬ inVDDPPRegionA (73 / 100) (8 / 100) := by
    rw [inVDDPPRegionA_iff]; push Not
    refine ⟨by norm_num, fun _ hmin ↦ False.elim ?_⟩
    rw [min_eq_left (by norm_num)] at hmin; linarith
  have hr_vdd : rVDD (73 / 100) (8 / 100) = 311 / 2000 := by
    rw [rVDD_of_provides hvdd, rPPV_of_not_regionA hA]
    split_ifs
    · linarith
    · norm_num
  have hg_mdc : gMDC (73 / 100) (8 / 100) = -4429 / 40000 := by
    rw [gMDC_def, rPPM_Ioc (by norm_num) (by norm_num), hr_ndc]; norm_num
  have ht_mdc : tMDC (73 / 100) (8 / 100) = 5329 / 40000 := by
    rw [tMDC_def, hr_ndc, rPNM2_lt (by norm_num)]; norm_num
  have hg_vdd : gVDD (73 / 100) (8 / 100) = 891 / 40000 := by
    rw [gVDD_def, ← rVDD_of_provides hvdd, hr_vdd, hr_ndc]; norm_num
  have hg_mea : gMEA (73 / 100) (8 / 100) = -4429 / 40000 := by
    rw [gMEA_eq_gMDC, hg_mdc]
  have hd_mdc : disclosureMassMDC (73 / 100) (8 / 100) (15 / 100) = 3 / 10 := by
    classical
    simp only [disclosureMassMDC, hmdc, ↓reduceIte, coveragePPM_def]
    norm_num
  have hd_vdd : disclosureMassVDD (73 / 100) (8 / 100) = 3 / 10 := by
    classical
    simp only [disclosureMassVDD, hvdd, hA, not_false_eq_true, and_self, ↓reduceIte]
    rw [min_eq_right (by norm_num), max_eq_right (by norm_num)]
    norm_num
  have hd_mea : disclosureMassMEA (73 / 100) (8 / 100) (15 / 100) = 0 := by
    classical simp only [disclosureMassMEA, hmea.2.2.2.2.2.1, ↓reduceIte]
  have hd_vddiq : disclosureMassVDDIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) = 3 / 10 := by
    classical
    simp only [disclosureMassVDDIQ, hprov_iq, ↓reduceIte, hxhat_iq]
    rw [min_eq_left (by norm_num : (7 : ℝ) / 20 ≤ 1 / 2)]
    norm_num
  have hr_vddiq : rVDDIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) = 577 / 4000 :=
    (rVDDIQ_of_provides hprov_iq).trans hr_iq
  have hpi_vddiq : piVDDIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) (15 / 100) = 90593 / 800000 := by
    rw [piVDDIQ_eq_piNDC, hpi_ndc]
  have hplat_vddiq : platformProfitVDDIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) (15 / 100) = 24807 / 400000 := by
    rw [platformProfitVDDIQ_of_provides hprov_iq, hplat_ndc, hg_iq]; norm_num
  have hcov_vddiq : coverageVDDIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) = 17 / 20 :=
    (coverageVDDIQ_of_provides hprov_iq).trans hcov_iq
  have hcs_vddiq : csVDDIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) = 107 / 800 :=
    (csVDDIQ_of_provides hprov_iq).trans hcs_iq
  have hsw_vddiq : swVDDIQ (73 / 100) (8 / 100) (1 / 2)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 2)) = 1689 / 4000 :=
    (swVDDIQ_of_provides hprov_iq).trans hsw_iq
  refine ⟨⟨hmdc, hvdd, hmea.2.2.2.2.2.1, hprov_iq⟩,
    ⟨hd_mdc, hd_vdd, hd_mea, hd_vddiq⟩,
    ⟨hcov_ndc, hcov_mdc, hcov_vdd, hmea.2.2.2.2.2.2.2.2.2.1.trans hcov_ndc, hcov_vddiq⟩,
    ⟨hr_ndc, hr_mdc, hr_vdd, hmea.2.2.2.2.2.2.1.trans hr_ndc, hr_vddiq⟩,
    ⟨hpi_ndc, hmdc_out.2.1,
      htab_vdd.2.1.trans (by norm_num), hmea.2.2.2.2.2.2.2.1.trans hpi_ndc, hpi_vddiq⟩,
    ⟨hplat_ndc, hmdc_out.2.2.1.trans (by norm_num),
      htab_vdd.2.2.1.trans (by norm_num), hmea.2.2.2.2.2.2.2.2.1.trans hplat_ndc, hplat_vddiq⟩,
    ⟨hcs_ndc, hmdc_out.2.2.2.1.trans (by norm_num),
      htab_vdd.2.2.2.1.trans (by norm_num), hmea.2.2.2.2.2.2.2.2.2.2.1.trans hcs_ndc, hcs_vddiq⟩,
    ⟨hsw_ndc, hmdc_out.2.2.2.2.trans (by norm_num),
      htab_vdd.2.2.2.2.trans (by norm_num), hmea.2.2.2.2.2.2.2.2.2.2.2.trans hsw_ndc, hsw_vddiq⟩,
    ⟨hg_mdc, hg_vdd, hg_mea, hg_iq⟩,
    ⟨ht_mdc, tVDD_eq_zero _ _, tMEA_eq_zero _ _, tVDDIQ_eq_zero _ _ _ _⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hg_mdc]; norm_num
  · rw [hg_vdd]; norm_num
  · rw [hg_mea]; norm_num
  · rw [hg_iq]; norm_num
  · rw [hg_mdc, ht_mdc]; norm_num
  · rw [hg_vdd, tVDD_eq_zero]; norm_num
  · rw [hg_mea, tMEA_eq_zero]; norm_num
  · rw [hg_iq, tVDDIQ_eq_zero]; norm_num

/-- Four-decimal rounding verification (`|val - entry| ≤ 5 / 100000`) for every numerical entry
and note value reported in Table 1. -/
theorem table_numerical_counterfactual_rounded :
    let v := benchmarkMarket.v
    let c := benchmarkMarket.c
    let γ := benchmarkMarket.γ
    let q : ℝ := 1 / 2
    let p := vddIQSelectedPrice v c q
    -- Disclosure mass: 0.0000, 0.3000, 0.3000, 0.0000, 0.3000
    (disclosureMassMDC v c γ = 3000 / 10000 ∧ disclosureMassVDD v c = 3000 / 10000 ∧
      disclosureMassMEA v c γ = 0 ∧ disclosureMassVDDIQ v c q p = 3000 / 10000) ∧
    -- Market coverage: 0.7300, 0.3000, 1.0000, 0.7300, 0.8500
    (coverageNDC v = 7300 / 10000 ∧ coverageMDC v c γ = 3000 / 10000 ∧
      coverageVDD v c = 10000 / 10000 ∧ coverageMEA v c γ = 7300 / 10000 ∧
      coverageVDDIQ v c q p = 8500 / 10000) ∧
    -- Seller revenue: 0.1332, 0.0225, 0.1555, 0.1332, 0.1443
    (|rNDC v - 1332 / 10000| ≤ 5 / 100000 ∧ rMDC v c γ = 225 / 10000 ∧
      rVDD v c = 1555 / 10000 ∧ |rMEA v c γ - 1332 / 10000| ≤ 5 / 100000 ∧
      |rVDDIQ v c q p - 1443 / 10000| ≤ 5 / 100000) ∧
    -- Seller net profit: 0.1132, 0.0000, 0.1132, 0.1132, 0.1132
    (|piNDC v γ - 1132 / 10000| ≤ 5 / 100000 ∧ piMDC v c γ = 0 ∧
      |piVDD v c γ - 1132 / 10000| ≤ 5 / 100000 ∧ |piMEA v c γ - 1132 / 10000| ≤ 5 / 100000 ∧
      |piVDDIQ v c q p γ - 1132 / 10000| ≤ 5 / 100000) ∧
    -- Platform profit: 0.0400, 0.0450, 0.0845, 0.0400, 0.0620
    (|platformProfitNDC v γ - 400 / 10000| ≤ 5 / 100000 ∧
      platformProfitMDC v c γ = 450 / 10000 ∧
      |platformProfitVDD v c γ - 845 / 10000| ≤ 5 / 100000 ∧
      |platformProfitMEA v c γ - 400 / 10000| ≤ 5 / 100000 ∧
      |platformProfitVDDIQ v c q p γ - 620 / 10000| ≤ 5 / 100000) ∧
    -- Consumer surplus: 0.1332, 0.0225, 0.1450, 0.1332, 0.1338
    (|csNDC v - 1332 / 10000| ≤ 5 / 100000 ∧ csMDC v c γ = 225 / 10000 ∧
      csVDD v c = 1450 / 10000 ∧ |csMEA v c γ - 1332 / 10000| ≤ 5 / 100000 ∧
      |csVDDIQ v c q p - 1338 / 10000| ≤ 5 / 100000) ∧
    -- Social welfare: 0.3997, 0.0675, 0.4560, 0.3997, 0.4223
    (|swNDC v - 3997 / 10000| ≤ 5 / 100000 ∧ swMDC v c γ = 675 / 10000 ∧
      swVDD v c = 4560 / 10000 ∧ |swMEA v c γ - 3997 / 10000| ≤ 5 / 100000 ∧
      |swVDDIQ v c q p - 4223 / 10000| ≤ 5 / 100000) ∧
    -- Sales-revenue effect G: 0.0000, -0.1107, 0.0223, 0.0000, 0.0110
    (|gMDC v c - (-1107 / 10000)| ≤ 5 / 100000 ∧ |gVDD v c - 223 / 10000| ≤ 5 / 100000 ∧
      |gVDDIQ v c q p - 110 / 10000| ≤ 5 / 100000) ∧
    -- Competition-threat effect T: 0.0000, 0.1332, 0.0000, 0.0000, 0.0000
    (|tMDC v c - 1332 / 10000| ≤ 5 / 100000) ∧
    -- Notes: commission-based (-0.0332, 0.0067, 0.0033) and
    -- data-monetization (0.0383, 0.0379, 0.0187)
    (|2 * γ * gMDC v c - (-332 / 10000)| ≤ 5 / 100000 ∧
      |2 * γ * gVDD v c - 67 / 10000| ≤ 5 / 100000 ∧
      |2 * γ * gVDDIQ v c q p - 33 / 10000| ≤ 5 / 100000 ∧
      |2 * (1 - γ) * (gMDC v c + tMDC v c) - 383 / 10000| ≤ 5 / 100000 ∧
      |2 * (1 - γ) * (gVDD v c + tVDD v c) - 379 / 10000| ≤ 5 / 100000 ∧
      |2 * (1 - γ) * (gVDDIQ v c q p + tVDDIQ v c q p) - 187 / 10000| ≤ 5 / 100000) := by
  have hex := table_numerical_counterfactual_exact
  dsimp only at hex ⊢
  simp only [benchmarkMarket_v, benchmarkMarket_c, benchmarkMarket_γ] at hex ⊢
  rcases hex with
    ⟨_, ⟨hd_mdc, hd_vdd, hd_mea, hd_vddiq⟩,
     ⟨hcov_ndc, hcov_mdc, hcov_vdd, hcov_mea, hcov_vddiq⟩,
     ⟨hr_ndc, hr_mdc, hr_vdd, hr_mea, hr_vddiq⟩,
     ⟨hpi_ndc, hpi_mdc, hpi_vdd, hpi_mea, hpi_vddiq⟩,
     ⟨hplat_ndc, hplat_mdc, hplat_vdd, hplat_mea, hplat_vddiq⟩,
     ⟨hcs_ndc, hcs_mdc, hcs_vdd, hcs_mea, hcs_vddiq⟩,
     ⟨hsw_ndc, hsw_mdc, hsw_vdd, hsw_mea, hsw_vddiq⟩,
     ⟨hg_mdc, hg_vdd, _, hg_iq⟩,
     ⟨ht_mdc, ht_vdd, _, ht_iq⟩, _⟩
  rw [hd_mdc, hd_vdd, hd_mea, hd_vddiq, hcov_ndc, hcov_mdc, hcov_vdd, hcov_mea, hcov_vddiq,
    hr_ndc, hr_mdc, hr_vdd, hr_mea, hr_vddiq, hpi_ndc, hpi_mdc, hpi_vdd, hpi_mea, hpi_vddiq,
    hplat_ndc, hplat_mdc, hplat_vdd, hplat_mea, hplat_vddiq, hcs_ndc, hcs_mdc, hcs_vdd,
    hcs_mea, hcs_vddiq, hsw_ndc, hsw_mdc, hsw_vdd, hsw_mea, hsw_vddiq, hg_mdc, hg_vdd, hg_iq,
    ht_mdc, ht_vdd, ht_iq]
  simp only [abs_le]; norm_num

end NumericalCounterfactualTable

section ConversionAndThreatDiagnostics

/-- Promotional sales revenue `R_disc(τ, ℓ) = (1 - τ) * p * (1 + ℓ) * D` under targeted
discount `τ ∈ [0, 1)` and proportional purchase-rate lift `ℓ ≥ 0`. -/
def promoRevenue (p D τ ℓ : ℝ) : ℝ := (1 - τ) * p * (1 + ℓ) * D

/-- Proportional promotional revenue change `ΔR(τ, ℓ) = (1 + ℓ) * (1 - τ) - 1`. -/
def promoRevenueChange (τ ℓ : ℝ) : ℝ := (1 + ℓ) * (1 - τ) - 1

/-- Zero-revenue-change break-even conversion lift `ℓ*(τ) = τ / (1 - τ)`. -/
noncomputable def breakevenLift (τ : ℝ) : ℝ := τ / (1 - τ)

/-- **Conversion versus revenue lift diagnostic** (`main.tex:845-851`):
1. `promoRevenue p D τ ℓ - p * D = p * D * promoRevenueChange τ ℓ`.
2. For `τ < 1`, `promoRevenueChange τ ℓ ≥ 0` iff `breakevenLift τ ≤ ℓ`, and positive conversion
   lift `0 < ℓ < breakevenLift τ` strictly reduces sales revenue (`promoRevenueChange τ ℓ < 0`).
3. A `20%` lift with a `20%` discount (`τ = 1/5`, `ℓ = 1/5`) reduces revenue by `4%`
   (`promoRevenueChange (1/5) (1/5) = -1/25`), whereas break-even requires `25%` (`1/4`).
4. Whenever `salesRevenueEffect R < 0` and `(fullImplFees R γ).f1 > 0` (`γ < 1`), the positive
   access fee must be supported by a strictly positive competition-threat effect `0 < T`. -/
theorem prop_conversion_vs_revenue_lift {p D τ ℓ γ : ℝ} (hτ1 : τ < 1)
    (hγ1 : γ < 1) (R : FourStateRevenues) :
    (promoRevenue p D τ ℓ - p * D = p * D * promoRevenueChange τ ℓ) ∧
    (0 ≤ promoRevenueChange τ ℓ ↔ breakevenLift τ ≤ ℓ) ∧
    (promoRevenueChange τ ℓ < 0 ↔ ℓ < breakevenLift τ) ∧
    (0 < τ → 0 < ℓ → ℓ < breakevenLift τ → 0 < ℓ ∧ promoRevenueChange τ ℓ < 0) ∧
    (promoRevenueChange (1 / 5) (1 / 5) = -1 / 25 ∧ breakevenLift (1 / 5) = 1 / 4) ∧
    (salesRevenueEffect R < 0 → 0 < (fullImplFees R γ).f1 → 0 < competitionThreatEffect R) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hiff : 0 ≤ promoRevenueChange τ ℓ ↔ breakevenLift τ ≤ ℓ := by
    rw [promoRevenueChange, breakevenLift, div_le_iff₀ h1τ]
    constructor <;> intro h <;> linarith
  have hlt : promoRevenueChange τ ℓ < 0 ↔ ℓ < breakevenLift τ := by
    rw [← not_le, hiff, not_le]
  refine ⟨by rw [promoRevenue, promoRevenueChange]; ring, hiff, hlt,
    fun _ hℓ0 hℓb ↦ ⟨hℓ0, hlt.2 hℓb⟩,
    ⟨by rw [promoRevenueChange]; norm_num, by rw [breakevenLift]; norm_num⟩, ?_⟩
  intro hG hF
  rw [fullImplFees_f1] at hF
  have hsum : 0 < salesRevenueEffect R + competitionThreatEffect R :=
    pos_of_mul_pos_right hF (sub_nonneg.mpr hγ1.le)
  linarith

/-- Reduced-form MDC platform data value
`V_data^{MDC}(ψ, γ) = 2 * G^{MDC} + 2 * (1 - γ) * ψ * T^{MDC}` when share `ψ ∈ [0, 1]` of the
baseline exclusive-access threat `T^{MDC}` is available. -/
noncomputable def scaledThreatDataValue (v c ψ γ : ℝ) : ℝ :=
  2 * gMDC v c + 2 * (1 - γ) * (ψ * tMDC v c)

/-- Minimum threat share `ψ*(γ) = -G^{MDC} / [(1 - γ) * T^{MDC}]` required for nonnegative MDC
data value (`main.tex:857`). -/
noncomputable def threatAvailabilityThreshold (v c γ : ℝ) : ℝ :=
  -gMDC v c / ((1 - γ) * tMDC v c)

/-- Maximum commission rate `γ* = 1 + G^{MDC} / T^{MDC}` supporting MDC data provision under full
threat availability `ψ = 1`. -/
noncomputable def mdcCommissionThreshold (v c : ℝ) : ℝ :=
  1 + gMDC v c / tMDC v c

/-- **Threat availability and commission rate sensitivity** (`main.tex:853-868`):
1. At full threat availability `ψ = 1`, `scaledThreatDataValue v c 1 γ` equals
   `platformDataValue (mdcRevenues v c) γ`.
2. For `0 < v`, `0 < c`, and `γ < 1`, `0 ≤ scaledThreatDataValue v c ψ γ ↔`
   `threatAvailabilityThreshold v c γ ≤ ψ`, `0 < threatAvailabilityThreshold v c γ`, and
   `threatAvailabilityThreshold v c γ ≤ 1 ↔ γ ≤ mdcCommissionThreshold v c`.
3. When `mdcCommissionThreshold v c < γ < 1`, `scaledThreatDataValue v c ψ γ < 0` for all `ψ ≤ 1`.
4. At `benchmarkMarket` (`v = 0.73, c = 0.08, γ = 0.15`), `ψ* = 88580 / 90593` (`≈ 0.978`) and
   `γ* = 900 / 5329` (`≈ 0.169`). -/
theorem prop_threat_availability_sensitivity {v c γ ψ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hγ1 : γ < 1) :
    (scaledThreatDataValue v c 1 γ = platformDataValue (mdcRevenues v c) γ) ∧
    (0 ≤ scaledThreatDataValue v c ψ γ ↔ threatAvailabilityThreshold v c γ ≤ ψ) ∧
    (0 < threatAvailabilityThreshold v c γ) ∧
    (threatAvailabilityThreshold v c γ ≤ 1 ↔ γ ≤ mdcCommissionThreshold v c) ∧
    (mdcCommissionThreshold v c < γ → ψ ≤ 1 → scaledThreatDataValue v c ψ γ < 0) ∧
    (threatAvailabilityThreshold (73 / 100) (8 / 100) (15 / 100) = 88580 / 90593 ∧
      |threatAvailabilityThreshold (73 / 100) (8 / 100) (15 / 100) - 978 / 1000| ≤ 3 / 10000 ∧
      mdcCommissionThreshold (73 / 100) (8 / 100) = 900 / 5329 ∧
      |mdcCommissionThreshold (73 / 100) (8 / 100) - 169 / 1000| ≤ 2 / 10000) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have ht : 0 < tMDC v c := tMDC_pos hv hc
  have hg : gMDC v c < 0 := gMDC_neg hv hc
  have hden : 0 < (1 - γ) * tMDC v c := mul_pos h1γ ht
  have hiff : 0 ≤ scaledThreatDataValue v c ψ γ ↔ threatAvailabilityThreshold v c γ ≤ ψ := by
    rw [scaledThreatDataValue, threatAvailabilityThreshold, div_le_iff₀ hden]
    constructor <;> intro h <;> linarith
  have hpos : 0 < threatAvailabilityThreshold v c γ := div_pos (neg_pos.mpr hg) hden
  have hle1 : threatAvailabilityThreshold v c γ ≤ 1 ↔ γ ≤ mdcCommissionThreshold v c := by
    rw [threatAvailabilityThreshold, mdcCommissionThreshold, div_le_one hden]
    have hgam : γ ≤ 1 + gMDC v c / tMDC v c ↔ (γ - 1) * tMDC v c ≤ gMDC v c := by
      rw [← le_div_iff₀ ht]; constructor <;> intro h <;> linarith
    rw [hgam]; constructor <;> intro h <;> linarith
  have hneg_all : mdcCommissionThreshold v c < γ → ψ ≤ 1 → scaledThreatDataValue v c ψ γ < 0 := by
    intro hγ_gt hψ1
    rw [← not_le, hiff, not_le]
    exact lt_of_le_of_lt hψ1 (lt_of_not_ge (mt hle1.mp (not_le.mpr hγ_gt)))
  have hg_bm : gMDC (73 / 100) (8 / 100) = -4429 / 40000 := by
    rw [gMDC_def, rPPM_Ioc (by norm_num) (by norm_num), rNDC_lt_one (by norm_num)]; norm_num
  have ht_bm : tMDC (73 / 100) (8 / 100) = 5329 / 40000 := by
    rw [tMDC_def, rNDC_lt_one (by norm_num), rPNM2_lt (by norm_num)]; norm_num
  have hpsi_bm : threatAvailabilityThreshold (73 / 100) (8 / 100) (15 / 100) = 88580 / 90593 := by
    rw [threatAvailabilityThreshold, hg_bm, ht_bm]; norm_num
  have hgam_bm : mdcCommissionThreshold (73 / 100) (8 / 100) = 900 / 5329 := by
    rw [mdcCommissionThreshold, hg_bm, ht_bm]; norm_num
  refine ⟨?_, hiff, hpos, hle1, hneg_all, hpsi_bm, ?_, hgam_bm, ?_⟩
  · rw [scaledThreatDataValue, platformDataValue_def, gMDC_def, tMDC_def,
      salesRevenueEffect_def, competitionThreatEffect_def]
    simp only [mdcRevenues_rN, mdcRevenues_rB, mdcRevenues_rU]; ring
  · rw [hpsi_bm]; simp only [abs_le]; norm_num
  · rw [hgam_bm]; simp only [abs_le]; norm_num

end ConversionAndThreatDiagnostics

section IdentificationComparativeStatics

private lemma gVDDIQ_v09_c001_q01_neg :
    gVDDIQ (9 / 10) (1 / 100) (1 / 10)
      (vddIQSelectedPrice (9 / 10) (1 / 100) (1 / 10)) < 0 := by
  have hd : vddIQSelectedD (9 / 10) (1 / 100) (1 / 10) = 252 / 925 := by
    rw [vddIQSelectedD_of_lt (by norm_num)]; norm_num
  have hp : vddIQSelectedPrice (9 / 10) (1 / 100) (1 / 10) = 1721 / 3700 := by
    rw [vddIQSelectedPrice_of_lt (by norm_num)]; norm_num
  have hy : ndcDemand1 (9 / 10) (1721 / 3700) (1721 / 3700) = 1609 / 3700 := by
    rw [ndcDemand1_def]; norm_num
  have hdem : vddIQAnonDemand (9 / 10) (252 / 925) (1 / 10) (1721 / 3700) (1721 / 3700) =
      15489 / 37000 := by
    rw [vddIQAnonDemand_def, vddAnonDemand_def, hy, min_eq_right (by norm_num),
      max_eq_left (by norm_num : (1609 : ℝ) / 3700 - (1 - 252 / 925) ≤ 0)]
    norm_num
  have hr : rPPVIQ (9 / 10) (1 / 100) (1 / 10)
      (vddIQSelectedPrice (9 / 10) (1 / 100) (1 / 10)) = 27365533 / 136900000 := by
    rw [rPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd, hp, vddIQAnonRev_def, hdem]
    norm_num
  rw [gVDDIQ_def, hr, rNDC_lt_one (by norm_num)]
  norm_num

private lemma gVDDIQ_v09_c035_q01_pos :
    0 < gVDDIQ (9 / 10) (7 / 20) (1 / 10)
      (vddIQSelectedPrice (9 / 10) (7 / 20) (1 / 10)) := by
  have hd : vddIQSelectedD (9 / 10) (7 / 20) (1 / 10) = 9 / 20 := by
    rw [vddIQSelectedD_of_ge (by norm_num)]; norm_num
  have hp : vddIQSelectedPrice (9 / 10) (7 / 20) (1 / 10) = 9 / 20 := by
    rw [vddIQSelectedPrice_of_ge (by norm_num) (by norm_num)]; norm_num
  have hy : ndcDemand1 (9 / 10) (9 / 20) (9 / 20) = 9 / 20 := by
    rw [ndcDemand1_def]; norm_num
  have hdem : vddIQAnonDemand (9 / 10) (9 / 20) (1 / 10) (9 / 20) (9 / 20) = 9 / 20 := by
    rw [vddIQAnonDemand_def, vddAnonDemand_def, hy, min_self,
      max_eq_left (by norm_num : (9 : ℝ) / 20 - (1 - 9 / 20) ≤ 0)]
    norm_num
  have hr : rPPVIQ (9 / 10) (7 / 20) (1 / 10)
      (vddIQSelectedPrice (9 / 10) (7 / 20) (1 / 10)) = 811 / 4000 := by
    rw [rPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd, hp, vddIQAnonRev_def, hdem]
    norm_num
  rw [gVDDIQ_def, hr, rNDC_lt_one (by norm_num)]
  norm_num

private lemma gVDDIQ_v075_c001_q01_pos :
    0 < gVDDIQ (3 / 4) (1 / 100) (1 / 10)
      (vddIQSelectedPrice (3 / 4) (1 / 100) (1 / 10)) := by
  have hd : vddIQSelectedD (3 / 4) (1 / 100) (1 / 10) = 1143 / 3700 := by
    rw [vddIQSelectedD_of_lt (by norm_num)]; norm_num
  have hp : vddIQSelectedPrice (3 / 4) (1 / 100) (1 / 10) = 1451 / 3700 := by
    rw [vddIQSelectedPrice_of_lt (by norm_num)]; norm_num
  have hy : ndcDemand1 (3 / 4) (1451 / 3700) (1451 / 3700) = 1324 / 3700 := by
    rw [ndcDemand1_def]; norm_num
  have hdem : vddIQAnonDemand (3 / 4) (1143 / 3700) (1 / 10) (1451 / 3700) (1451 / 3700) =
      13059 / 37000 := by
    rw [vddIQAnonDemand_def, vddAnonDemand_def, hy, min_eq_right (by norm_num),
      max_eq_left (by norm_num : (1324 : ℝ) / 3700 - (1 - 1143 / 3700) ≤ 0)]
    norm_num
  have hr : rPPVIQ (3 / 4) (1 / 100) (1 / 10)
      (vddIQSelectedPrice (3 / 4) (1 / 100) (1 / 10)) = 19448458 / 136900000 := by
    rw [rPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd, hp, vddIQAnonRev_def, hdem]
    norm_num
  rw [gVDDIQ_def, hr, rNDC_lt_one (by norm_num)]
  norm_num

/-- **Non-monotonicity of `VDD-IQ` data-provision thresholds in privacy cost and valuation**
(`main.tex:871`):
1. Holding valuation `v = 0.9` and identification probability `q = 0.1` fixed, raising privacy cost
   from `c₁ = 0.01` to `c₂ = 0.35` switches `gVDDIQ` (and hence `platformDataValue`) from strictly
   negative to strictly positive, turning data provision from unprofitable to profitable.
2. Holding privacy cost `c = 0.01` and identification probability `q = 0.1` fixed, raising valuation
   from `v₁ = 0.75` to `v₂ = 0.9` switches `gVDDIQ` (and `platformDataValue`) from strictly
   positive to strictly negative, eliminating profitable data provision. -/
theorem prop_vddIQ_nonmonotone_threshold (γ : ℝ) :
    let p₁ := vddIQSelectedPrice (9 / 10) (1 / 100) (1 / 10)
    let p₂ := vddIQSelectedPrice (9 / 10) (7 / 20) (1 / 10)
    let p₃ := vddIQSelectedPrice (3 / 4) (1 / 100) (1 / 10)
    (gVDDIQ (9 / 10) (1 / 100) (1 / 10) p₁ < 0 ∧
      platformDataValue (vddIQRevenues (9 / 10) (1 / 100) (1 / 10) p₁) γ < 0 ∧
      ¬ vddIQProvides (9 / 10) (1 / 100) (1 / 10) p₁ ∧
      0 < gVDDIQ (9 / 10) (7 / 20) (1 / 10) p₂ ∧
      0 < platformDataValue (vddIQRevenues (9 / 10) (7 / 20) (1 / 10) p₂) γ ∧
      vddIQProvides (9 / 10) (7 / 20) (1 / 10) p₂) ∧
    (0 < gVDDIQ (3 / 4) (1 / 100) (1 / 10) p₃ ∧
      0 < platformDataValue (vddIQRevenues (3 / 4) (1 / 100) (1 / 10) p₃) γ ∧
      vddIQProvides (3 / 4) (1 / 100) (1 / 10) p₃ ∧
      gVDDIQ (9 / 10) (1 / 100) (1 / 10) p₁ < 0 ∧
      platformDataValue (vddIQRevenues (9 / 10) (1 / 100) (1 / 10) p₁) γ < 0 ∧
      ¬ vddIQProvides (9 / 10) (1 / 100) (1 / 10) p₁) := by
  dsimp only
  have h1 := gVDDIQ_v09_c001_q01_neg
  have h2 := gVDDIQ_v09_c035_q01_pos
  have h3 := gVDDIQ_v075_c001_q01_pos
  have hn1 : ¬ vddIQProvides (9 / 10) (1 / 100) (1 / 10)
      (vddIQSelectedPrice (9 / 10) (1 / 100) (1 / 10)) :=
    fun h ↦ not_le.mpr h1 ((vddIQProvides_iff _ _ _ _).1 h).2
  have hp2 : vddIQProvides (9 / 10) (7 / 20) (1 / 10)
      (vddIQSelectedPrice (9 / 10) (7 / 20) (1 / 10)) := by
    rw [vddIQProvides_iff,
      omegaPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hd : vddIQSelectedD (9 / 10) (7 / 20) (1 / 10) = 9 / 20 := by
      rw [vddIQSelectedD_of_ge (by norm_num)]; norm_num
    rw [hd]
    exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, h2.le⟩
  have hp3 : vddIQProvides (3 / 4) (1 / 100) (1 / 10)
      (vddIQSelectedPrice (3 / 4) (1 / 100) (1 / 10)) := by
    rw [vddIQProvides_iff,
      omegaPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hd : vddIQSelectedD (3 / 4) (1 / 100) (1 / 10) = 1143 / 3700 := by
      rw [vddIQSelectedD_of_lt (by norm_num)]; norm_num
    rw [hd]
    exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, h3.le⟩
  rw [platformDataValue_vddIQRevenues, platformDataValue_vddIQRevenues,
    platformDataValue_vddIQRevenues]
  exact ⟨⟨h1, by linarith, hn1, h2, by linarith, hp2⟩,
    ⟨h3, by linarith, hp3, h1, by linarith, hn1⟩⟩

/-- **Divergence of platform profit and consumer surplus under improving identification quality**
(`main.tex:871`): at `benchmarkMarket` (`v = 0.73`, `c = 0.08`,
`γ = 0.15`), increasing identification probability from `q₁ = 1 / 20` (`0.05`) to `q₂ = 3 / 38`
(`≈ 0.079`) strictly increases platform profit (`platformProfitVDDIQ`) while strictly reducing
consumer surplus (`csVDDIQ`) below its `q₁` and `NDC` levels, whereas further improvement to
`q₃ = 1` raises consumer surplus strictly above `NDC`. -/
theorem prop_vddIQ_platform_vs_cs_divergence :
    let v := benchmarkMarket.v
    let c := benchmarkMarket.c
    let γ := benchmarkMarket.γ
    let p₁ := vddIQSelectedPrice v c (1 / 20)
    let p₂ := vddIQSelectedPrice v c (3 / 38)
    let p₃ := vddIQSelectedPrice v c 1
    platformProfitNDC v γ < platformProfitVDDIQ v c (1 / 20) p₁ γ ∧
    platformProfitVDDIQ v c (1 / 20) p₁ γ < platformProfitVDDIQ v c (3 / 38) p₂ γ ∧
    csVDDIQ v c (3 / 38) p₂ < csVDDIQ v c (1 / 20) p₁ ∧
    csVDDIQ v c (1 / 20) p₁ < csNDC v ∧
    csNDC v < csVDDIQ v c 1 p₃ := by
  dsimp only
  simp only [benchmarkMarket_v, benchmarkMarket_c, benchmarkMarket_γ]
  have hd1 : vddIQSelectedD (73 / 100) (8 / 100) (1 / 20) = 247 / 700 := by
    rw [vddIQSelectedD_of_lt (by norm_num)]; norm_num
  have hp1 : vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 20) = 131 / 350 := by
    rw [vddIQSelectedPrice_of_lt (by norm_num)]; norm_num
  have hx1 : vddXHat (73 / 100) (8 / 100) (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 20)) =
      247 / 700 := by
    rw [hp1, vddXHat_def]; norm_num
  have hy1 : ndcDemand1 (73 / 100) (131 / 350) (131 / 350) = 249 / 700 := by
    rw [ndcDemand1_def]; norm_num
  have hdem1 : vddIQAnonDemand (73 / 100) (247 / 700) (1 / 20) (131 / 350) (131 / 350) =
      2489 / 7000 := by
    rw [vddIQAnonDemand_def, vddAnonDemand_def, hy1, min_eq_right (by norm_num),
      max_eq_left (by norm_num : (249 : ℝ) / 700 - (1 - 247 / 700) ≤ 0)]
    norm_num
  have hr1 : rPPVIQ (73 / 100) (8 / 100) (1 / 20)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 20)) = 1314845 / 9800000 := by
    rw [rPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd1, hp1, vddIQAnonRev_def, hdem1]
    norm_num
  have hg1 : gVDDIQ (73 / 100) (8 / 100) (1 / 20)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 20)) = 33 / 35000 := by
    rw [gVDDIQ_def, hr1, rNDC_lt_one (by norm_num)]; norm_num
  have hprov1 : vddIQProvides (73 / 100) (8 / 100) (1 / 20)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 20)) := by
    rw [vddIQProvides_iff,
      omegaPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd1]
    exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, by rw [hg1]; norm_num⟩
  have hcs1 : csVDDIQ (73 / 100) (8 / 100) (1 / 20)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (1 / 20)) = 1251037 / 9800000 := by
    rw [csVDDIQ_of_provides hprov1, csPPVIQ_def]; dsimp only
    rw [hx1, hp1, min_eq_left (by norm_num : (247 : ℝ) / 700 ≤ 1 / 2)]
    norm_num
  have hd2 : vddIQSelectedD (73 / 100) (8 / 100) (3 / 38) = 7 / 20 := by
    rw [vddIQSelectedD_of_ge (by norm_num)]; norm_num
  have hp2 : vddIQSelectedPrice (73 / 100) (8 / 100) (3 / 38) = 19 / 50 := by
    rw [vddIQSelectedPrice_of_Ico (by norm_num) (by norm_num)]; norm_num
  have hx2 : vddXHat (73 / 100) (8 / 100) (vddIQSelectedPrice (73 / 100) (8 / 100) (3 / 38)) =
      7 / 20 := by
    rw [hp2, vddXHat_def]; norm_num
  have hy2 : ndcDemand1 (73 / 100) (19 / 50) (19 / 50) = 7 / 20 := by
    rw [ndcDemand1_def]; norm_num
  have hdem2 : vddIQAnonDemand (73 / 100) (7 / 20) (3 / 38) (19 / 50) (19 / 50) = 7 / 20 := by
    rw [vddIQAnonDemand_def, vddAnonDemand_def, hy2, min_self,
      max_eq_left (by norm_num : (7 : ℝ) / 20 - (1 - 7 / 20) ≤ 0)]
    norm_num
  have hr2 : rPPVIQ (73 / 100) (8 / 100) (3 / 38)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (3 / 38)) = 10243 / 76000 := by
    rw [rPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd2, hp2, vddIQAnonRev_def, hdem2]
    norm_num
  have hg2 : gVDDIQ (73 / 100) (8 / 100) (3 / 38)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (3 / 38)) = 1179 / 760000 := by
    rw [gVDDIQ_def, hr2, rNDC_lt_one (by norm_num)]; norm_num
  have hprov2 : vddIQProvides (73 / 100) (8 / 100) (3 / 38)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (3 / 38)) := by
    rw [vddIQProvides_iff,
      omegaPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd2]
    exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, by rw [hg2]; norm_num⟩
  have hcs2 : csVDDIQ (73 / 100) (8 / 100) (3 / 38)
      (vddIQSelectedPrice (73 / 100) (8 / 100) (3 / 38)) = 1889 / 15200 := by
    rw [csVDDIQ_of_provides hprov2, csPPVIQ_def]; dsimp only
    rw [hx2, hp2, min_eq_left (by norm_num : (7 : ℝ) / 20 ≤ 1 / 2)]
    norm_num
  have hd3 : vddIQSelectedD (73 / 100) (8 / 100) 1 = 7 / 20 := by
    rw [vddIQSelectedD_of_ge (by norm_num)]; norm_num
  have hp3 : vddIQSelectedPrice (73 / 100) (8 / 100) 1 = 19 / 50 := by
    rw [vddIQSelectedPrice_of_Ico (by norm_num) (by norm_num)]; norm_num
  have hx3 : vddXHat (73 / 100) (8 / 100) (vddIQSelectedPrice (73 / 100) (8 / 100) 1) =
      7 / 20 := by
    rw [hp3, vddXHat_def]; norm_num
  have hy3 : ndcDemand1 (73 / 100) (19 / 50) (19 / 50) = 7 / 20 := by
    rw [ndcDemand1_def]; norm_num
  have hdem3 : vddIQAnonDemand (73 / 100) (7 / 20) 1 (19 / 50) (19 / 50) = 7 / 20 := by
    rw [vddIQAnonDemand_def, vddAnonDemand_def, hy3, min_self,
      max_eq_left (by norm_num : (7 : ℝ) / 20 - (1 - 7 / 20) ≤ 0)]
    norm_num
  have hr3 : rPPVIQ (73 / 100) (8 / 100) 1
      (vddIQSelectedPrice (73 / 100) (8 / 100) 1) = 311 / 2000 := by
    rw [rPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd3, hp3, vddIQAnonRev_def, hdem3]
    norm_num
  have hprov3 : vddIQProvides (73 / 100) (8 / 100) 1
      (vddIQSelectedPrice (73 / 100) (8 / 100) 1) := by
    rw [vddIQProvides_iff,
      omegaPPVIQ_of_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hd3]
    exact ⟨⟨1 / 2, by norm_num, by norm_num⟩,
      by rw [gVDDIQ_def, hr3, rNDC_lt_one (by norm_num)]; norm_num⟩
  have hcs3 : csVDDIQ (73 / 100) (8 / 100) 1
      (vddIQSelectedPrice (73 / 100) (8 / 100) 1) = 29 / 200 := by
    rw [csVDDIQ_of_provides hprov3, csPPVIQ_def]; dsimp only
    rw [hx3, hp3, min_eq_left (by norm_num : (7 : ℝ) / 20 ≤ 1 / 2)]
    norm_num
  have hcs_ndc : csNDC (73 / 100) = 5329 / 40000 := by rw [csNDC_lt_one (by norm_num)]; norm_num
  rw [platformProfitVDDIQ_of_provides hprov1, platformProfitVDDIQ_of_provides hprov2, hg1, hg2,
    hcs1, hcs2, hcs3, hcs_ndc]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end IdentificationComparativeStatics

end Papers.arxiv_2610_22864

end
