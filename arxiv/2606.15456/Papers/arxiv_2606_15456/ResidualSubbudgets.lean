module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Finite-Window Computational
   Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects", arXiv:2606.15456 (v1),
   https://arxiv.org/abs/2606.15456. Original paper copyright (c) 2026 Runlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15456.EnhancedTailTransfer

/-!
# Finite-Window Residual Sub-Budgets and Assembled Enhanced-Tail Ledger Criterion

This module formalizes the enhanced-tail same-gauge representative selector, the four explicit
finite-window residual sub-budgets (chart mismatch, localization leakage, adjacent-scale
reproduction drift, and gate/tax mismatch) together with their affine variants and ledger
contributions, and the assembled enhanced-tail residual-budget criterion from Runlong Yu,
*Finite-Window Computational Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects*
(`arXiv:2606.15456v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.15456».IsEnhancedTailSelector`,
  `Papers.«arxiv-2606.15456».enhanced_tail_selector_core_bound`: approximate enhanced-tail
  same-gauge representative selector and core norm control.
- `Papers.«arxiv-2606.15456».chartResidualO`, `Papers.«arxiv-2606.15456».chartResidualRep`,
  `Papers.«arxiv-2606.15456».chartResidualTax`, `Papers.«arxiv-2606.15456».chartResidualTail`,
  `Papers.«arxiv-2606.15456».totalChartResidual`, `Papers.«arxiv-2606.15456».chartSlope`,
  `Papers.«arxiv-2606.15456».componentwise_chart_residual_bounds`,
  `Papers.«arxiv-2606.15456».chart_residual_subbudget_enhanced_tail`,
  `Papers.«arxiv-2606.15456».affine_chart_residual_variant`,
  `Papers.«arxiv-2606.15456».chart_contribution_enhanced_tail_ledger`: chart mismatch operators,
  residuals, linear and affine sub-budgets, and ledger specialization.
- `Papers.«arxiv-2606.15456».locLeakageEn`, `Papers.«arxiv-2606.15456».locLeakageFlux`,
  `Papers.«arxiv-2606.15456».locLeakagePrs`, `Papers.«arxiv-2606.15456».locLeakageMom`,
  `Papers.«arxiv-2606.15456».totalLocLeakage`, `Papers.«arxiv-2606.15456».locLeakageSlope`,
  `Papers.«arxiv-2606.15456».componentwise_loc_leakage_bounds`,
  `Papers.«arxiv-2606.15456».loc_leakage_subbudget_enhanced_tail`,
  `Papers.«arxiv-2606.15456».affine_loc_leakage_variant`,
  `Papers.«arxiv-2606.15456».loc_contribution_enhanced_tail_ledger`: localization leakage
  sub-budget and ledger specialization.
- `Papers.«arxiv-2606.15456».repDriftComponent`, `Papers.«arxiv-2606.15456».totalRepDrift`,
  `Papers.«arxiv-2606.15456».repDriftSlope`,
  `Papers.«arxiv-2606.15456».componentwise_rep_drift_bounds`,
  `Papers.«arxiv-2606.15456».rep_drift_subbudget_enhanced_tail`,
  `Papers.«arxiv-2606.15456».affine_rep_drift_variant`,
  `Papers.«arxiv-2606.15456».rep_contribution_enhanced_tail_ledger`: adjacent-scale reproduction
  drift sub-budget and ledger specialization.
- `Papers.«arxiv-2606.15456».gateMismatchDet`, `Papers.«arxiv-2606.15456».gateMismatchTax`,
  `Papers.«arxiv-2606.15456».gateMismatchSlack`, `Papers.«arxiv-2606.15456».totalGateMismatch`,
  `Papers.«arxiv-2606.15456».gateMismatchSlope`,
  `Papers.«arxiv-2606.15456».componentwise_gate_mismatch_bounds`,
  `Papers.«arxiv-2606.15456».gate_mismatch_subbudget_enhanced_tail`,
  `Papers.«arxiv-2606.15456».affine_gate_mismatch_variant`,
  `Papers.«arxiv-2606.15456».gate_contribution_enhanced_tail_ledger`: gate/tax mismatch sub-budget
  and ledger specialization.
- `Papers.«arxiv-2606.15456».assembled_enhanced_tail_residual_budget`: assembled six-component
  enhanced-tail residual budget criterion.

## Source correspondence

- `\label{subsec:chart-residual-subbudget-enhanced-tail}`,
  `\label{ass:enhanced-tail-same-gauge-selector}`: `IsEnhancedTailSelector`
- `\label{def:finite-window-chart-residual-operators}`,
  `\label{def:component-chart-residuals}`: `chartResidualO`, `chartResidualRep`,
  `chartResidualTax`, `chartResidualTail`, `totalChartResidual`
- `\label{lem:componentwise-chart-residual-bounds}`: `componentwise_chart_residual_bounds`
- `\label{lem:enhanced-tail-selector-core-bound}`: `enhanced_tail_selector_core_bound`
- `\label{prop:chart-residual-subbudget-enhanced-tail}`: `chartSlope`,
  `chart_residual_subbudget_enhanced_tail`, `chart_residual_subbudget_zero_sel`
- `\label{prop:affine-chart-residual-variant}`: `affine_chart_residual_variant`
- `\label{cor:chart-contribution-enhanced-tail-ledger}`: `chart_contribution_enhanced_tail_ledger`
- `\label{subsec:localization-leakage-subbudget-enhanced-tail}`,
  `\label{def:finite-window-localization-leakage-operators}`,
  `\label{def:localization-leakage-residuals}`: `locLeakageEn`, `locLeakageFlux`, `locLeakagePrs`,
  `locLeakageMom`, `totalLocLeakage`
- `\label{lem:componentwise-localization-leakage-bounds}`: `componentwise_loc_leakage_bounds`
- `\label{prop:localization-leakage-subbudget-enhanced-tail}`: `locLeakageSlope`,
  `loc_leakage_subbudget_enhanced_tail`, `loc_leakage_subbudget_zero_sel`
- `\label{prop:affine-localization-leakage-variant}`: `affine_loc_leakage_variant`
- `\label{cor:localization-contribution-enhanced-tail-ledger}`:
  `loc_contribution_enhanced_tail_ledger`
- `\label{subsec:reproduction-drift-subbudget-enhanced-tail}`,
  `\label{def:finite-window-reproduction-drift-operators}`,
  `\label{def:reproduction-drift-residuals}`: `repDriftComponent`, `totalRepDrift`
- `\label{lem:componentwise-reproduction-drift-bounds}`: `repDriftSlope`,
  `componentwise_rep_drift_bounds`
- `\label{prop:reproduction-drift-subbudget-enhanced-tail}`:
  `rep_drift_subbudget_enhanced_tail`, `rep_drift_subbudget_zero_sel`
- `\label{prop:affine-reproduction-drift-variant}`: `affine_rep_drift_variant`
- `\label{cor:reproduction-contribution-enhanced-tail-ledger}`:
  `rep_contribution_enhanced_tail_ledger`
- `\label{subsec:gate-tax-mismatch-subbudget-enhanced-tail}`,
  `\label{def:finite-window-gate-tax-mismatch-operators}`,
  `\label{def:gate-tax-mismatch-residuals}`: `gateMismatchDet`, `gateMismatchTax`,
  `gateMismatchSlack`, `totalGateMismatch`
- `\label{lem:componentwise-gate-tax-mismatch-bounds}`: `componentwise_gate_mismatch_bounds`
- `\label{prop:gate-tax-mismatch-subbudget-enhanced-tail}`: `gateMismatchSlope`,
  `gate_mismatch_subbudget_enhanced_tail`, `gate_mismatch_subbudget_zero_sel`
- `\label{prop:affine-gate-tax-mismatch-variant}`: `affine_gate_mismatch_variant`
- `\label{cor:gate-tax-contribution-enhanced-tail-ledger}`: `gate_contribution_enhanced_tail_ledger`
- `\label{subsec:assembled-enhanced-tail-residual-budget-criterion}`,
  `\label{cor:assembled-finite-window-enhanced-tail-residual-budget}`:
  `assembled_enhanced_tail_residual_budget`
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15456

/-! ### 1. Enhanced-Tail Same-Gauge Selector and Chart Residual Sub-Budget -/

section ChartSubbudget

variable {Λ : Finset ℤ} {F : ℤ → Type*}
  [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  {Dcl Yobs Iloc Yharm YchartO YchartRep YchartTax YchartTail : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
  [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
  [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
  [NormedAddCommGroup YchartO] [NormedSpace ℝ YchartO]
  [NormedAddCommGroup YchartRep] [NormedSpace ℝ YchartRep]
  [NormedAddCommGroup YchartTax] [NormedSpace ℝ YchartTax]
  [NormedAddCommGroup YchartTail] [NormedSpace ℝ YchartTail]
  {Kcl : Submodule ℝ Dcl}

/-- Enhanced-tail same-gauge representative selector `ζsel : Iloc → ↥Γint` nearly attaining
`combinedTailEnhancedDist` within additive selector defect `δsel ≥ 0`. -/
structure IsEnhancedTailSelector (Γint : Submodule ℝ Iloc)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm)
    (αproj αharm : ℝ) (ζsel : Iloc → ↥Γint) (δsel : ℝ) : Prop where
  /-- Nonnegativity of `αproj`. -/
  αproj_nonneg : 0 ≤ αproj
  /-- Nonnegativity of `αharm`. -/
  αharm_nonneg : 0 ≤ αharm
  /-- Nonnegativity of the selector defect `δsel`. -/
  δsel_nonneg : 0 ≤ δsel
  /-- Approximate minimizer bound along `D - ζsel D`. -/
  sel_le : ∀ D : Iloc,
    ‖D - (ζsel D : Iloc)‖ + αproj * projTailSize Pcl Ucl Rcl D (ζsel D : Iloc) +
      αharm * harmTailSize Jharm Piharm pharm D (ζsel D : Iloc) ≤
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + δsel

/-- Any exact minimizer from `IsSameGaugeEnhancedTailCompat` induces `IsEnhancedTailSelector` with
zero selector defect `δsel = 0`. -/
theorem IsSameGaugeEnhancedTailCompat.toIsEnhancedTailSelector
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm etaCore DeltaCore : ℝ}
    {ζsel : Iloc → ↥Γint}
    (h : IsSameGaugeEnhancedTailCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      αproj αharm etaCore DeltaCore ζsel) :
    IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel 0 where
  αproj_nonneg := h.αproj_pos.le
  αharm_nonneg := h.αharm_pos.le
  δsel_nonneg := le_rfl
  sel_le D := by rw [add_zero, ← h.attains_dist D]

/-- Enhanced-tail selector bound for the selected core norm `‖D - ζsel D‖`. -/
theorem enhanced_tail_selector_core_bound
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    (D : Iloc) :
    ‖D - (ζsel D : Iloc)‖ ≤
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + δsel := by
  have hle := hsel.sel_le D
  have hp := mul_nonneg hsel.αproj_nonneg (projTailSize_nonneg Pcl Ucl Rcl D (ζsel D : Iloc))
  have hh := mul_nonneg hsel.αharm_nonneg (harmTailSize_nonneg Jharm Piharm pharm D (ζsel D : Iloc))
  linarith

/-- Observation-coordinate chart mismatch residual $\mathcal{R}_{\mathrm{chart}}^O(\mathcal{D}) =
\|K_{\mathrm{chart}}^O(\mathcal{D} - \zeta_\ast(\mathcal{D}))\|$. -/
def chartResidualO {Γint : Submodule ℝ Iloc} (KO : Iloc →L[ℝ] YchartO)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖KO (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `chartResidualO`. -/
theorem chartResidualO_def {Γint : Submodule ℝ Iloc} (KO : Iloc →L[ℝ] YchartO)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    chartResidualO KO ζsel D = ‖KO (D - (ζsel D : Iloc))‖ := by rfl

/-- Reproduction-coordinate chart mismatch residual
$\mathcal{R}_{\mathrm{chart}}^{\mathrm{Rep}}(\mathcal{D}) =
\|K_{\mathrm{chart}}^{\mathrm{Rep}}(\mathcal{D} - \zeta_\ast(\mathcal{D}))\|$. -/
def chartResidualRep {Γint : Submodule ℝ Iloc} (KRep : Iloc →L[ℝ] YchartRep)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖KRep (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `chartResidualRep`. -/
theorem chartResidualRep_def {Γint : Submodule ℝ Iloc} (KRep : Iloc →L[ℝ] YchartRep)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    chartResidualRep KRep ζsel D = ‖KRep (D - (ζsel D : Iloc))‖ := by rfl

/-- Tax-coordinate chart mismatch residual
$\mathcal{R}_{\mathrm{chart}}^{\mathrm{Tax}}(\mathcal{D}) =
\|K_{\mathrm{chart}}^{\mathrm{Tax}}(\mathcal{D} - \zeta_\ast(\mathcal{D}))\|$. -/
def chartResidualTax {Γint : Submodule ℝ Iloc} (KTax : Iloc →L[ℝ] YchartTax)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖KTax (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `chartResidualTax`. -/
theorem chartResidualTax_def {Γint : Submodule ℝ Iloc} (KTax : Iloc →L[ℝ] YchartTax)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    chartResidualTax KTax ζsel D = ‖KTax (D - (ζsel D : Iloc))‖ := by rfl

/-- Pressure-tail chart mismatch residual
$\mathcal{R}_{\mathrm{chart}}^{\mathrm{Tail}}(\mathcal{D}) =
\|K_{\mathrm{chart}}^{\mathrm{Tail}}(\mathcal{D} - \zeta_\ast(\mathcal{D}))\|$. -/
def chartResidualTail {Γint : Submodule ℝ Iloc} (KTail : Iloc →L[ℝ] YchartTail)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖KTail (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `chartResidualTail`. -/
theorem chartResidualTail_def {Γint : Submodule ℝ Iloc} (KTail : Iloc →L[ℝ] YchartTail)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    chartResidualTail KTail ζsel D = ‖KTail (D - (ζsel D : Iloc))‖ := by rfl

/-- Total finite-window chart residual $\mathcal{R}_{\mathrm{chart}}(\mathcal{D})$. -/
def totalChartResidual {Γint : Submodule ℝ Iloc} (KO : Iloc →L[ℝ] YchartO)
    (KRep : Iloc →L[ℝ] YchartRep) (KTax : Iloc →L[ℝ] YchartTax)
    (KTail : Iloc →L[ℝ] YchartTail) (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  chartResidualO KO ζsel D + chartResidualRep KRep ζsel D +
    chartResidualTax KTax ζsel D + chartResidualTail KTail ζsel D

/-- Unfolding identity for `totalChartResidual`. -/
theorem totalChartResidual_def {Γint : Submodule ℝ Iloc} (KO : Iloc →L[ℝ] YchartO)
    (KRep : Iloc →L[ℝ] YchartRep) (KTax : Iloc →L[ℝ] YchartTax)
    (KTail : Iloc →L[ℝ] YchartTail) (ζsel : Iloc → ↥Γint) (D : Iloc) :
    totalChartResidual KO KRep KTax KTail ζsel D =
      chartResidualO KO ζsel D + chartResidualRep KRep ζsel D +
        chartResidualTax KTax ζsel D + chartResidualTail KTail ζsel D := by rfl

/-- Nonnegativity of `totalChartResidual`. -/
theorem totalChartResidual_nonneg {Γint : Submodule ℝ Iloc} (KO : Iloc →L[ℝ] YchartO)
    (KRep : Iloc →L[ℝ] YchartRep) (KTax : Iloc →L[ℝ] YchartTax)
    (KTail : Iloc →L[ℝ] YchartTail) (ζsel : Iloc → ↥Γint) (D : Iloc) :
    0 ≤ totalChartResidual KO KRep KTax KTail ζsel D := by
  rw [totalChartResidual_def, chartResidualO_def, chartResidualRep_def, chartResidualTax_def,
    chartResidualTail_def]
  positivity

/-- Combined operator-norm slope $C_{\mathrm{chart}} = \|K^O\| + \|K^{\mathrm{Rep}}\| +
\|K^{\mathrm{Tax}}\| + \|K^{\mathrm{Tail}}\|$. -/
def chartSlope (KO : Iloc →L[ℝ] YchartO) (KRep : Iloc →L[ℝ] YchartRep)
    (KTax : Iloc →L[ℝ] YchartTax) (KTail : Iloc →L[ℝ] YchartTail) : ℝ :=
  ‖KO‖ + ‖KRep‖ + ‖KTax‖ + ‖KTail‖

/-- Unfolding identity for `chartSlope`. -/
theorem chartSlope_def (KO : Iloc →L[ℝ] YchartO) (KRep : Iloc →L[ℝ] YchartRep)
    (KTax : Iloc →L[ℝ] YchartTax) (KTail : Iloc →L[ℝ] YchartTail) :
    chartSlope KO KRep KTax KTail = ‖KO‖ + ‖KRep‖ + ‖KTax‖ + ‖KTail‖ := by rfl

/-- Nonnegativity of `chartSlope`. -/
theorem chartSlope_nonneg (KO : Iloc →L[ℝ] YchartO) (KRep : Iloc →L[ℝ] YchartRep)
    (KTax : Iloc →L[ℝ] YchartTax) (KTail : Iloc →L[ℝ] YchartTail) :
    0 ≤ chartSlope KO KRep KTax KTail := by
  rw [chartSlope_def]; positivity

/-- Componentwise operator-norm bounds for the four chart mismatch residuals. -/
theorem componentwise_chart_residual_bounds {Γint : Submodule ℝ Iloc}
    (KO : Iloc →L[ℝ] YchartO) (KRep : Iloc →L[ℝ] YchartRep)
    (KTax : Iloc →L[ℝ] YchartTax) (KTail : Iloc →L[ℝ] YchartTail)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    chartResidualO KO ζsel D ≤ ‖KO‖ * ‖D - (ζsel D : Iloc)‖ ∧
    chartResidualRep KRep ζsel D ≤ ‖KRep‖ * ‖D - (ζsel D : Iloc)‖ ∧
    chartResidualTax KTax ζsel D ≤ ‖KTax‖ * ‖D - (ζsel D : Iloc)‖ ∧
    chartResidualTail KTail ζsel D ≤ ‖KTail‖ * ‖D - (ζsel D : Iloc)‖ :=
  ⟨KO.le_opNorm _, KRep.le_opNorm _, KTax.le_opNorm _, KTail.le_opNorm _⟩

/-- Chart residual sub-budget in the combined enhanced-tail geometry with slope `chartSlope` and
additive loss `chartSlope * δsel`. -/
theorem chart_residual_subbudget_enhanced_tail
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    (KO : Iloc →L[ℝ] YchartO) (KRep : Iloc →L[ℝ] YchartRep)
    (KTax : Iloc →L[ℝ] YchartTax) (KTail : Iloc →L[ℝ] YchartTail) (D : Iloc) :
    totalChartResidual KO KRep KTax KTail ζsel D ≤
      chartSlope KO KRep KTax KTail *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
      chartSlope KO KRep KTax KTail * δsel := by
  obtain ⟨hO, hRep, hTax, hTail⟩ :=
    componentwise_chart_residual_bounds KO KRep KTax KTail ζsel D
  have hsum : totalChartResidual KO KRep KTax KTail ζsel D ≤
      chartSlope KO KRep KTax KTail * ‖D - (ζsel D : Iloc)‖ := by
    rw [totalChartResidual_def, chartSlope_def]; linarith
  have hcore := enhanced_tail_selector_core_bound hsel D
  have hm := mul_le_mul_of_nonneg_left hcore (chartSlope_nonneg KO KRep KTax KTail)
  linarith

/-- Exact-minimizer specialization (`δsel = 0`) of `chart_residual_subbudget_enhanced_tail` with
zero additive chart slack. -/
theorem chart_residual_subbudget_zero_sel
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ} {ζsel : Iloc → ↥Γint}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel 0)
    (KO : Iloc →L[ℝ] YchartO) (KRep : Iloc →L[ℝ] YchartRep)
    (KTax : Iloc →L[ℝ] YchartTax) (KTail : Iloc →L[ℝ] YchartTail) (D : Iloc) :
    totalChartResidual KO KRep KTax KTail ζsel D ≤
      chartSlope KO KRep KTax KTail *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D := by
  simpa using chart_residual_subbudget_enhanced_tail hsel KO KRep KTax KTail D

/-- Affine chart residual sub-budget variant when each of the four component chart residuals
satisfies an affine bound in `‖D - ζsel D‖`. -/
theorem affine_chart_residual_variant
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    {KO : Iloc →L[ℝ] YchartO} {KRep : Iloc →L[ℝ] YchartRep}
    {KTax : Iloc →L[ℝ] YchartTax} {KTail : Iloc →L[ℝ] YchartTail}
    {CO CRep CTax CTail ΔO ΔRep ΔTax ΔTail : ℝ}
    (hCO : 0 ≤ CO) (hCRep : 0 ≤ CRep) (hCTax : 0 ≤ CTax) (hCTail : 0 ≤ CTail)
    (hO : ∀ D : Iloc, chartResidualO KO ζsel D ≤ CO * ‖D - (ζsel D : Iloc)‖ + ΔO)
    (hRep : ∀ D : Iloc, chartResidualRep KRep ζsel D ≤ CRep * ‖D - (ζsel D : Iloc)‖ + ΔRep)
    (hTax : ∀ D : Iloc, chartResidualTax KTax ζsel D ≤ CTax * ‖D - (ζsel D : Iloc)‖ + ΔTax)
    (hTail : ∀ D : Iloc, chartResidualTail KTail ζsel D ≤ CTail * ‖D - (ζsel D : Iloc)‖ + ΔTail)
    (D : Iloc) :
    totalChartResidual KO KRep KTax KTail ζsel D ≤
      (CO + CRep + CTax + CTail) *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
      ((CO + CRep + CTax + CTail) * δsel + ΔO + ΔRep + ΔTax + ΔTail) := by
  have hsum : totalChartResidual KO KRep KTax KTail ζsel D ≤
      (CO + CRep + CTax + CTail) * ‖D - (ζsel D : Iloc)‖ + (ΔO + ΔRep + ΔTax + ΔTail) := by
    rw [totalChartResidual_def]
    have := hO D; have := hRep D; have := hTax D; have := hTail D
    linarith
  have hm := mul_le_mul_of_nonneg_left (enhanced_tail_selector_core_bound hsel D)
    (by linarith : 0 ≤ CO + CRep + CTax + CTail)
  linarith

/-- Specialization of `enhanced_tail_residual_budget_from_subbudgets` supplying the chart slot via
`affine_chart_residual_variant` (covering the purely linear operator-norm case at `Δ* = 0`). -/
theorem chart_contribution_enhanced_tail_ledger
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, F k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rstep : ∀ k, F k →ₗ[ℝ] F (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm etaCore DeltaCore : ℝ}
    {Θ : Iloc → ↥Kcl} {Mloc : Iloc → ℝ} {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    {KO : Iloc →L[ℝ] YchartO} {KRep : Iloc →L[ℝ] YchartRep}
    {KTax : Iloc →L[ℝ] YchartTax} {KTail : Iloc →L[ℝ] YchartTail}
    {CO CRep CTax CTail ΔO ΔRep ΔTax ΔTail : ℝ}
    {Rloc Rrep Rgate : Iloc → ℝ}
    {etaLoc etaRep etaGate DeltaLoc DeltaRep DeltaGate : ℝ}
    (hcore : IsSameGaugeEnhancedTailCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      αproj αharm etaCore DeltaCore ζsel)
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    (hCO : 0 ≤ CO) (hCRep : 0 ≤ CRep) (hCTax : 0 ≤ CTax) (hCTail : 0 ≤ CTail)
    (hΔO : 0 ≤ ΔO) (hΔRep : 0 ≤ ΔRep) (hΔTax : 0 ≤ ΔTax) (hΔTail : 0 ≤ ΔTail)
    (hO : ∀ D, chartResidualO KO ζsel D ≤ CO * ‖D - (ζsel D : Iloc)‖ + ΔO)
    (hRep : ∀ D, chartResidualRep KRep ζsel D ≤ CRep * ‖D - (ζsel D : Iloc)‖ + ΔRep)
    (hTax : ∀ D, chartResidualTax KTax ζsel D ≤ CTax * ‖D - (ζsel D : Iloc)‖ + ΔTax)
    (hTail : ∀ D, chartResidualTail KTail ζsel D ≤ CTail * ‖D - (ζsel D : Iloc)‖ + ΔTail)
    (hRloc_nn : ∀ D, 0 ≤ Rloc D) (hRrep_nn : ∀ D, 0 ≤ Rrep D) (hRgate_nn : ∀ D, 0 ≤ Rgate D)
    (hetaLoc : 0 ≤ etaLoc) (hetaRep : 0 ≤ etaRep) (hetaGate : 0 ≤ etaGate)
    (hDeltaLoc : 0 ≤ DeltaLoc) (hDeltaRep : 0 ≤ DeltaRep) (hDeltaGate : 0 ≤ DeltaGate)
    (hdet : ∀ D, compDetectorSize coordEquiv Ocl Rstep tax CR CT (Θ D) ≤
      Mloc D + decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        (totalChartResidual KO KRep KTax KTail ζsel) Rloc Rrep Rgate D)
    (hloc : ∀ D, Rloc D ≤ etaLoc *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaLoc)
    (hrep : ∀ D, Rrep D ≤ etaRep *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaRep)
    (hgate : ∀ D, Rgate D ≤ etaGate *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaGate) :
    IsEnhancedTailResidualBudget Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm
      (decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        (totalChartResidual KO KRep KTax KTail ζsel) Rloc Rrep Rgate)
      (decTailSlope etaCore αproj αharm (CO + CRep + CTax + CTail) etaLoc etaRep etaGate)
      (decTailLoss DeltaCore
        ((CO + CRep + CTax + CTail) * δsel + ΔO + ΔRep + ΔTax + ΔTail)
        DeltaLoc DeltaRep DeltaGate) := by
  have hetaC : 0 ≤ CO + CRep + CTax + CTail := by linarith
  have hDeltaC : 0 ≤ (CO + CRep + CTax + CTail) * δsel + ΔO + ΔRep + ΔTax + ΔTail := by
    have := mul_nonneg hetaC hsel.δsel_nonneg; linarith
  exact (enhanced_tail_residual_budget_from_subbudgets hcore
    { Rchart_nonneg := totalChartResidual_nonneg KO KRep KTax KTail ζsel
      Rloc_nonneg := hRloc_nn
      Rrep_nonneg := hRrep_nn
      Rgate_nonneg := hRgate_nn
      etaChart_nonneg := hetaC
      etaLoc_nonneg := hetaLoc
      etaRep_nonneg := hetaRep
      etaGate_nonneg := hetaGate
      DeltaChart_nonneg := hDeltaC
      DeltaLoc_nonneg := hDeltaLoc
      DeltaRep_nonneg := hDeltaRep
      DeltaGate_nonneg := hDeltaGate
      detector_comparison := hdet
      chart_bound := affine_chart_residual_variant hsel hCO hCRep hCTax hCTail hO hRep hTax hTail
      loc_bound := hloc
      rep_bound := hrep
      gate_bound := hgate }).2

end ChartSubbudget

/-! ### 2. Localization Leakage Sub-Budget -/

section LocalizationSubbudget

variable {Λ : Finset ℤ} {F : ℤ → Type*}
  [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  {Dcl Yobs Iloc Yharm YlocEn YlocFlux YlocPrs YlocMom : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
  [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
  [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
  [NormedAddCommGroup YlocEn] [NormedSpace ℝ YlocEn]
  [NormedAddCommGroup YlocFlux] [NormedSpace ℝ YlocFlux]
  [NormedAddCommGroup YlocPrs] [NormedSpace ℝ YlocPrs]
  [NormedAddCommGroup YlocMom] [NormedSpace ℝ YlocMom]
  {Kcl : Submodule ℝ Dcl}

/-- Energy/trace localization leakage residual $\mathcal{R}_{\mathrm{loc}}^{\mathrm{en}}$. -/
def locLeakageEn {Γint : Submodule ℝ Iloc} (Ken : Iloc →L[ℝ] YlocEn)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖Ken (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `locLeakageEn`. -/
theorem locLeakageEn_def {Γint : Submodule ℝ Iloc} (Ken : Iloc →L[ℝ] YlocEn)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    locLeakageEn Ken ζsel D = ‖Ken (D - (ζsel D : Iloc))‖ := by rfl

/-- Cutoff-flux localization leakage residual $\mathcal{R}_{\mathrm{loc}}^{\mathrm{flux}}$. -/
def locLeakageFlux {Γint : Submodule ℝ Iloc} (Kflux : Iloc →L[ℝ] YlocFlux)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖Kflux (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `locLeakageFlux`. -/
theorem locLeakageFlux_def {Γint : Submodule ℝ Iloc} (Kflux : Iloc →L[ℝ] YlocFlux)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    locLeakageFlux Kflux ζsel D = ‖Kflux (D - (ζsel D : Iloc))‖ := by rfl

/-- Pressure localization leakage residual $\mathcal{R}_{\mathrm{loc}}^{\mathrm{prs}}$. -/
def locLeakagePrs {Γint : Submodule ℝ Iloc} (Kprs : Iloc →L[ℝ] YlocPrs)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖Kprs (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `locLeakagePrs`. -/
theorem locLeakagePrs_def {Γint : Submodule ℝ Iloc} (Kprs : Iloc →L[ℝ] YlocPrs)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    locLeakagePrs Kprs ζsel D = ‖Kprs (D - (ζsel D : Iloc))‖ := by rfl

/-- Momentum localization leakage residual $\mathcal{R}_{\mathrm{loc}}^{\mathrm{mom}}$. -/
def locLeakageMom {Γint : Submodule ℝ Iloc} (Kmom : Iloc →L[ℝ] YlocMom)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖Kmom (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `locLeakageMom`. -/
theorem locLeakageMom_def {Γint : Submodule ℝ Iloc} (Kmom : Iloc →L[ℝ] YlocMom)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    locLeakageMom Kmom ζsel D = ‖Kmom (D - (ζsel D : Iloc))‖ := by rfl

/-- Total localization leakage residual $\mathcal{R}_{\mathrm{loc}}(\mathcal{D})$. -/
def totalLocLeakage {Γint : Submodule ℝ Iloc} (Ken : Iloc →L[ℝ] YlocEn)
    (Kflux : Iloc →L[ℝ] YlocFlux) (Kprs : Iloc →L[ℝ] YlocPrs)
    (Kmom : Iloc →L[ℝ] YlocMom) (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  locLeakageEn Ken ζsel D + locLeakageFlux Kflux ζsel D +
    locLeakagePrs Kprs ζsel D + locLeakageMom Kmom ζsel D

/-- Unfolding identity for `totalLocLeakage`. -/
theorem totalLocLeakage_def {Γint : Submodule ℝ Iloc} (Ken : Iloc →L[ℝ] YlocEn)
    (Kflux : Iloc →L[ℝ] YlocFlux) (Kprs : Iloc →L[ℝ] YlocPrs)
    (Kmom : Iloc →L[ℝ] YlocMom) (ζsel : Iloc → ↥Γint) (D : Iloc) :
    totalLocLeakage Ken Kflux Kprs Kmom ζsel D =
      locLeakageEn Ken ζsel D + locLeakageFlux Kflux ζsel D +
        locLeakagePrs Kprs ζsel D + locLeakageMom Kmom ζsel D := by rfl

/-- Nonnegativity of `totalLocLeakage`. -/
theorem totalLocLeakage_nonneg {Γint : Submodule ℝ Iloc} (Ken : Iloc →L[ℝ] YlocEn)
    (Kflux : Iloc →L[ℝ] YlocFlux) (Kprs : Iloc →L[ℝ] YlocPrs)
    (Kmom : Iloc →L[ℝ] YlocMom) (ζsel : Iloc → ↥Γint) (D : Iloc) :
    0 ≤ totalLocLeakage Ken Kflux Kprs Kmom ζsel D := by
  rw [totalLocLeakage_def, locLeakageEn_def, locLeakageFlux_def, locLeakagePrs_def,
    locLeakageMom_def]
  positivity

/-- Combined localization leakage operator-norm slope $C_{\mathrm{loc}}$. -/
def locLeakageSlope (Ken : Iloc →L[ℝ] YlocEn) (Kflux : Iloc →L[ℝ] YlocFlux)
    (Kprs : Iloc →L[ℝ] YlocPrs) (Kmom : Iloc →L[ℝ] YlocMom) : ℝ :=
  ‖Ken‖ + ‖Kflux‖ + ‖Kprs‖ + ‖Kmom‖

/-- Unfolding identity for `locLeakageSlope`. -/
theorem locLeakageSlope_def (Ken : Iloc →L[ℝ] YlocEn) (Kflux : Iloc →L[ℝ] YlocFlux)
    (Kprs : Iloc →L[ℝ] YlocPrs) (Kmom : Iloc →L[ℝ] YlocMom) :
    locLeakageSlope Ken Kflux Kprs Kmom = ‖Ken‖ + ‖Kflux‖ + ‖Kprs‖ + ‖Kmom‖ := by rfl

/-- Nonnegativity of `locLeakageSlope`. -/
theorem locLeakageSlope_nonneg (Ken : Iloc →L[ℝ] YlocEn) (Kflux : Iloc →L[ℝ] YlocFlux)
    (Kprs : Iloc →L[ℝ] YlocPrs) (Kmom : Iloc →L[ℝ] YlocMom) :
    0 ≤ locLeakageSlope Ken Kflux Kprs Kmom := by
  rw [locLeakageSlope_def]; positivity

/-- Componentwise operator-norm bounds for the four localization leakage residuals. -/
theorem componentwise_loc_leakage_bounds {Γint : Submodule ℝ Iloc}
    (Ken : Iloc →L[ℝ] YlocEn) (Kflux : Iloc →L[ℝ] YlocFlux)
    (Kprs : Iloc →L[ℝ] YlocPrs) (Kmom : Iloc →L[ℝ] YlocMom)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    locLeakageEn Ken ζsel D ≤ ‖Ken‖ * ‖D - (ζsel D : Iloc)‖ ∧
    locLeakageFlux Kflux ζsel D ≤ ‖Kflux‖ * ‖D - (ζsel D : Iloc)‖ ∧
    locLeakagePrs Kprs ζsel D ≤ ‖Kprs‖ * ‖D - (ζsel D : Iloc)‖ ∧
    locLeakageMom Kmom ζsel D ≤ ‖Kmom‖ * ‖D - (ζsel D : Iloc)‖ :=
  ⟨Ken.le_opNorm _, Kflux.le_opNorm _, Kprs.le_opNorm _, Kmom.le_opNorm _⟩

/-- Localization leakage sub-budget in the combined enhanced-tail geometry with slope
`locLeakageSlope` and additive loss `locLeakageSlope * δsel`. -/
theorem loc_leakage_subbudget_enhanced_tail
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    (Ken : Iloc →L[ℝ] YlocEn) (Kflux : Iloc →L[ℝ] YlocFlux)
    (Kprs : Iloc →L[ℝ] YlocPrs) (Kmom : Iloc →L[ℝ] YlocMom) (D : Iloc) :
    totalLocLeakage Ken Kflux Kprs Kmom ζsel D ≤
      locLeakageSlope Ken Kflux Kprs Kmom *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
      locLeakageSlope Ken Kflux Kprs Kmom * δsel := by
  obtain ⟨h1, h2, h3, h4⟩ := componentwise_loc_leakage_bounds Ken Kflux Kprs Kmom ζsel D
  have hsum : totalLocLeakage Ken Kflux Kprs Kmom ζsel D ≤
      locLeakageSlope Ken Kflux Kprs Kmom * ‖D - (ζsel D : Iloc)‖ := by
    rw [totalLocLeakage_def, locLeakageSlope_def]; linarith
  have hm := mul_le_mul_of_nonneg_left (enhanced_tail_selector_core_bound hsel D)
    (locLeakageSlope_nonneg Ken Kflux Kprs Kmom)
  linarith

/-- Exact-minimizer specialization (`δsel = 0`) of `loc_leakage_subbudget_enhanced_tail`. -/
theorem loc_leakage_subbudget_zero_sel
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ} {ζsel : Iloc → ↥Γint}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel 0)
    (Ken : Iloc →L[ℝ] YlocEn) (Kflux : Iloc →L[ℝ] YlocFlux)
    (Kprs : Iloc →L[ℝ] YlocPrs) (Kmom : Iloc →L[ℝ] YlocMom) (D : Iloc) :
    totalLocLeakage Ken Kflux Kprs Kmom ζsel D ≤
      locLeakageSlope Ken Kflux Kprs Kmom *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D := by
  simpa using loc_leakage_subbudget_enhanced_tail hsel Ken Kflux Kprs Kmom D

/-- Affine localization leakage sub-budget variant. -/
theorem affine_loc_leakage_variant
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    {Ken : Iloc →L[ℝ] YlocEn} {Kflux : Iloc →L[ℝ] YlocFlux}
    {Kprs : Iloc →L[ℝ] YlocPrs} {Kmom : Iloc →L[ℝ] YlocMom}
    {Cen Cflux Cprs Cmom Δen Δflux Δprs Δmom : ℝ}
    (hCen : 0 ≤ Cen) (hCflux : 0 ≤ Cflux) (hCprs : 0 ≤ Cprs) (hCmom : 0 ≤ Cmom)
    (hen : ∀ D, locLeakageEn Ken ζsel D ≤ Cen * ‖D - (ζsel D : Iloc)‖ + Δen)
    (hflux : ∀ D, locLeakageFlux Kflux ζsel D ≤ Cflux * ‖D - (ζsel D : Iloc)‖ + Δflux)
    (hprs : ∀ D, locLeakagePrs Kprs ζsel D ≤ Cprs * ‖D - (ζsel D : Iloc)‖ + Δprs)
    (hmom : ∀ D, locLeakageMom Kmom ζsel D ≤ Cmom * ‖D - (ζsel D : Iloc)‖ + Δmom)
    (D : Iloc) :
    totalLocLeakage Ken Kflux Kprs Kmom ζsel D ≤
      (Cen + Cflux + Cprs + Cmom) *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
      ((Cen + Cflux + Cprs + Cmom) * δsel + Δen + Δflux + Δprs + Δmom) := by
  have hsum : totalLocLeakage Ken Kflux Kprs Kmom ζsel D ≤
      (Cen + Cflux + Cprs + Cmom) * ‖D - (ζsel D : Iloc)‖ + (Δen + Δflux + Δprs + Δmom) := by
    rw [totalLocLeakage_def]
    have := hen D; have := hflux D; have := hprs D; have := hmom D
    linarith
  have hm := mul_le_mul_of_nonneg_left (enhanced_tail_selector_core_bound hsel D)
    (by linarith : 0 ≤ Cen + Cflux + Cprs + Cmom)
  linarith

/-- Specialization of `enhanced_tail_residual_budget_from_subbudgets` supplying the localization
slot via `affine_loc_leakage_variant`. -/
theorem loc_contribution_enhanced_tail_ledger
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, F k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rstep : ∀ k, F k →ₗ[ℝ] F (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm etaCore DeltaCore : ℝ}
    {Θ : Iloc → ↥Kcl} {Mloc : Iloc → ℝ} {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    {Ken : Iloc →L[ℝ] YlocEn} {Kflux : Iloc →L[ℝ] YlocFlux}
    {Kprs : Iloc →L[ℝ] YlocPrs} {Kmom : Iloc →L[ℝ] YlocMom}
    {Cen Cflux Cprs Cmom Δen Δflux Δprs Δmom : ℝ}
    {Rchart Rrep Rgate : Iloc → ℝ}
    {etaChart etaRep etaGate DeltaChart DeltaRep DeltaGate : ℝ}
    (hcore : IsSameGaugeEnhancedTailCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      αproj αharm etaCore DeltaCore ζsel)
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    (hCen : 0 ≤ Cen) (hCflux : 0 ≤ Cflux) (hCprs : 0 ≤ Cprs) (hCmom : 0 ≤ Cmom)
    (hΔen : 0 ≤ Δen) (hΔflux : 0 ≤ Δflux) (hΔprs : 0 ≤ Δprs) (hΔmom : 0 ≤ Δmom)
    (hen : ∀ D, locLeakageEn Ken ζsel D ≤ Cen * ‖D - (ζsel D : Iloc)‖ + Δen)
    (hflux : ∀ D, locLeakageFlux Kflux ζsel D ≤ Cflux * ‖D - (ζsel D : Iloc)‖ + Δflux)
    (hprs : ∀ D, locLeakagePrs Kprs ζsel D ≤ Cprs * ‖D - (ζsel D : Iloc)‖ + Δprs)
    (hmom : ∀ D, locLeakageMom Kmom ζsel D ≤ Cmom * ‖D - (ζsel D : Iloc)‖ + Δmom)
    (hRchart_nn : ∀ D, 0 ≤ Rchart D) (hRrep_nn : ∀ D, 0 ≤ Rrep D) (hRgate_nn : ∀ D, 0 ≤ Rgate D)
    (hetaChart : 0 ≤ etaChart) (hetaRep : 0 ≤ etaRep) (hetaGate : 0 ≤ etaGate)
    (hDeltaChart : 0 ≤ DeltaChart) (hDeltaRep : 0 ≤ DeltaRep) (hDeltaGate : 0 ≤ DeltaGate)
    (hdet : ∀ D, compDetectorSize coordEquiv Ocl Rstep tax CR CT (Θ D) ≤
      Mloc D + decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        Rchart (totalLocLeakage Ken Kflux Kprs Kmom ζsel) Rrep Rgate D)
    (hchart : ∀ D, Rchart D ≤ etaChart *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaChart)
    (hrep : ∀ D, Rrep D ≤ etaRep *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaRep)
    (hgate : ∀ D, Rgate D ≤ etaGate *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaGate) :
    IsEnhancedTailResidualBudget Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm
      (decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        Rchart (totalLocLeakage Ken Kflux Kprs Kmom ζsel) Rrep Rgate)
      (decTailSlope etaCore αproj αharm etaChart (Cen + Cflux + Cprs + Cmom) etaRep etaGate)
      (decTailLoss DeltaCore DeltaChart
        ((Cen + Cflux + Cprs + Cmom) * δsel + Δen + Δflux + Δprs + Δmom)
        DeltaRep DeltaGate) := by
  have hetaL : 0 ≤ Cen + Cflux + Cprs + Cmom := by linarith
  have hDeltaL : 0 ≤ (Cen + Cflux + Cprs + Cmom) * δsel + Δen + Δflux + Δprs + Δmom := by
    have := mul_nonneg hetaL hsel.δsel_nonneg; linarith
  exact (enhanced_tail_residual_budget_from_subbudgets hcore
    { Rchart_nonneg := hRchart_nn
      Rloc_nonneg := totalLocLeakage_nonneg Ken Kflux Kprs Kmom ζsel
      Rrep_nonneg := hRrep_nn
      Rgate_nonneg := hRgate_nn
      etaChart_nonneg := hetaChart
      etaLoc_nonneg := hetaL
      etaRep_nonneg := hetaRep
      etaGate_nonneg := hetaGate
      DeltaChart_nonneg := hDeltaChart
      DeltaLoc_nonneg := hDeltaL
      DeltaRep_nonneg := hDeltaRep
      DeltaGate_nonneg := hDeltaGate
      detector_comparison := hdet
      chart_bound := hchart
      loc_bound := affine_loc_leakage_variant hsel hCen hCflux hCprs hCmom hen hflux hprs hmom
      rep_bound := hrep
      gate_bound := hgate }).2

end LocalizationSubbudget

/-! ### 3. Adjacent-Scale Reproduction Drift Sub-Budget -/

section ReproductionSubbudget

variable {Λ : Finset ℤ} {F Yrep : ℤ → Type*}
  [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  [∀ k, NormedAddCommGroup (Yrep k)] [∀ k, NormedSpace ℝ (Yrep k)]
  {Dcl Yobs Iloc Yharm : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
  [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
  [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
  {Kcl : Submodule ℝ Dcl}

/-- Component reproduction drift residual $\mathcal{R}_k^{\mathrm{rep}}(\mathcal{D}) =
\|K_k^{\mathrm{rep}}(\mathcal{D} - \zeta_\ast(\mathcal{D}))\|_{Y_k^{\mathrm{rep}}}$ at scale `k`. -/
def repDriftComponent {Γint : Submodule ℝ Iloc} (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k)
    (ζsel : Iloc → ↥Γint) (k : ℤ) (D : Iloc) : ℝ :=
  ‖Krep k (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `repDriftComponent`. -/
theorem repDriftComponent_def {Γint : Submodule ℝ Iloc} (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k)
    (ζsel : Iloc → ↥Γint) (k : ℤ) (D : Iloc) :
    repDriftComponent Krep ζsel k D = ‖Krep k (D - (ζsel D : Iloc))‖ := by rfl

/-- Total finite-window reproduction drift residual
$\mathcal{R}_{\mathrm{rep}}(\mathcal{D}) = \sum_{k \in \Lambda_{\mathrm{adj}}}
\mathcal{R}_k^{\mathrm{rep}}(\mathcal{D})$. -/
def totalRepDrift (Λ : Finset ℤ) {Γint : Submodule ℝ Iloc}
    (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k) (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ∑ k ∈ adjacentWindow Λ, repDriftComponent Krep ζsel k D

/-- Unfolding identity for `totalRepDrift`. -/
theorem totalRepDrift_def (Λ : Finset ℤ) {Γint : Submodule ℝ Iloc}
    (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k) (ζsel : Iloc → ↥Γint) (D : Iloc) :
    totalRepDrift Λ Krep ζsel D =
      ∑ k ∈ adjacentWindow Λ, repDriftComponent Krep ζsel k D := by rfl

/-- Nonnegativity of `totalRepDrift`. -/
theorem totalRepDrift_nonneg (Λ : Finset ℤ) {Γint : Submodule ℝ Iloc}
    (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k) (ζsel : Iloc → ↥Γint) (D : Iloc) :
    0 ≤ totalRepDrift Λ Krep ζsel D := by
  rw [totalRepDrift_def]
  exact Finset.sum_nonneg fun k _ ↦ norm_nonneg _

/-- Summed adjacent-scale reproduction operator-norm slope
$C_{\mathrm{rep}} = \sum_{k \in \Lambda_{\mathrm{adj}}} \|K_k^{\mathrm{rep}}\|$. -/
def repDriftSlope (Λ : Finset ℤ) (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k) : ℝ :=
  ∑ k ∈ adjacentWindow Λ, ‖Krep k‖

/-- Unfolding identity for `repDriftSlope`. -/
theorem repDriftSlope_def (Λ : Finset ℤ) (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k) :
    repDriftSlope Λ Krep = ∑ k ∈ adjacentWindow Λ, ‖Krep k‖ := by rfl

/-- Nonnegativity of `repDriftSlope`. -/
theorem repDriftSlope_nonneg (Λ : Finset ℤ) (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k) :
    0 ≤ repDriftSlope Λ Krep := by
  rw [repDriftSlope_def]
  exact Finset.sum_nonneg fun k _ ↦ norm_nonneg _

/-- Componentwise and summed operator-norm bounds for adjacent-scale reproduction drift. -/
theorem componentwise_rep_drift_bounds (Λ : Finset ℤ) {Γint : Submodule ℝ Iloc}
    (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k) (ζsel : Iloc → ↥Γint) (D : Iloc) :
    (∀ k ∈ adjacentWindow Λ,
      repDriftComponent Krep ζsel k D ≤ ‖Krep k‖ * ‖D - (ζsel D : Iloc)‖) ∧
    totalRepDrift Λ Krep ζsel D ≤ repDriftSlope Λ Krep * ‖D - (ζsel D : Iloc)‖ := by
  refine ⟨fun k _ ↦ (Krep k).le_opNorm _, ?_⟩
  rw [totalRepDrift_def, repDriftSlope_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ (Krep k).le_opNorm _

/-- Reproduction drift sub-budget in the combined enhanced-tail geometry with slope
`repDriftSlope Λ Krep` and additive loss `repDriftSlope Λ Krep * δsel`. -/
theorem rep_drift_subbudget_enhanced_tail (Λ : Finset ℤ)
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k) (D : Iloc) :
    totalRepDrift Λ Krep ζsel D ≤
      repDriftSlope Λ Krep *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
      repDriftSlope Λ Krep * δsel := by
  have hsum := (componentwise_rep_drift_bounds Λ Krep ζsel D).2
  have hm := mul_le_mul_of_nonneg_left (enhanced_tail_selector_core_bound hsel D)
    (repDriftSlope_nonneg Λ Krep)
  linarith

/-- Exact-minimizer specialization (`δsel = 0`) of `rep_drift_subbudget_enhanced_tail`. -/
theorem rep_drift_subbudget_zero_sel (Λ : Finset ℤ)
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ} {ζsel : Iloc → ↥Γint}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel 0)
    (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k) (D : Iloc) :
    totalRepDrift Λ Krep ζsel D ≤
      repDriftSlope Λ Krep *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D := by
  simpa using rep_drift_subbudget_enhanced_tail Λ hsel Krep D

/-- Affine reproduction drift sub-budget variant over `adjacentWindow Λ`. -/
theorem affine_rep_drift_variant (Λ : Finset ℤ)
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    {Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k} {Ck Δk : ℤ → ℝ}
    (hCk : ∀ k ∈ adjacentWindow Λ, 0 ≤ Ck k)
    (hcomp : ∀ k ∈ adjacentWindow Λ, ∀ D : Iloc,
      repDriftComponent Krep ζsel k D ≤ Ck k * ‖D - (ζsel D : Iloc)‖ + Δk k)
    (D : Iloc) :
    totalRepDrift Λ Krep ζsel D ≤
      (∑ k ∈ adjacentWindow Λ, Ck k) *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
      ((∑ k ∈ adjacentWindow Λ, Ck k) * δsel + ∑ k ∈ adjacentWindow Λ, Δk k) := by
  have hsum : totalRepDrift Λ Krep ζsel D ≤
      (∑ k ∈ adjacentWindow Λ, Ck k) * ‖D - (ζsel D : Iloc)‖ +
        ∑ k ∈ adjacentWindow Λ, Δk k := by
    rw [totalRepDrift_def, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k hk ↦ hcomp k hk D
  have hC_nn : 0 ≤ ∑ k ∈ adjacentWindow Λ, Ck k := Finset.sum_nonneg hCk
  have hm := mul_le_mul_of_nonneg_left (enhanced_tail_selector_core_bound hsel D) hC_nn
  linarith

/-- Specialization of `enhanced_tail_residual_budget_from_subbudgets` supplying the reproduction
slot via `affine_rep_drift_variant`. -/
theorem rep_contribution_enhanced_tail_ledger
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, F k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rstep : ∀ k, F k →ₗ[ℝ] F (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm etaCore DeltaCore : ℝ}
    {Θ : Iloc → ↥Kcl} {Mloc : Iloc → ℝ} {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    {Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k} {Ck Δk : ℤ → ℝ}
    {Rchart Rloc Rgate : Iloc → ℝ}
    {etaChart etaLoc etaGate DeltaChart DeltaLoc DeltaGate : ℝ}
    (hcore : IsSameGaugeEnhancedTailCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      αproj αharm etaCore DeltaCore ζsel)
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    (hCk : ∀ k ∈ adjacentWindow Λ, 0 ≤ Ck k)
    (hΔk : ∀ k ∈ adjacentWindow Λ, 0 ≤ Δk k)
    (hcomp : ∀ k ∈ adjacentWindow Λ, ∀ D : Iloc,
      repDriftComponent Krep ζsel k D ≤ Ck k * ‖D - (ζsel D : Iloc)‖ + Δk k)
    (hRchart_nn : ∀ D, 0 ≤ Rchart D) (hRloc_nn : ∀ D, 0 ≤ Rloc D) (hRgate_nn : ∀ D, 0 ≤ Rgate D)
    (hetaChart : 0 ≤ etaChart) (hetaLoc : 0 ≤ etaLoc) (hetaGate : 0 ≤ etaGate)
    (hDeltaChart : 0 ≤ DeltaChart) (hDeltaLoc : 0 ≤ DeltaLoc) (hDeltaGate : 0 ≤ DeltaGate)
    (hdet : ∀ D, compDetectorSize coordEquiv Ocl Rstep tax CR CT (Θ D) ≤
      Mloc D + decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        Rchart Rloc (totalRepDrift Λ Krep ζsel) Rgate D)
    (hchart : ∀ D, Rchart D ≤ etaChart *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaChart)
    (hloc : ∀ D, Rloc D ≤ etaLoc *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaLoc)
    (hgate : ∀ D, Rgate D ≤ etaGate *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaGate) :
    IsEnhancedTailResidualBudget Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm
      (decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        Rchart Rloc (totalRepDrift Λ Krep ζsel) Rgate)
      (decTailSlope etaCore αproj αharm etaChart etaLoc (∑ k ∈ adjacentWindow Λ, Ck k) etaGate)
      (decTailLoss DeltaCore DeltaChart DeltaLoc
        ((∑ k ∈ adjacentWindow Λ, Ck k) * δsel + ∑ k ∈ adjacentWindow Λ, Δk k)
        DeltaGate) := by
  have hetaR : 0 ≤ ∑ k ∈ adjacentWindow Λ, Ck k := Finset.sum_nonneg hCk
  have hDeltaR : 0 ≤ (∑ k ∈ adjacentWindow Λ, Ck k) * δsel + ∑ k ∈ adjacentWindow Λ, Δk k :=
    add_nonneg (mul_nonneg hetaR hsel.δsel_nonneg) (Finset.sum_nonneg hΔk)
  exact (enhanced_tail_residual_budget_from_subbudgets hcore
    { Rchart_nonneg := hRchart_nn
      Rloc_nonneg := hRloc_nn
      Rrep_nonneg := totalRepDrift_nonneg Λ Krep ζsel
      Rgate_nonneg := hRgate_nn
      etaChart_nonneg := hetaChart
      etaLoc_nonneg := hetaLoc
      etaRep_nonneg := hetaR
      etaGate_nonneg := hetaGate
      DeltaChart_nonneg := hDeltaChart
      DeltaLoc_nonneg := hDeltaLoc
      DeltaRep_nonneg := hDeltaR
      DeltaGate_nonneg := hDeltaGate
      detector_comparison := hdet
      chart_bound := hchart
      loc_bound := hloc
      rep_bound := affine_rep_drift_variant Λ hsel hCk hcomp
      gate_bound := hgate }).2

end ReproductionSubbudget

/-! ### 4. Gate/Tax Mismatch Sub-Budget -/

section GateSubbudget

variable {Λ : Finset ℤ} {F : ℤ → Type*}
  [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  {Dcl Yobs Iloc Yharm YgateDet YgateTax YgateSlack : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
  [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
  [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
  [NormedAddCommGroup YgateDet] [NormedSpace ℝ YgateDet]
  [NormedAddCommGroup YgateTax] [NormedSpace ℝ YgateTax]
  [NormedAddCommGroup YgateSlack] [NormedSpace ℝ YgateSlack]
  {Kcl : Submodule ℝ Dcl}

/-- Detector-gate mismatch residual $\mathcal{R}_{\mathrm{gate}}^{\mathrm{det}}$. -/
def gateMismatchDet {Γint : Submodule ℝ Iloc} (Kdet : Iloc →L[ℝ] YgateDet)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖Kdet (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `gateMismatchDet`. -/
theorem gateMismatchDet_def {Γint : Submodule ℝ Iloc} (Kdet : Iloc →L[ℝ] YgateDet)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    gateMismatchDet Kdet ζsel D = ‖Kdet (D - (ζsel D : Iloc))‖ := by rfl

/-- Tax-functional mismatch residual $\mathcal{R}_{\mathrm{gate}}^{\mathrm{tax}}$. -/
def gateMismatchTax {Γint : Submodule ℝ Iloc} (Ktax : Iloc →L[ℝ] YgateTax)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖Ktax (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `gateMismatchTax`. -/
theorem gateMismatchTax_def {Γint : Submodule ℝ Iloc} (Ktax : Iloc →L[ℝ] YgateTax)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    gateMismatchTax Ktax ζsel D = ‖Ktax (D - (ζsel D : Iloc))‖ := by rfl

/-- Ledger-slack mismatch residual $\mathcal{R}_{\mathrm{gate}}^{\mathrm{slack}}$. -/
def gateMismatchSlack {Γint : Submodule ℝ Iloc} (Kslack : Iloc →L[ℝ] YgateSlack)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  ‖Kslack (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `gateMismatchSlack`. -/
theorem gateMismatchSlack_def {Γint : Submodule ℝ Iloc} (Kslack : Iloc →L[ℝ] YgateSlack)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    gateMismatchSlack Kslack ζsel D = ‖Kslack (D - (ζsel D : Iloc))‖ := by rfl

/-- Total gate/tax mismatch residual $\mathcal{R}_{\mathrm{gate}}(\mathcal{D})$. -/
def totalGateMismatch {Γint : Submodule ℝ Iloc} (Kdet : Iloc →L[ℝ] YgateDet)
    (Ktax : Iloc →L[ℝ] YgateTax) (Kslack : Iloc →L[ℝ] YgateSlack)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  gateMismatchDet Kdet ζsel D + gateMismatchTax Ktax ζsel D + gateMismatchSlack Kslack ζsel D

/-- Unfolding identity for `totalGateMismatch`. -/
theorem totalGateMismatch_def {Γint : Submodule ℝ Iloc} (Kdet : Iloc →L[ℝ] YgateDet)
    (Ktax : Iloc →L[ℝ] YgateTax) (Kslack : Iloc →L[ℝ] YgateSlack)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    totalGateMismatch Kdet Ktax Kslack ζsel D =
      gateMismatchDet Kdet ζsel D + gateMismatchTax Ktax ζsel D +
        gateMismatchSlack Kslack ζsel D := by rfl

/-- Nonnegativity of `totalGateMismatch`. -/
theorem totalGateMismatch_nonneg {Γint : Submodule ℝ Iloc} (Kdet : Iloc →L[ℝ] YgateDet)
    (Ktax : Iloc →L[ℝ] YgateTax) (Kslack : Iloc →L[ℝ] YgateSlack)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    0 ≤ totalGateMismatch Kdet Ktax Kslack ζsel D := by
  rw [totalGateMismatch_def, gateMismatchDet_def, gateMismatchTax_def, gateMismatchSlack_def]
  positivity

/-- Combined gate/tax mismatch operator-norm slope $C_{\mathrm{gate}}$. -/
def gateMismatchSlope (Kdet : Iloc →L[ℝ] YgateDet) (Ktax : Iloc →L[ℝ] YgateTax)
    (Kslack : Iloc →L[ℝ] YgateSlack) : ℝ :=
  ‖Kdet‖ + ‖Ktax‖ + ‖Kslack‖

/-- Unfolding identity for `gateMismatchSlope`. -/
theorem gateMismatchSlope_def (Kdet : Iloc →L[ℝ] YgateDet) (Ktax : Iloc →L[ℝ] YgateTax)
    (Kslack : Iloc →L[ℝ] YgateSlack) :
    gateMismatchSlope Kdet Ktax Kslack = ‖Kdet‖ + ‖Ktax‖ + ‖Kslack‖ := by rfl

/-- Nonnegativity of `gateMismatchSlope`. -/
theorem gateMismatchSlope_nonneg (Kdet : Iloc →L[ℝ] YgateDet) (Ktax : Iloc →L[ℝ] YgateTax)
    (Kslack : Iloc →L[ℝ] YgateSlack) :
    0 ≤ gateMismatchSlope Kdet Ktax Kslack := by
  rw [gateMismatchSlope_def]; positivity

/-- Componentwise operator-norm bounds for the three gate/tax mismatch residuals. -/
theorem componentwise_gate_mismatch_bounds {Γint : Submodule ℝ Iloc}
    (Kdet : Iloc →L[ℝ] YgateDet) (Ktax : Iloc →L[ℝ] YgateTax)
    (Kslack : Iloc →L[ℝ] YgateSlack) (ζsel : Iloc → ↥Γint) (D : Iloc) :
    gateMismatchDet Kdet ζsel D ≤ ‖Kdet‖ * ‖D - (ζsel D : Iloc)‖ ∧
    gateMismatchTax Ktax ζsel D ≤ ‖Ktax‖ * ‖D - (ζsel D : Iloc)‖ ∧
    gateMismatchSlack Kslack ζsel D ≤ ‖Kslack‖ * ‖D - (ζsel D : Iloc)‖ :=
  ⟨Kdet.le_opNorm _, Ktax.le_opNorm _, Kslack.le_opNorm _⟩

/-- Gate/tax mismatch sub-budget in the combined enhanced-tail geometry with slope
`gateMismatchSlope` and additive loss `gateMismatchSlope * δsel`. -/
theorem gate_mismatch_subbudget_enhanced_tail
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    (Kdet : Iloc →L[ℝ] YgateDet) (Ktax : Iloc →L[ℝ] YgateTax)
    (Kslack : Iloc →L[ℝ] YgateSlack) (D : Iloc) :
    totalGateMismatch Kdet Ktax Kslack ζsel D ≤
      gateMismatchSlope Kdet Ktax Kslack *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
      gateMismatchSlope Kdet Ktax Kslack * δsel := by
  obtain ⟨h1, h2, h3⟩ := componentwise_gate_mismatch_bounds Kdet Ktax Kslack ζsel D
  have hsum : totalGateMismatch Kdet Ktax Kslack ζsel D ≤
      gateMismatchSlope Kdet Ktax Kslack * ‖D - (ζsel D : Iloc)‖ := by
    rw [totalGateMismatch_def, gateMismatchSlope_def]; linarith
  have hm := mul_le_mul_of_nonneg_left (enhanced_tail_selector_core_bound hsel D)
    (gateMismatchSlope_nonneg Kdet Ktax Kslack)
  linarith

/-- Exact-minimizer specialization (`δsel = 0`) of `gate_mismatch_subbudget_enhanced_tail`. -/
theorem gate_mismatch_subbudget_zero_sel
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ} {ζsel : Iloc → ↥Γint}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel 0)
    (Kdet : Iloc →L[ℝ] YgateDet) (Ktax : Iloc →L[ℝ] YgateTax)
    (Kslack : Iloc →L[ℝ] YgateSlack) (D : Iloc) :
    totalGateMismatch Kdet Ktax Kslack ζsel D ≤
      gateMismatchSlope Kdet Ktax Kslack *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D := by
  simpa using gate_mismatch_subbudget_enhanced_tail hsel Kdet Ktax Kslack D

/-- Affine gate/tax mismatch sub-budget variant. -/
theorem affine_gate_mismatch_variant
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    {Kdet : Iloc →L[ℝ] YgateDet} {Ktax : Iloc →L[ℝ] YgateTax}
    {Kslack : Iloc →L[ℝ] YgateSlack}
    {Cdet Ctax Cslack Δdet Δtax Δslack : ℝ}
    (hCdet : 0 ≤ Cdet) (hCtax : 0 ≤ Ctax) (hCslack : 0 ≤ Cslack)
    (hdet : ∀ D, gateMismatchDet Kdet ζsel D ≤ Cdet * ‖D - (ζsel D : Iloc)‖ + Δdet)
    (htax : ∀ D, gateMismatchTax Ktax ζsel D ≤ Ctax * ‖D - (ζsel D : Iloc)‖ + Δtax)
    (hslack : ∀ D, gateMismatchSlack Kslack ζsel D ≤ Cslack * ‖D - (ζsel D : Iloc)‖ + Δslack)
    (D : Iloc) :
    totalGateMismatch Kdet Ktax Kslack ζsel D ≤
      (Cdet + Ctax + Cslack) *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
      ((Cdet + Ctax + Cslack) * δsel + Δdet + Δtax + Δslack) := by
  have hsum : totalGateMismatch Kdet Ktax Kslack ζsel D ≤
      (Cdet + Ctax + Cslack) * ‖D - (ζsel D : Iloc)‖ + (Δdet + Δtax + Δslack) := by
    rw [totalGateMismatch_def]
    have := hdet D; have := htax D; have := hslack D
    linarith
  have hm := mul_le_mul_of_nonneg_left (enhanced_tail_selector_core_bound hsel D)
    (by linarith : 0 ≤ Cdet + Ctax + Cslack)
  linarith

/-- Specialization of `enhanced_tail_residual_budget_from_subbudgets` supplying the gate/tax slot
via `affine_gate_mismatch_variant`. -/
theorem gate_contribution_enhanced_tail_ledger
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, F k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rstep : ∀ k, F k →ₗ[ℝ] F (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm etaCore DeltaCore : ℝ}
    {Θ : Iloc → ↥Kcl} {Mloc : Iloc → ℝ} {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    {Kdet : Iloc →L[ℝ] YgateDet} {Ktax : Iloc →L[ℝ] YgateTax}
    {Kslack : Iloc →L[ℝ] YgateSlack}
    {Cdet Ctax Cslack Δdet Δtax Δslack : ℝ}
    {Rchart Rloc Rrep : Iloc → ℝ}
    {etaChart etaLoc etaRep DeltaChart DeltaLoc DeltaRep : ℝ}
    (hcore : IsSameGaugeEnhancedTailCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      αproj αharm etaCore DeltaCore ζsel)
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    (hCdet : 0 ≤ Cdet) (hCtax : 0 ≤ Ctax) (hCslack : 0 ≤ Cslack)
    (hΔdet : 0 ≤ Δdet) (hΔtax : 0 ≤ Δtax) (hΔslack : 0 ≤ Δslack)
    (hdetG : ∀ D, gateMismatchDet Kdet ζsel D ≤ Cdet * ‖D - (ζsel D : Iloc)‖ + Δdet)
    (htaxG : ∀ D, gateMismatchTax Ktax ζsel D ≤ Ctax * ‖D - (ζsel D : Iloc)‖ + Δtax)
    (hslackG : ∀ D, gateMismatchSlack Kslack ζsel D ≤ Cslack * ‖D - (ζsel D : Iloc)‖ + Δslack)
    (hRchart_nn : ∀ D, 0 ≤ Rchart D) (hRloc_nn : ∀ D, 0 ≤ Rloc D) (hRrep_nn : ∀ D, 0 ≤ Rrep D)
    (hetaChart : 0 ≤ etaChart) (hetaLoc : 0 ≤ etaLoc) (hetaRep : 0 ≤ etaRep)
    (hDeltaChart : 0 ≤ DeltaChart) (hDeltaLoc : 0 ≤ DeltaLoc) (hDeltaRep : 0 ≤ DeltaRep)
    (hdet : ∀ D, compDetectorSize coordEquiv Ocl Rstep tax CR CT (Θ D) ≤
      Mloc D + decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        Rchart Rloc Rrep (totalGateMismatch Kdet Ktax Kslack ζsel) D)
    (hchart : ∀ D, Rchart D ≤ etaChart *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaChart)
    (hloc : ∀ D, Rloc D ≤ etaLoc *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaLoc)
    (hrep : ∀ D, Rrep D ≤ etaRep *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D + DeltaRep) :
    IsEnhancedTailResidualBudget Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm
      (decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        Rchart Rloc Rrep (totalGateMismatch Kdet Ktax Kslack ζsel))
      (decTailSlope etaCore αproj αharm etaChart etaLoc etaRep (Cdet + Ctax + Cslack))
      (decTailLoss DeltaCore DeltaChart DeltaLoc DeltaRep
        ((Cdet + Ctax + Cslack) * δsel + Δdet + Δtax + Δslack)) := by
  have hetaG : 0 ≤ Cdet + Ctax + Cslack := by linarith
  have hDeltaG : 0 ≤ (Cdet + Ctax + Cslack) * δsel + Δdet + Δtax + Δslack := by
    have := mul_nonneg hetaG hsel.δsel_nonneg; linarith
  exact (enhanced_tail_residual_budget_from_subbudgets hcore
    { Rchart_nonneg := hRchart_nn
      Rloc_nonneg := hRloc_nn
      Rrep_nonneg := hRrep_nn
      Rgate_nonneg := totalGateMismatch_nonneg Kdet Ktax Kslack ζsel
      etaChart_nonneg := hetaChart
      etaLoc_nonneg := hetaLoc
      etaRep_nonneg := hetaRep
      etaGate_nonneg := hetaG
      DeltaChart_nonneg := hDeltaChart
      DeltaLoc_nonneg := hDeltaLoc
      DeltaRep_nonneg := hDeltaRep
      DeltaGate_nonneg := hDeltaG
      detector_comparison := hdet
      chart_bound := hchart
      loc_bound := hloc
      rep_bound := hrep
      gate_bound := affine_gate_mismatch_variant hsel hCdet hCtax hCslack hdetG htaxG hslackG }).2

end GateSubbudget

/-! ### 5. Assembled Enhanced-Tail Residual-Budget Criterion -/

section AssembledBudget

variable {Λ : Finset ℤ} {Yrep : ℤ → Type*}
  [∀ k, NormedAddCommGroup (Yrep k)] [∀ k, NormedSpace ℝ (Yrep k)]
  {Iloc Yharm YchartO YchartRep YchartTax YchartTail : Type*}
  {YlocEn YlocFlux YlocPrs YlocMom YgateDet YgateTax YgateSlack : Type*}
  [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
  [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
  [NormedAddCommGroup YchartO] [NormedSpace ℝ YchartO]
  [NormedAddCommGroup YchartRep] [NormedSpace ℝ YchartRep]
  [NormedAddCommGroup YchartTax] [NormedSpace ℝ YchartTax]
  [NormedAddCommGroup YchartTail] [NormedSpace ℝ YchartTail]
  [NormedAddCommGroup YlocEn] [NormedSpace ℝ YlocEn]
  [NormedAddCommGroup YlocFlux] [NormedSpace ℝ YlocFlux]
  [NormedAddCommGroup YlocPrs] [NormedSpace ℝ YlocPrs]
  [NormedAddCommGroup YlocMom] [NormedSpace ℝ YlocMom]
  [NormedAddCommGroup YgateDet] [NormedSpace ℝ YgateDet]
  [NormedAddCommGroup YgateTax] [NormedSpace ℝ YgateTax]
  [NormedAddCommGroup YgateSlack] [NormedSpace ℝ YgateSlack]

/-- Assembled finite-window enhanced-tail residual budget combining
`IsSameGaugeEnhancedTailCompat`, `IsEnhancedTailSelector`, and the four operator families (`chart`,
`loc`, `rep`, `gate`) into `IsEnhancedTailResidualBudget`. -/
theorem assembled_enhanced_tail_residual_budget (Λ : Finset ℤ)
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm etaCore DeltaCore : ℝ}
    {ζsel : Iloc → ↥Γint} {δsel : ℝ}
    (hcore : IsSameGaugeEnhancedTailCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      αproj αharm etaCore DeltaCore ζsel)
    (hsel : IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm ζsel δsel)
    (KO : Iloc →L[ℝ] YchartO) (KRep : Iloc →L[ℝ] YchartRep)
    (KTax : Iloc →L[ℝ] YchartTax) (KTail : Iloc →L[ℝ] YchartTail)
    (Ken : Iloc →L[ℝ] YlocEn) (Kflux : Iloc →L[ℝ] YlocFlux)
    (Kprs : Iloc →L[ℝ] YlocPrs) (Kmom : Iloc →L[ℝ] YlocMom)
    (Krep : ∀ k : ℤ, Iloc →L[ℝ] Yrep k)
    (Kdet : Iloc →L[ℝ] YgateDet) (Ktax : Iloc →L[ℝ] YgateTax)
    (Kslack : Iloc →L[ℝ] YgateSlack) :
    IsEnhancedTailResidualBudget Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm
      (decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        (totalChartResidual KO KRep KTax KTail ζsel)
        (totalLocLeakage Ken Kflux Kprs Kmom ζsel)
        (totalRepDrift Λ Krep ζsel)
        (totalGateMismatch Kdet Ktax Kslack ζsel))
      (decTailSlope etaCore αproj αharm
        (chartSlope KO KRep KTax KTail)
        (locLeakageSlope Ken Kflux Kprs Kmom)
        (repDriftSlope Λ Krep)
        (gateMismatchSlope Kdet Ktax Kslack))
      (decTailLoss DeltaCore
        (chartSlope KO KRep KTax KTail * δsel)
        (locLeakageSlope Ken Kflux Kprs Kmom * δsel)
        (repDriftSlope Λ Krep * δsel)
        (gateMismatchSlope Kdet Ktax Kslack * δsel)) where
  etaTail_nonneg := by
    rw [decTailSlope_def]
    have hc_nn : 0 ≤ max αproj⁻¹ αharm⁻¹ :=
      (inv_nonneg.mpr hcore.αproj_pos.le).trans (le_max_left _ _)
    have := hcore.etaCore_nonneg
    have := chartSlope_nonneg KO KRep KTax KTail
    have := locLeakageSlope_nonneg Ken Kflux Kprs Kmom
    have := repDriftSlope_nonneg Λ Krep
    have := gateMismatchSlope_nonneg Kdet Ktax Kslack
    generalize max αproj⁻¹ αharm⁻¹ = c at *
    linarith
  DeltaTail_nonneg := by
    rw [decTailLoss_def]
    have := hcore.DeltaCore_nonneg
    have := mul_nonneg (chartSlope_nonneg KO KRep KTax KTail) hsel.δsel_nonneg
    have := mul_nonneg (locLeakageSlope_nonneg Ken Kflux Kprs Kmom) hsel.δsel_nonneg
    have := mul_nonneg (repDriftSlope_nonneg Λ Krep) hsel.δsel_nonneg
    have := mul_nonneg (gateMismatchSlope_nonneg Kdet Ktax Kslack) hsel.δsel_nonneg
    linarith
  err_bound D := by
    rw [decomposedTailResidual_def, coreLedgerResidual_def, tailLedgerResidual_def,
      decTailSlope_def, decTailLoss_def]
    have h1 := hcore.core_bound D
    have h2 := simultaneous_pressure_tail_observability Γint Pcl Ucl Rcl Jharm Piharm pharm
      hcore.αproj_pos hcore.αharm_pos D
    have h3 := chart_residual_subbudget_enhanced_tail hsel KO KRep KTax KTail D
    have h4 := loc_leakage_subbudget_enhanced_tail hsel Ken Kflux Kprs Kmom D
    have h5 := rep_drift_subbudget_enhanced_tail Λ hsel Krep D
    have h6 := gate_mismatch_subbudget_enhanced_tail hsel Kdet Ktax Kslack D
    generalize max αproj⁻¹ αharm⁻¹ = c at *
    linarith

end AssembledBudget

end Papers.arxiv_2606_15456

end
