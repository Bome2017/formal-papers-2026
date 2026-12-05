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

public import Papers.arxiv_2606_15456.CleanAntiphantom
public import Papers.arxiv_2606_15456.IntrinsicPressureBudget

/-!
# Enhanced-Tail Localized Transfer, Subclaim Decomposition, and Quotient Chart Visibility

This module formalizes pressure-source control and conditional localized transfer in the combined
enhanced-tail quotient geometry, the three-channel chart-visibility and six-residual ledger
subclaim decomposition, and the finite-window quotient left-inverse and pressure-tail recovery
criteria for chart visibility from Runlong Yu, *Finite-Window Computational Anti-Phantom Theorems
for Scale-Critical Navier-Stokes Defects* (`arXiv:2606.15456v1`), proved under standard Lean
axioms.

Given an intrinsic defect space `Iloc` with gauge subspace `Γint : Submodule ℝ Iloc`, normalized
pressure-source maps, and positive tail weights `αproj, αharm > 0`, we establish:

1. Conditional pressure-source control `intrinsicPressureErr ≤ (etaCore + max αproj⁻¹ αharm⁻¹) *
   combinedTailEnhancedDist + DeltaCore` under `IsSameGaugeEnhancedTailCompat`, together with
   conditional localized transfer `enhanced_tail_localized_transfer` under
   `IsEnhancedTailTransferComparison` and `IsEnhancedTailResidualBudget`.
2. Decomposition of the enhanced-tail transfer hypotheses into the three visibility channels
   (`coreVisChannel`, `projVisChannel`, `harmVisChannel`) governed by `IsThreeChannelTailVisibility`
   and the six-term residual ledger `decomposedTailResidual` governed by `IsEnhancedTailSubbudgets`,
   yielding `enhanced_tail_quotient_comparison_from_channels`,
   `enhanced_tail_residual_budget_from_subbudgets`, and
   `subclaim_criterion_enhanced_tail_localized_transfer`.
3. Intrinsic-core chart visibility from a bounded quotient left inverse
   (`IsBoundedCoreQuotientLeftInverse`) and controlled representative selector
   (`IsControlledSameGaugeCoreRep`), plus projection-tail and harmonic-tail chart visibility from
   bounded clean quotient recovery maps (`IsTailNormRep`, `IsCleanQuotientPressureTailRecovery`),
   assembled in `three_channel_visibility_sufficient_condition`.

## Main declarations

- `Papers.«arxiv-2606.15456».IsSameGaugeEnhancedTailCompat`,
  `Papers.«arxiv-2606.15456».pressure_source_control_enhanced_tail_geometry`: same-gauge
  compatibility in the combined enhanced-tail geometry and conditional pressure-source control.
- `Papers.«arxiv-2606.15456».IsEnhancedTailTransferComparison`,
  `Papers.«arxiv-2606.15456».IsEnhancedTailResidualBudget`,
  `Papers.«arxiv-2606.15456».enhanced_tail_localized_transfer`: local-to-clean transfer comparison,
  residual budget, and localized anti-phantom transfer in the combined enhanced-tail geometry.
- `Papers.«arxiv-2606.15456».coreVisChannel`, `Papers.«arxiv-2606.15456».projVisChannel`,
  `Papers.«arxiv-2606.15456».harmVisChannel`,
  `Papers.«arxiv-2606.15456».combinedTailEnhancedDist_le_channels`,
  `Papers.«arxiv-2606.15456».IsThreeChannelTailVisibility`,
  `Papers.«arxiv-2606.15456».visMinSlope`, `Papers.«arxiv-2606.15456».visTransferFactor`,
  `Papers.«arxiv-2606.15456».visAdditiveLoss`,
  `Papers.«arxiv-2606.15456».enhanced_tail_quotient_comparison_from_channels`: three-channel
  chart visibility and quotient comparison derivation.
- `Papers.«arxiv-2606.15456».coreLedgerResidual`, `Papers.«arxiv-2606.15456».tailLedgerResidual`,
  `Papers.«arxiv-2606.15456».decomposedTailResidual`,
  `Papers.«arxiv-2606.15456».IsEnhancedTailSubbudgets`,
  `Papers.«arxiv-2606.15456».decTailSlope`, `Papers.«arxiv-2606.15456».decTailLoss`,
  `Papers.«arxiv-2606.15456».enhanced_tail_residual_budget_from_subbudgets`,
  `Papers.«arxiv-2606.15456».subclaim_criterion_enhanced_tail_localized_transfer`: six-term
  decomposed residual ledger, sub-budget assembly, and subclaim transfer criterion.
- `Papers.«arxiv-2606.15456».intrinsicQuotientClass`,
  `Papers.«arxiv-2606.15456».cleanQuotientClass`,
  `Papers.«arxiv-2606.15456».IsBoundedCoreQuotientLeftInverse`,
  `Papers.«arxiv-2606.15456».IsControlledSameGaugeCoreRep`,
  `Papers.«arxiv-2606.15456».intrinsic_core_chart_visibility_left_inverse`: quotient classes and
  intrinsic-core chart visibility from a bounded quotient left inverse.
- `Papers.«arxiv-2606.15456».IsTailNormRep`,
  `Papers.«arxiv-2606.15456».IsCleanQuotientPressureTailRecovery`,
  `Papers.«arxiv-2606.15456».pressure_tail_chart_visibility_recovery`,
  `Papers.«arxiv-2606.15456».three_channel_visibility_sufficient_condition`: norm-preserving
  pressure-tail representations, clean quotient recovery, and sufficient condition for
  three-channel chart visibility.

## Source correspondence

- `\label{subsec:pressure-source-transfer-combined-enhanced-tail}`,
  `\label{ass:same-gauge-enhanced-tail-compatibility}`: `IsSameGaugeEnhancedTailCompat`
- `\label{thm:pressure-source-control-enhanced-tail-geometry}`:
  `pressure_source_control_enhanced_tail_geometry`
- `\label{ass:enhanced-tail-local-to-clean-transfer-comparison}`:
  `IsEnhancedTailTransferComparison`
- `\label{ass:enhanced-tail-localized-residual-budget}`: `IsEnhancedTailResidualBudget`
- `\label{thm:enhanced-tail-localized-transfer}`: `enhanced_tail_localized_transfer`
- `\label{subsec:enhanced-tail-transfer-subclaim-decomposition}`: `coreVisChannel`,
  `projVisChannel`, `harmVisChannel`, `combinedTailEnhancedDist_le_channels`
- `\label{ass:three-channel-enhanced-tail-chart-visibility}`: `IsThreeChannelTailVisibility`
- `\label{prop:enhanced-tail-quotient-comparison-from-channels}`: `visMinSlope`,
  `visTransferFactor`, `visAdditiveLoss`, `visTransferFactor_pos`, `visTransferFactor_le_one`,
  `enhanced_tail_quotient_comparison_from_channels`
- `\label{def:decomposed-enhanced-tail-residual-ledger}`: `coreLedgerResidual`,
  `tailLedgerResidual`, `decomposedTailResidual`
- `\label{ass:enhanced-tail-detector-residual-subbudgets}`: `IsEnhancedTailSubbudgets`
- `\label{prop:enhanced-tail-residual-budget-from-subbudgets}`: `decTailSlope`, `decTailLoss`,
  `enhanced_tail_residual_budget_from_subbudgets`
- `\label{cor:subclaim-criterion-enhanced-tail-localized-transfer}`:
  `subclaim_criterion_enhanced_tail_localized_transfer`
- `\label{subsec:intrinsic-core-chart-visibility-left-inverse}`,
  `\label{def:intrinsic-clean-quotient-classes}`: `intrinsicQuotientClass`, `cleanQuotientClass`,
  `norm_intrinsicQuotientClass`, `norm_cleanQuotientClass`
- `\label{ass:bounded-intrinsic-core-quotient-left-inverse}`: `IsBoundedCoreQuotientLeftInverse`
- `\label{ass:controlled-same-gauge-core-representative}`: `IsControlledSameGaugeCoreRep`
- `\label{lem:intrinsic-core-chart-visibility-left-inverse}`:
  `intrinsic_core_chart_visibility_left_inverse`
- `\label{subsec:pressure-tail-chart-visibility-recovery}`,
  `\label{def:projection-harmonic-tail-data}`: `IsTailNormRep`
- `\label{ass:clean-quotient-pressure-tail-recovery}`: `IsCleanQuotientPressureTailRecovery`
- `\label{lem:pressure-tail-chart-visibility-recovery}`: `pressure_tail_chart_visibility_recovery`
- `\label{cor:finite-window-three-channel-visibility-sufficient-condition}`:
  `three_channel_visibility_sufficient_condition`
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15456

/-! ### 1. Pressure-Source Transfer in the Combined Enhanced-Tail Geometry -/

section EnhancedTailPressureTransfer

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
variable {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]

/-- Same-gauge compatibility in the combined enhanced-tail quotient geometry: a gauge
representative selector `ζsel : Iloc → ↥Γint` attains `combinedTailEnhancedDist` and controls the
annular cutoff-Riesz commutator plus active covariance mismatch affinely in
`combinedTailEnhancedDist` with slope `etaCore ≥ 0` and slack `DeltaCore ≥ 0`. -/
structure IsSameGaugeEnhancedTailCompat (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm)
    (αproj αharm etaCore DeltaCore : ℝ) (ζsel : Iloc → ↥Γint) : Prop where
  /-- Positivity of the projection-tail weight `αproj`. -/
  αproj_pos : 0 < αproj
  /-- Positivity of the harmonic-tail weight `αharm`. -/
  αharm_pos : 0 < αharm
  /-- Nonnegativity of the core slope `etaCore`. -/
  etaCore_nonneg : 0 ≤ etaCore
  /-- Nonnegativity of the core additive slack `DeltaCore`. -/
  DeltaCore_nonneg : 0 ≤ DeltaCore
  /-- Exact attainment of `combinedTailEnhancedDist` along the selected gauge representative
  `ζsel D`. -/
  attains_dist : ∀ D : Iloc,
    combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D =
      ‖D - (ζsel D : Iloc)‖ + αproj * projTailSize Pcl Ucl Rcl D (ζsel D : Iloc) +
        αharm * harmTailSize Jharm Piharm pharm D (ζsel D : Iloc)
  /-- Affine control of the doubled annular commutator and Riesz-weighted active covariance
  mismatch on `D - ζsel D` by `combinedTailEnhancedDist`. -/
  core_bound : ∀ D : Iloc,
    2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - (ζsel D : Iloc)))‖ ^ 2 +
      rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - (ζsel D : Iloc))‖ ≤
        etaCore * combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
          DeltaCore

/-- Conditional pressure-source control in the combined enhanced-tail quotient geometry: under
`IsSameGaugeEnhancedTailCompat`, the intrinsic pressure-source error `intrinsicPressureErr` is
bounded affinely by `combinedTailEnhancedDist` with slope `etaCore + max αproj⁻¹ αharm⁻¹` and
additive slack `DeltaCore`. -/
theorem pressure_source_control_enhanced_tail_geometry
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm etaCore DeltaCore : ℝ}
    {ζsel : Iloc → ↥Γint}
    (hcompat : IsSameGaugeEnhancedTailCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      αproj αharm etaCore DeltaCore ζsel)
    (D : Iloc) :
    intrinsicPressureErr Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      (etaCore + max αproj⁻¹ αharm⁻¹) *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
        DeltaCore := by
  have hmem := (ζsel D).2
  have herr := intrinsicPressureErr_le_sourceSize_of_mem Γint η Pcl uLoc Ucl Rcl Jharm Piharm
    pharm D hmem
  have hcore := hcompat.core_bound D
  have hatt := hcompat.attains_dist D
  let c := max αproj⁻¹ αharm⁻¹
  have hc : 0 ≤ c := (inv_nonneg.mpr hcompat.αproj_pos.le).trans (le_max_left _ _)
  have hTp_nonneg :=
    mul_nonneg hcompat.αproj_pos.le (projTailSize_nonneg Pcl Ucl Rcl D (ζsel D : Iloc))
  have hTh_nonneg :=
    mul_nonneg hcompat.αharm_pos.le (harmTailSize_nonneg Jharm Piharm pharm D (ζsel D : Iloc))
  have h1 : projTailSize Pcl Ucl Rcl D (ζsel D : Iloc) ≤
      c * (αproj * projTailSize Pcl Ucl Rcl D (ζsel D : Iloc)) :=
    (inv_mul_cancel_left₀ hcompat.αproj_pos.ne' _).symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hTp_nonneg)
  have h2 : harmTailSize Jharm Piharm pharm D (ζsel D : Iloc) ≤
      c * (αharm * harmTailSize Jharm Piharm pharm D (ζsel D : Iloc)) :=
    (inv_mul_cancel_left₀ hcompat.αharm_pos.ne' _).symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hTh_nonneg)
  have h3 : 0 ≤ c * ‖D - (ζsel D : Iloc)‖ := mul_nonneg hc (norm_nonneg _)
  have htail :
      projTailSize Pcl Ucl Rcl D (ζsel D : Iloc) +
        harmTailSize Jharm Piharm pharm D (ζsel D : Iloc) ≤
      c * combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D := by
    rw [hatt]
    linarith
  linarith

end EnhancedTailPressureTransfer

section EnhancedTailLocalizedTransfer

variable {Λ : Finset ℤ} {F : ℤ → Type*}
  [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  {Dcl Yobs Iloc Yharm : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
  [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
  [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
  {Kcl : Submodule ℝ Dcl}

/-- Local-to-clean transfer comparison in the combined enhanced-tail quotient geometry, relating
`combinedTailEnhancedDist` and `Mloc` to `cleanQuotientDist` and `compDetectorSize` along a chart
`Θ : Iloc → ↥Kcl` with distortion `0 ≤ epsG < 1`, additive chart loss `0 ≤ deltaG`, and
nonnegative localized residual `ErrLoc`. -/
structure IsEnhancedTailTransferComparison
    (Γcl : Submodule ℝ ↥Kcl) (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, F k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rstep : ∀ k, F k →ₗ[ℝ] F (k + 1))
    (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (Γint : Submodule ℝ Iloc) (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    (Jharm : Yharm →L[ℝ] PressureObsSpace) (Piharm : Yharm →L[ℝ] Yharm)
    (pharm : Iloc →ₗ[ℝ] Yharm) (αproj αharm : ℝ)
    (Θ : Iloc → ↥Kcl) (Mloc ErrLoc : Iloc → ℝ) (epsG deltaG : ℝ) : Prop where
  /-- Nonnegativity of the multiplicative chart distortion `epsG`. -/
  epsG_nonneg : 0 ≤ epsG
  /-- Strict sub-unity bound `epsG < 1`. -/
  epsG_lt_one : epsG < 1
  /-- Nonnegativity of the additive quotient-chart loss `deltaG`. -/
  deltaG_nonneg : 0 ≤ deltaG
  /-- Pointwise nonnegativity of the localized residual functional `ErrLoc`. -/
  err_nonneg : ∀ D : Iloc, 0 ≤ ErrLoc D
  /-- Lower bound on the clean quotient distance of `Θ D` in terms of
  `combinedTailEnhancedDist`. -/
  dist_comparison : ∀ D : Iloc,
    (1 - epsG) *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D - deltaG ≤
      cleanQuotientDist Γcl (Θ D)
  /-- Upper bound on the clean computational detector of `Θ D` by `Mloc D + ErrLoc D`. -/
  detector_comparison : ∀ D : Iloc,
    compDetectorSize coordEquiv Ocl Rstep tax CR CT (Θ D) ≤ Mloc D + ErrLoc D

/-- Enhanced-tail localized residual budget bounding `ErrLoc D` affinely in
`combinedTailEnhancedDist` with nonnegative slope `etaTail` and additive loss `DeltaTail`. -/
structure IsEnhancedTailResidualBudget
    (Γint : Submodule ℝ Iloc) (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    (Jharm : Yharm →L[ℝ] PressureObsSpace) (Piharm : Yharm →L[ℝ] Yharm)
    (pharm : Iloc →ₗ[ℝ] Yharm) (αproj αharm : ℝ)
    (ErrLoc : Iloc → ℝ) (etaTail DeltaTail : ℝ) : Prop where
  /-- Nonnegativity of the residual-budget slope `etaTail`. -/
  etaTail_nonneg : 0 ≤ etaTail
  /-- Nonnegativity of the additive residual loss `DeltaTail`. -/
  DeltaTail_nonneg : 0 ≤ DeltaTail
  /-- Affine upper bound on `ErrLoc D` in terms of `combinedTailEnhancedDist`. -/
  err_bound : ∀ D : Iloc,
    ErrLoc D ≤
      etaTail * combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
        DeltaTail

/-- Conditional localized anti-phantom transfer in the combined enhanced-tail quotient geometry:
in a nontrivial finite-dimensional clean quotient with `CR > 0`, `CT > 0`, gauge compatibility,
a kernel-free clean detector, `IsEnhancedTailTransferComparison`, and
`IsEnhancedTailResidualBudget`, the localized detector `Mloc D` controls
`combinedTailEnhancedDist` with slope `antiphantomConst * (1 - epsG) - etaTail` and additive loss
`antiphantomConst * deltaG + DeltaTail`. -/
theorem enhanced_tail_localized_transfer [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, F k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rstep : ∀ k, F k →ₗ[ℝ] F (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rstep tax)
    (hkf : IsKernelFreeDetector Γcl coordEquiv Ocl Rstep tax)
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {Θ : Iloc → ↥Kcl} {Mloc ErrLoc : Iloc → ℝ} {epsG deltaG etaTail DeltaTail : ℝ}
    (hcomp : IsEnhancedTailTransferComparison Γcl coordEquiv Ocl Rstep tax CR CT
      Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm Θ Mloc ErrLoc epsG deltaG)
    (hbud : IsEnhancedTailResidualBudget Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm
      ErrLoc etaTail DeltaTail)
    (D : Iloc) :
    (antiphantomConst coordEquiv Ocl Rstep tax CR CT hcompat * (1 - epsG) - etaTail) *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D -
      antiphantomConst coordEquiv Ocl Rstep tax CR CT hcompat * deltaG - DeltaTail ≤ Mloc D := by
  have hμ_pos : 0 < antiphantomConst coordEquiv Ocl Rstep tax CR CT hcompat :=
    antiphantomConst_pos_of_isKernelFree hCR hCT hcompat hkf
  have hclean :
      antiphantomConst coordEquiv Ocl Rstep tax CR CT hcompat * cleanQuotientDist Γcl (Θ D) ≤
        compDetectorSize coordEquiv Ocl Rstep tax CR CT (Θ D) :=
    antiphantomConst_mul_cleanQuotientDist_le hCR.le hCT.le hcompat (Θ D)
  have hdist := mul_le_mul_of_nonneg_left (hcomp.dist_comparison D) hμ_pos.le
  have hdet := hcomp.detector_comparison D
  have herr := hbud.err_bound D
  linarith

end EnhancedTailLocalizedTransfer

/-! ### 2. Subclaim Decomposition for Enhanced-Tail Transfer -/

section SubclaimDecomposition

variable {Λ : Finset ℤ} {F : ℤ → Type*}
  [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  {Dcl Yobs Iloc Yharm : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
  [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
  [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
  {Kcl : Submodule ℝ Dcl}

/-- Intrinsic-core visibility channel $X_0(\mathcal{D}; \zeta) = \|\mathcal{D} - \zeta\|$ on a
gauge representative `ζ`. -/
def coreVisChannel (D ζ : Iloc) : ℝ := ‖D - ζ‖

omit [NormedSpace ℝ Iloc] in
/-- Unfolding identity for `coreVisChannel`. -/
theorem coreVisChannel_def (D ζ : Iloc) : coreVisChannel D ζ = ‖D - ζ‖ := by rfl

omit [NormedSpace ℝ Iloc] in
/-- Nonnegativity of `coreVisChannel`. -/
theorem coreVisChannel_nonneg (D ζ : Iloc) : 0 ≤ coreVisChannel D ζ := norm_nonneg _

/-- Weighted clean projection-tail visibility channel
$X_{\mathrm{proj}}(\mathcal{D}; \zeta) = \alpha_{\mathrm{proj}} \,
\mathcal{T}_{\mathrm{proj}}(\mathcal{D}; \zeta)$. -/
def projVisChannel (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    (αproj : ℝ) (D ζ : Iloc) : ℝ :=
  αproj * projTailSize Pcl Ucl Rcl D ζ

/-- Unfolding identity for `projVisChannel`. -/
theorem projVisChannel_def (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    (αproj : ℝ) (D ζ : Iloc) :
    projVisChannel Pcl Ucl Rcl αproj D ζ = αproj * projTailSize Pcl Ucl Rcl D ζ := by rfl

/-- Nonnegativity of `projVisChannel` for `0 ≤ αproj`. -/
theorem projVisChannel_nonneg (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    {αproj : ℝ} (hα : 0 ≤ αproj) (D ζ : Iloc) :
    0 ≤ projVisChannel Pcl Ucl Rcl αproj D ζ :=
  mul_nonneg hα (projTailSize_nonneg Pcl Ucl Rcl D ζ)

/-- Weighted harmonic-tail visibility channel
$X_{\mathrm{harm}}(\mathcal{D}; \zeta) = \alpha_{\mathrm{harm}} \,
\mathcal{T}_{\mathrm{harm}}(\mathcal{D}; \zeta)$. -/
def harmVisChannel (Jharm : Yharm →L[ℝ] PressureObsSpace) (Piharm : Yharm →L[ℝ] Yharm)
    (pharm : Iloc →ₗ[ℝ] Yharm) (αharm : ℝ) (D ζ : Iloc) : ℝ :=
  αharm * harmTailSize Jharm Piharm pharm D ζ

/-- Unfolding identity for `harmVisChannel`. -/
theorem harmVisChannel_def (Jharm : Yharm →L[ℝ] PressureObsSpace) (Piharm : Yharm →L[ℝ] Yharm)
    (pharm : Iloc →ₗ[ℝ] Yharm) (αharm : ℝ) (D ζ : Iloc) :
    harmVisChannel Jharm Piharm pharm αharm D ζ =
      αharm * harmTailSize Jharm Piharm pharm D ζ := by rfl

/-- Nonnegativity of `harmVisChannel` for `0 ≤ αharm`. -/
theorem harmVisChannel_nonneg (Jharm : Yharm →L[ℝ] PressureObsSpace) (Piharm : Yharm →L[ℝ] Yharm)
    (pharm : Iloc →ₗ[ℝ] Yharm) {αharm : ℝ} (hα : 0 ≤ αharm) (D ζ : Iloc) :
    0 ≤ harmVisChannel Jharm Piharm pharm αharm D ζ :=
  mul_nonneg hα (harmTailSize_nonneg Jharm Piharm pharm D ζ)

/-- For any gauge element `ζ ∈ Γint` and nonnegative weights `0 ≤ αproj`, `0 ≤ αharm`, the
combined enhanced-tail distance is bounded above by the sum of the three visibility channels
evaluated at `ζ`. -/
theorem combinedTailEnhancedDist_le_channels (Γint : Submodule ℝ Iloc)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm) {αproj αharm : ℝ}
    (hαp : 0 ≤ αproj) (hαh : 0 ≤ αharm) (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D ≤
      coreVisChannel D ζ + projVisChannel Pcl Ucl Rcl αproj D ζ +
        harmVisChannel Jharm Piharm pharm αharm D ζ := by
  rw [coreVisChannel_def, projVisChannel_def, harmVisChannel_def]
  exact combinedTailEnhancedDist_le_of_mem Γint Pcl Ucl Rcl Jharm Piharm pharm hαp hαh D hζ

/-- Three-channel enhanced-tail chart visibility along a gauge representative selector
`ζsel : Iloc → ↥Γint`, requiring `cleanQuotientDist Γcl (Θ D)` to bound each of `coreVisChannel`,
`projVisChannel`, and `harmVisChannel` from below with positive slopes `κ0, κproj, κharm > 0` and
nonnegative slacks `δ0, δproj, δharm ≥ 0`. -/
structure IsThreeChannelTailVisibility
    (Γcl : Submodule ℝ ↥Kcl) (Γint : Submodule ℝ Iloc)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm)
    (αproj αharm : ℝ) (Θ : Iloc → ↥Kcl) (ζsel : Iloc → ↥Γint)
    (κ0 κproj κharm δ0 δproj δharm : ℝ) : Prop where
  /-- Positivity of the projection-tail weight `αproj`. -/
  αproj_pos : 0 < αproj
  /-- Positivity of the harmonic-tail weight `αharm`. -/
  αharm_pos : 0 < αharm
  /-- Positivity of the intrinsic-core visibility slope `κ0`. -/
  κ0_pos : 0 < κ0
  /-- Positivity of the projection-tail visibility slope `κproj`. -/
  κproj_pos : 0 < κproj
  /-- Positivity of the harmonic-tail visibility slope `κharm`. -/
  κharm_pos : 0 < κharm
  /-- Nonnegativity of the intrinsic-core visibility slack `δ0`. -/
  δ0_nonneg : 0 ≤ δ0
  /-- Nonnegativity of the projection-tail visibility slack `δproj`. -/
  δproj_nonneg : 0 ≤ δproj
  /-- Nonnegativity of the harmonic-tail visibility slack `δharm`. -/
  δharm_nonneg : 0 ≤ δharm
  /-- Intrinsic-core visibility lower bound on `cleanQuotientDist Γcl (Θ D)`. -/
  core_vis : ∀ D : Iloc,
    κ0 * coreVisChannel D (ζsel D : Iloc) - δ0 ≤ cleanQuotientDist Γcl (Θ D)
  /-- Projection-tail visibility lower bound on `cleanQuotientDist Γcl (Θ D)`. -/
  proj_vis : ∀ D : Iloc,
    κproj * projVisChannel Pcl Ucl Rcl αproj D (ζsel D : Iloc) - δproj ≤
      cleanQuotientDist Γcl (Θ D)
  /-- Harmonic-tail visibility lower bound on `cleanQuotientDist Γcl (Θ D)`. -/
  harm_vis : ∀ D : Iloc,
    κharm * harmVisChannel Jharm Piharm pharm αharm D (ζsel D : Iloc) - δharm ≤
      cleanQuotientDist Γcl (Θ D)

/-- Minimum visibility slope $\kappa_\ast = \min\{\kappa_0, \kappa_{\mathrm{proj}},
\kappa_{\mathrm{harm}}\}$. -/
def visMinSlope (κ0 κproj κharm : ℝ) : ℝ := min κ0 (min κproj κharm)

/-- Unfolding identity for `visMinSlope`. -/
theorem visMinSlope_def (κ0 κproj κharm : ℝ) :
    visMinSlope κ0 κproj κharm = min κ0 (min κproj κharm) := by rfl

/-- Positivity of `visMinSlope` when all three channel slopes are positive. -/
theorem visMinSlope_pos {κ0 κproj κharm : ℝ} (h0 : 0 < κ0) (hp : 0 < κproj) (hh : 0 < κharm) :
    0 < visMinSlope κ0 κproj κharm := by
  rw [visMinSlope_def]
  exact lt_min h0 (lt_min hp hh)

/-- Truncated quotient-comparison slope factor $\lambda_G = \min\{1, \kappa_\ast / 3\}$. -/
def visTransferFactor (κ0 κproj κharm : ℝ) : ℝ := min 1 (visMinSlope κ0 κproj κharm / 3)

/-- Unfolding identity for `visTransferFactor`. -/
theorem visTransferFactor_def (κ0 κproj κharm : ℝ) :
    visTransferFactor κ0 κproj κharm = min 1 (visMinSlope κ0 κproj κharm / 3) := by rfl

/-- Strict positivity `0 < visTransferFactor κ0 κproj κharm` for positive channel slopes. -/
theorem visTransferFactor_pos {κ0 κproj κharm : ℝ} (h0 : 0 < κ0) (hp : 0 < κproj)
    (hh : 0 < κharm) : 0 < visTransferFactor κ0 κproj κharm := by
  rw [visTransferFactor_def]
  exact lt_min zero_lt_one (div_pos (visMinSlope_pos h0 hp hh) (by norm_num))

/-- Upper bound `visTransferFactor κ0 κproj κharm ≤ 1`. -/
theorem visTransferFactor_le_one (κ0 κproj κharm : ℝ) :
    visTransferFactor κ0 κproj κharm ≤ 1 := by
  rw [visTransferFactor_def]
  exact min_le_left _ _

/-- Averaged visibility additive slack $\delta_G^{\mathrm{vis}} =
(\delta_0 + \delta_{\mathrm{proj}} + \delta_{\mathrm{harm}}) / 3$. -/
def visAdditiveLoss (δ0 δproj δharm : ℝ) : ℝ := (δ0 + δproj + δharm) / 3

/-- Unfolding identity for `visAdditiveLoss`. -/
theorem visAdditiveLoss_def (δ0 δproj δharm : ℝ) :
    visAdditiveLoss δ0 δproj δharm = (δ0 + δproj + δharm) / 3 := by rfl

/-- Nonnegativity of `visAdditiveLoss` when the three channel slacks are nonnegative. -/
theorem visAdditiveLoss_nonneg {δ0 δproj δharm : ℝ} (h0 : 0 ≤ δ0) (hp : 0 ≤ δproj)
    (hh : 0 ≤ δharm) : 0 ≤ visAdditiveLoss δ0 δproj δharm := by
  rw [visAdditiveLoss_def]
  positivity

/-- Enhanced-tail quotient comparison from three-channel visibility: under
`IsThreeChannelTailVisibility`, `cleanQuotientDist Γcl (Θ D)` dominates
`visTransferFactor κ0 κproj κharm * combinedTailEnhancedDist ... D -
visAdditiveLoss δ0 δproj δharm`, with distortion `epsG = 1 - visTransferFactor κ0 κproj κharm`
satisfying `0 ≤ epsG < 1`. -/
theorem enhanced_tail_quotient_comparison_from_channels
    {Γcl : Submodule ℝ ↥Kcl} {Γint : Submodule ℝ Iloc}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    {Θ : Iloc → ↥Kcl} {ζsel : Iloc → ↥Γint}
    {κ0 κproj κharm δ0 δproj δharm : ℝ}
    (hvis : IsThreeChannelTailVisibility Γcl Γint Pcl Ucl Rcl Jharm Piharm pharm
      αproj αharm Θ ζsel κ0 κproj κharm δ0 δproj δharm) :
    (0 ≤ 1 - visTransferFactor κ0 κproj κharm ∧
      1 - visTransferFactor κ0 κproj κharm < 1 ∧
      0 ≤ visAdditiveLoss δ0 δproj δharm) ∧
    ∀ D : Iloc,
      visTransferFactor κ0 κproj κharm *
          combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D -
        visAdditiveLoss δ0 δproj δharm ≤ cleanQuotientDist Γcl (Θ D) := by
  have hlam_pos := visTransferFactor_pos hvis.κ0_pos hvis.κproj_pos hvis.κharm_pos
  have hlam_le_one := visTransferFactor_le_one κ0 κproj κharm
  have hδ_nonneg := visAdditiveLoss_nonneg hvis.δ0_nonneg hvis.δproj_nonneg hvis.δharm_nonneg
  refine ⟨⟨by linarith, by linarith, hδ_nonneg⟩, fun D ↦ ?_⟩
  have h0 := hvis.core_vis D
  have hp := hvis.proj_vis D
  have hh := hvis.harm_vis D
  have hX0_nn := coreVisChannel_nonneg D (ζsel D : Iloc)
  have hXp_nn := projVisChannel_nonneg Pcl Ucl Rcl hvis.αproj_pos.le D (ζsel D : Iloc)
  have hXh_nn := harmVisChannel_nonneg Jharm Piharm pharm hvis.αharm_pos.le D (ζsel D : Iloc)
  have hκ_le0 : visMinSlope κ0 κproj κharm ≤ κ0 := min_le_left _ _
  have hκ_lep : visMinSlope κ0 κproj κharm ≤ κproj :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hκ_leh : visMinSlope κ0 κproj κharm ≤ κharm :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hm0 := mul_le_mul_of_nonneg_right hκ_le0 hX0_nn
  have hmp := mul_le_mul_of_nonneg_right hκ_lep hXp_nn
  have hmh := mul_le_mul_of_nonneg_right hκ_leh hXh_nn
  have hdist_le := combinedTailEnhancedDist_le_channels Γint Pcl Ucl Rcl Jharm Piharm pharm
    hvis.αproj_pos.le hvis.αharm_pos.le D (ζsel D).2
  have hκ_pos := visMinSlope_pos hvis.κ0_pos hvis.κproj_pos hvis.κharm_pos
  have hstep1 :
      (visMinSlope κ0 κproj κharm / 3) *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D ≤
      (visMinSlope κ0 κproj κharm / 3) *
        (coreVisChannel D (ζsel D : Iloc) +
          projVisChannel Pcl Ucl Rcl αproj D (ζsel D : Iloc) +
          harmVisChannel Jharm Piharm pharm αharm D (ζsel D : Iloc)) :=
    mul_le_mul_of_nonneg_left hdist_le (by positivity)
  have hlam_le_third : visTransferFactor κ0 κproj κharm ≤ visMinSlope κ0 κproj κharm / 3 := by
    rw [visTransferFactor_def]; exact min_le_right _ _
  have hdist_nn := combinedTailEnhancedDist_nonneg Γint Pcl Ucl Rcl Jharm Piharm pharm
    hvis.αproj_pos.le hvis.αharm_pos.le D
  have hstep2 := mul_le_mul_of_nonneg_right hlam_le_third hdist_nn
  rw [visAdditiveLoss_def]
  linarith

/-- Core pressure-source ledger residual
$\mathcal{R}_{\mathrm{core}}(\mathcal{D}) = 2 C_\eta \|u_{\zeta_\ast}\|_{L^3(A_{3/4,1})}^2 +
C_{\mathrm{Riesz}} \|M_{\zeta_\ast}^{\mathrm{act}}\|_{X_{\mathrm{src}}}$ along `ζsel`. -/
def coreLedgerResidual {Γint : Submodule ℝ Iloc} (η : NormalizedCutoff)
    (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    (ζsel : Iloc → ↥Γint) (D : Iloc) : ℝ :=
  2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - (ζsel D : Iloc)))‖ ^ 2 +
    rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - (ζsel D : Iloc))‖

/-- Unfolding identity for `coreLedgerResidual`. -/
theorem coreLedgerResidual_def {Γint : Submodule ℝ Iloc} (η : NormalizedCutoff)
    (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    coreLedgerResidual η uLoc Ucl Rcl ζsel D =
      2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - (ζsel D : Iloc)))‖ ^ 2 +
        rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - (ζsel D : Iloc))‖ := by rfl

/-- Nonnegativity of `coreLedgerResidual`. -/
theorem coreLedgerResidual_nonneg {Γint : Submodule ℝ Iloc} (η : NormalizedCutoff)
    (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    (ζsel : Iloc → ↥Γint) (D : Iloc) :
    0 ≤ coreLedgerResidual η uLoc Ucl Rcl ζsel D := by
  rw [coreLedgerResidual_def]
  exact add_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (quadraticCommutatorConst_nonneg η)) (sq_nonneg _))
    (mul_nonneg rieszBoundConst_nonneg (norm_nonneg _))

/-- Quotient pressure-tail ledger residual
$\mathcal{R}_{\mathrm{tail}}(\mathcal{D}) = \mathcal{T}_{\mathrm{proj},q}(\mathcal{D}) +
\mathcal{T}_{\mathrm{harm},q}(\mathcal{D})$. -/
def tailLedgerResidual (Γint : Submodule ℝ Iloc)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm) (D : Iloc) : ℝ :=
  projTailQuotientSize Γint Pcl Ucl Rcl D + harmTailQuotientSize Γint Jharm Piharm pharm D

/-- Unfolding identity for `tailLedgerResidual`. -/
theorem tailLedgerResidual_def (Γint : Submodule ℝ Iloc)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm) (D : Iloc) :
    tailLedgerResidual Γint Pcl Ucl Rcl Jharm Piharm pharm D =
      projTailQuotientSize Γint Pcl Ucl Rcl D +
        harmTailQuotientSize Γint Jharm Piharm pharm D := by rfl

/-- Nonnegativity of `tailLedgerResidual`. -/
theorem tailLedgerResidual_nonneg (Γint : Submodule ℝ Iloc)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm) (D : Iloc) :
    0 ≤ tailLedgerResidual Γint Pcl Ucl Rcl Jharm Piharm pharm D := by
  rw [tailLedgerResidual_def]
  exact add_nonneg (projTailQuotientSize_nonneg Γint Pcl Ucl Rcl D)
    (harmTailQuotientSize_nonneg Γint Jharm Piharm pharm D)

/-- Six-term decomposed enhanced-tail residual functional
$\mathrm{Err}_{\Lambda,\mathrm{dec}}^{\mathrm{loc}}(\mathcal{D}) =
\mathcal{R}_{\mathrm{core}}(\mathcal{D}) + \mathcal{R}_{\mathrm{tail}}(\mathcal{D}) +
\mathcal{R}_{\mathrm{chart}}(\mathcal{D}) + \mathcal{R}_{\mathrm{loc}}(\mathcal{D}) +
\mathcal{R}_{\mathrm{rep}}(\mathcal{D}) + \mathcal{R}_{\mathrm{gate}}(\mathcal{D})$. -/
def decomposedTailResidual (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm) (ζsel : Iloc → ↥Γint)
    (Rchart Rloc Rrep Rgate : Iloc → ℝ) (D : Iloc) : ℝ :=
  coreLedgerResidual η uLoc Ucl Rcl ζsel D +
    tailLedgerResidual Γint Pcl Ucl Rcl Jharm Piharm pharm D +
    Rchart D + Rloc D + Rrep D + Rgate D

/-- Unfolding identity for `decomposedTailResidual`. -/
theorem decomposedTailResidual_def (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm) (ζsel : Iloc → ↥Γint)
    (Rchart Rloc Rrep Rgate : Iloc → ℝ) (D : Iloc) :
    decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        Rchart Rloc Rrep Rgate D =
      coreLedgerResidual η uLoc Ucl Rcl ζsel D +
        tailLedgerResidual Γint Pcl Ucl Rcl Jharm Piharm pharm D +
        Rchart D + Rloc D + Rrep D + Rgate D := by rfl

/-- Nonnegativity of `decomposedTailResidual` when the four finite-window residual functionals are
nonnegative. -/
theorem decomposedTailResidual_nonneg (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm) (ζsel : Iloc → ↥Γint)
    {Rchart Rloc Rrep Rgate : Iloc → ℝ} {D : Iloc}
    (hchart : 0 ≤ Rchart D) (hloc : 0 ≤ Rloc D) (hrep : 0 ≤ Rrep D) (hgate : 0 ≤ Rgate D) :
    0 ≤ decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
      Rchart Rloc Rrep Rgate D := by
  rw [decomposedTailResidual_def]
  have hcore := coreLedgerResidual_nonneg η uLoc Ucl Rcl ζsel D
  have htail := tailLedgerResidual_nonneg Γint Pcl Ucl Rcl Jharm Piharm pharm D
  linarith

/-- Enhanced-tail detector comparison and four-channel residual sub-budget hypothesis for chart,
localization, reproduction, and gate/tax residuals. -/
structure IsEnhancedTailSubbudgets
    (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, F k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rstep : ∀ k, F k →ₗ[ℝ] F (k + 1))
    (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm)
    (αproj αharm : ℝ) (Θ : Iloc → ↥Kcl) (Mloc : Iloc → ℝ) (ζsel : Iloc → ↥Γint)
    (Rchart Rloc Rrep Rgate : Iloc → ℝ)
    (etaChart etaLoc etaRep etaGate DeltaChart DeltaLoc DeltaRep DeltaGate : ℝ) : Prop where
  /-- Pointwise nonnegativity of `Rchart`. -/
  Rchart_nonneg : ∀ D : Iloc, 0 ≤ Rchart D
  /-- Pointwise nonnegativity of `Rloc`. -/
  Rloc_nonneg : ∀ D : Iloc, 0 ≤ Rloc D
  /-- Pointwise nonnegativity of `Rrep`. -/
  Rrep_nonneg : ∀ D : Iloc, 0 ≤ Rrep D
  /-- Pointwise nonnegativity of `Rgate`. -/
  Rgate_nonneg : ∀ D : Iloc, 0 ≤ Rgate D
  /-- Nonnegativity of the chart slope `etaChart`. -/
  etaChart_nonneg : 0 ≤ etaChart
  /-- Nonnegativity of the localization slope `etaLoc`. -/
  etaLoc_nonneg : 0 ≤ etaLoc
  /-- Nonnegativity of the reproduction slope `etaRep`. -/
  etaRep_nonneg : 0 ≤ etaRep
  /-- Nonnegativity of the gate/tax slope `etaGate`. -/
  etaGate_nonneg : 0 ≤ etaGate
  /-- Nonnegativity of the chart slack `DeltaChart`. -/
  DeltaChart_nonneg : 0 ≤ DeltaChart
  /-- Nonnegativity of the localization slack `DeltaLoc`. -/
  DeltaLoc_nonneg : 0 ≤ DeltaLoc
  /-- Nonnegativity of the reproduction slack `DeltaRep`. -/
  DeltaRep_nonneg : 0 ≤ DeltaRep
  /-- Nonnegativity of the gate/tax slack `DeltaGate`. -/
  DeltaGate_nonneg : 0 ≤ DeltaGate
  /-- Detector comparison mediated by the six-term residual ledger. -/
  detector_comparison : ∀ D : Iloc,
    compDetectorSize coordEquiv Ocl Rstep tax CR CT (Θ D) ≤
      Mloc D + decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        Rchart Rloc Rrep Rgate D
  /-- Affine sub-budget bound for the chart residual `Rchart`. -/
  chart_bound : ∀ D : Iloc,
    Rchart D ≤
      etaChart * combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
        DeltaChart
  /-- Affine sub-budget bound for the localization leakage residual `Rloc`. -/
  loc_bound : ∀ D : Iloc,
    Rloc D ≤
      etaLoc * combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
        DeltaLoc
  /-- Affine sub-budget bound for the reproduction drift residual `Rrep`. -/
  rep_bound : ∀ D : Iloc,
    Rrep D ≤
      etaRep * combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
        DeltaRep
  /-- Affine sub-budget bound for the gate/tax mismatch residual `Rgate`. -/
  gate_bound : ∀ D : Iloc,
    Rgate D ≤
      etaGate * combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D +
        DeltaGate

/-- Total decomposed residual-budget slope
$\eta_{\Lambda,\mathrm{dec}}^{\sharp,\mathrm{tail}} = \eta_{\mathrm{core}} +
\max\{\alpha_{\mathrm{proj}}^{-1}, \alpha_{\mathrm{harm}}^{-1}\} + \eta_{\mathrm{chart}} +
\eta_{\mathrm{loc}} + \eta_{\mathrm{rep}} + \eta_{\mathrm{gate}}$. -/
def decTailSlope (etaCore αproj αharm etaChart etaLoc etaRep etaGate : ℝ) : ℝ :=
  etaCore + max αproj⁻¹ αharm⁻¹ + etaChart + etaLoc + etaRep + etaGate

/-- Unfolding identity for `decTailSlope`. -/
theorem decTailSlope_def (etaCore αproj αharm etaChart etaLoc etaRep etaGate : ℝ) :
    decTailSlope etaCore αproj αharm etaChart etaLoc etaRep etaGate =
      etaCore + max αproj⁻¹ αharm⁻¹ + etaChart + etaLoc + etaRep + etaGate := by rfl

/-- Total decomposed residual-budget additive loss
$\Delta_{\Lambda,\mathrm{dec}}^{\sharp,\mathrm{tail}} = \Delta_{\mathrm{core}} +
\Delta_{\mathrm{chart}} + \Delta_{\mathrm{loc}} + \Delta_{\mathrm{rep}} +
\Delta_{\mathrm{gate}}$. -/
def decTailLoss (DeltaCore DeltaChart DeltaLoc DeltaRep DeltaGate : ℝ) : ℝ :=
  DeltaCore + DeltaChart + DeltaLoc + DeltaRep + DeltaGate

/-- Unfolding identity for `decTailLoss`. -/
theorem decTailLoss_def (DeltaCore DeltaChart DeltaLoc DeltaRep DeltaGate : ℝ) :
    decTailLoss DeltaCore DeltaChart DeltaLoc DeltaRep DeltaGate =
      DeltaCore + DeltaChart + DeltaLoc + DeltaRep + DeltaGate := by rfl

/-- Enhanced-tail residual budget assembled from `IsSameGaugeEnhancedTailCompat` and
`IsEnhancedTailSubbudgets`, proving both the detector comparison and the
`IsEnhancedTailResidualBudget` realization for `decomposedTailResidual` with constants
`decTailSlope` and `decTailLoss`. -/
theorem enhanced_tail_residual_budget_from_subbudgets
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, F k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rstep : ∀ k, F k →ₗ[ℝ] F (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm etaCore DeltaCore : ℝ}
    {Θ : Iloc → ↥Kcl} {Mloc : Iloc → ℝ} {ζsel : Iloc → ↥Γint}
    {Rchart Rloc Rrep Rgate : Iloc → ℝ}
    {etaChart etaLoc etaRep etaGate DeltaChart DeltaLoc DeltaRep DeltaGate : ℝ}
    (hcore : IsSameGaugeEnhancedTailCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      αproj αharm etaCore DeltaCore ζsel)
    (hsub : IsEnhancedTailSubbudgets coordEquiv Ocl Rstep tax CR CT
      Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm αproj αharm Θ Mloc ζsel
      Rchart Rloc Rrep Rgate etaChart etaLoc etaRep etaGate
      DeltaChart DeltaLoc DeltaRep DeltaGate) :
    (∀ D : Iloc,
      compDetectorSize coordEquiv Ocl Rstep tax CR CT (Θ D) ≤
        Mloc D + decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
          Rchart Rloc Rrep Rgate D) ∧
    IsEnhancedTailResidualBudget Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm
      (decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        Rchart Rloc Rrep Rgate)
      (decTailSlope etaCore αproj αharm etaChart etaLoc etaRep etaGate)
      (decTailLoss DeltaCore DeltaChart DeltaLoc DeltaRep DeltaGate) := by
  refine ⟨hsub.detector_comparison, ?_⟩
  have hc_nn : 0 ≤ max αproj⁻¹ αharm⁻¹ :=
    (inv_nonneg.mpr hcore.αproj_pos.le).trans (le_max_left _ _)
  refine
    { etaTail_nonneg := by
        rw [decTailSlope_def]
        have := hcore.etaCore_nonneg; have := hsub.etaChart_nonneg
        have := hsub.etaLoc_nonneg; have := hsub.etaRep_nonneg; have := hsub.etaGate_nonneg
        generalize max αproj⁻¹ αharm⁻¹ = c at *
        linarith
      DeltaTail_nonneg := by
        rw [decTailLoss_def]
        have := hcore.DeltaCore_nonneg; have := hsub.DeltaChart_nonneg
        have := hsub.DeltaLoc_nonneg; have := hsub.DeltaRep_nonneg
        have := hsub.DeltaGate_nonneg
        linarith
      err_bound := fun D ↦ ?_ }
  rw [decomposedTailResidual_def, coreLedgerResidual_def, tailLedgerResidual_def,
    decTailSlope_def, decTailLoss_def]
  have h1 := hcore.core_bound D
  have h2 := simultaneous_pressure_tail_observability Γint Pcl Ucl Rcl Jharm Piharm pharm
    hcore.αproj_pos hcore.αharm_pos D
  have h3 := hsub.chart_bound D
  have h4 := hsub.loc_bound D
  have h5 := hsub.rep_bound D
  have h6 := hsub.gate_bound D
  generalize max αproj⁻¹ αharm⁻¹ = c at *
  linarith

/-- Subclaim criterion for enhanced-tail localized transfer: combining three-channel chart
visibility, same-gauge enhanced-tail core compatibility, and the four residual sub-budgets yields
both `IsEnhancedTailTransferComparison` (with `1 - epsG = visTransferFactor κ0 κproj κharm` and
`deltaG = visAdditiveLoss δ0 δproj δharm`) and the quantitative enhanced-tail localized transfer
inequality. -/
theorem subclaim_criterion_enhanced_tail_localized_transfer [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, F k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rstep : ∀ k, F k →ₗ[ℝ] F (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rstep tax)
    (hkf : IsKernelFreeDetector Γcl coordEquiv Ocl Rstep tax)
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm etaCore DeltaCore : ℝ}
    {Θ : Iloc → ↥Kcl} {Mloc : Iloc → ℝ} {ζvis ζsel : Iloc → ↥Γint}
    {κ0 κproj κharm δ0 δproj δharm : ℝ}
    {Rchart Rloc Rrep Rgate : Iloc → ℝ}
    {etaChart etaLoc etaRep etaGate DeltaChart DeltaLoc DeltaRep DeltaGate : ℝ}
    (hvis : IsThreeChannelTailVisibility Γcl Γint Pcl Ucl Rcl Jharm Piharm pharm
      αproj αharm Θ ζvis κ0 κproj κharm δ0 δproj δharm)
    (hcore : IsSameGaugeEnhancedTailCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      αproj αharm etaCore DeltaCore ζsel)
    (hsub : IsEnhancedTailSubbudgets coordEquiv Ocl Rstep tax CR CT
      Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm αproj αharm Θ Mloc ζsel
      Rchart Rloc Rrep Rgate etaChart etaLoc etaRep etaGate
      DeltaChart DeltaLoc DeltaRep DeltaGate)
    (D : Iloc) :
    (antiphantomConst coordEquiv Ocl Rstep tax CR CT hcompat *
          visTransferFactor κ0 κproj κharm -
        decTailSlope etaCore αproj αharm etaChart etaLoc etaRep etaGate) *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D -
      antiphantomConst coordEquiv Ocl Rstep tax CR CT hcompat *
        visAdditiveLoss δ0 δproj δharm -
      decTailLoss DeltaCore DeltaChart DeltaLoc DeltaRep DeltaGate ≤ Mloc D := by
  obtain ⟨⟨heps_nn, heps_lt, hδ_nn⟩, hqcomp⟩ :=
    enhanced_tail_quotient_comparison_from_channels hvis
  obtain ⟨hdet, hbud⟩ := enhanced_tail_residual_budget_from_subbudgets hcore hsub
  have hcomp : IsEnhancedTailTransferComparison Γcl coordEquiv Ocl Rstep tax CR CT
      Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm Θ Mloc
      (decomposedTailResidual Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm ζsel
        Rchart Rloc Rrep Rgate)
      (1 - visTransferFactor κ0 κproj κharm) (visAdditiveLoss δ0 δproj δharm) :=
    { epsG_nonneg := heps_nn
      epsG_lt_one := heps_lt
      deltaG_nonneg := hδ_nn
      err_nonneg := fun X ↦ decomposedTailResidual_nonneg Γint η Pcl uLoc Ucl Rcl Jharm Piharm
        pharm ζsel (hsub.Rchart_nonneg X) (hsub.Rloc_nonneg X) (hsub.Rrep_nonneg X)
        (hsub.Rgate_nonneg X)
      dist_comparison := fun X ↦ by simpa [sub_sub_cancel] using hqcomp X
      detector_comparison := hdet }
  have htr := enhanced_tail_localized_transfer hCR hCT hcompat hkf hcomp hbud D
  simpa [sub_sub_cancel] using htr

end SubclaimDecomposition

/-! ### 3. Intrinsic-Core Chart Visibility from a Quotient Left Inverse -/

section CoreQuotientVisibility

variable {Dcl Iloc : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
  {Kcl : Submodule ℝ Dcl}

/-- Intrinsic quotient class $[\mathcal{D}]_{\mathrm{int}} \in
\mathfrak{I}_\Lambda^{\mathrm{loc}} / \Gamma_\Lambda^{\mathrm{int}}$. -/
def intrinsicQuotientClass (Γint : Submodule ℝ Iloc) (D : Iloc) : Iloc ⧸ Γint :=
  Submodule.Quotient.mk D

/-- Unfolding identity for `intrinsicQuotientClass`. -/
theorem intrinsicQuotientClass_def (Γint : Submodule ℝ Iloc) (D : Iloc) :
    intrinsicQuotientClass Γint D = Submodule.Quotient.mk D := by rfl

/-- Equality between the quotient norm of `intrinsicQuotientClass Γint D` and
`subspaceQuotientDist Γint D`. -/
@[simp, grind =]
theorem norm_intrinsicQuotientClass (Γint : Submodule ℝ Iloc) (D : Iloc) :
    ‖intrinsicQuotientClass Γint D‖ = subspaceQuotientDist Γint D :=
  (subspaceQuotientDist_eq_quotient_norm Γint D).symm

/-- Clean quotient class $[d]_{\mathrm{cl}} \in
\mathcal{K}_\Lambda^{\mathrm{cl}} / \Gamma_\Lambda^{\mathrm{cl}}$. -/
def cleanQuotientClass (Γcl : Submodule ℝ ↥Kcl) (d : ↥Kcl) : ↥Kcl ⧸ Γcl :=
  Submodule.Quotient.mk d

/-- Unfolding identity for `cleanQuotientClass`. -/
theorem cleanQuotientClass_def (Γcl : Submodule ℝ ↥Kcl) (d : ↥Kcl) :
    cleanQuotientClass Γcl d = Submodule.Quotient.mk d := by rfl

/-- Equality between the quotient norm of `cleanQuotientClass Γcl d` and
`cleanQuotientDist Γcl d`. -/
@[simp, grind =]
theorem norm_cleanQuotientClass (Γcl : Submodule ℝ ↥Kcl) (d : ↥Kcl) :
    ‖cleanQuotientClass Γcl d‖ = cleanQuotientDist Γcl d :=
  (cleanQuotientDist_eq_quotient_norm Γcl d).symm

/-- Bounded intrinsic-core quotient left inverse up to additive reconstruction defect `δrec ≥ 0`:
a linear map `Lcore : (↥Kcl ⧸ Γcl) →ₗ[ℝ] (Iloc ⧸ Γint)` with operator bound `Ccore > 0`
approximating `[D]_int` from `[Θ D]_cl` within `δrec`. -/
structure IsBoundedCoreQuotientLeftInverse (Γcl : Submodule ℝ ↥Kcl) (Γint : Submodule ℝ Iloc)
    (Θ : Iloc → ↥Kcl) (Lcore : (↥Kcl ⧸ Γcl) →ₗ[ℝ] (Iloc ⧸ Γint))
    (Ccore δrec : ℝ) : Prop where
  /-- Positivity of the operator bound `Ccore`. -/
  Ccore_pos : 0 < Ccore
  /-- Nonnegativity of the quotient reconstruction defect `δrec`. -/
  δrec_nonneg : 0 ≤ δrec
  /-- Operator norm bound `‖Lcore q‖ ≤ Ccore * ‖q‖` on clean quotient classes. -/
  op_bound : ∀ q : ↥Kcl ⧸ Γcl, ‖Lcore q‖ ≤ Ccore * ‖q‖
  /-- Approximate left-inverse reconstruction bound on `[D]_int - Lcore [Θ D]_cl`. -/
  rec_bound : ∀ D : Iloc,
    ‖intrinsicQuotientClass Γint D - Lcore (cleanQuotientClass Γcl (Θ D))‖ ≤ δrec

/-- Controlled same-gauge core representative condition bounding `coreVisChannel D (ζsel D)`
affinely by `subspaceQuotientDist Γint D` with slope `Csel > 0` and slack `δsel ≥ 0`. -/
structure IsControlledSameGaugeCoreRep (Γint : Submodule ℝ Iloc) (ζsel : Iloc → ↥Γint)
    (Csel δsel : ℝ) : Prop where
  /-- Positivity of the representative-selection constant `Csel`. -/
  Csel_pos : 0 < Csel
  /-- Nonnegativity of the representative-selection slack `δsel`. -/
  δsel_nonneg : 0 ≤ δsel
  /-- Affine control of `coreVisChannel D (ζsel D)` by `subspaceQuotientDist Γint D`. -/
  sel_bound : ∀ D : Iloc,
    coreVisChannel D (ζsel D : Iloc) ≤ Csel * subspaceQuotientDist Γint D + δsel

/-- Intrinsic-core chart visibility from a bounded quotient left inverse and controlled same-gauge
representative: `cleanQuotientDist Γcl (Θ D)` dominates `coreVisChannel D (ζsel D)` with slope
`1 / (Ccore * Csel)` and additive slack `δsel / (Ccore * Csel) + δrec / Ccore`. -/
theorem intrinsic_core_chart_visibility_left_inverse
    {Γcl : Submodule ℝ ↥Kcl} {Γint : Submodule ℝ Iloc}
    {Θ : Iloc → ↥Kcl} {Lcore : (↥Kcl ⧸ Γcl) →ₗ[ℝ] (Iloc ⧸ Γint)}
    {ζsel : Iloc → ↥Γint} {Ccore δrec Csel δsel : ℝ}
    (hleft : IsBoundedCoreQuotientLeftInverse Γcl Γint Θ Lcore Ccore δrec)
    (hsel : IsControlledSameGaugeCoreRep Γint ζsel Csel δsel)
    (D : Iloc) :
    (1 / (Ccore * Csel)) * coreVisChannel D (ζsel D : Iloc) -
        (δsel / (Ccore * Csel) + δrec / Ccore) ≤
      cleanQuotientDist Γcl (Θ D) := by
  have hCcore := hleft.Ccore_pos
  have hCsel := hsel.Csel_pos
  have hprod : 0 < Ccore * Csel := mul_pos hCcore hCsel
  have htri :
      ‖intrinsicQuotientClass Γint D‖ ≤
        ‖Lcore (cleanQuotientClass Γcl (Θ D))‖ +
          ‖intrinsicQuotientClass Γint D - Lcore (cleanQuotientClass Γcl (Θ D))‖ := by
    have h := norm_add_le (Lcore (cleanQuotientClass Γcl (Θ D)))
      (intrinsicQuotientClass Γint D - Lcore (cleanQuotientClass Γcl (Θ D)))
    simpa [add_sub_cancel] using h
  have hrec := hleft.rec_bound D
  have hop := hleft.op_bound (cleanQuotientClass Γcl (Θ D))
  rw [norm_intrinsicQuotientClass] at htri
  rw [norm_cleanQuotientClass] at hop
  have hdist_le :
      subspaceQuotientDist Γint D ≤ Ccore * cleanQuotientDist Γcl (Θ D) + δrec := by
    linarith
  have hselD := hsel.sel_bound D
  have hX_le :
      coreVisChannel D (ζsel D : Iloc) ≤
        Ccore * Csel * cleanQuotientDist Γcl (Θ D) + (δsel + Csel * δrec) := by
    have hmul := mul_le_mul_of_nonneg_left hdist_le hCsel.le
    linarith
  have hdiv := div_le_div_of_nonneg_right hX_le hprod.le
  have hrew1 :
      (Ccore * Csel * cleanQuotientDist Γcl (Θ D) + (δsel + Csel * δrec)) / (Ccore * Csel) =
        cleanQuotientDist Γcl (Θ D) + (δsel / (Ccore * Csel) + δrec / Ccore) := by
    field_simp [hCcore.ne', hCsel.ne']
  have hrew2 :
      coreVisChannel D (ζsel D : Iloc) / (Ccore * Csel) =
        (1 / (Ccore * Csel)) * coreVisChannel D (ζsel D : Iloc) := by
    ring
  rw [hrew1, hrew2] at hdiv
  linarith

end CoreQuotientVisibility

/-! ### 4. Pressure-Tail Chart Visibility from Clean Tail Recovery -/

section PressureTailRecovery

variable {Dcl Iloc Yharm YprojTail YharmTail : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
  [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
  [NormedAddCommGroup YprojTail] [NormedSpace ℝ YprojTail]
  [NormedAddCommGroup YharmTail] [NormedSpace ℝ YharmTail]
  {Kcl : Submodule ℝ Dcl}

/-- Norm-preserving finite-window tail representations `τproj : Iloc → Iloc → YprojTail` and
`τharm : Iloc → Iloc → YharmTail` whose norms equal `projTailSize` and `harmTailSize` for every
`D` and `ζ`. -/
structure IsTailNormRep (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    (Jharm : Yharm →L[ℝ] PressureObsSpace) (Piharm : Yharm →L[ℝ] Yharm)
    (pharm : Iloc →ₗ[ℝ] Yharm)
    (τproj : Iloc → Iloc → YprojTail) (τharm : Iloc → Iloc → YharmTail) : Prop where
  /-- Exact norm identity `‖τproj D ζ‖ = projTailSize Pcl Ucl Rcl D ζ`. -/
  norm_τproj : ∀ D ζ : Iloc, ‖τproj D ζ‖ = projTailSize Pcl Ucl Rcl D ζ
  /-- Exact norm identity `‖τharm D ζ‖ = harmTailSize Jharm Piharm pharm D ζ`. -/
  norm_τharm : ∀ D ζ : Iloc, ‖τharm D ζ‖ = harmTailSize Jharm Piharm pharm D ζ

/-- Bounded clean-quotient recovery of the selected projection and harmonic pressure tails via
linear maps `Lproj : (↥Kcl ⧸ Γcl) →ₗ[ℝ] YprojTail` and `Lharm : (↥Kcl ⧸ Γcl) →ₗ[ℝ] YharmTail`
up to additive reconstruction defects `δprojRec, δharmRec ≥ 0`. -/
structure IsCleanQuotientPressureTailRecovery
    (Γcl : Submodule ℝ ↥Kcl) (Γint : Submodule ℝ Iloc)
    (Θ : Iloc → ↥Kcl) (ζsel : Iloc → ↥Γint)
    (τproj : Iloc → Iloc → YprojTail) (τharm : Iloc → Iloc → YharmTail)
    (Lproj : (↥Kcl ⧸ Γcl) →ₗ[ℝ] YprojTail) (Lharm : (↥Kcl ⧸ Γcl) →ₗ[ℝ] YharmTail)
    (Cproj Charm δprojRec δharmRec : ℝ) : Prop where
  /-- Positivity of the projection-recovery operator bound `Cproj`. -/
  Cproj_pos : 0 < Cproj
  /-- Positivity of the harmonic-recovery operator bound `Charm`. -/
  Charm_pos : 0 < Charm
  /-- Nonnegativity of the projection-tail reconstruction defect `δprojRec`. -/
  δprojRec_nonneg : 0 ≤ δprojRec
  /-- Nonnegativity of the harmonic-tail reconstruction defect `δharmRec`. -/
  δharmRec_nonneg : 0 ≤ δharmRec
  /-- Operator norm bound `‖Lproj q‖ ≤ Cproj * ‖q‖`. -/
  proj_op_bound : ∀ q : ↥Kcl ⧸ Γcl, ‖Lproj q‖ ≤ Cproj * ‖q‖
  /-- Operator norm bound `‖Lharm q‖ ≤ Charm * ‖q‖`. -/
  harm_op_bound : ∀ q : ↥Kcl ⧸ Γcl, ‖Lharm q‖ ≤ Charm * ‖q‖
  /-- Projection-tail reconstruction bound along `ζsel D`. -/
  proj_rec_bound : ∀ D : Iloc,
    ‖τproj D (ζsel D : Iloc) - Lproj (cleanQuotientClass Γcl (Θ D))‖ ≤ δprojRec
  /-- Harmonic-tail reconstruction bound along `ζsel D`. -/
  harm_rec_bound : ∀ D : Iloc,
    ‖τharm D (ζsel D : Iloc) - Lharm (cleanQuotientClass Γcl (Θ D))‖ ≤ δharmRec

/-- Pressure-tail chart visibility from clean quotient recovery: for `αproj > 0` and `αharm > 0`,
`IsTailNormRep` and `IsCleanQuotientPressureTailRecovery` yield lower bounds on
`cleanQuotientDist Γcl (Θ D)` in terms of `projVisChannel` (with slope `1 / (αproj * Cproj)` and
slack `δprojRec / Cproj`) and `harmVisChannel` (with slope `1 / (αharm * Charm)` and slack
`δharmRec / Charm`). -/
theorem pressure_tail_chart_visibility_recovery
    {Γcl : Submodule ℝ ↥Kcl} {Γint : Submodule ℝ Iloc}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    (hαp : 0 < αproj) (hαh : 0 < αharm)
    {Θ : Iloc → ↥Kcl} {ζsel : Iloc → ↥Γint}
    {τproj : Iloc → Iloc → YprojTail} {τharm : Iloc → Iloc → YharmTail}
    {Lproj : (↥Kcl ⧸ Γcl) →ₗ[ℝ] YprojTail} {Lharm : (↥Kcl ⧸ Γcl) →ₗ[ℝ] YharmTail}
    {Cproj Charm δprojRec δharmRec : ℝ}
    (hrep : IsTailNormRep Pcl Ucl Rcl Jharm Piharm pharm τproj τharm)
    (hrec : IsCleanQuotientPressureTailRecovery Γcl Γint Θ ζsel τproj τharm Lproj Lharm
      Cproj Charm δprojRec δharmRec)
    (D : Iloc) :
    ((1 / (αproj * Cproj)) * projVisChannel Pcl Ucl Rcl αproj D (ζsel D : Iloc) -
        δprojRec / Cproj ≤ cleanQuotientDist Γcl (Θ D)) ∧
    ((1 / (αharm * Charm)) * harmVisChannel Jharm Piharm pharm αharm D (ζsel D : Iloc) -
        δharmRec / Charm ≤ cleanQuotientDist Γcl (Θ D)) := by
  constructor
  · have hCp := hrec.Cproj_pos
    have htri :
        ‖τproj D (ζsel D : Iloc)‖ ≤
          ‖Lproj (cleanQuotientClass Γcl (Θ D))‖ +
            ‖τproj D (ζsel D : Iloc) - Lproj (cleanQuotientClass Γcl (Θ D))‖ := by
      have h := norm_add_le (Lproj (cleanQuotientClass Γcl (Θ D)))
        (τproj D (ζsel D : Iloc) - Lproj (cleanQuotientClass Γcl (Θ D)))
      simpa [add_sub_cancel] using h
    rw [hrep.norm_τproj] at htri
    have hop := hrec.proj_op_bound (cleanQuotientClass Γcl (Θ D))
    rw [norm_cleanQuotientClass] at hop
    have hr := hrec.proj_rec_bound D
    have hT_le :
        projTailSize Pcl Ucl Rcl D (ζsel D : Iloc) ≤
          Cproj * cleanQuotientDist Γcl (Θ D) + δprojRec := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hT_le hCp.le
    have hrew1 :
        (Cproj * cleanQuotientDist Γcl (Θ D) + δprojRec) / Cproj =
          cleanQuotientDist Γcl (Θ D) + δprojRec / Cproj := by
      field_simp [hCp.ne']
    have hrew2 :
        projTailSize Pcl Ucl Rcl D (ζsel D : Iloc) / Cproj =
          (1 / (αproj * Cproj)) * projVisChannel Pcl Ucl Rcl αproj D (ζsel D : Iloc) := by
      rw [projVisChannel_def]
      field_simp [hαp.ne', hCp.ne']
    rw [hrew1, hrew2] at hdiv
    linarith
  · have hCh := hrec.Charm_pos
    have htri :
        ‖τharm D (ζsel D : Iloc)‖ ≤
          ‖Lharm (cleanQuotientClass Γcl (Θ D))‖ +
            ‖τharm D (ζsel D : Iloc) - Lharm (cleanQuotientClass Γcl (Θ D))‖ := by
      have h := norm_add_le (Lharm (cleanQuotientClass Γcl (Θ D)))
        (τharm D (ζsel D : Iloc) - Lharm (cleanQuotientClass Γcl (Θ D)))
      simpa [add_sub_cancel] using h
    rw [hrep.norm_τharm] at htri
    have hop := hrec.harm_op_bound (cleanQuotientClass Γcl (Θ D))
    rw [norm_cleanQuotientClass] at hop
    have hr := hrec.harm_rec_bound D
    have hT_le :
        harmTailSize Jharm Piharm pharm D (ζsel D : Iloc) ≤
          Charm * cleanQuotientDist Γcl (Θ D) + δharmRec := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hT_le hCh.le
    have hrew1 :
        (Charm * cleanQuotientDist Γcl (Θ D) + δharmRec) / Charm =
          cleanQuotientDist Γcl (Θ D) + δharmRec / Charm := by
      field_simp [hCh.ne']
    have hrew2 :
        harmTailSize Jharm Piharm pharm D (ζsel D : Iloc) / Charm =
          (1 / (αharm * Charm)) * harmVisChannel Jharm Piharm pharm αharm D (ζsel D : Iloc) := by
      rw [harmVisChannel_def]
      field_simp [hαh.ne', hCh.ne']
    rw [hrew1, hrew2] at hdiv
    linarith

/-- Finite-window sufficient condition for three-channel enhanced-tail chart visibility: combining
`IsBoundedCoreQuotientLeftInverse`, `IsControlledSameGaugeCoreRep`, `IsTailNormRep`, and
`IsCleanQuotientPressureTailRecovery` realizes `IsThreeChannelTailVisibility` with explicit
constants. -/
theorem three_channel_visibility_sufficient_condition
    {Γcl : Submodule ℝ ↥Kcl} {Γint : Submodule ℝ Iloc}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    (hαp : 0 < αproj) (hαh : 0 < αharm)
    {Θ : Iloc → ↥Kcl} {ζsel : Iloc → ↥Γint}
    {Lcore : (↥Kcl ⧸ Γcl) →ₗ[ℝ] (Iloc ⧸ Γint)} {Ccore δrec Csel δsel : ℝ}
    {τproj : Iloc → Iloc → YprojTail} {τharm : Iloc → Iloc → YharmTail}
    {Lproj : (↥Kcl ⧸ Γcl) →ₗ[ℝ] YprojTail} {Lharm : (↥Kcl ⧸ Γcl) →ₗ[ℝ] YharmTail}
    {Cproj Charm δprojRec δharmRec : ℝ}
    (hleft : IsBoundedCoreQuotientLeftInverse Γcl Γint Θ Lcore Ccore δrec)
    (hsel : IsControlledSameGaugeCoreRep Γint ζsel Csel δsel)
    (hrep : IsTailNormRep Pcl Ucl Rcl Jharm Piharm pharm τproj τharm)
    (hrec : IsCleanQuotientPressureTailRecovery Γcl Γint Θ ζsel τproj τharm Lproj Lharm
      Cproj Charm δprojRec δharmRec) :
    IsThreeChannelTailVisibility Γcl Γint Pcl Ucl Rcl Jharm Piharm pharm
      αproj αharm Θ ζsel
      (1 / (Ccore * Csel)) (1 / (αproj * Cproj)) (1 / (αharm * Charm))
      (δsel / (Ccore * Csel) + δrec / Ccore) (δprojRec / Cproj) (δharmRec / Charm) where
  αproj_pos := hαp
  αharm_pos := hαh
  κ0_pos := one_div_pos.mpr (mul_pos hleft.Ccore_pos hsel.Csel_pos)
  κproj_pos := one_div_pos.mpr (mul_pos hαp hrec.Cproj_pos)
  κharm_pos := one_div_pos.mpr (mul_pos hαh hrec.Charm_pos)
  δ0_nonneg := add_nonneg
    (div_nonneg hsel.δsel_nonneg (mul_pos hleft.Ccore_pos hsel.Csel_pos).le)
    (div_nonneg hleft.δrec_nonneg hleft.Ccore_pos.le)
  δproj_nonneg := div_nonneg hrec.δprojRec_nonneg hrec.Cproj_pos.le
  δharm_nonneg := div_nonneg hrec.δharmRec_nonneg hrec.Charm_pos.le
  core_vis D := intrinsic_core_chart_visibility_left_inverse hleft hsel D
  proj_vis D := (pressure_tail_chart_visibility_recovery hαp hαh hrep hrec D).1
  harm_vis D := (pressure_tail_chart_visibility_recovery hαp hαh hrep hrec D).2

end PressureTailRecovery

end Papers.arxiv_2606_15456

end
