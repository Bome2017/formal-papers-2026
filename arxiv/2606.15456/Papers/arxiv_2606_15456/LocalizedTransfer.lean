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
public import Papers.arxiv_2606_15456.ScaleWindowNorm
public import Papers.arxiv_2606_15456.NormalizedPressure

/-!
# Conditional Localized Transfer, Failure Modes, and Model A Pressure-Source Observability

This module formalizes the conditional localized transfer corollary from the clean computational
gap, the taxonomy and exhaustion of finite-window failure modes, pressure-source quotient
observability, the enhanced localized quotient distance and its one-sided component-budget
comparison with the baseline localized distance, the weighted seven-coordinate Model A enhanced
quotient geometry, and conditional intrinsic control of the Model A enhanced distance from
Runlong Yu, *Finite-Window Computational Anti-Phantom Theorems for Scale-Critical Navier-Stokes
Defects* (`arXiv:2606.15456v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.15456».IsLocalToCleanTransferComparison`,
  `Papers.«arxiv-2606.15456».IsLocalizedResidualBudget`,
  `Papers.«arxiv-2606.15456».localized_transfer_from_computational_gap`,
  `Papers.«arxiv-2606.15456».localized_transfer_pos_coeff`: local-to-clean transfer comparison,
  localized residual budget, and conditional localized transfer from the clean computational gap.
- `Papers.«arxiv-2606.15456».IsFixedWindowPhantom`,
  `Papers.«arxiv-2606.15456».exists_fixedWindowPhantom_iff_not_isKernelFreeDetector`,
  `Papers.«arxiv-2606.15456».IsMovingWindowGapCollapse`,
  `Papers.«arxiv-2606.15456».IsAsymptoticInvisibleSeq`,
  `Papers.«arxiv-2606.15456».movingWindowGapCollapse_of_asymptoticInvisibleSeq`,
  `Papers.«arxiv-2606.15456».IsTransferThresholdFailure`,
  `Papers.«arxiv-2606.15456».failure_mode_exhaustion`: fixed-window computational phantoms,
  moving-window gap collapse, asymptotic invisible sequences, transfer-threshold failure, and
  exhaustion of finite-window failure modes.
- `Papers.«arxiv-2606.15456».pressureSourceMismatch`,
  `Papers.«arxiv-2606.15456».pressureSourceResidual`,
  `Papers.«arxiv-2606.15456».pressureSourceQuotientResidual`,
  `Papers.«arxiv-2606.15456».IsPressureSourceQuotientObs`,
  `Papers.«arxiv-2606.15456».conditional_pressure_source_observability`,
  `Papers.«arxiv-2606.15456».pressure_source_decision_point`: localized pressure-source mismatch,
  weighted and quotient-compatible pressure-source residuals, structural observability, and the
  three-route observability decision point.
- `Papers.«arxiv-2606.15456».enhancedLocalizedDist`,
  `Papers.«arxiv-2606.15456».enhanced_distance_pressure_source_observability`,
  `Papers.«arxiv-2606.15456».IsEnhancedLocalToCleanComparison`,
  `Papers.«arxiv-2606.15456».IsEnhancedLocalizedResidualBudget`,
  `Papers.«arxiv-2606.15456».enhanced_distance_localized_transfer`,
  `Papers.«arxiv-2606.15456».quotientPressureComponentBudget`,
  `Papers.«arxiv-2606.15456».component_budget_controls_pressure_residual`,
  `Papers.«arxiv-2606.15456».IsOriginalDistComponentBudget`,
  `Papers.«arxiv-2606.15456».conditional_enhanced_original_distance_comparison`,
  `Papers.«arxiv-2606.15456».enhanced_original_distance_equiv_of_zero_loss`: enhanced localized
  quotient distance, enhanced-distance transfer, four-component pressure-source quotient budget,
  and conditional comparison with the baseline localized quotient distance.
- `Papers.«arxiv-2606.15456».IsPosHomogeneousNonneg`,
  `Papers.«arxiv-2606.15456».modelAPressureQuotientResidual`,
  `Papers.«arxiv-2606.15456».modelAEnhancedDist`,
  `Papers.«arxiv-2606.15456».model_a_pressure_source_observability`,
  `Papers.«arxiv-2606.15456».model_a_homogeneity`,
  `Papers.«arxiv-2606.15456».model_a_gauge_vanishing`,
  `Papers.«arxiv-2606.15456».IsModelAEnhancedTransferComparison`,
  `Papers.«arxiv-2606.15456».IsModelAEnhancedResidualBudget`,
  `Papers.«arxiv-2606.15456».model_a_enhanced_distance_localized_transfer`,
  `Papers.«arxiv-2606.15456».IsIntrinsicPressureSourceControl`,
  `Papers.«arxiv-2606.15456».conditional_intrinsic_control_model_a_enhanced_distance`: Model A
  positively homogeneous pressure-source quotient residual, enhanced localized distance,
  homogeneity and gauge vanishing, enhanced localized transfer, and conditional intrinsic control.
- `Papers.«arxiv-2606.15456».TwoScaleScalarSeven`,
  `Papers.«arxiv-2606.15456».exists_originalDistComponentBudget_realization`,
  `Papers.«arxiv-2606.15456».exists_nontrivial_localized_transfer_realization`: concrete two-scale
  seven-component and 3D Bochner joint satisfiability verification for all localized transfer,
  pressure-source observability, component-budget, and Model A assumption structures.

## Source correspondence

- `\label{sec:localized-transfer-corollary}`,
  `\label{def:abstract-localized-detector-package}`: `subspaceQuotientDist`
- `\label{ass:local-to-clean-transfer-comparison}`: `IsLocalToCleanTransferComparison`
- `\label{ass:localized-residual-budget}`: `IsLocalizedResidualBudget`
- `\label{cor:localized-transfer-from-computational-gap}`:
  `localized_transfer_from_computational_gap`, `localized_transfer_pos_coeff`
- `\label{sec:failure-modes}`, `\label{def:fixed-window-computational-phantom}`:
  `IsFixedWindowPhantom`, `isFixedWindowPhantom_iff_notMem`,
  `exists_fixedWindowPhantom_iff_not_isKernelFreeDetector`
- `\label{def:moving-window-gap-collapse}`: `IsMovingWindowGapCollapse`
- `\label{def:asymptotic-invisible-sequence}`: `IsAsymptoticInvisibleSeq`,
  `movingWindowGapCollapse_of_asymptoticInvisibleSeq`
- `\label{def:localized-transfer-threshold-failure}`: `IsTransferThresholdFailure`
- `\label{prop:failure-mode-exhaustion}`: `failure_mode_exhaustion`
- `\label{sec:pressure-source-observability}`, `\label{def:localized-pressure-source-datum}`:
  `pressureSourceMismatch`
- `\label{def:pressure-source-residual}`: `pressureSourceResidual`,
  `pressureSourceQuotientResidual`
- `\label{ass:pressure-source-quotient-observability}`: `IsPressureSourceQuotientObs`
- `\label{prop:conditional-pressure-source-observability}`:
  `conditional_pressure_source_observability`
- `\label{prop:pressure-source-decision-point}`: `pressure_source_decision_point`
- `\label{def:enhanced-localized-quotient-distance}`: `enhancedLocalizedDist`
- `\label{lem:enhanced-distance-pressure-source-observability}`:
  `enhanced_distance_pressure_source_observability`
- `\label{ass:enhanced-local-to-clean-transfer-comparison}`: `IsEnhancedLocalToCleanComparison`
- `\label{ass:enhanced-localized-residual-budget}`: `IsEnhancedLocalizedResidualBudget`
- `\label{thm:enhanced-distance-localized-transfer}`: `enhanced_distance_localized_transfer`
- `\label{def:quotient-pressure-source-component-budget}`: `quotientPressureComponentBudget`
- `\label{lem:component-budget-controls-pressure-residual}`:
  `component_budget_controls_pressure_residual`
- `\label{ass:original-distance-pressure-source-component-budget}`:
  `IsOriginalDistComponentBudget`
- `\label{prop:conditional-enhanced-original-distance-comparison}`:
  `conditional_enhanced_original_distance_comparison`,
  `enhanced_original_distance_equiv_of_zero_loss`
- `\label{def:model-a-pressure-source-quotient-residual}`: `IsPosHomogeneousNonneg`,
  `modelAPressureQuotientResidual`
- `\label{def:model-a-enhanced-localized-distance}`: `modelAEnhancedDist`
- `\label{lem:model-a-pressure-source-observability}`: `model_a_pressure_source_observability`
- `\label{lem:model-a-homogeneity-gauge-vanishing}`: `model_a_homogeneity`,
  `model_a_gauge_vanishing`
- `\label{ass:model-a-enhanced-transfer-comparison}`: `IsModelAEnhancedTransferComparison`
- `\label{ass:model-a-enhanced-residual-budget}`: `IsModelAEnhancedResidualBudget`
- `\label{thm:model-a-enhanced-distance-localized-transfer}`:
  `model_a_enhanced_distance_localized_transfer`
- `\label{ass:intrinsic-pressure-source-control}`: `IsIntrinsicPressureSourceControl`
- `\label{prop:conditional-intrinsic-control-model-a-enhanced-distance}`:
  `conditional_intrinsic_control_model_a_enhanced_distance`
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15456

open scoped Topology

universe u v

/-! ### 1. Conditional Localized Transfer from the Computational Gap -/

section LocalizedTransfer

variable {Λ : Finset ℤ} {D : ℤ → Type*}
  [∀ k, NormedAddCommGroup (D k)] [∀ k, NormedSpace ℝ (D k)]
  {Dcl Yobs Kloc : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
  [NormedAddCommGroup Kloc] [NormedSpace ℝ Kloc]
  {Kcl : Submodule ℝ Dcl}

/-- Local-to-clean transfer comparison hypothesis relating the localized quotient distance
$\mathrm{dist}_{\mathrm{loc}}(\mathfrak{D}, \Gamma_\Lambda^{\mathrm{loc}})$ and localized
detector $\mathcal{M}_\Lambda^{\mathrm{loc}}(\mathfrak{D})$ to the clean quotient distance and
clean computational detector along $\Theta : K_{\mathrm{loc}} \to
\mathcal{K}_\Lambda^{\mathrm{cl}}$ up to $0 \le \varepsilon_G < 1$, $\delta_G \ge 0$, and a
nonnegative residual $\mathrm{Err}_\Lambda^{\mathrm{loc}}$. -/
structure IsLocalToCleanTransferComparison
    (Γcl : Submodule ℝ ↥Kcl) (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1))
    (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (Γloc : Submodule ℝ Kloc) (Θ : Kloc → ↥Kcl)
    (Mloc ErrLoc : Kloc → ℝ) (epsG deltaG : ℝ) : Prop where
  /-- Nonnegativity of the multiplicative chart distortion $\varepsilon_G$. -/
  epsG_nonneg : 0 ≤ epsG
  /-- Strict sub-unity bound $\varepsilon_G < 1$ on the chart distortion. -/
  epsG_lt_one : epsG < 1
  /-- Nonnegativity of the additive quotient-chart loss $\delta_G$. -/
  deltaG_nonneg : 0 ≤ deltaG
  /-- Nonnegativity of the localized residual $\mathrm{Err}_\Lambda^{\mathrm{loc}}$. -/
  err_nonneg : ∀ D : Kloc, 0 ≤ ErrLoc D
  /-- Lower bound on the clean quotient distance of $\Theta(D)$ in terms of the localized
  quotient distance of $D$. -/
  dist_comparison :
    ∀ D : Kloc,
      (1 - epsG) * subspaceQuotientDist Γloc D - deltaG ≤ cleanQuotientDist Γcl (Θ D)
  /-- Upper bound on the clean computational detector of $\Theta(D)$ by the localized detector
  plus the localized residual functional. -/
  detector_comparison :
    ∀ D : Kloc,
      compDetectorSize coordEquiv Ocl Rcl tax CR CT (Θ D) ≤ Mloc D + ErrLoc D

/-- Localized residual budget controlling $\mathrm{Err}_\Lambda^{\mathrm{loc}}(D)$ affinely by
the localized quotient distance with nonnegative slope $\eta_\Lambda$ and additive loss
$\Delta_\Lambda$. -/
structure IsLocalizedResidualBudget
    (Γloc : Submodule ℝ Kloc) (ErrLoc : Kloc → ℝ) (etaΛ DeltaΛ : ℝ) : Prop where
  /-- Nonnegativity of the residual-budget slope $\eta_\Lambda$. -/
  eta_nonneg : 0 ≤ etaΛ
  /-- Nonnegativity of the additive residual loss $\Delta_\Lambda$. -/
  delta_nonneg : 0 ≤ DeltaΛ
  /-- Affine upper bound $\mathrm{Err}_\Lambda^{\mathrm{loc}}(D) \le
  \eta_\Lambda \, \mathrm{dist}_{\mathrm{loc}}(D, \Gamma_\Lambda^{\mathrm{loc}}) +
  \Delta_\Lambda$. -/
  err_bound :
    ∀ D : Kloc, ErrLoc D ≤ etaΛ * subspaceQuotientDist Γloc D + DeltaΛ

/-- Conditional localized transfer corollary: in a nontrivial finite-dimensional clean quotient
with $C_R > 0$, $C_T > 0$, gauge compatibility, a kernel-free clean detector, local-to-clean
transfer comparison, and a localized residual budget, the localized detector controls the
localized quotient distance with coefficient $\mu_\Lambda^{\mathrm{comp}}(1 - \varepsilon_G) -
\eta_\Lambda$ and additive loss $\mu_\Lambda^{\mathrm{comp}} \delta_G + \Delta_\Lambda$. -/
theorem localized_transfer_from_computational_gap [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    (hkf : IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax)
    {Γloc : Submodule ℝ Kloc} {Θ : Kloc → ↥Kcl} {Mloc ErrLoc : Kloc → ℝ}
    {epsG deltaG etaΛ DeltaΛ : ℝ}
    (hcomp : IsLocalToCleanTransferComparison Γcl coordEquiv Ocl Rcl tax CR CT
      Γloc Θ Mloc ErrLoc epsG deltaG)
    (hbud : IsLocalizedResidualBudget Γloc ErrLoc etaΛ DeltaΛ) (D : Kloc) :
    (antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * (1 - epsG) - etaΛ) *
        subspaceQuotientDist Γloc D -
      antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * deltaG - DeltaΛ ≤ Mloc D := by
  have hμ_pos : 0 < antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat :=
    antiphantomConst_pos_of_isKernelFree hCR hCT hcompat hkf
  have hclean :
      antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * cleanQuotientDist Γcl (Θ D) ≤
        compDetectorSize coordEquiv Ocl Rcl tax CR CT (Θ D) :=
    antiphantomConst_mul_cleanQuotientDist_le hCR.le hCT.le hcompat (Θ D)
  have hdist := mul_le_mul_of_nonneg_left (hcomp.dist_comparison D) hμ_pos.le
  have hdet := hcomp.detector_comparison D
  have herr := hbud.err_bound D
  linarith

/-- Explicit quotient-distance control under the positive-coefficient threshold
$\eta_\Lambda < \mu_\Lambda^{\mathrm{comp}}(1 - \varepsilon_G)$. -/
theorem localized_transfer_pos_coeff [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    (hkf : IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax)
    {Γloc : Submodule ℝ Kloc} {Θ : Kloc → ↥Kcl} {Mloc ErrLoc : Kloc → ℝ}
    {epsG deltaG etaΛ DeltaΛ : ℝ}
    (hcomp : IsLocalToCleanTransferComparison Γcl coordEquiv Ocl Rcl tax CR CT
      Γloc Θ Mloc ErrLoc epsG deltaG)
    (hbud : IsLocalizedResidualBudget Γloc ErrLoc etaΛ DeltaΛ)
    (hthresh : etaΛ < antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * (1 - epsG))
    (D : Kloc) :
    0 < antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * (1 - epsG) - etaΛ ∧
      subspaceQuotientDist Γloc D ≤
        (Mloc D + (antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * deltaG + DeltaΛ)) /
          (antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * (1 - epsG) - etaΛ) := by
  have hpos : 0 < antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * (1 - epsG) - etaΛ :=
    sub_pos.mpr hthresh
  refine ⟨hpos, (le_div_iff₀' hpos).mpr ?_⟩
  have htr := localized_transfer_from_computational_gap hCR hCT hcompat hkf hcomp hbud D
  linarith

end LocalizedTransfer

/-! ### 2. Finite-Window and Moving-Window Failure Modes -/

section FailureModes

section FixedWindow

variable {Λ : Finset ℤ} {D : ℤ → Type*}
  [∀ k, NormedAddCommGroup (D k)] [∀ k, NormedSpace ℝ (D k)]
  {Dcl Yobs Kloc : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
  [NormedAddCommGroup Kloc] [NormedSpace ℝ Kloc]
  {Kcl : Submodule ℝ Dcl}

/-- A fixed-window computational phantom is a constrained clean defect $d \in
\mathcal{K}_\Lambda^{\mathrm{cl}}$ at positive clean quotient distance whose observation,
adjacent-scale reproduction residual, and tax all vanish. -/
def IsFixedWindowPhantom (Γcl : Submodule ℝ ↥Kcl) (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1))
    (tax : CleanTaxFunctional ↥Kcl) (d : ↥Kcl) : Prop :=
  0 < cleanQuotientDist Γcl d ∧ Ocl d = 0 ∧ cleanRepResidual coordEquiv Rcl d = 0 ∧ tax d = 0

/-- Unfolding identity for `IsFixedWindowPhantom`. -/
theorem isFixedWindowPhantom_def (Γcl : Submodule ℝ ↥Kcl) (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1))
    (tax : CleanTaxFunctional ↥Kcl) (d : ↥Kcl) :
    IsFixedWindowPhantom Γcl coordEquiv Ocl Rcl tax d =
      (0 < cleanQuotientDist Γcl d ∧ Ocl d = 0 ∧
        cleanRepResidual coordEquiv Rcl d = 0 ∧ tax d = 0) := by rfl

/-- Defining equivalence for `IsFixedWindowPhantom`. -/
@[simp, grind =]
theorem isFixedWindowPhantom_iff {Γcl : Submodule ℝ ↥Kcl} {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k}
    {Ocl : ↥Kcl →ₗ[ℝ] Yobs} {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)}
    {tax : CleanTaxFunctional ↥Kcl} {d : ↥Kcl} :
    IsFixedWindowPhantom Γcl coordEquiv Ocl Rcl tax d ↔
      0 < cleanQuotientDist Γcl d ∧ Ocl d = 0 ∧
        cleanRepResidual coordEquiv Rcl d = 0 ∧ tax d = 0 := by rfl

/-- On a finite-dimensional clean defect space, a fixed-window phantom is equivalently a non-gauge
defect $d \notin \Gamma_\Lambda^{\mathrm{cl}}$ that is invisible, reproducible, and tax-free. -/
theorem isFixedWindowPhantom_iff_notMem [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k}
    {Ocl : ↥Kcl →ₗ[ℝ] Yobs} {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)}
    {tax : CleanTaxFunctional ↥Kcl} {d : ↥Kcl} :
    IsFixedWindowPhantom Γcl coordEquiv Ocl Rcl tax d ↔
      d ∉ Γcl ∧ Ocl d = 0 ∧ cleanRepResidual coordEquiv Rcl d = 0 ∧ tax d = 0 := by
  rw [isFixedWindowPhantom_iff, cleanQuotientDist_pos_iff]

/-- On a finite-dimensional clean defect space, existence of a fixed-window computational phantom
is equivalent to failure of `IsKernelFreeDetector`. -/
theorem exists_fixedWindowPhantom_iff_not_isKernelFreeDetector [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k}
    {Ocl : ↥Kcl →ₗ[ℝ] Yobs} {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)}
    {tax : CleanTaxFunctional ↥Kcl} :
    (∃ d : ↥Kcl, IsFixedWindowPhantom Γcl coordEquiv Ocl Rcl tax d) ↔
      ¬ IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax := by
  simp only [isFixedWindowPhantom_iff_notMem, isKernelFreeDetector_iff]
  push Not
  exact ⟨fun ⟨d, hd, hO, hR, hT⟩ ↦ ⟨d, hO, hR, hT, hd⟩,
    fun ⟨d, hO, hR, hT, hd⟩ ↦ ⟨d, hd, hO, hR, hT⟩⟩

/-- Localized transfer-threshold failure: either the residual slope violates the positive-gap
threshold $\mu(1 - \varepsilon_G) \le \eta_\Lambda$ or the combined additive loss
$\mu \delta_G + \Delta_\Lambda$ exceeds the target loss bound. -/
def IsTransferThresholdFailure (μ epsG deltaG etaΛ DeltaΛ lossBound : ℝ) : Prop :=
  μ * (1 - epsG) ≤ etaΛ ∨ lossBound < μ * deltaG + DeltaΛ

/-- Unfolding identity for `IsTransferThresholdFailure`. -/
theorem isTransferThresholdFailure_def (μ epsG deltaG etaΛ DeltaΛ lossBound : ℝ) :
    IsTransferThresholdFailure μ epsG deltaG etaΛ DeltaΛ lossBound =
      (μ * (1 - epsG) ≤ etaΛ ∨ lossBound < μ * deltaG + DeltaΛ) := by rfl

/-- Defining equivalence for `IsTransferThresholdFailure`. -/
@[simp, grind =]
theorem isTransferThresholdFailure_iff {μ epsG deltaG etaΛ DeltaΛ lossBound : ℝ} :
    IsTransferThresholdFailure μ epsG deltaG etaΛ DeltaΛ lossBound ↔
      μ * (1 - epsG) ≤ etaΛ ∨ lossBound < μ * deltaG + DeltaΛ := by rfl

/-- Exhaustion of finite-window failure modes: in a nontrivial finite-dimensional clean quotient
with $C_R > 0$ and $C_T > 0$, if a target localized lower bound
$c_{\mathrm{loc}} \, \mathrm{dist}_{\mathrm{loc}}(D, \Gamma_\Lambda^{\mathrm{loc}}) -
\Delta_{\mathrm{loc}} \le \mathcal{M}_\Lambda^{\mathrm{loc}}(D)$ fails, then for any candidate
residual functional and transfer constants at least one of the six obstructions (missing gauge
compatibility, fixed-window phantom, insufficient gap coefficient, failed local-to-clean
comparison, failed residual budget, or transfer-threshold/loss failure) holds. -/
theorem failure_mode_exhaustion [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT)
    {Γloc : Submodule ℝ Kloc} {Θ : Kloc → ↥Kcl} {Mloc : Kloc → ℝ}
    {cLoc DeltaLoc : ℝ}
    (hfail : ¬ ∀ D : Kloc, cLoc * subspaceQuotientDist Γloc D - DeltaLoc ≤ Mloc D)
    (ErrLoc : Kloc → ℝ) (epsG deltaG etaΛ DeltaΛ : ℝ) :
    ¬ IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax ∨
      (∃ d : ↥Kcl, IsFixedWindowPhantom Γcl coordEquiv Ocl Rcl tax d) ∨
      (∃ hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax,
        antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * (1 - epsG) - etaΛ < cLoc) ∨
      ¬ IsLocalToCleanTransferComparison Γcl coordEquiv Ocl Rcl tax CR CT
          Γloc Θ Mloc ErrLoc epsG deltaG ∨
      ¬ IsLocalizedResidualBudget Γloc ErrLoc etaΛ DeltaΛ ∨
      (∃ hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax,
        IsTransferThresholdFailure
          (antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat)
          epsG deltaG etaΛ DeltaΛ DeltaLoc) := by
  by_cases hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax
  · right
    by_cases hkf : IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax
    · right
      by_cases hcoef :
          antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * (1 - epsG) - etaΛ < cLoc
      · exact Or.inl ⟨hcompat, hcoef⟩
      · right
        by_cases hcomp : IsLocalToCleanTransferComparison Γcl coordEquiv Ocl Rcl tax CR CT
            Γloc Θ Mloc ErrLoc epsG deltaG
        · right
          by_cases hbud : IsLocalizedResidualBudget Γloc ErrLoc etaΛ DeltaΛ
          · right
            refine ⟨hcompat, ?_⟩
            by_contra htf
            rw [isTransferThresholdFailure_iff] at htf
            push Not at hcoef htf
            refine hfail fun D ↦ ?_
            have htr :=
              localized_transfer_from_computational_gap hCR hCT hcompat hkf hcomp hbud D
            have hdist_nonneg : 0 ≤ subspaceQuotientDist Γloc D :=
              subspaceQuotientDist_nonneg Γloc D
            have hmul :
                cLoc * subspaceQuotientDist Γloc D ≤
                  (antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * (1 - epsG) - etaΛ) *
                    subspaceQuotientDist Γloc D :=
              mul_le_mul_of_nonneg_right hcoef hdist_nonneg
            linarith [htf.2]
          · exact Or.inl hbud
        · exact Or.inl hcomp
    · exact Or.inl (exists_fixedWindowPhantom_iff_not_isKernelFreeDetector.mpr hkf)
  · exact Or.inl hcompat

end FixedWindow

section MovingWindow

variable {Λ : ℕ → Finset ℤ} {D : ℕ → ℤ → Type*}
  [∀ n k, NormedAddCommGroup (D n k)] [∀ n k, NormedSpace ℝ (D n k)]
  {Dcl Yobs : ℕ → Type*}
  [∀ n, NormedAddCommGroup (Dcl n)] [∀ n, NormedSpace ℝ (Dcl n)]
  [∀ n, NormedAddCommGroup (Yobs n)] [∀ n, NormedSpace ℝ (Yobs n)]
  {Kcl : ∀ n, Submodule ℝ (Dcl n)}

/-- Moving-window computational gap collapse along a sequence of windows $\Lambda_n$: each window
satisfies gauge compatibility and the kernel-free condition, while
$\mu_{\Lambda_n}^{\mathrm{comp}} \to 0$ as $n \to \infty$. -/
def IsMovingWindowGapCollapse
    (Γcl : ∀ n, Submodule ℝ ↥(Kcl n))
    (coordEquiv : ∀ n, Dcl n ≃ₗ[ℝ] ∀ k : ↥(Λ n), D n k)
    (Ocl : ∀ n, ↥(Kcl n) →ₗ[ℝ] Yobs n)
    (Rcl : ∀ n k, D n k →ₗ[ℝ] D n (k + 1))
    (tax : ∀ n, CleanTaxFunctional ↥(Kcl n))
    (CR CT : ℕ → ℝ)
    (hcompat : ∀ n, IsGaugeCompatibleDetector (Γcl n) (coordEquiv n) (Ocl n) (Rcl n) (tax n)) :
    Prop :=
  (∀ n, IsKernelFreeDetector (Γcl n) (coordEquiv n) (Ocl n) (Rcl n) (tax n)) ∧
    Filter.Tendsto
      (fun n ↦ antiphantomConst (coordEquiv n) (Ocl n) (Rcl n) (tax n) (CR n) (CT n) (hcompat n))
      Filter.atTop (𝓝 0)

/-- Unfolding identity for `IsMovingWindowGapCollapse`. -/
theorem isMovingWindowGapCollapse_def
    (Γcl : ∀ n, Submodule ℝ ↥(Kcl n))
    (coordEquiv : ∀ n, Dcl n ≃ₗ[ℝ] ∀ k : ↥(Λ n), D n k)
    (Ocl : ∀ n, ↥(Kcl n) →ₗ[ℝ] Yobs n)
    (Rcl : ∀ n k, D n k →ₗ[ℝ] D n (k + 1))
    (tax : ∀ n, CleanTaxFunctional ↥(Kcl n))
    (CR CT : ℕ → ℝ)
    (hcompat : ∀ n, IsGaugeCompatibleDetector (Γcl n) (coordEquiv n) (Ocl n) (Rcl n) (tax n)) :
    IsMovingWindowGapCollapse Γcl coordEquiv Ocl Rcl tax CR CT hcompat =
      ((∀ n, IsKernelFreeDetector (Γcl n) (coordEquiv n) (Ocl n) (Rcl n) (tax n)) ∧
        Filter.Tendsto
          (fun n ↦ antiphantomConst (coordEquiv n) (Ocl n) (Rcl n) (tax n) (CR n) (CT n)
            (hcompat n))
          Filter.atTop (𝓝 0)) := by rfl

/-- Defining equivalence for `IsMovingWindowGapCollapse`. -/
@[simp, grind =]
theorem isMovingWindowGapCollapse_iff
    {Γcl : ∀ n, Submodule ℝ ↥(Kcl n)}
    {coordEquiv : ∀ n, Dcl n ≃ₗ[ℝ] ∀ k : ↥(Λ n), D n k}
    {Ocl : ∀ n, ↥(Kcl n) →ₗ[ℝ] Yobs n}
    {Rcl : ∀ n k, D n k →ₗ[ℝ] D n (k + 1)}
    {tax : ∀ n, CleanTaxFunctional ↥(Kcl n)}
    {CR CT : ℕ → ℝ}
    {hcompat : ∀ n, IsGaugeCompatibleDetector (Γcl n) (coordEquiv n) (Ocl n) (Rcl n) (tax n)} :
    IsMovingWindowGapCollapse Γcl coordEquiv Ocl Rcl tax CR CT hcompat ↔
      (∀ n, IsKernelFreeDetector (Γcl n) (coordEquiv n) (Ocl n) (Rcl n) (tax n)) ∧
        Filter.Tendsto
          (fun n ↦ antiphantomConst (coordEquiv n) (Ocl n) (Rcl n) (tax n) (CR n) (CT n)
            (hcompat n))
          Filter.atTop (𝓝 0) := by rfl

/-- Asymptotic invisible reproducible tax-free sequence: a sequence of constrained defects
$d_n$ at unit clean quotient distance whose computational detector sizes converge to $0$ as
$n \to \infty$. -/
def IsAsymptoticInvisibleSeq
    (Γcl : ∀ n, Submodule ℝ ↥(Kcl n))
    (coordEquiv : ∀ n, Dcl n ≃ₗ[ℝ] ∀ k : ↥(Λ n), D n k)
    (Ocl : ∀ n, ↥(Kcl n) →ₗ[ℝ] Yobs n)
    (Rcl : ∀ n k, D n k →ₗ[ℝ] D n (k + 1))
    (tax : ∀ n, CleanTaxFunctional ↥(Kcl n))
    (CR CT : ℕ → ℝ) (d : ∀ n, ↥(Kcl n)) : Prop :=
  (∀ n, cleanQuotientDist (Γcl n) (d n) = 1) ∧
    Filter.Tendsto
      (fun n ↦ compDetectorSize (coordEquiv n) (Ocl n) (Rcl n) (tax n) (CR n) (CT n) (d n))
      Filter.atTop (𝓝 0)

/-- Unfolding identity for `IsAsymptoticInvisibleSeq`. -/
theorem isAsymptoticInvisibleSeq_def
    (Γcl : ∀ n, Submodule ℝ ↥(Kcl n))
    (coordEquiv : ∀ n, Dcl n ≃ₗ[ℝ] ∀ k : ↥(Λ n), D n k)
    (Ocl : ∀ n, ↥(Kcl n) →ₗ[ℝ] Yobs n)
    (Rcl : ∀ n k, D n k →ₗ[ℝ] D n (k + 1))
    (tax : ∀ n, CleanTaxFunctional ↥(Kcl n))
    (CR CT : ℕ → ℝ) (d : ∀ n, ↥(Kcl n)) :
    IsAsymptoticInvisibleSeq Γcl coordEquiv Ocl Rcl tax CR CT d =
      ((∀ n, cleanQuotientDist (Γcl n) (d n) = 1) ∧
        Filter.Tendsto
          (fun n ↦ compDetectorSize (coordEquiv n) (Ocl n) (Rcl n) (tax n) (CR n) (CT n) (d n))
          Filter.atTop (𝓝 0)) := by rfl

/-- Defining equivalence for `IsAsymptoticInvisibleSeq`. -/
@[simp, grind =]
theorem isAsymptoticInvisibleSeq_iff
    {Γcl : ∀ n, Submodule ℝ ↥(Kcl n)}
    {coordEquiv : ∀ n, Dcl n ≃ₗ[ℝ] ∀ k : ↥(Λ n), D n k}
    {Ocl : ∀ n, ↥(Kcl n) →ₗ[ℝ] Yobs n}
    {Rcl : ∀ n k, D n k →ₗ[ℝ] D n (k + 1)}
    {tax : ∀ n, CleanTaxFunctional ↥(Kcl n)}
    {CR CT : ℕ → ℝ} {d : ∀ n, ↥(Kcl n)} :
    IsAsymptoticInvisibleSeq Γcl coordEquiv Ocl Rcl tax CR CT d ↔
      (∀ n, cleanQuotientDist (Γcl n) (d n) = 1) ∧
        Filter.Tendsto
          (fun n ↦ compDetectorSize (coordEquiv n) (Ocl n) (Rcl n) (tax n) (CR n) (CT n) (d n))
          Filter.atTop (𝓝 0) := by rfl

/-- Any asymptotic invisible reproducible tax-free sequence along gauge-compatible kernel-free
windows with $C_{R,n} \ge 0$ and $C_{T,n} \ge 0$ forces moving-window gap collapse. -/
theorem movingWindowGapCollapse_of_asymptoticInvisibleSeq
    {Γcl : ∀ n, Submodule ℝ ↥(Kcl n)}
    {coordEquiv : ∀ n, Dcl n ≃ₗ[ℝ] ∀ k : ↥(Λ n), D n k}
    {Ocl : ∀ n, ↥(Kcl n) →ₗ[ℝ] Yobs n}
    {Rcl : ∀ n k, D n k →ₗ[ℝ] D n (k + 1)}
    {tax : ∀ n, CleanTaxFunctional ↥(Kcl n)}
    {CR CT : ℕ → ℝ} (hCR : ∀ n, 0 ≤ CR n) (hCT : ∀ n, 0 ≤ CT n)
    (hcompat : ∀ n, IsGaugeCompatibleDetector (Γcl n) (coordEquiv n) (Ocl n) (Rcl n) (tax n))
    (hkf : ∀ n, IsKernelFreeDetector (Γcl n) (coordEquiv n) (Ocl n) (Rcl n) (tax n))
    {d : ∀ n, ↥(Kcl n)}
    (hasymp : IsAsymptoticInvisibleSeq Γcl coordEquiv Ocl Rcl tax CR CT d) :
    IsMovingWindowGapCollapse Γcl coordEquiv Ocl Rcl tax CR CT hcompat := by
  refine ⟨hkf, squeeze_zero
    (fun n ↦ antiphantomConst_nonneg (coordEquiv n) (Ocl n) (Rcl n) (tax n) (hCR n) (hCT n)
      (hcompat n))
    (fun n ↦ ?_) hasymp.2⟩
  have hle := antiphantomConst_mul_cleanQuotientDist_le (hCR n) (hCT n) (hcompat n) (d n)
  rwa [hasymp.1 n, mul_one] at hle

end MovingWindow

end FailureModes

/-! ### 3. Pressure-Source Quotient Observability -/

section PressureSourceObservability

/-- Scale-$k$ pressure-source mismatch
$S_k^{\mathrm{prs}}(\mathfrak{D}) = \Pi_{\mathrm{src}, k} \mathscr{A}_{\mathrm{src}, k}
(P_k^{\mathrm{act}}(\mathfrak{D}), U_k(\mathfrak{D}), R_k(\mathfrak{D}))$. -/
def pressureSourceMismatch {Kloc : Type*} {Xsrc Zsrc U Pact R : ℤ → Type*}
    [∀ k, AddCommGroup (Zsrc k)] [∀ k, Module ℝ (Zsrc k)]
    [∀ k, AddCommGroup (Xsrc k)] [∀ k, Module ℝ (Xsrc k)]
    (Pk : ∀ k, Kloc → Pact k) (Uk : ∀ k, Kloc → U k) (Rk : ∀ k, Kloc → R k)
    (Asrc : ∀ k, Pact k × U k × R k → Zsrc k)
    (Pisrc : ∀ k, Zsrc k →ₗ[ℝ] Xsrc k) (k : ℤ) (D : Kloc) : Xsrc k :=
  Pisrc k (Asrc k (Pk k D, Uk k D, Rk k D))

/-- Unapplied unfolding identity for `pressureSourceMismatch`. -/
theorem pressureSourceMismatch_def {Kloc : Type*} {Xsrc Zsrc U Pact R : ℤ → Type*}
    [∀ k, AddCommGroup (Zsrc k)] [∀ k, Module ℝ (Zsrc k)]
    [∀ k, AddCommGroup (Xsrc k)] [∀ k, Module ℝ (Xsrc k)]
    (Pk : ∀ k, Kloc → Pact k) (Uk : ∀ k, Kloc → U k) (Rk : ∀ k, Kloc → R k)
    (Asrc : ∀ k, Pact k × U k × R k → Zsrc k)
    (Pisrc : ∀ k, Zsrc k →ₗ[ℝ] Xsrc k) (k : ℤ) :
    pressureSourceMismatch Pk Uk Rk Asrc Pisrc k =
      fun D ↦ Pisrc k (Asrc k (Pk k D, Uk k D, Rk k D)) := by rfl

/-- Pointwise evaluation identity for `pressureSourceMismatch`. -/
@[simp, grind =]
theorem pressureSourceMismatch_apply {Kloc : Type*} {Xsrc Zsrc U Pact R : ℤ → Type*}
    [∀ k, AddCommGroup (Zsrc k)] [∀ k, Module ℝ (Zsrc k)]
    [∀ k, AddCommGroup (Xsrc k)] [∀ k, Module ℝ (Xsrc k)]
    (Pk : ∀ k, Kloc → Pact k) (Uk : ∀ k, Kloc → U k) (Rk : ∀ k, Kloc → R k)
    (Asrc : ∀ k, Pact k × U k × R k → Zsrc k)
    (Pisrc : ∀ k, Zsrc k →ₗ[ℝ] Xsrc k) (k : ℤ) (D : Kloc) :
    pressureSourceMismatch Pk Uk Rk Asrc Pisrc k D =
      Pisrc k (Asrc k (Pk k D, Uk k D, Rk k D)) := by rfl

/-- Weighted finite-window pressure-source residual
$\mathrm{Err}_{\mathrm{src}}^{\mathrm{prs}}(D) =
\bigl(\sum_{k \in \Lambda} w_k \|S_k(D)\|^2\bigr)^{1/2}$. -/
def pressureSourceResidual {Kloc : Type*} {Xsrc : ℤ → Type*}
    [∀ k, SeminormedAddCommGroup (Xsrc k)]
    (Λ : Finset ℤ) (w : ℤ → ℝ) (S : ∀ k, Kloc → Xsrc k) (D : Kloc) : ℝ :=
  Real.sqrt (∑ k ∈ Λ.attach, w k.1 * ‖S k.1 D‖ ^ 2)

/-- Unfolding identity for `pressureSourceResidual`. -/
theorem pressureSourceResidual_def {Kloc : Type*} {Xsrc : ℤ → Type*}
    [∀ k, SeminormedAddCommGroup (Xsrc k)]
    (Λ : Finset ℤ) (w : ℤ → ℝ) (S : ∀ k, Kloc → Xsrc k) (D : Kloc) :
    pressureSourceResidual Λ w S D =
      Real.sqrt (∑ k ∈ Λ.attach, w k.1 * ‖S k.1 D‖ ^ 2) := by rfl

/-- Equivalence of `pressureSourceResidual` with the unattached sum over `k ∈ Λ`. -/
theorem pressureSourceResidual_eq_sum {Kloc : Type*} {Xsrc : ℤ → Type*}
    [∀ k, SeminormedAddCommGroup (Xsrc k)]
    (Λ : Finset ℤ) (w : ℤ → ℝ) (S : ∀ k, Kloc → Xsrc k) (D : Kloc) :
    pressureSourceResidual Λ w S D =
      Real.sqrt (∑ k ∈ Λ, w k * ‖S k D‖ ^ 2) := by
  rw [pressureSourceResidual_def, Finset.sum_attach Λ fun k ↦ w k * ‖S k D‖ ^ 2]

/-- Nonnegativity of `pressureSourceResidual`. -/
theorem pressureSourceResidual_nonneg {Kloc : Type*} {Xsrc : ℤ → Type*}
    [∀ k, SeminormedAddCommGroup (Xsrc k)]
    (Λ : Finset ℤ) (w : ℤ → ℝ) (S : ∀ k, Kloc → Xsrc k) (D : Kloc) :
    0 ≤ pressureSourceResidual Λ w S D :=
  Real.sqrt_nonneg _

/-- Quotient-compatible pressure-source residual
$\mathrm{Err}_{\mathrm{src}, q}^{\mathrm{prs}}(D) =
\inf_{\gamma \in \Gamma_\Lambda^{\mathrm{loc}}}
\mathrm{Err}_{\mathrm{src}}^{\mathrm{prs}}(D - \gamma)$. -/
def pressureSourceQuotientResidual {Kloc : Type*} [AddCommGroup Kloc] [Module ℝ Kloc]
    (Γloc : Submodule ℝ Kloc) (errSrc : Kloc → ℝ) (D : Kloc) : ℝ :=
  sInf (Set.range fun γ : ↥Γloc ↦ errSrc (D - (γ : Kloc)))

/-- Unfolding identity for `pressureSourceQuotientResidual`. -/
theorem pressureSourceQuotientResidual_def {Kloc : Type*} [AddCommGroup Kloc] [Module ℝ Kloc]
    (Γloc : Submodule ℝ Kloc) (errSrc : Kloc → ℝ) (D : Kloc) :
    pressureSourceQuotientResidual Γloc errSrc D =
      sInf (Set.range fun γ : ↥Γloc ↦ errSrc (D - (γ : Kloc))) := by rfl

/-- Nonnegativity of `pressureSourceQuotientResidual` whenever `errSrc` is nonnegative. -/
theorem pressureSourceQuotientResidual_nonneg {Kloc : Type*} [AddCommGroup Kloc] [Module ℝ Kloc]
    (Γloc : Submodule ℝ Kloc) {errSrc : Kloc → ℝ} (herr : ∀ X, 0 ≤ errSrc X) (D : Kloc) :
    0 ≤ pressureSourceQuotientResidual Γloc errSrc D := by
  rw [pressureSourceQuotientResidual_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨γ, rfl⟩
  exact herr _

/-- Upper bound `pressureSourceQuotientResidual Γloc errSrc D ≤ errSrc (D - γ)` for any
`γ ∈ Γloc` when `errSrc` is nonnegative. -/
theorem pressureSourceQuotientResidual_le_of_mem {Kloc : Type*} [AddCommGroup Kloc]
    [Module ℝ Kloc] (Γloc : Submodule ℝ Kloc) {errSrc : Kloc → ℝ} (herr : ∀ X, 0 ≤ errSrc X)
    (D : Kloc) {γ : Kloc} (hγ : γ ∈ Γloc) :
    pressureSourceQuotientResidual Γloc errSrc D ≤ errSrc (D - γ) := by
  rw [pressureSourceQuotientResidual_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨γ, hγ⟩, rfl⟩
  rintro _ ⟨_, rfl⟩
  exact herr _

/-- Upper bound `pressureSourceQuotientResidual Γloc errSrc D ≤ errSrc D` obtained by choosing
the zero gauge element `0 ∈ Γloc`. -/
theorem pressureSourceQuotientResidual_le_self {Kloc : Type*} [AddCommGroup Kloc]
    [Module ℝ Kloc] (Γloc : Submodule ℝ Kloc) {errSrc : Kloc → ℝ} (herr : ∀ X, 0 ≤ errSrc X)
    (D : Kloc) :
    pressureSourceQuotientResidual Γloc errSrc D ≤ errSrc D := by
  simpa using pressureSourceQuotientResidual_le_of_mem Γloc herr D Γloc.zero_mem

/-- Gauge-coset translation invariance of `pressureSourceQuotientResidual` under subtracting
`γ₀ ∈ Γloc`. -/
theorem pressureSourceQuotientResidual_sub_mem {Kloc : Type*} [AddCommGroup Kloc]
    [Module ℝ Kloc] (Γloc : Submodule ℝ Kloc) (errSrc : Kloc → ℝ) (D : Kloc) {γ₀ : Kloc}
    (hγ₀ : γ₀ ∈ Γloc) :
    pressureSourceQuotientResidual Γloc errSrc (D - γ₀) =
      pressureSourceQuotientResidual Γloc errSrc D := by
  rw [pressureSourceQuotientResidual_def, pressureSourceQuotientResidual_def]
  congr 1; ext r; constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨⟨γ₀ + γ.1, add_mem hγ₀ γ.2⟩, by simp [sub_sub]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨⟨γ.1 - γ₀, sub_mem γ.2 hγ₀⟩, by simp [sub_sub_sub_cancel_right]⟩

/-- Structural pressure-source quotient observability hypothesis bounding the quotient
pressure-source residual affinely by the baseline localized quotient distance with additive loss
$\Delta_{\mathrm{src}} \ge 0$. -/
structure IsPressureSourceQuotientObs {Kloc : Type*}
    [NormedAddCommGroup Kloc] [NormedSpace ℝ Kloc]
    (Γloc : Submodule ℝ Kloc) (errSrc : Kloc → ℝ) (Csrc DeltaSrc : ℝ) : Prop where
  /-- Nonnegativity of the additive observability loss $\Delta_{\mathrm{src}}$. -/
  deltaSrc_nonneg : 0 ≤ DeltaSrc
  /-- Affine control of `pressureSourceQuotientResidual` by `subspaceQuotientDist`. -/
  obs_bound :
    ∀ D : Kloc,
      pressureSourceQuotientResidual Γloc errSrc D ≤
        Csrc * subspaceQuotientDist Γloc D + DeltaSrc

/-- Conditional pressure-source quotient observability: under `IsPressureSourceQuotientObs`, the
quotient pressure-source residual is controlled affinely by the localized quotient distance. -/
theorem conditional_pressure_source_observability {Kloc : Type*}
    [NormedAddCommGroup Kloc] [NormedSpace ℝ Kloc]
    {Γloc : Submodule ℝ Kloc} {errSrc : Kloc → ℝ} {Csrc DeltaSrc : ℝ}
    (hobs : IsPressureSourceQuotientObs Γloc errSrc Csrc DeltaSrc) (D : Kloc) :
    pressureSourceQuotientResidual Γloc errSrc D ≤
      Csrc * subspaceQuotientDist Γloc D + DeltaSrc :=
  hobs.obs_bound D

end PressureSourceObservability

/-! ### 4. Enhanced Localized Quotient Distance and One-Sided Distance Comparison -/

section EnhancedDistance

variable {Λ : Finset ℤ} {D : ℤ → Type*}
  [∀ k, NormedAddCommGroup (D k)] [∀ k, NormedSpace ℝ (D k)]
  {Dcl Yobs Kloc : Type*}
  [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
  [NormedAddCommGroup Kloc] [NormedSpace ℝ Kloc]
  {Kcl : Submodule ℝ Dcl}

/-- Enhanced localized quotient distance
$\mathrm{dist}_{\mathrm{loc}}^\sharp(D, \Gamma_\Lambda^{\mathrm{loc}}) =
\mathrm{dist}_{\mathrm{loc}}(D, \Gamma_\Lambda^{\mathrm{loc}}) +
\alpha_{\mathrm{src}} \, \mathrm{Err}_{\mathrm{src}, q}^{\mathrm{prs}}(D)$. -/
def enhancedLocalizedDist (Γloc : Submodule ℝ Kloc) (errSrc : Kloc → ℝ) (αsrc : ℝ) (D : Kloc) :
    ℝ :=
  subspaceQuotientDist Γloc D + αsrc * pressureSourceQuotientResidual Γloc errSrc D

/-- Unfolding identity for `enhancedLocalizedDist`. -/
theorem enhancedLocalizedDist_def (Γloc : Submodule ℝ Kloc) (errSrc : Kloc → ℝ) (αsrc : ℝ)
    (D : Kloc) :
    enhancedLocalizedDist Γloc errSrc αsrc D =
      subspaceQuotientDist Γloc D + αsrc * pressureSourceQuotientResidual Γloc errSrc D := by
  rfl

/-- Baseline localized quotient distance is bounded above by `enhancedLocalizedDist` whenever
$\alpha_{\mathrm{src}} \ge 0$ and `errSrc` is nonnegative. -/
theorem subspaceQuotientDist_le_enhancedLocalizedDist (Γloc : Submodule ℝ Kloc)
    {errSrc : Kloc → ℝ} (herr : ∀ X, 0 ≤ errSrc X) {αsrc : ℝ} (hα : 0 ≤ αsrc) (D : Kloc) :
    subspaceQuotientDist Γloc D ≤ enhancedLocalizedDist Γloc errSrc αsrc D := by
  rw [enhancedLocalizedDist_def]
  exact le_add_of_nonneg_right
    (mul_nonneg hα (pressureSourceQuotientResidual_nonneg Γloc herr D))

/-- Enhanced-distance pressure-source observability: for any $\alpha_{\mathrm{src}} > 0$,
$\mathrm{Err}_{\mathrm{src}, q}^{\mathrm{prs}}(D) \le
\alpha_{\mathrm{src}}^{-1} \, \mathrm{dist}_{\mathrm{loc}}^\sharp(D,
\Gamma_\Lambda^{\mathrm{loc}})$. -/
theorem enhanced_distance_pressure_source_observability (Γloc : Submodule ℝ Kloc)
    (errSrc : Kloc → ℝ) {αsrc : ℝ} (hα : 0 < αsrc) (D : Kloc) :
    pressureSourceQuotientResidual Γloc errSrc D ≤
      αsrc⁻¹ * enhancedLocalizedDist Γloc errSrc αsrc D := by
  have hle : αsrc * pressureSourceQuotientResidual Γloc errSrc D ≤
      enhancedLocalizedDist Γloc errSrc αsrc D := by
    rw [enhancedLocalizedDist_def]
    exact le_add_of_nonneg_left (subspaceQuotientDist_nonneg Γloc D)
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hmul

/-- Pressure-source observability decision point: records the conditional implication from
`IsPressureSourceQuotientObs` and verifies that each of the three structural routes (enhanced
quotient distance with $\alpha_{\mathrm{src}} > 0$, structural baseline observability, or a
sharpened residual dominating `pressureSourceQuotientResidual` with a residual budget) yields an
explicit upper bound on `pressureSourceQuotientResidual`. -/
theorem pressure_source_decision_point (Γloc : Submodule ℝ Kloc) (errSrc ErrSharp : Kloc → ℝ)
    (αsrc Csrc DeltaSrc etaSharp DeltaSharp : ℝ) :
    (IsPressureSourceQuotientObs Γloc errSrc Csrc DeltaSrc →
      ∀ D : Kloc,
        pressureSourceQuotientResidual Γloc errSrc D ≤
          Csrc * subspaceQuotientDist Γloc D + DeltaSrc) ∧
    (0 < αsrc →
      ∀ D : Kloc,
        pressureSourceQuotientResidual Γloc errSrc D ≤
          αsrc⁻¹ * enhancedLocalizedDist Γloc errSrc αsrc D) ∧
    ((∀ D : Kloc, pressureSourceQuotientResidual Γloc errSrc D ≤ ErrSharp D) →
      IsLocalizedResidualBudget Γloc ErrSharp etaSharp DeltaSharp →
      ∀ D : Kloc,
        pressureSourceQuotientResidual Γloc errSrc D ≤
          etaSharp * subspaceQuotientDist Γloc D + DeltaSharp) :=
  ⟨fun hobs D ↦ conditional_pressure_source_observability hobs D,
   fun hα D ↦ enhanced_distance_pressure_source_observability Γloc errSrc hα D,
   fun hdom hbud D ↦ (hdom D).trans (hbud.err_bound D)⟩

/-- Local-to-clean transfer comparison formulated with respect to `enhancedLocalizedDist`. -/
structure IsEnhancedLocalToCleanComparison
    (Γcl : Submodule ℝ ↥Kcl) (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1))
    (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (Γloc : Submodule ℝ Kloc) (errSrc : Kloc → ℝ) (αsrc : ℝ) (Θ : Kloc → ↥Kcl)
    (Mloc ErrLoc : Kloc → ℝ) (epsG deltaG : ℝ) : Prop where
  /-- Nonnegativity of $\varepsilon_G$. -/
  epsG_nonneg : 0 ≤ epsG
  /-- Strict sub-unity bound $\varepsilon_G < 1$. -/
  epsG_lt_one : epsG < 1
  /-- Nonnegativity of $\delta_G$. -/
  deltaG_nonneg : 0 ≤ deltaG
  /-- Nonnegativity of the localized residual $\mathrm{Err}_\Lambda^{\mathrm{loc}}$. -/
  err_nonneg : ∀ D : Kloc, 0 ≤ ErrLoc D
  /-- Lower bound on the clean quotient distance of $\Theta(D)$ by the enhanced localized
  quotient distance of $D$. -/
  dist_comparison :
    ∀ D : Kloc,
      (1 - epsG) * enhancedLocalizedDist Γloc errSrc αsrc D - deltaG ≤
        cleanQuotientDist Γcl (Θ D)
  /-- Upper bound on the clean computational detector of $\Theta(D)$ by localized detector plus
  residual. -/
  detector_comparison :
    ∀ D : Kloc,
      compDetectorSize coordEquiv Ocl Rcl tax CR CT (Θ D) ≤ Mloc D + ErrLoc D

/-- Localized residual budget formulated with respect to `enhancedLocalizedDist`. -/
structure IsEnhancedLocalizedResidualBudget
    (Γloc : Submodule ℝ Kloc) (errSrc : Kloc → ℝ) (αsrc : ℝ)
    (ErrLoc : Kloc → ℝ) (etaΛ DeltaΛ : ℝ) : Prop where
  /-- Nonnegativity of the enhanced residual slope $\eta_\Lambda$. -/
  eta_nonneg : 0 ≤ etaΛ
  /-- Nonnegativity of the additive residual loss $\Delta_\Lambda$. -/
  delta_nonneg : 0 ≤ DeltaΛ
  /-- Affine upper bound on `ErrLoc D` in terms of `enhancedLocalizedDist`. -/
  err_bound :
    ∀ D : Kloc, ErrLoc D ≤ etaΛ * enhancedLocalizedDist Γloc errSrc αsrc D + DeltaΛ

/-- Conditional enhanced-distance localized transfer theorem: transfers the clean computational
gap to a lower bound on $\mathcal{M}_\Lambda^{\mathrm{loc}}(D)$ in terms of
`enhancedLocalizedDist`. -/
theorem enhanced_distance_localized_transfer [FiniteDimensional ℝ Dcl]
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    (hkf : IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax)
    {Γloc : Submodule ℝ Kloc} {errSrc : Kloc → ℝ} {αsrc : ℝ}
    {Θ : Kloc → ↥Kcl} {Mloc ErrLoc : Kloc → ℝ} {epsG deltaG etaΛ DeltaΛ : ℝ}
    (hcomp : IsEnhancedLocalToCleanComparison Γcl coordEquiv Ocl Rcl tax CR CT
      Γloc errSrc αsrc Θ Mloc ErrLoc epsG deltaG)
    (hbud : IsEnhancedLocalizedResidualBudget Γloc errSrc αsrc ErrLoc etaΛ DeltaΛ) (D : Kloc) :
    (antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * (1 - epsG) - etaΛ) *
        enhancedLocalizedDist Γloc errSrc αsrc D -
      antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * deltaG - DeltaΛ ≤ Mloc D := by
  have hμ_pos : 0 < antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat :=
    antiphantomConst_pos_of_isKernelFree hCR hCT hcompat hkf
  have hclean :
      antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * cleanQuotientDist Γcl (Θ D) ≤
        compDetectorSize coordEquiv Ocl Rcl tax CR CT (Θ D) :=
    antiphantomConst_mul_cleanQuotientDist_le hCR.le hCT.le hcompat (Θ D)
  have hdist := mul_le_mul_of_nonneg_left (hcomp.dist_comparison D) hμ_pos.le
  have hdet := hcomp.detector_comparison D
  have herr := hbud.err_bound D
  linarith

/-- Quotient pressure-source component budget $B_{\mathrm{src}, q}^{\mathrm{prs}}(D)$ formed by
taking the infimum over $\gamma \in \Gamma_\Lambda^{\mathrm{loc}}$ of the sum of the four
normalized pressure-source component norms evaluated at $D - \gamma$. -/
def quotientPressureComponentBudget (Γloc : Submodule ℝ Kloc) (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : Kloc → SourceTensorSpace) (hharm : Kloc → PressureObsSpace) (D : Kloc) : ℝ :=
  sInf (Set.range fun γ : ↥Γloc ↦
    ‖cutoffCommutator η (f (D - (γ : Kloc)))‖ +
      ‖activeSourceResidual η (f (D - (γ : Kloc))) (Fcl (D - (γ : Kloc)))‖ +
      ‖cleanProjResidual Pcl (Fcl (D - (γ : Kloc)))‖ +
      ‖harmResidualDirect (hharm (D - (γ : Kloc)))‖)

/-- Unfolding identity for `quotientPressureComponentBudget`. -/
theorem quotientPressureComponentBudget_def (Γloc : Submodule ℝ Kloc) (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : Kloc → SourceTensorSpace) (hharm : Kloc → PressureObsSpace) (D : Kloc) :
    quotientPressureComponentBudget Γloc η Pcl f Fcl hharm D =
      sInf (Set.range fun γ : ↥Γloc ↦
        ‖cutoffCommutator η (f (D - (γ : Kloc)))‖ +
          ‖activeSourceResidual η (f (D - (γ : Kloc))) (Fcl (D - (γ : Kloc)))‖ +
          ‖cleanProjResidual Pcl (Fcl (D - (γ : Kloc)))‖ +
          ‖harmResidualDirect (hharm (D - (γ : Kloc)))‖) := by rfl

/-- Nonnegativity of `quotientPressureComponentBudget`. -/
theorem quotientPressureComponentBudget_nonneg (Γloc : Submodule ℝ Kloc) (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : Kloc → SourceTensorSpace) (hharm : Kloc → PressureObsSpace) (D : Kloc) :
    0 ≤ quotientPressureComponentBudget Γloc η Pcl f Fcl hharm D := by
  rw [quotientPressureComponentBudget_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨γ, rfl⟩
  positivity

/-- The four-term quotient pressure-source component budget dominates the concrete quotient
pressure-source residual. -/
theorem component_budget_controls_pressure_residual (Γloc : Submodule ℝ Kloc)
    (η : NormalizedCutoff) (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : Kloc → SourceTensorSpace) (hharm : Kloc → PressureObsSpace) (D : Kloc) :
    pressureSourceQuotientResidual Γloc
        (fun X ↦ concretePressureErr η Pcl (f X) (Fcl X) (hharm X)) D ≤
      quotientPressureComponentBudget Γloc η Pcl f Fcl hharm D := by
  rw [quotientPressureComponentBudget_def]
  refine le_csInf ⟨_, ⟨(0 : ↥Γloc), rfl⟩⟩ ?_
  rintro _ ⟨γ, rfl⟩
  exact (pressureSourceQuotientResidual_le_of_mem Γloc
    (fun X ↦ concretePressureErr_nonneg η Pcl (f X) (Fcl X) (hharm X)) D γ.2).trans
    (concretePressureErr_le_sum η Pcl (f (D - (γ : Kloc))) (Fcl (D - (γ : Kloc)))
      (hharm (D - (γ : Kloc))))

/-- Original-distance pressure-source component budget hypothesis controlling
`quotientPressureComponentBudget` affinely by `subspaceQuotientDist` with additive loss
$\Delta_{\mathrm{cmp}} \ge 0$. -/
structure IsOriginalDistComponentBudget (Γloc : Submodule ℝ Kloc) (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : Kloc → SourceTensorSpace) (hharm : Kloc → PressureObsSpace)
    (Ccmp Deltacmp : ℝ) : Prop where
  /-- Nonnegativity of the additive component-budget loss $\Delta_{\mathrm{cmp}}$. -/
  deltacmp_nonneg : 0 ≤ Deltacmp
  /-- Affine control of `quotientPressureComponentBudget` by `subspaceQuotientDist`. -/
  budget_bound :
    ∀ D : Kloc,
      quotientPressureComponentBudget Γloc η Pcl f Fcl hharm D ≤
        Ccmp * subspaceQuotientDist Γloc D + Deltacmp

/-- Conditional comparison between `enhancedLocalizedDist` and `subspaceQuotientDist` under
`IsOriginalDistComponentBudget` for $\alpha_{\mathrm{src}} > 0$. -/
theorem conditional_enhanced_original_distance_comparison {Γloc : Submodule ℝ Kloc}
    {η : NormalizedCutoff} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {f Fcl : Kloc → SourceTensorSpace} {hharm : Kloc → PressureObsSpace}
    {αsrc Ccmp Deltacmp : ℝ} (hα : 0 < αsrc)
    (hcmp : IsOriginalDistComponentBudget Γloc η Pcl f Fcl hharm Ccmp Deltacmp) (D : Kloc) :
    subspaceQuotientDist Γloc D ≤
        enhancedLocalizedDist Γloc
          (fun X ↦ concretePressureErr η Pcl (f X) (Fcl X) (hharm X)) αsrc D ∧
      enhancedLocalizedDist Γloc
          (fun X ↦ concretePressureErr η Pcl (f X) (Fcl X) (hharm X)) αsrc D ≤
        (1 + αsrc * Ccmp) * subspaceQuotientDist Γloc D + αsrc * Deltacmp := by
  refine ⟨subspaceQuotientDist_le_enhancedLocalizedDist Γloc
    (fun X ↦ concretePressureErr_nonneg η Pcl (f X) (Fcl X) (hharm X)) hα.le D, ?_⟩
  have hres :
      pressureSourceQuotientResidual Γloc
          (fun X ↦ concretePressureErr η Pcl (f X) (Fcl X) (hharm X)) D ≤
        Ccmp * subspaceQuotientDist Γloc D + Deltacmp :=
    (component_budget_controls_pressure_residual Γloc η Pcl f Fcl hharm D).trans
      (hcmp.budget_bound D)
  have hmul := mul_le_mul_of_nonneg_left hres hα.le
  rw [enhancedLocalizedDist_def]
  linarith

/-- Two-sided multiplicative comparison between `enhancedLocalizedDist` and
`subspaceQuotientDist` when $\Delta_{\mathrm{cmp}} = 0$. -/
theorem enhanced_original_distance_equiv_of_zero_loss {Γloc : Submodule ℝ Kloc}
    {η : NormalizedCutoff} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {f Fcl : Kloc → SourceTensorSpace} {hharm : Kloc → PressureObsSpace}
    {αsrc Ccmp : ℝ} (hα : 0 < αsrc)
    (hcmp : IsOriginalDistComponentBudget Γloc η Pcl f Fcl hharm Ccmp 0) (D : Kloc) :
    subspaceQuotientDist Γloc D ≤
        enhancedLocalizedDist Γloc
          (fun X ↦ concretePressureErr η Pcl (f X) (Fcl X) (hharm X)) αsrc D ∧
      enhancedLocalizedDist Γloc
          (fun X ↦ concretePressureErr η Pcl (f X) (Fcl X) (hharm X)) αsrc D ≤
        (1 + αsrc * Ccmp) * subspaceQuotientDist Γloc D := by
  obtain ⟨h1, h2⟩ := conditional_enhanced_original_distance_comparison hα hcmp D
  exact ⟨h1, by simpa using h2⟩

end EnhancedDistance

/-! ### 5. Model A Enhanced Localized Distance and Conditional Intrinsic Control -/

section ModelA

/-- Nonnegativity and positive scalar homogeneity ($c \ge 0$) of a pressure-source residual
functional `errSrc : E → ℝ`. -/
structure IsPosHomogeneousNonneg {E : Type*} [SMul ℝ E] (errSrc : E → ℝ) : Prop where
  /-- Nonnegativity of `errSrc x` for every `x : E`. -/
  nonneg : ∀ x : E, 0 ≤ errSrc x
  /-- Positive scalar homogeneity `errSrc (c • x) = c * errSrc x` for every `c ≥ 0`. -/
  map_smul_nonneg : ∀ {c : ℝ}, 0 ≤ c → ∀ x : E, errSrc (c • x) = c * errSrc x

/-- Any positively homogeneous functional on an $\mathbb{R}$-module vanishes at `0`. -/
theorem IsPosHomogeneousNonneg.map_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {errSrc : E → ℝ} (h : IsPosHomogeneousNonneg errSrc) : errSrc 0 = 0 := by
  simpa using h.map_smul_nonneg le_rfl (0 : E)

private lemma pressureSourceQuotientResidual_smul_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γloc : Submodule ℝ E) {errSrc : E → ℝ} (herr : IsPosHomogeneousNonneg errSrc)
    {c : ℝ} (hc : 0 < c) (D : E) :
    pressureSourceQuotientResidual Γloc errSrc (c • D) ≤
      c * pressureSourceQuotientResidual Γloc errSrc D := by
  rw [← div_le_iff₀' hc, pressureSourceQuotientResidual_def]
  refine le_csInf ⟨errSrc (D - (0 : ↥Γloc)), ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨γ, rfl⟩
  rw [div_le_iff₀' hc]
  calc pressureSourceQuotientResidual Γloc errSrc (c • D)
      ≤ errSrc (c • D - c • (γ : E)) :=
        pressureSourceQuotientResidual_le_of_mem Γloc herr.nonneg (c • D) (Γloc.smul_mem c γ.2)
    _ = errSrc (c • (D - (γ : E))) := by rw [smul_sub]
    _ = c * errSrc (D - (γ : E)) := herr.map_smul_nonneg hc.le _

/-- Positive homogeneity of `pressureSourceQuotientResidual` under `IsPosHomogeneousNonneg`. -/
theorem pressureSourceQuotientResidual_smul_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γloc : Submodule ℝ E) {errSrc : E → ℝ} (herr : IsPosHomogeneousNonneg errSrc)
    {c : ℝ} (hc : 0 ≤ c) (D : E) :
    pressureSourceQuotientResidual Γloc errSrc (c • D) =
      c * pressureSourceQuotientResidual Γloc errSrc D := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, zero_mul]
    exact le_antisymm
      ((pressureSourceQuotientResidual_le_self Γloc herr.nonneg 0).trans_eq herr.map_zero)
      (pressureSourceQuotientResidual_nonneg Γloc herr.nonneg 0)
  · refine le_antisymm (pressureSourceQuotientResidual_smul_pos Γloc herr hc_pos D) ?_
    have hinv := pressureSourceQuotientResidual_smul_pos Γloc herr (inv_pos.mpr hc_pos) (c • D)
    rw [inv_smul_smul₀ hc_pos.ne'] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

/-- Vanishing of `pressureSourceQuotientResidual` on gauge elements `D ∈ Γloc` under
`IsPosHomogeneousNonneg`. -/
theorem pressureSourceQuotientResidual_eq_zero_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γloc : Submodule ℝ E) {errSrc : E → ℝ} (herr : IsPosHomogeneousNonneg errSrc)
    {D : E} (hD : D ∈ Γloc) :
    pressureSourceQuotientResidual Γloc errSrc D = 0 :=
  le_antisymm
    ((pressureSourceQuotientResidual_le_of_mem Γloc herr.nonneg D hD).trans_eq
      (by rw [sub_self, herr.map_zero]))
    (pressureSourceQuotientResidual_nonneg Γloc herr.nonneg D)

section ScaleSevenModelA

variable {Λ : Finset ℤ} {w a : SevenWeights}
  {VU VP VR VPi VPhi VT Vs : ℤ → Type u}
  {UU PP RR FF EE TT SS : ℤ → Type v}
  [∀ k, NormedAddCommGroup (VU k)] [∀ k, NormedSpace ℝ (VU k)]
  [∀ k, NormedAddCommGroup (VP k)] [∀ k, NormedSpace ℝ (VP k)]
  [∀ k, NormedAddCommGroup (VR k)] [∀ k, NormedSpace ℝ (VR k)]
  [∀ k, NormedAddCommGroup (VPi k)] [∀ k, NormedSpace ℝ (VPi k)]
  [∀ k, NormedAddCommGroup (VPhi k)] [∀ k, NormedSpace ℝ (VPhi k)]
  [∀ k, NormedAddCommGroup (VT k)] [∀ k, NormedSpace ℝ (VT k)]
  [∀ k, NormedAddCommGroup (Vs k)] [∀ k, NormedSpace ℝ (Vs k)]
  [∀ k, NormedAddCommGroup (UU k)] [∀ k, NormedSpace ℝ (UU k)]
  [∀ k, NormedAddCommGroup (PP k)] [∀ k, NormedSpace ℝ (PP k)]
  [∀ k, NormedAddCommGroup (RR k)] [∀ k, NormedSpace ℝ (RR k)]
  [∀ k, NormedAddCommGroup (FF k)] [∀ k, NormedSpace ℝ (FF k)]
  [∀ k, NormedAddCommGroup (EE k)] [∀ k, NormedSpace ℝ (EE k)]
  [∀ k, NormedAddCommGroup (TT k)] [∀ k, NormedSpace ℝ (TT k)]
  [∀ k, NormedAddCommGroup (SS k)] [∀ k, NormedSpace ℝ (SS k)]

/-- Model A quotient pressure-source residual on `ScaleSevenSpace`. -/
abbrev modelAPressureQuotientResidual
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ)
    (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) : ℝ :=
  pressureSourceQuotientResidual Γloc errSrc D

/-- Unfolding identity for `modelAPressureQuotientResidual`. -/
theorem modelAPressureQuotientResidual_def
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ)
    (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) :
    modelAPressureQuotientResidual Γloc errSrc D =
      pressureSourceQuotientResidual Γloc errSrc D := by rfl

/-- Model A enhanced localized quotient distance
$\mathrm{dist}_{\mathrm{loc}, \alpha}^\sharp(D, \Gamma_\Lambda^{\mathrm{loc}}) =
\mathrm{dist}_{\mathrm{loc}, 0}(D, \Gamma_\Lambda^{\mathrm{loc}}) +
\alpha_{\mathrm{src}} \, \mathrm{Err}_{\mathrm{src}, q}^{\mathrm{prs}}(D)$ on
`ScaleSevenSpace`. -/
def modelAEnhancedDist
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ)
    (αsrc : ℝ) (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) : ℝ :=
  scaleSevenQuotientDist Γloc D + αsrc * modelAPressureQuotientResidual Γloc errSrc D

/-- Unfolding identity for `modelAEnhancedDist`. -/
theorem modelAEnhancedDist_def
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ)
    (αsrc : ℝ) (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) :
    modelAEnhancedDist Γloc errSrc αsrc D =
      scaleSevenQuotientDist Γloc D + αsrc * modelAPressureQuotientResidual Γloc errSrc D := by
  rfl

/-- Agreement between `modelAEnhancedDist` and `enhancedLocalizedDist` on `ScaleSevenSpace`. -/
theorem modelAEnhancedDist_eq_enhancedLocalizedDist
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ)
    (αsrc : ℝ) (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) :
    modelAEnhancedDist Γloc errSrc αsrc D = enhancedLocalizedDist Γloc errSrc αsrc D := by rfl

/-- Model A pressure-source observability: for $\alpha_{\mathrm{src}} > 0$,
$\mathrm{Err}_{\mathrm{src}, q}^{\mathrm{prs}}(D) \le
\alpha_{\mathrm{src}}^{-1} \, \mathrm{dist}_{\mathrm{loc}, \alpha}^\sharp(D,
\Gamma_\Lambda^{\mathrm{loc}})$. -/
theorem model_a_pressure_source_observability
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ)
    {αsrc : ℝ} (hα : 0 < αsrc) (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) :
    modelAPressureQuotientResidual Γloc errSrc D ≤
      αsrc⁻¹ * modelAEnhancedDist Γloc errSrc αsrc D :=
  enhanced_distance_pressure_source_observability Γloc errSrc hα D

/-- Positive scalar homogeneity ($c \ge 0$) of `modelAEnhancedDist` under
`IsPosHomogeneousNonneg`. -/
theorem model_a_homogeneity
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    {errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ}
    (herr : IsPosHomogeneousNonneg errSrc) (αsrc : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) :
    modelAEnhancedDist Γloc errSrc αsrc (c • D) =
      c * modelAEnhancedDist Γloc errSrc αsrc D := by
  rw [modelAEnhancedDist_eq_enhancedLocalizedDist, modelAEnhancedDist_eq_enhancedLocalizedDist,
    enhancedLocalizedDist_def, enhancedLocalizedDist_def,
    subspaceQuotientDist_smul_nonneg Γloc hc D,
    pressureSourceQuotientResidual_smul_nonneg Γloc herr hc D]
  ring

/-- Gauge vanishing of `modelAEnhancedDist` on localized gauge elements $D \in
\Gamma_\Lambda^{\mathrm{loc}}$ under `IsPosHomogeneousNonneg`. -/
theorem model_a_gauge_vanishing
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    {errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ}
    (herr : IsPosHomogeneousNonneg errSrc) (αsrc : ℝ)
    {D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs} (hD : D ∈ Γloc) :
    modelAEnhancedDist Γloc errSrc αsrc D = 0 := by
  rw [modelAEnhancedDist_eq_enhancedLocalizedDist, enhancedLocalizedDist_def,
    subspaceQuotientDist_eq_zero_of_mem Γloc hD,
    pressureSourceQuotientResidual_eq_zero_of_mem Γloc herr hD, mul_zero, add_zero]

/-- Model A enhanced local-to-clean transfer comparison hypothesis on `ScaleSevenSpace`. -/
structure IsModelAEnhancedTransferComparison
    {Dcl Yobs : Type*} {CleanScale : ℤ → Type*}
    [∀ k, NormedAddCommGroup (CleanScale k)] [∀ k, NormedSpace ℝ (CleanScale k)]
    [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
    [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
    {Kcl : Submodule ℝ Dcl}
    (Γcl : Submodule ℝ ↥Kcl) (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, CleanScale k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, CleanScale k →ₗ[ℝ] CleanScale (k + 1))
    (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ) (αsrc : ℝ)
    (Θ : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ↥Kcl)
    (Mloc ErrLoc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ)
    (epsG deltaG : ℝ) : Prop where
  /-- Nonnegativity of $\varepsilon_G$. -/
  epsG_nonneg : 0 ≤ epsG
  /-- Strict sub-unity bound $\varepsilon_G < 1$. -/
  epsG_lt_one : epsG < 1
  /-- Nonnegativity of $\delta_G$. -/
  deltaG_nonneg : 0 ≤ deltaG
  /-- Nonnegativity of `ErrLoc`. -/
  err_nonneg : ∀ D, 0 ≤ ErrLoc D
  /-- Lower bound on clean quotient distance in terms of `modelAEnhancedDist`. -/
  dist_comparison :
    ∀ D, (1 - epsG) * modelAEnhancedDist Γloc errSrc αsrc D - deltaG ≤
      cleanQuotientDist Γcl (Θ D)
  /-- Upper bound on clean computational detector in terms of `Mloc` and `ErrLoc`. -/
  detector_comparison :
    ∀ D, compDetectorSize coordEquiv Ocl Rcl tax CR CT (Θ D) ≤ Mloc D + ErrLoc D

/-- Model A enhanced residual budget hypothesis on `ScaleSevenSpace`. -/
structure IsModelAEnhancedResidualBudget
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ) (αsrc : ℝ)
    (ErrLoc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ)
    (etaΛ DeltaΛ : ℝ) : Prop where
  /-- Nonnegativity of $\eta_\Lambda$. -/
  eta_nonneg : 0 ≤ etaΛ
  /-- Nonnegativity of $\Delta_\Lambda$. -/
  delta_nonneg : 0 ≤ DeltaΛ
  /-- Affine control of `ErrLoc` by `modelAEnhancedDist`. -/
  err_bound :
    ∀ D, ErrLoc D ≤ etaΛ * modelAEnhancedDist Γloc errSrc αsrc D + DeltaΛ

/-- Conditional Model A enhanced-distance localized transfer theorem on `ScaleSevenSpace`. -/
theorem model_a_enhanced_distance_localized_transfer
    {Dcl Yobs : Type*} {CleanScale : ℤ → Type*}
    [∀ k, NormedAddCommGroup (CleanScale k)] [∀ k, NormedSpace ℝ (CleanScale k)]
    [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl] [FiniteDimensional ℝ Dcl]
    [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs]
    {Kcl : Submodule ℝ Dcl} {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)]
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, CleanScale k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, CleanScale k →ₗ[ℝ] CleanScale (k + 1)}
    {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    (hkf : IsKernelFreeDetector Γcl coordEquiv Ocl Rcl tax)
    {Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs)}
    {errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ} {αsrc : ℝ}
    {Θ : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ↥Kcl}
    {Mloc ErrLoc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ}
    {epsG deltaG etaΛ DeltaΛ : ℝ}
    (hcomp : IsModelAEnhancedTransferComparison Γcl coordEquiv Ocl Rcl tax CR CT
      Γloc errSrc αsrc Θ Mloc ErrLoc epsG deltaG)
    (hbud : IsModelAEnhancedResidualBudget Γloc errSrc αsrc ErrLoc etaΛ DeltaΛ)
    (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) :
    (antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * (1 - epsG) - etaΛ) *
        modelAEnhancedDist Γloc errSrc αsrc D -
      antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat * deltaG - DeltaΛ ≤ Mloc D :=
  enhanced_distance_localized_transfer hCR hCT hcompat hkf
    ⟨hcomp.epsG_nonneg, hcomp.epsG_lt_one, hcomp.deltaG_nonneg, hcomp.err_nonneg,
      hcomp.dist_comparison, hcomp.detector_comparison⟩
    ⟨hbud.eta_nonneg, hbud.delta_nonneg, hbud.err_bound⟩ D

/-- Intrinsic pressure-source control hypothesis bounding the Model A quotient pressure-source
residual of an extracted coordinate vector $\mathcal{L}_A \mathcal{D}$ affinely by the intrinsic
quotient distance $\mathrm{dist}_{\mathrm{loc}, \mathrm{int}}(\mathcal{D},
\Gamma_\Lambda^{\mathrm{int}})$ with additive loss $\Delta_{\mathrm{src}, \mathrm{int}} \ge 0$. -/
structure IsIntrinsicPressureSourceControl
    (LA : ScaleSevenSpace Λ a UU PP RR FF EE TT SS →ₗ[ℝ]
      ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs)
    (Γint : Submodule ℝ (ScaleSevenSpace Λ a UU PP RR FF EE TT SS))
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ)
    (CsrcInt DeltaSrcInt : ℝ) : Prop where
  /-- Nonnegativity of $\Delta_{\mathrm{src}, \mathrm{int}}$. -/
  deltaSrcInt_nonneg : 0 ≤ DeltaSrcInt
  /-- Affine control of `modelAPressureQuotientResidual Γloc errSrc (LA D)` by
  `scaleSevenQuotientDist Γint D`. -/
  src_bound :
    ∀ D : ScaleSevenSpace Λ a UU PP RR FF EE TT SS,
      modelAPressureQuotientResidual Γloc errSrc (LA D) ≤
        CsrcInt * scaleSevenQuotientDist Γint D + DeltaSrcInt

/-- Conditional intrinsic control of the Model A enhanced distance: combining bounded coordinate
extraction `IsBoundedCoordExtraction` with `IsIntrinsicPressureSourceControl` bounds
`modelAEnhancedDist Γloc errSrc αsrc (LA D)` affinely by `scaleSevenQuotientDist Γint D`. -/
theorem conditional_intrinsic_control_model_a_enhanced_distance
    {LA : ScaleSevenSpace Λ a UU PP RR FF EE TT SS →ₗ[ℝ]
      ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs}
    {Γint : Submodule ℝ (ScaleSevenSpace Λ a UU PP RR FF EE TT SS)}
    {Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs)}
    {βU βP βR βPi βPhi βT βs : ℤ → ℝ}
    (hext : IsBoundedCoordExtraction LA Γint Γloc βU βP βR βPi βPhi βT βs)
    {errSrc : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs → ℝ}
    {αsrc CsrcInt DeltaSrcInt : ℝ} (hα : 0 ≤ αsrc)
    (hsrc : IsIntrinsicPressureSourceControl LA Γint Γloc errSrc CsrcInt DeltaSrcInt)
    (D : ScaleSevenSpace Λ a UU PP RR FF EE TT SS) :
    modelAEnhancedDist Γloc errSrc αsrc (LA D) ≤
      (coordExtractConst Λ w a βU βP βR βPi βPhi βT βs + αsrc * CsrcInt) *
        scaleSevenQuotientDist Γint D + αsrc * DeltaSrcInt := by
  have hbase := scaleSevenQuotientDist_coordExtract_le hext D
  have hprs := mul_le_mul_of_nonneg_left (hsrc.src_bound D) hα
  rw [modelAEnhancedDist_def]
  linarith

end ScaleSevenModelA

end ModelA

/-! ### 6. Concrete Joint Non-Vacuity Verification -/

section NonVacuity

/-- Concrete two-scale seven-component Model A scalar space over `dyadicWindow 0 1` with unit
weights. -/
abbrev TwoScaleScalarSeven : Type :=
  ScaleSevenSpace (dyadicWindow 0 1) unitSevenWeights
    (fun _ ↦ ℝ) (fun _ ↦ ℝ) (fun _ ↦ ℝ) (fun _ ↦ ℝ) (fun _ ↦ ℝ) (fun _ ↦ ℝ) (fun _ ↦ ℝ)

/-- Concrete satisfiability of `IsOriginalDistComponentBudget` on `TwoScaleScalarSeven` in the
normalized 3D Bochner pressure-source geometry with `canonicalNormalizedCutoff`. -/
theorem exists_originalDistComponentBudget_realization (Γloc : Submodule ℝ TwoScaleScalarSeven) :
    IsOriginalDistComponentBudget Γloc canonicalNormalizedCutoff 0
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 1 0 := by
  refine ⟨le_rfl, fun D ↦ ?_⟩
  have hzero :
      ‖cutoffCommutator canonicalNormalizedCutoff 0‖ + ‖activeSourceResidual
          canonicalNormalizedCutoff 0 0‖ +
        ‖cleanProjResidual (0 : PressureObsSpace →L[ℝ] PressureObsSpace) 0‖ +
        ‖harmResidualDirect 0‖ = 0 := by
    have h1 : cutoffCommutator canonicalNormalizedCutoff 0 = 0 :=
      (cutoffCommutator canonicalNormalizedCutoff).toLinearMap.map_zero
    have h2 : activeSourceResidual canonicalNormalizedCutoff 0 0 = 0 := by
      have hr0 : rieszPressureCLM 0 = 0 := rieszPressureCLM.toLinearMap.map_zero
      have hm0 : mulCutoffPressure canonicalNormalizedCutoff 0 = 0 :=
        (mulCutoffPressure canonicalNormalizedCutoff).toLinearMap.map_zero
      rw [activeSourceResidual_def, hr0, hm0, sub_self]
    have h3 : cleanProjResidual (0 : PressureObsSpace →L[ℝ] PressureObsSpace) 0 = 0 :=
      (cleanProjResidual (0 : PressureObsSpace →L[ℝ] PressureObsSpace)).toLinearMap.map_zero
    rw [h1, h2, h3, norm_harmResidualDirect, norm_zero, add_zero, add_zero, add_zero]
  have hle0 : quotientPressureComponentBudget Γloc canonicalNormalizedCutoff 0
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) D ≤ 0 := by
    rw [quotientPressureComponentBudget_def]
    refine csInf_le ⟨0, ?_⟩ ⟨0, hzero⟩
    rintro _ ⟨γ, rfl⟩; positivity
  linarith [subspaceQuotientDist_nonneg Γloc D]

/-- Concrete joint satisfiability of the localized transfer, pressure-source observability,
and Model A enhanced-distance hypotheses on `TwoScaleScalarSeven` with nontrivial localized and
clean gauge subspaces and positive transfer gap. -/
theorem exists_nontrivial_localized_transfer_realization :
    ∃ (Kcl : Submodule ℝ (∀ _ : ↥(dyadicWindow 0 1), ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ))
      (Gcl : ℝ →ₗ[ℝ] ∀ _ : ↥(dyadicWindow 0 1), ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ)
      (Ocl : ↥Kcl →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ)
      (Rcl : ∀ _ : ℤ, ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ →ₗ[ℝ] ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ)
      (tax : CleanTaxFunctional ↥Kcl)
      (hcompat : IsGaugeCompatibleDetector (cleanGaugeSubspace Kcl Gcl)
        (LinearEquiv.refl ℝ _) Ocl Rcl tax)
      (Γloc : Submodule ℝ TwoScaleScalarSeven)
      (errSrc Mloc ErrLoc₀ ErrLoc : TwoScaleScalarSeven → ℝ)
      (Θ : TwoScaleScalarSeven → ↥Kcl)
      (D₀ : TwoScaleScalarSeven)
      (Csrc etaΛ : ℝ),
      cleanGaugeSubspace Kcl Gcl ≠ ⊥ ∧
      Nontrivial (↥Kcl ⧸ cleanGaugeSubspace Kcl Gcl) ∧
      IsKernelFreeDetector (cleanGaugeSubspace Kcl Gcl) (LinearEquiv.refl ℝ _) Ocl Rcl tax ∧
      Γloc ≠ ⊥ ∧
      0 < scaleSevenQuotientDist Γloc D₀ ∧
      0 < modelAPressureQuotientResidual Γloc errSrc D₀ ∧
      IsPosHomogeneousNonneg errSrc ∧
      IsPressureSourceQuotientObs Γloc errSrc Csrc 0 ∧
      IsLocalToCleanTransferComparison (cleanGaugeSubspace Kcl Gcl) (LinearEquiv.refl ℝ _)
        Ocl Rcl tax 1 1 Γloc Θ Mloc ErrLoc₀ (1 / 4) 0 ∧
      IsLocalizedResidualBudget Γloc ErrLoc₀ etaΛ 0 ∧
      IsEnhancedLocalToCleanComparison (cleanGaugeSubspace Kcl Gcl) (LinearEquiv.refl ℝ _)
        Ocl Rcl tax 1 1 Γloc errSrc 1 Θ Mloc ErrLoc (1 / 4) 0 ∧
      IsEnhancedLocalizedResidualBudget Γloc errSrc 1 ErrLoc etaΛ 0 ∧
      IsModelAEnhancedTransferComparison (cleanGaugeSubspace Kcl Gcl) (LinearEquiv.refl ℝ _)
        Ocl Rcl tax 1 1 Γloc errSrc 1 Θ Mloc ErrLoc (1 / 4) 0 ∧
      IsModelAEnhancedResidualBudget Γloc errSrc 1 ErrLoc etaΛ 0 ∧
      etaΛ < antiphantomConst (LinearEquiv.refl ℝ _) Ocl Rcl tax 1 1 hcompat * (1 - 1 / 4) ∧
      IsBoundedCoordExtraction (LinearMap.id : TwoScaleScalarSeven →ₗ[ℝ] TwoScaleScalarSeven)
        Γloc Γloc (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 1) ∧
      IsIntrinsicPressureSourceControl
        (LinearMap.id : TwoScaleScalarSeven →ₗ[ℝ] TwoScaleScalarSeven) Γloc Γloc errSrc
        Csrc 0 := by
  obtain ⟨Kcl, Gcl, Ocl, Rcl, tax, hcompat, d₀, hΓcl_ne, hNontriv, hkf, hμ_pos, hd₀_pos, -⟩ :=
    exists_nontrivial_sixComponent_cleanGap
  let Γcl := cleanGaugeSubspace Kcl Gcl
  have h0 : (0 : ℤ) ∈ dyadicWindow 0 1 := mem_dyadicWindow_iff.mpr ⟨by omega, by omega⟩
  let uProj : TwoScaleScalarSeven →L[ℝ] ℝ := coordUCLM 0 h0
  let pProj : TwoScaleScalarSeven →L[ℝ] ℝ := coordPCLM 0 h0
  let sProj : TwoScaleScalarSeven →L[ℝ] ℝ := coordsCLM 0 h0
  let Γloc : Submodule ℝ TwoScaleScalarSeven :=
    LinearMap.ker uProj.toLinearMap ⊓ LinearMap.ker sProj.toLinearMap
  let errSrc : TwoScaleScalarSeven → ℝ := fun D ↦ ‖sProj D‖
  have herr : IsPosHomogeneousNonneg errSrc :=
    ⟨fun _ ↦ norm_nonneg _, fun {c} hc x ↦ by
      dsimp only [errSrc]
      rw [map_smul, norm_smul, Real.norm_of_nonneg hc]⟩
  let g₀ : TwoScaleScalarSeven :=
    mkScaleSeven unitSevenWeights (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  have hg₀_mem : g₀ ∈ Γloc := by
    refine ⟨?_, ?_⟩
    · exact coordUCLM_mkScaleSeven 0 h0 _ _ _ _ _ _ _
    · exact coordsCLM_mkScaleSeven 0 h0 _ _ _ _ _ _ _
  have hΓloc_ne : Γloc ≠ ⊥ := fun hbot ↦ by
    have hg0 : g₀ = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hg₀_mem)
    have hp1 : pProj g₀ = 1 := coordPCLM_mkScaleSeven 0 h0 _ _ _ _ _ _ _
    have hp0 : pProj g₀ = 0 := by rw [hg0, map_zero]
    linarith
  let D₀ : TwoScaleScalarSeven :=
    mkScaleSeven unitSevenWeights (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
  have hdist_D₀ : 0 < scaleSevenQuotientDist Γloc D₀ := by
    have hsw : 0 < √unitSevenWeights.wU := Real.sqrt_pos.mpr unitSevenWeights.wU_pos
    refine lt_of_lt_of_le hsw ?_
    change √unitSevenWeights.wU ≤ subspaceQuotientDist Γloc D₀
    rw [subspaceQuotientDist_def]
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨γ, rfl⟩
    have huγ : uProj γ.1 = 0 := γ.2.1
    have huD : uProj (D₀ - γ.1) = 1 := by
      rw [map_sub, huγ, sub_zero]
      exact coordUCLM_mkScaleSeven 0 h0 _ _ _ _ _ _ _
    have hle' : ‖uProj (D₀ - γ.1)‖ ≤ (√unitSevenWeights.wU)⁻¹ * ‖D₀ - γ.1‖ :=
      norm_coordUCLM_apply_le 0 h0 (D₀ - γ.1)
    rw [huD, Real.norm_eq_abs, abs_one] at hle'
    have hmul := mul_le_mul_of_nonneg_left hle' hsw.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hsw.ne', one_mul] at hmul
  have hres_D₀ : 0 < modelAPressureQuotientResidual Γloc errSrc D₀ := by
    refine lt_of_lt_of_le zero_lt_one ?_
    rw [modelAPressureQuotientResidual_def, pressureSourceQuotientResidual_def]
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨γ, rfl⟩
    have hsγ : sProj γ.1 = 0 := γ.2.2
    have hsD : sProj (D₀ - γ.1) = 1 := by
      rw [map_sub, hsγ, sub_zero]
      exact coordsCLM_mkScaleSeven 0 h0 _ _ _ _ _ _ _
    dsimp only [errSrc]
    rw [hsD, Real.norm_eq_abs, abs_one]
  have hobs : IsPressureSourceQuotientObs Γloc errSrc ‖sProj‖ 0 := by
    refine ⟨le_rfl, fun D ↦ ?_⟩
    rw [add_zero]
    rcases eq_or_lt_of_le (norm_nonneg sProj) with h0norm | hpos_norm
    · rw [← h0norm, zero_mul]
      refine (pressureSourceQuotientResidual_le_self Γloc herr.nonneg D).trans ?_
      have hs0 := sProj.le_opNorm D
      rw [← h0norm, zero_mul] at hs0
      exact hs0
    · rw [← div_le_iff₀' hpos_norm, subspaceQuotientDist_def]
      refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨γ, rfl⟩
      rw [div_le_iff₀' hpos_norm]
      exact (pressureSourceQuotientResidual_le_of_mem Γloc herr.nonneg D γ.2).trans
        (sProj.le_opNorm (D - γ.1))
  let Θ : TwoScaleScalarSeven → ↥Kcl :=
    fun D ↦ (modelAEnhancedDist Γloc errSrc 1 D / cleanQuotientDist Γcl d₀) • d₀
  have henh_nonneg : ∀ D, 0 ≤ modelAEnhancedDist Γloc errSrc 1 D := fun D ↦ by
    rw [modelAEnhancedDist_eq_enhancedLocalizedDist, enhancedLocalizedDist_def]
    exact add_nonneg (subspaceQuotientDist_nonneg Γloc D)
      (mul_nonneg zero_le_one (pressureSourceQuotientResidual_nonneg Γloc herr.nonneg D))
  have hΘ_dist : ∀ D, cleanQuotientDist Γcl (Θ D) = modelAEnhancedDist Γloc errSrc 1 D :=
    fun D ↦ by
      dsimp only [Θ]
      rw [cleanQuotientDist_smul, abs_of_nonneg (div_nonneg (henh_nonneg D) hd₀_pos.le),
        div_mul_cancel₀ _ hd₀_pos.ne']
  let μ := antiphantomConst (LinearEquiv.refl ℝ _) Ocl Rcl tax 1 1 hcompat
  let etaΛ : ℝ := μ / 4
  let Mloc : TwoScaleScalarSeven → ℝ :=
    fun D ↦ compDetectorSize (LinearEquiv.refl ℝ _) Ocl Rcl tax 1 1 (Θ D)
  let ErrLoc₀ : TwoScaleScalarSeven → ℝ := fun D ↦ etaΛ * subspaceQuotientDist Γloc D
  let ErrLoc : TwoScaleScalarSeven → ℝ := fun D ↦ etaΛ * modelAEnhancedDist Γloc errSrc 1 D
  have heta_nonneg : 0 ≤ etaΛ := div_nonneg hμ_pos.le (by norm_num)
  have hcomp0 : IsLocalToCleanTransferComparison Γcl (LinearEquiv.refl ℝ _) Ocl Rcl tax 1 1
      Γloc Θ Mloc ErrLoc₀ (1 / 4) 0 := by
    refine ⟨by norm_num, by norm_num, le_rfl,
      fun D ↦ mul_nonneg heta_nonneg (subspaceQuotientDist_nonneg Γloc D),
      fun D ↦ ?_, fun D ↦ ?_⟩
    · rw [hΘ_dist D, modelAEnhancedDist_eq_enhancedLocalizedDist]
      have hle := subspaceQuotientDist_le_enhancedLocalizedDist Γloc herr.nonneg zero_le_one D
      have hdist0 := subspaceQuotientDist_nonneg Γloc D
      linarith
    · have h0err : 0 ≤ ErrLoc₀ D := mul_nonneg heta_nonneg (subspaceQuotientDist_nonneg Γloc D)
      dsimp only [Mloc]; linarith
  have hcompEnh : IsEnhancedLocalToCleanComparison Γcl (LinearEquiv.refl ℝ _) Ocl Rcl tax 1 1
      Γloc errSrc 1 Θ Mloc ErrLoc (1 / 4) 0 := by
    refine ⟨by norm_num, by norm_num, le_rfl,
      fun D ↦ mul_nonneg heta_nonneg (henh_nonneg D), fun D ↦ ?_, fun D ↦ ?_⟩
    · rw [hΘ_dist D, modelAEnhancedDist_eq_enhancedLocalizedDist]
      have h0enh : 0 ≤ enhancedLocalizedDist Γloc errSrc 1 D := henh_nonneg D
      linarith
    · have h0err : 0 ≤ ErrLoc D := mul_nonneg heta_nonneg (henh_nonneg D)
      dsimp only [Mloc]; linarith
  have hid_le : ∀ {X : Type} [SeminormedAddCommGroup X] (x : X), ‖x‖ ≤ 1 * ‖x‖ :=
    fun x ↦ (one_mul ‖x‖).symm.le
  exact ⟨Kcl, Gcl, Ocl, Rcl, tax, hcompat, Γloc, errSrc, Mloc, ErrLoc₀, ErrLoc, Θ, D₀,
    ‖sProj‖, etaΛ, hΓcl_ne, hNontriv, hkf, hΓloc_ne, hdist_D₀, hres_D₀, herr, hobs, hcomp0,
    ⟨heta_nonneg, le_rfl, fun D ↦ by dsimp only [ErrLoc₀]; rw [add_zero]⟩,
    hcompEnh,
    ⟨heta_nonneg, le_rfl, fun D ↦ by
      dsimp only [ErrLoc]; rw [modelAEnhancedDist_eq_enhancedLocalizedDist, add_zero]⟩,
    ⟨hcompEnh.epsG_nonneg, hcompEnh.epsG_lt_one, hcompEnh.deltaG_nonneg, hcompEnh.err_nonneg,
      hcompEnh.dist_comparison, hcompEnh.detector_comparison⟩,
    ⟨heta_nonneg, le_rfl, fun D ↦ by dsimp only [ErrLoc]; rw [add_zero]⟩,
    by dsimp only [etaΛ, μ]; linarith,
    ⟨fun _ _ _ ↦ hid_le _, fun _ _ _ ↦ hid_le _, fun _ _ _ ↦ hid_le _, fun _ _ _ ↦ hid_le _,
      fun _ _ _ ↦ hid_le _, fun _ _ _ ↦ hid_le _, fun _ _ _ ↦ hid_le _, fun _ hζ ↦ hζ⟩,
    ⟨le_rfl, hobs.obs_bound⟩⟩

end NonVacuity

end Papers.arxiv_2606_15456

end
