module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriella Bretti, Maurizio Ceseri,
   Elia Onofri, and Matteo Paoluzzi, "Structural Identifiability and Comparative Calibration of
   Water Retention Curves for Imbibition in Porous Media", arXiv:2602.23932 (v1, manuscript.tex),
   https://arxiv.org/abs/2602.23932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2602_23932.NumericalScheme
public import Papers.arxiv_2602_23932.RetentionModels
public import Papers.arxiv_2602_23932.RichardsFramework

import Mathlib.Topology.Order.Compact

/-!
# Structural Identifiability and Comparative Calibration of Water Retention Curves

This module unites the continuous Richards–Darcy imbibition framework
(`Papers.«arxiv-2602.23932».RichardsFramework`), the four parametric water retention curve families
(`Papers.«arxiv-2602.23932».RetentionModels`), and the explicit finite-difference trapezoidal
forward operator (`Papers.«arxiv-2602.23932».NumericalScheme`) with the parameter calibration
inverse problem, Cartesian grid optimization, and structural identifiability theory of
`arXiv:2602.23932v1`:

1. **Constitutive Mualem, Darcy, and WRC bridges**: operator-level connections linking
   `mualemConductivity`, `darcyDiffusivity`, and `IsWaterRetentionCurve` to the Brooks–Corey (BC),
   van Genuchten–Mualem (vG), Natalini–Nitsch (NN), and Bretti–Ceseri–Paoluzzi (BkP) models.
2. **Reduced and unreduced model parameter vectors and brick benchmark**: parameter carriers
   `BCParams`, `VGParams`, `NNParams`, `BkPParams` and unreduced hydraulic carriers
   `BCHydraulicParams`, `VGHydraulicParams`, `NNHydraulicParams`, `BkPHydraulicParams` with
   `c = K_s ψ_b` reduction maps, unit-conductivity gauge sections (`K_s = 1, ψ_b = c`), model
   diffusivity maps, and concrete calibrated parameter vectors from the brick imbibition benchmark.
3. **Replicate averaging, normalized least-squares cost, and calibrated minimizers**:
   `replicateAverage`, `normalizedLeastSquares` (with nonnegativity, guarded zero-loss
   characterization, necessity of nonzero reference observations, and multiplicative scale
   invariance), `parameterLoss`, `IsCalibratedMinimizer`, and global minimizer existence on finite
   grids and compact continuous domains.
4. **Cartesian product grids, curse of dimensionality, and adaptive refinement**:
   `cartesianParamGrid`, exact multiplicative and exponential `M ^ d` cardinality laws, monotone
   loss decrease across progressive localized grid refinements, and exact grid-count factorizations
   for the benchmark calibration runs.
5. **Structural identifiability and observability of `c = K_s ψ_b`**: general factorization
   non-identifiability for `IsStructurallyIdentifiableOn`, multiplicative hyperbola invariance
   `(K_s, ψ_b) ↦ (s K_s, s⁻¹ ψ_b)` across all four models at the diffusivity, continuous IBVP,
   discrete grid trajectory, forward imbibition curve, and least-squares calibration levels, unique
   `K_s = 1` gauge representatives, and converse structural observability (injectivity) of `c` at
   both the constitutive diffusivity level and the discrete imbibition curve level.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2602.23932».PorousMedium`:

* Wave 1 constitutive bridges:
  `mualemConductivity_brooksCoreyPressure`, `darcyDiffusivity_brooksCorey`,
  `mualemConductivity_vanGenuchtenPressure`, `darcyDiffusivity_vanGenuchten`,
  `darcyDiffusivity_nataliniNitsch`, `darcyDiffusivity_bkp`,
  `isWaterRetentionCurve_brooksCoreyWRC`, `vanGenuchtenWRC`,
  `isWaterRetentionCurve_vanGenuchtenWRC`.
* Parameter structures, reductions, and brick benchmark configurations:
  `BCParams`, `VGParams`, `NNParams`, `BkPParams`, `BCHydraulicParams`, `VGHydraulicParams`,
  `NNHydraulicParams`, `BkPHydraulicParams`, `brickPorosity`, `brickLength`,
  `brickExtWaterContent`, `waterViscosity`, `benchmarkGridPoints`, `calibratedBCParams`,
  `calibratedVGParams`, `calibratedNNParams`, `calibratedBkPParams`.
* Experimental averaging, normalized least-squares loss, and minimizers:
  `replicateAverage`, `normalizedLeastSquares`, `normalizedLeastSquares_eq_zero_iff`,
  `normalizedLeastSquares_const_mul`, `parameterLoss`, `IsCalibratedMinimizer`,
  `exists_isCalibratedMinimizer_finset`, `exists_isCalibratedMinimizer_compact`.
* Cartesian grids and adaptive refinement:
  `cartesianParamGrid`, `card_cartesianParamGrid`, `card_cartesianParamGrid_uniform`,
  `card_cartesianParamGrid_snoc`, `parameterLoss_le_of_adaptive_refinement`,
  `parameterLoss_antitone_of_adaptive_chain`.
* Structural identifiability and `c = K_s ψ_b` observability:
  `IsStructurallyIdentifiableOn`, `FactorsThroughOn`,
  `not_isStructurallyIdentifiableOn_of_factorsThroughOn`, `ImbibitionInvariantPair`,
  `bc_hyperbola_invariance`, `vg_hyperbola_invariance`, `nn_hyperbola_invariance`,
  `bkp_hyperbola_invariance`, `not_isStructurallyIdentifiableOn_bc`,
  `not_isStructurallyIdentifiableOn_vg`, `not_isStructurallyIdentifiableOn_nn`,
  `not_isStructurallyIdentifiableOn_bkp`, `existsUnique_unit_conductivity_rep`,
  `simulatedImbibitionCurve_step_one`, `simulatedImbibitionCurve_scale_injective_step_one`,
  `bcForward_injective_c_dry`, `bcForward_injective_c`, `vgForward_injective_c`,
  `nnForward_injective_c`, `bkpForward_injective_c`.

## Source correspondence

Anchored to `manuscript.tex` and
`figs/optimisationTable.tex` (`arXiv:2602.23932v1`):

* Sections 3.1–3.5 (`\label{eg:general_wrc}`, `\label{eq:mualem}`, `\label{eq:diffusion_sat_new}`,
  `\label{BC}`, `\label{BC_diff}`, `\label{MvG}`, `\label{MvG_diff}`, `\label{NN_diff}`,
  `\label{BCP}`, `\label{BkP_diff}`): Mualem, Darcy, and `IsWaterRetentionCurve` bridges for BC,
  vG, NN, and BkP.
* Section 3.6 (`\label{sec:parameter_set}`, `\label{eq:a_b}`, `\label{eq:c}`,
  `\label{eq:effective_D}`, and unit-conductivity normalization remark at lines 386–389):
  parameter vectors, unreduced hydraulic carriers, `toBCParams` / `gaugeSection` projections,
  and `existsUnique_unit_conductivity_rep`.
* Section 4.1 (`\label{fig:benchmark}`, lines 425–448): `brickPorosity`, `brickLength`,
  `brickExtWaterContent`, and `replicateAverage`.
* Section 4.3 (`\label{eq:forward}`, lines 569–640): `BCParams`, `VGParams`, `NNParams`,
  `BkPParams`, `normalizedLeastSquares`, `parameterLoss`, `IsCalibratedMinimizer`,
  `cartesianParamGrid`, `card_cartesianParamGrid_uniform`, and
  `parameterLoss_le_of_adaptive_refinement`.
* Section 5 & `figs/optimisationTable.tex` (`\label{sec:res}`, `\label{tab:optim_results}`,
  `\label{fig:optim_BC}`–`\label{fig:fit_all_models}`, lines 645–823): `calibratedBCParams`,
  `calibratedVGParams`, `calibratedNNParams`, `calibratedBkPParams`, grid evaluation counts, and
  constitutive non-identifiability.
* Abstract, Section 1 contribution (iii), and Section 6 (`\label{sec:concl}`, lines 68, 145,
  841–850, 904–908): `IsStructurallyIdentifiableOn`, hyperbola non-identifiability of `(K_s, ψ_b)`
  across BC, vG, NN, and BkP, and converse observability of `c = K_s ψ_b`.
-/

namespace Papers.arxiv_2602_23932.PorousMedium

open Papers.arxiv_2602_23932.PorousMedium

@[expose] public section

/-! ### 1. Unifying Wave 1 Bridges: Mualem, Darcy, and Water Retention Curves -/

section Wave1Bridges

/-- Operator-level Mualem bridge for Brooks–Corey: for `ψb ≠ 0`, `0 < lam`, and `0 ≤ Θ`, Mualem's
integral conductivity functional applied to `brooksCoreyPressure ψb lam` equals
`brooksCoreyConductivity Ks lam Θ`. -/
theorem mualemConductivity_brooksCoreyPressure (Ks : ℝ) {ψb lam Θ : ℝ}
    (hψb : ψb ≠ 0) (hlam : 0 < lam) (hΘ : 0 ≤ Θ) :
    mualemConductivity Ks (brooksCoreyPressure ψb lam) Θ = brooksCoreyConductivity Ks lam Θ := by
  rw [mualemConductivity_def]; exact brooksCoreyConductivity_eq_mualem Ks hψb hlam hΘ

/-- Operator-level Darcy diffusivity bridge for Brooks–Corey at any positive saturation `0 < Θ`. -/
theorem darcyDiffusivity_brooksCorey (Ks ψb μ θr θs lam : ℝ) {Θ : ℝ} (hΘ : 0 < Θ) :
    darcyDiffusivity (brooksCoreyConductivity Ks lam) (brooksCoreyPressure ψb lam) μ θr θs Θ =
      brooksCoreyDiffusivity (mualemDiffScale Ks ψb μ θr θs lam) lam Θ := by
  rw [darcyDiffusivity_def]; exact brooksCoreyDiffusivity_eq_darcy Ks ψb μ θr θs lam hΘ

/-- Operator-level Mualem bridge for constrained van Genuchten (`n = lam + 1`): for `ψb ≠ 0`,
`0 < lam`, and `Θ ∈ Set.Icc 0 1`, `mualemConductivity` applied to
`vanGenuchtenPressure ψb lam (lam + 1)` equals `vanGenuchtenConductivity Ks (vanGenuchtenM lam) Θ`.
-/
theorem mualemConductivity_vanGenuchtenPressure (Ks : ℝ) {ψb lam Θ : ℝ}
    (hψb : ψb ≠ 0) (hlam : 0 < lam) (hΘ : Θ ∈ Set.Icc 0 1) :
    mualemConductivity Ks (vanGenuchtenPressure ψb lam (lam + 1)) Θ =
      vanGenuchtenConductivity Ks (vanGenuchtenM lam) Θ := by
  rw [mualemConductivity_def]; exact vanGenuchtenConductivity_eq_mualem Ks hψb hlam hΘ

/-- Operator-level Darcy diffusivity bridge for constrained van Genuchten (`n = lam + 1`) on
`Θ ∈ Set.Ioo 0 1` for `0 < lam`. -/
theorem darcyDiffusivity_vanGenuchten (Ks ψb μ θr θs : ℝ) {lam Θ : ℝ}
    (hlam : 0 < lam) (hΘ : Θ ∈ Set.Ioo 0 1) :
    darcyDiffusivity (vanGenuchtenConductivity Ks (vanGenuchtenM lam))
        (vanGenuchtenPressure ψb lam (lam + 1)) μ θr θs Θ =
      vanGenuchtenDiffusivity (mualemDiffScale Ks ψb μ θr θs lam) lam (vanGenuchtenM lam) Θ := by
  rw [darcyDiffusivity_def]; exact vanGenuchtenDiffusivity_eq_darcy Ks ψb μ θr θs hlam hΘ

/-- Operator-level Darcy diffusivity bridge for Natalini–Nitsch at any nonzero `Θ ≠ 0`. -/
theorem darcyDiffusivity_nataliniNitsch (Ks ψb μ θr θs : ℝ) {Θ : ℝ} (hΘ : Θ ≠ 0) :
    darcyDiffusivity (nataliniNitschConductivity Ks) (nataliniNitschPressure ψb) μ θr θs Θ =
      nataliniNitschDiffusivity (nnDiffScale Ks ψb μ θr θs) Θ := by
  rw [darcyDiffusivity_def]; exact nataliniNitschDiffusivity_eq_darcy Ks ψb μ θr θs hΘ

/-- Operator-level Darcy diffusivity bridge for BkP when `θr < θs` and `0 < Θ`. -/
theorem darcyDiffusivity_bkp (Ks ψb μ : ℝ) {θr θs : ℝ} (α γ : ℝ) {Θ : ℝ}
    (hθ : θr < θs) (hΘ : 0 < Θ) :
    darcyDiffusivity (bkpConductivity Ks γ) (bkpPressure ψb θr θs α) μ θr θs Θ =
      bkpDiffusivity (bkpDiffScale Ks ψb μ θr θs α) α γ Θ := by
  rw [darcyDiffusivity_def]; exact bkpDiffusivity_eq_darcy Ks ψb μ α γ hθ hΘ

/-- The clamped Brooks–Corey curve `brooksCoreyWRC ψb lam` satisfies `IsWaterRetentionCurve`
whenever `ψb < 0` and `0 < lam`. -/
theorem isWaterRetentionCurve_brooksCoreyWRC {ψb lam : ℝ} (hψb : ψb < 0) (hlam : 0 < lam) :
    IsWaterRetentionCurve (brooksCoreyWRC ψb lam) :=
  isWaterRetentionCurve_iff.mpr ⟨(monotone_brooksCoreyWRC hψb hlam).monotoneOn _,
    fun ψ _ ↦ Set.Ioc_subset_Icc_self (brooksCoreyWRC_mem_Ioc hψb hlam ψ),
    fun _ hψ ↦ brooksCoreyWRC_of_gt (hψb.trans hψ)⟩

/-- Piecewise van Genuchten water retention curve equal to `vanGenuchtenSaturation ψb lam n ψ` in
the unsaturated regime `ψ ≤ 0` and clamped to `1` in the saturated regime `ψ > 0`. -/
noncomputable def vanGenuchtenWRC (ψb lam n ψ : ℝ) : ℝ :=
  if ψ ≤ 0 then vanGenuchtenSaturation ψb lam n ψ else 1

theorem vanGenuchtenWRC_def (ψb lam n ψ : ℝ) :
    vanGenuchtenWRC ψb lam n ψ = if ψ ≤ 0 then vanGenuchtenSaturation ψb lam n ψ else 1 := rfl

@[simp, grind =]
theorem vanGenuchtenWRC_of_nonpos {ψb lam n ψ : ℝ} (hψ : ψ ≤ 0) :
    vanGenuchtenWRC ψb lam n ψ = vanGenuchtenSaturation ψb lam n ψ := by
  simp [vanGenuchtenWRC, hψ]

@[simp, grind =]
theorem vanGenuchtenWRC_of_pos {ψb lam n ψ : ℝ} (hψ : 0 < ψ) :
    vanGenuchtenWRC ψb lam n ψ = 1 := by
  simp [vanGenuchtenWRC, hψ.not_ge]

/-- For `ψb < 0`, `0 < lam`, and `0 < n`, the piecewise van Genuchten curve satisfies
`IsWaterRetentionCurve (fun ψ ↦ if ψ ≤ 0 then vanGenuchtenSaturation ψb lam n ψ else 1)`. -/
theorem isWaterRetentionCurve_vanGenuchten_ite {ψb lam n : ℝ}
    (hψb : ψb < 0) (hlam : 0 < lam) (hn : 0 < n) :
    IsWaterRetentionCurve (fun ψ ↦ if ψ ≤ 0 then vanGenuchtenSaturation ψb lam n ψ else 1) := by
  rw [isWaterRetentionCurve_iff]
  refine ⟨fun ψ₁ hψ₁ ψ₂ hψ₂ hle ↦ ?_, fun ψ hψ ↦ ?_, fun _ hψ ↦ by simp [hψ.not_ge]⟩
  · have h₁ : ψ₁ ≤ 0 := hψ₁; have h₂ : ψ₂ ≤ 0 := hψ₂
    simp only [h₁, h₂, ↓reduceIte]
    exact (strictMonoOn_vanGenuchtenSaturation hψb hlam hn).monotoneOn hψ₁ hψ₂ hle
  · simp only [hψ, ↓reduceIte]
    exact Set.Ioc_subset_Icc_self (vanGenuchtenSaturation_mem_Ioc hψb hlam hn hψ)

/-- `vanGenuchtenWRC ψb lam n` satisfies `IsWaterRetentionCurve` for `ψb < 0`, `0 < lam`, `0 < n`.
-/
theorem isWaterRetentionCurve_vanGenuchtenWRC {ψb lam n : ℝ}
    (hψb : ψb < 0) (hlam : 0 < lam) (hn : 0 < n) :
    IsWaterRetentionCurve (vanGenuchtenWRC ψb lam n) :=
  isWaterRetentionCurve_vanGenuchten_ite hψb hlam hn

end Wave1Bridges

/-! ### 2. Model Parameter Vectors, Hydraulic Gauge Reductions, and Brick Benchmark -/

section ParameterVectors

/-- Reduced calibration parameter vector `p_BC = (a, b, c, λ, klog)` for the Brooks–Corey model. -/
@[ext]
structure BCParams where
  /-- Relative residual water content `a = θ_r / n_0`. -/
  a : ℝ
  /-- Relative saturated water content `b = θ_s / n_0`. -/
  b : ℝ
  /-- Combined diffusion scaling parameter `c = K_s ψ_b`. -/
  c : ℝ
  /-- Pore-size distribution exponent `λ`. -/
  lam : ℝ
  /-- Base-10 logarithm `klog = log_{10}(K_w)` of the boundary exchange rate. -/
  klog : ℝ

/-- Reduced calibration parameter vector `p_vG = (a, b, c, λ, klog)` for constrained van Genuchten.
-/
@[ext]
structure VGParams where
  /-- Relative residual water content `a = θ_r / n_0`. -/
  a : ℝ
  /-- Relative saturated water content `b = θ_s / n_0`. -/
  b : ℝ
  /-- Combined diffusion scaling parameter `c = K_s ψ_b`. -/
  c : ℝ
  /-- Pore-size distribution exponent `λ = n - 1`. -/
  lam : ℝ
  /-- Base-10 logarithm `klog = log_{10}(K_w)` of the boundary exchange rate. -/
  klog : ℝ

/-- Reduced calibration parameter vector `p_NN = (a, b, c, klog)` for the Natalini–Nitsch model. -/
@[ext]
structure NNParams where
  /-- Relative residual water content `a = θ_r / n_0`. -/
  a : ℝ
  /-- Relative saturated water content `b = θ_s / n_0`. -/
  b : ℝ
  /-- Combined diffusion scaling parameter `c = K_s ψ_b`. -/
  c : ℝ
  /-- Base-10 logarithm `klog = log_{10}(K_w)` of the boundary exchange rate. -/
  klog : ℝ

/-- Reduced calibration parameter vector `p_BkP = (a, b, c, α, γ, klog)` for the BkP model. -/
@[ext]
structure BkPParams where
  /-- Relative residual water content `a = θ_r / n_0`. -/
  a : ℝ
  /-- Relative saturated water content `b = θ_s / n_0`. -/
  b : ℝ
  /-- Combined diffusion scaling parameter `c = K_s ψ_b`. -/
  c : ℝ
  /-- Capillary pressure saturation exponent `α`. -/
  α : ℝ
  /-- Hydraulic conductivity saturation exponent `γ`. -/
  γ : ℝ
  /-- Base-10 logarithm `klog = log_{10}(K_w)` of the boundary exchange rate. -/
  klog : ℝ

/-- Unreduced physical hydraulic parameters `(a, b, Ks, ψb, λ, klog)` for Brooks–Corey. -/
@[ext]
structure BCHydraulicParams where
  /-- Relative residual water content `a = θ_r / n_0`. -/
  a : ℝ
  /-- Relative saturated water content `b = θ_s / n_0`. -/
  b : ℝ
  /-- Saturated hydraulic conductivity `K_s`. -/
  Ks : ℝ
  /-- Bubbling capillary pressure scale `ψ_b`. -/
  ψb : ℝ
  /-- Pore-size distribution exponent `λ`. -/
  lam : ℝ
  /-- Base-10 logarithm `klog = log_{10}(K_w)` of the boundary exchange rate. -/
  klog : ℝ

/-- Unreduced physical hydraulic parameters `(a, b, Ks, ψb, λ, klog)` for van Genuchten–Mualem. -/
@[ext]
structure VGHydraulicParams where
  /-- Relative residual water content `a = θ_r / n_0`. -/
  a : ℝ
  /-- Relative saturated water content `b = θ_s / n_0`. -/
  b : ℝ
  /-- Saturated hydraulic conductivity `K_s`. -/
  Ks : ℝ
  /-- Capillary pressure scale `ψ_b`. -/
  ψb : ℝ
  /-- Pore-size distribution exponent `λ = n - 1`. -/
  lam : ℝ
  /-- Base-10 logarithm `klog = log_{10}(K_w)` of the boundary exchange rate. -/
  klog : ℝ

/-- Unreduced physical hydraulic parameters `(a, b, Ks, ψb, klog)` for Natalini–Nitsch. -/
@[ext]
structure NNHydraulicParams where
  /-- Relative residual water content `a = θ_r / n_0`. -/
  a : ℝ
  /-- Relative saturated water content `b = θ_s / n_0`. -/
  b : ℝ
  /-- Saturated hydraulic conductivity `K_s`. -/
  Ks : ℝ
  /-- Capillary pressure scale `ψ_b`. -/
  ψb : ℝ
  /-- Base-10 logarithm `klog = log_{10}(K_w)` of the boundary exchange rate. -/
  klog : ℝ

/-- Unreduced physical hydraulic parameters `(a, b, Ks, ψb, α, γ, klog)` for BkP. -/
@[ext]
structure BkPHydraulicParams where
  /-- Relative residual water content `a = θ_r / n_0`. -/
  a : ℝ
  /-- Relative saturated water content `b = θ_s / n_0`. -/
  b : ℝ
  /-- Saturated hydraulic conductivity `K_s`. -/
  Ks : ℝ
  /-- Bubbling capillary pressure scale `ψ_b`. -/
  ψb : ℝ
  /-- Capillary pressure saturation exponent `α`. -/
  α : ℝ
  /-- Hydraulic conductivity saturation exponent `γ`. -/
  γ : ℝ
  /-- Base-10 logarithm `klog = log_{10}(K_w)` of the boundary exchange rate. -/
  klog : ℝ

/-- Projection of unreduced Brooks–Corey hydraulic parameters onto `BCParams` (`c = Ks * ψb`). -/
def BCHydraulicParams.toBCParams (h : BCHydraulicParams) : BCParams :=
  ⟨h.a, h.b, diffusionScaling h.Ks h.ψb, h.lam, h.klog⟩

/-- Unit-conductivity gauge section `BCParams → BCHydraulicParams` (`Ks = 1`, `ψb = c`). -/
def BCParams.gaugeSection (p : BCParams) : BCHydraulicParams :=
  ⟨p.a, p.b, 1, p.c, p.lam, p.klog⟩

/-- Multiplicative hyperbola rescaling `(Ks, ψb) ↦ (s * Ks, s⁻¹ * ψb)` on `BCHydraulicParams`. -/
noncomputable def BCHydraulicParams.rescale (s : ℝ) (h : BCHydraulicParams) : BCHydraulicParams :=
  ⟨h.a, h.b, s * h.Ks, s⁻¹ * h.ψb, h.lam, h.klog⟩

/-- Projection of unreduced van Genuchten hydraulic parameters onto `VGParams` (`c = Ks * ψb`). -/
def VGHydraulicParams.toVGParams (h : VGHydraulicParams) : VGParams :=
  ⟨h.a, h.b, diffusionScaling h.Ks h.ψb, h.lam, h.klog⟩

/-- Unit-conductivity gauge section `VGParams → VGHydraulicParams` (`Ks = 1`, `ψb = c`). -/
def VGParams.gaugeSection (p : VGParams) : VGHydraulicParams :=
  ⟨p.a, p.b, 1, p.c, p.lam, p.klog⟩

/-- Multiplicative hyperbola rescaling `(Ks, ψb) ↦ (s * Ks, s⁻¹ * ψb)` on `VGHydraulicParams`. -/
noncomputable def VGHydraulicParams.rescale (s : ℝ) (h : VGHydraulicParams) : VGHydraulicParams :=
  ⟨h.a, h.b, s * h.Ks, s⁻¹ * h.ψb, h.lam, h.klog⟩

/-- Projection of unreduced Natalini–Nitsch hydraulic parameters onto `NNParams` (`c = Ks * ψb`). -/
def NNHydraulicParams.toNNParams (h : NNHydraulicParams) : NNParams :=
  ⟨h.a, h.b, diffusionScaling h.Ks h.ψb, h.klog⟩

/-- Unit-conductivity gauge section `NNParams → NNHydraulicParams` (`Ks = 1`, `ψb = c`). -/
def NNParams.gaugeSection (p : NNParams) : NNHydraulicParams :=
  ⟨p.a, p.b, 1, p.c, p.klog⟩

/-- Multiplicative hyperbola rescaling `(Ks, ψb) ↦ (s * Ks, s⁻¹ * ψb)` on `NNHydraulicParams`. -/
noncomputable def NNHydraulicParams.rescale (s : ℝ) (h : NNHydraulicParams) : NNHydraulicParams :=
  ⟨h.a, h.b, s * h.Ks, s⁻¹ * h.ψb, h.klog⟩

/-- Projection of unreduced BkP hydraulic parameters onto `BkPParams` (`c = Ks * ψb`). -/
def BkPHydraulicParams.toBkPParams (h : BkPHydraulicParams) : BkPParams :=
  ⟨h.a, h.b, diffusionScaling h.Ks h.ψb, h.α, h.γ, h.klog⟩

/-- Unit-conductivity gauge section `BkPParams → BkPHydraulicParams` (`Ks = 1`, `ψb = c`). -/
def BkPParams.gaugeSection (p : BkPParams) : BkPHydraulicParams :=
  ⟨p.a, p.b, 1, p.c, p.α, p.γ, p.klog⟩

/-- Multiplicative hyperbola rescaling `(Ks, ψb) ↦ (s * Ks, s⁻¹ * ψb)` on `BkPHydraulicParams`. -/
noncomputable def BkPHydraulicParams.rescale (s : ℝ) (h : BkPHydraulicParams) :
    BkPHydraulicParams :=
  ⟨h.a, h.b, s * h.Ks, s⁻¹ * h.ψb, h.α, h.γ, h.klog⟩

@[simp, grind =]
theorem BCParams.toBCParams_gaugeSection (p : BCParams) : p.gaugeSection.toBCParams = p := by
  ext <;> simp [BCParams.gaugeSection, BCHydraulicParams.toBCParams, diffusionScaling_def]

@[simp, grind =]
theorem VGParams.toVGParams_gaugeSection (p : VGParams) : p.gaugeSection.toVGParams = p := by
  ext <;> simp [VGParams.gaugeSection, VGHydraulicParams.toVGParams, diffusionScaling_def]

@[simp, grind =]
theorem NNParams.toNNParams_gaugeSection (p : NNParams) : p.gaugeSection.toNNParams = p := by
  ext <;> simp [NNParams.gaugeSection, NNHydraulicParams.toNNParams, diffusionScaling_def]

@[simp, grind =]
theorem BkPParams.toBkPParams_gaugeSection (p : BkPParams) : p.gaugeSection.toBkPParams = p := by
  ext <;> simp [BkPParams.gaugeSection, BkPHydraulicParams.toBkPParams, diffusionScaling_def]

/-- Exact fiber characterization for `BCHydraulicParams.toBCParams`. -/
theorem BCHydraulicParams.toBCParams_eq_iff (h h' : BCHydraulicParams) :
    h.toBCParams = h'.toBCParams ↔
      h.a = h'.a ∧ h.b = h'.b ∧ diffusionScaling h.Ks h.ψb = diffusionScaling h'.Ks h'.ψb ∧
        h.lam = h'.lam ∧ h.klog = h'.klog := by
  simp [BCHydraulicParams.toBCParams, BCParams.ext_iff]

/-- Exact fiber characterization for `VGHydraulicParams.toVGParams`. -/
theorem VGHydraulicParams.toVGParams_eq_iff (h h' : VGHydraulicParams) :
    h.toVGParams = h'.toVGParams ↔
      h.a = h'.a ∧ h.b = h'.b ∧ diffusionScaling h.Ks h.ψb = diffusionScaling h'.Ks h'.ψb ∧
        h.lam = h'.lam ∧ h.klog = h'.klog := by
  simp [VGHydraulicParams.toVGParams, VGParams.ext_iff]

/-- Exact fiber characterization for `NNHydraulicParams.toNNParams`. -/
theorem NNHydraulicParams.toNNParams_eq_iff (h h' : NNHydraulicParams) :
    h.toNNParams = h'.toNNParams ↔
      h.a = h'.a ∧ h.b = h'.b ∧ diffusionScaling h.Ks h.ψb = diffusionScaling h'.Ks h'.ψb ∧
        h.klog = h'.klog := by
  simp [NNHydraulicParams.toNNParams, NNParams.ext_iff]

/-- Exact fiber characterization for `BkPHydraulicParams.toBkPParams`. -/
theorem BkPHydraulicParams.toBkPParams_eq_iff (h h' : BkPHydraulicParams) :
    h.toBkPParams = h'.toBkPParams ↔
      h.a = h'.a ∧ h.b = h'.b ∧ diffusionScaling h.Ks h.ψb = diffusionScaling h'.Ks h'.ψb ∧
        h.α = h'.α ∧ h.γ = h'.γ ∧ h.klog = h'.klog := by
  simp [BkPHydraulicParams.toBkPParams, BkPParams.ext_iff]

/-- Invariance of `diffusionScaling` under `(Ks, ψb) ↦ (s * Ks, s⁻¹ * ψb)` for `s ≠ 0`. -/
@[simp, grind =]
theorem diffusionScaling_rescale {s : ℝ} (hs : s ≠ 0) (Ks ψb : ℝ) :
    diffusionScaling (s * Ks) (s⁻¹ * ψb) = diffusionScaling Ks ψb := by
  rw [diffusionScaling_def, diffusionScaling_def]
  calc s * Ks * (s⁻¹ * ψb) = (s * s⁻¹) * (Ks * ψb) := by ring
    _ = Ks * ψb := by rw [mul_inv_cancel₀ hs, one_mul]

@[simp, grind =]
theorem BCHydraulicParams.toBCParams_rescale {s : ℝ} (hs : s ≠ 0) (h : BCHydraulicParams) :
    (h.rescale s).toBCParams = h.toBCParams := by
  simp [BCHydraulicParams.rescale, BCHydraulicParams.toBCParams, diffusionScaling_rescale hs]

@[simp, grind =]
theorem VGHydraulicParams.toVGParams_rescale {s : ℝ} (hs : s ≠ 0) (h : VGHydraulicParams) :
    (h.rescale s).toVGParams = h.toVGParams := by
  simp [VGHydraulicParams.rescale, VGHydraulicParams.toVGParams, diffusionScaling_rescale hs]

@[simp, grind =]
theorem NNHydraulicParams.toNNParams_rescale {s : ℝ} (hs : s ≠ 0) (h : NNHydraulicParams) :
    (h.rescale s).toNNParams = h.toNNParams := by
  simp [NNHydraulicParams.rescale, NNHydraulicParams.toNNParams, diffusionScaling_rescale hs]

@[simp, grind =]
theorem BkPHydraulicParams.toBkPParams_rescale {s : ℝ} (hs : s ≠ 0) (h : BkPHydraulicParams) :
    (h.rescale s).toBkPParams = h.toBkPParams := by
  simp [BkPHydraulicParams.rescale, BkPHydraulicParams.toBkPParams, diffusionScaling_rescale hs]

/-- Nonlinear saturation diffusivity `D(Θ)` induced by `p : BCParams` (`c = K_s ψ_b < 0` in the
negative bubbling-pressure sign convention). -/
noncomputable def BCParams.diffusivity (p : BCParams) (n₀ μ Θ : ℝ) : ℝ :=
  brooksCoreyDiffusivity (mualemDiffScale 1 p.c μ (n₀ * p.a) (n₀ * p.b) p.lam) p.lam Θ

/-- Nonlinear saturation diffusivity `D(Θ)` induced by unreduced `h : BCHydraulicParams`. -/
noncomputable def BCHydraulicParams.diffusivity (h : BCHydraulicParams) (n₀ μ Θ : ℝ) : ℝ :=
  brooksCoreyDiffusivity (mualemDiffScale h.Ks h.ψb μ (n₀ * h.a) (n₀ * h.b) h.lam) h.lam Θ

/-- Nonlinear saturation diffusivity `D(Θ)` induced by `p : VGParams`. -/
noncomputable def VGParams.diffusivity (p : VGParams) (n₀ μ Θ : ℝ) : ℝ :=
  vanGenuchtenDiffusivity (mualemDiffScale 1 p.c μ (n₀ * p.a) (n₀ * p.b) p.lam) p.lam
    (vanGenuchtenM p.lam) Θ

/-- Nonlinear saturation diffusivity `D(Θ)` induced by unreduced `h : VGHydraulicParams`. -/
noncomputable def VGHydraulicParams.diffusivity (h : VGHydraulicParams) (n₀ μ Θ : ℝ) : ℝ :=
  vanGenuchtenDiffusivity (mualemDiffScale h.Ks h.ψb μ (n₀ * h.a) (n₀ * h.b) h.lam) h.lam
    (vanGenuchtenM h.lam) Θ

/-- Nonlinear saturation diffusivity `D(Θ)` induced by `p : NNParams`. -/
noncomputable def NNParams.diffusivity (p : NNParams) (n₀ μ Θ : ℝ) : ℝ :=
  nataliniNitschDiffusivity (nnDiffScale 1 p.c μ (n₀ * p.a) (n₀ * p.b)) Θ

/-- Nonlinear saturation diffusivity `D(Θ)` induced by unreduced `h : NNHydraulicParams`. -/
noncomputable def NNHydraulicParams.diffusivity (h : NNHydraulicParams) (n₀ μ Θ : ℝ) : ℝ :=
  nataliniNitschDiffusivity (nnDiffScale h.Ks h.ψb μ (n₀ * h.a) (n₀ * h.b)) Θ

/-- Nonlinear saturation diffusivity `D(Θ)` induced by `p : BkPParams`. -/
noncomputable def BkPParams.diffusivity (p : BkPParams) (n₀ μ Θ : ℝ) : ℝ :=
  bkpDiffusivity (bkpDiffScale 1 p.c μ (n₀ * p.a) (n₀ * p.b) p.α) p.α p.γ Θ

/-- Nonlinear saturation diffusivity `D(Θ)` induced by unreduced `h : BkPHydraulicParams`. -/
noncomputable def BkPHydraulicParams.diffusivity (h : BkPHydraulicParams) (n₀ μ Θ : ℝ) : ℝ :=
  bkpDiffusivity (bkpDiffScale h.Ks h.ψb μ (n₀ * h.a) (n₀ * h.b) h.α) h.α h.γ Θ

theorem BCParams.diffusivity_def (p : BCParams) (n₀ μ Θ : ℝ) :
    p.diffusivity n₀ μ Θ =
      brooksCoreyDiffusivity (mualemDiffScale 1 p.c μ (n₀ * p.a) (n₀ * p.b) p.lam) p.lam Θ := rfl

theorem VGParams.diffusivity_def (p : VGParams) (n₀ μ Θ : ℝ) :
    p.diffusivity n₀ μ Θ =
      vanGenuchtenDiffusivity (mualemDiffScale 1 p.c μ (n₀ * p.a) (n₀ * p.b) p.lam) p.lam
        (vanGenuchtenM p.lam) Θ := rfl

theorem NNParams.diffusivity_def (p : NNParams) (n₀ μ Θ : ℝ) :
    p.diffusivity n₀ μ Θ =
      nataliniNitschDiffusivity (nnDiffScale 1 p.c μ (n₀ * p.a) (n₀ * p.b)) Θ := rfl

theorem BkPParams.diffusivity_def (p : BkPParams) (n₀ μ Θ : ℝ) :
    p.diffusivity n₀ μ Θ =
      bkpDiffusivity (bkpDiffScale 1 p.c μ (n₀ * p.a) (n₀ * p.b) p.α) p.α p.γ Θ := rfl

@[simp, grind =]
theorem BCHydraulicParams.diffusivity_eq_toBCParams (h : BCHydraulicParams) (n₀ μ Θ : ℝ) :
    h.diffusivity n₀ μ Θ = h.toBCParams.diffusivity n₀ μ Θ := by
  simp [BCHydraulicParams.diffusivity, BCParams.diffusivity, BCHydraulicParams.toBCParams,
    mualemDiffScale_def, diffusionScaling_def]

@[simp, grind =]
theorem VGHydraulicParams.diffusivity_eq_toVGParams (h : VGHydraulicParams) (n₀ μ Θ : ℝ) :
    h.diffusivity n₀ μ Θ = h.toVGParams.diffusivity n₀ μ Θ := by
  simp [VGHydraulicParams.diffusivity, VGParams.diffusivity, VGHydraulicParams.toVGParams,
    mualemDiffScale_def, diffusionScaling_def]

@[simp, grind =]
theorem NNHydraulicParams.diffusivity_eq_toNNParams (h : NNHydraulicParams) (n₀ μ Θ : ℝ) :
    h.diffusivity n₀ μ Θ = h.toNNParams.diffusivity n₀ μ Θ := by
  simp [NNHydraulicParams.diffusivity, NNParams.diffusivity, NNHydraulicParams.toNNParams,
    nnDiffScale_def, diffusionScaling_def]

@[simp, grind =]
theorem BkPHydraulicParams.diffusivity_eq_toBkPParams (h : BkPHydraulicParams) (n₀ μ Θ : ℝ) :
    h.diffusivity n₀ μ Θ = h.toBkPParams.diffusivity n₀ μ Θ := by
  simp [BkPHydraulicParams.diffusivity, BkPParams.diffusivity, BkPHydraulicParams.toBkPParams,
    bkpDiffScale_def, diffusionScaling_def]

/-- Multiplicative factorization `D(Θ) = c * brooksCoreyShape` for `BCParams.diffusivity`. -/
theorem BCParams.diffusivity_eq_c_mul_shape (p : BCParams) (n₀ μ Θ : ℝ) :
    p.diffusivity n₀ μ Θ = p.c * brooksCoreyShape μ (n₀ * p.a) (n₀ * p.b) p.lam Θ := by
  rw [BCParams.diffusivity_def, brooksCoreyDiffusivity_eq_mul_shape, one_mul]

/-- Multiplicative factorization `D(Θ) = c * vanGenuchtenShape` for `VGParams.diffusivity`. -/
theorem VGParams.diffusivity_eq_c_mul_shape (p : VGParams) (n₀ μ Θ : ℝ) :
    p.diffusivity n₀ μ Θ = p.c * vanGenuchtenShape μ (n₀ * p.a) (n₀ * p.b) p.lam Θ := by
  rw [VGParams.diffusivity_def, vanGenuchtenDiffusivity_eq_mul_shape, one_mul]

/-- Multiplicative factorization `D(Θ) = c * nataliniNitschShape` for `NNParams.diffusivity`. -/
theorem NNParams.diffusivity_eq_c_mul_shape (p : NNParams) (n₀ μ Θ : ℝ) :
    p.diffusivity n₀ μ Θ = p.c * nataliniNitschShape μ (n₀ * p.a) (n₀ * p.b) Θ := by
  rw [NNParams.diffusivity_def, nataliniNitschDiffusivity_eq_mul_shape, one_mul]

/-- Multiplicative factorization `D(Θ) = c * bkpShape` for `BkPParams.diffusivity`. -/
theorem BkPParams.diffusivity_eq_c_mul_shape (p : BkPParams) (n₀ μ Θ : ℝ) :
    p.diffusivity n₀ μ Θ = p.c * bkpShape μ (n₀ * p.a) (n₀ * p.b) p.α p.γ Θ := by
  rw [BkPParams.diffusivity_def, bkpDiffusivity_eq_mul_shape, one_mul]

/-- Discrete forward imbibition operator mapping `p : BCParams` to `k ↦ Q̂_k`. -/
noncomputable def bcForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) (p : BCParams) (k : ℕ) : ℝ :=
  simulatedImbibitionCurve (p.diffusivity n₀ μ) ρ L Nz dt (boundaryExchangeRate p.klog)
    (effectiveSaturation (n₀ * p.a) (n₀ * p.b) θext) Θ₀ k

/-- Discrete forward imbibition operator mapping `p : VGParams` to `k ↦ Q̂_k`. -/
noncomputable def vgForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) (p : VGParams) (k : ℕ) : ℝ :=
  simulatedImbibitionCurve (p.diffusivity n₀ μ) ρ L Nz dt (boundaryExchangeRate p.klog)
    (effectiveSaturation (n₀ * p.a) (n₀ * p.b) θext) Θ₀ k

/-- Discrete forward imbibition operator mapping `p : NNParams` to `k ↦ Q̂_k`. -/
noncomputable def nnForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) (p : NNParams) (k : ℕ) : ℝ :=
  simulatedImbibitionCurve (p.diffusivity n₀ μ) ρ L Nz dt (boundaryExchangeRate p.klog)
    (effectiveSaturation (n₀ * p.a) (n₀ * p.b) θext) Θ₀ k

/-- Discrete forward imbibition operator mapping `p : BkPParams` to `k ↦ Q̂_k`. -/
noncomputable def bkpForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) (p : BkPParams) (k : ℕ) : ℝ :=
  simulatedImbibitionCurve (p.diffusivity n₀ μ) ρ L Nz dt (boundaryExchangeRate p.klog)
    (effectiveSaturation (n₀ * p.a) (n₀ * p.b) θext) Θ₀ k

/-- Unreduced discrete forward imbibition operator on `BCHydraulicParams`. -/
noncomputable def bcHydraulicForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ)
    (h : BCHydraulicParams) (k : ℕ) : ℝ :=
  simulatedImbibitionCurve (h.diffusivity n₀ μ) ρ L Nz dt (boundaryExchangeRate h.klog)
    (effectiveSaturation (n₀ * h.a) (n₀ * h.b) θext) Θ₀ k

/-- Unreduced discrete forward imbibition operator on `VGHydraulicParams`. -/
noncomputable def vgHydraulicForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ)
    (h : VGHydraulicParams) (k : ℕ) : ℝ :=
  simulatedImbibitionCurve (h.diffusivity n₀ μ) ρ L Nz dt (boundaryExchangeRate h.klog)
    (effectiveSaturation (n₀ * h.a) (n₀ * h.b) θext) Θ₀ k

/-- Unreduced discrete forward imbibition operator on `NNHydraulicParams`. -/
noncomputable def nnHydraulicForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ)
    (h : NNHydraulicParams) (k : ℕ) : ℝ :=
  simulatedImbibitionCurve (h.diffusivity n₀ μ) ρ L Nz dt (boundaryExchangeRate h.klog)
    (effectiveSaturation (n₀ * h.a) (n₀ * h.b) θext) Θ₀ k

/-- Unreduced discrete forward imbibition operator on `BkPHydraulicParams`. -/
noncomputable def bkpHydraulicForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ)
    (h : BkPHydraulicParams) (k : ℕ) : ℝ :=
  simulatedImbibitionCurve (h.diffusivity n₀ μ) ρ L Nz dt (boundaryExchangeRate h.klog)
    (effectiveSaturation (n₀ * h.a) (n₀ * h.b) θext) Θ₀ k

@[simp, grind =]
theorem bcHydraulicForward_eq_bcForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ)
    (h : BCHydraulicParams) :
    bcHydraulicForward n₀ μ ρ L Nz dt θext Θ₀ h =
      bcForward n₀ μ ρ L Nz dt θext Θ₀ h.toBCParams :=
  funext (simulatedImbibitionCurve_congr_diffusivity
    (fun Θ ↦ h.diffusivity_eq_toBCParams n₀ μ Θ) ρ L Nz dt _ _ Θ₀)

@[simp, grind =]
theorem vgHydraulicForward_eq_vgForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ)
    (h : VGHydraulicParams) :
    vgHydraulicForward n₀ μ ρ L Nz dt θext Θ₀ h =
      vgForward n₀ μ ρ L Nz dt θext Θ₀ h.toVGParams :=
  funext (simulatedImbibitionCurve_congr_diffusivity
    (fun Θ ↦ h.diffusivity_eq_toVGParams n₀ μ Θ) ρ L Nz dt _ _ Θ₀)

@[simp, grind =]
theorem nnHydraulicForward_eq_nnForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ)
    (h : NNHydraulicParams) :
    nnHydraulicForward n₀ μ ρ L Nz dt θext Θ₀ h =
      nnForward n₀ μ ρ L Nz dt θext Θ₀ h.toNNParams :=
  funext (simulatedImbibitionCurve_congr_diffusivity
    (fun Θ ↦ h.diffusivity_eq_toNNParams n₀ μ Θ) ρ L Nz dt _ _ Θ₀)

@[simp, grind =]
theorem bkpHydraulicForward_eq_bkpForward (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ)
    (h : BkPHydraulicParams) :
    bkpHydraulicForward n₀ μ ρ L Nz dt θext Θ₀ h =
      bkpForward n₀ μ ρ L Nz dt θext Θ₀ h.toBkPParams :=
  funext (simulatedImbibitionCurve_congr_diffusivity
    (fun Θ ↦ h.diffusivity_eq_toBkPParams n₀ μ Θ) ρ L Nz dt _ _ Θ₀)

/-- Open porosity `n_0 = 0.285` of the common brick benchmark specimen. -/
def brickPorosity : ℝ := 0.285

/-- Specimen height `L = 5` cm of the cubic brick imbibition benchmark. -/
def brickLength : ℝ := 5

/-- External ambient water content `θ_ext = 0.06254` g/cm³ at the open top face. -/
def brickExtWaterContent : ℝ := 0.06254

/-- Dynamic viscosity of water `μ = 0.089` Poise (`8.9` millipoise at `25 °C`). -/
def waterViscosity : ℝ := 0.089

/-- Number of spatial grid subintervals `N_z = 200` in the benchmark finite-difference runs. -/
def benchmarkGridPoints : ℕ := 200

/-- Calibrated Brooks–Corey parameter vector at final refinement stage (`It = 2`):
`a = 0`, `b = 0.93`, `|c| = 1.1 × 10⁻⁴` (`c = -1.1 × 10⁻⁴` under negative `ψ_b`), `λ = 4.6`,
`klog = -4.7`. -/
def calibratedBCParams : BCParams := ⟨0, 0.93, -1.1e-4, 4.6, -4.7⟩

/-- Conversion from the van Genuchten reciprocal scale `α_vG = |c|⁻¹ > 0` (table footnote `†`,
tuning `c⁻¹`) to signed `c = -(α_vG)⁻¹ < 0`. -/
noncomputable def vgSignedCFromAlpha (αVG : ℝ) : ℝ := -αVG⁻¹

/-- Calibrated van Genuchten–Mualem parameter vector at final refinement stage (`It = 1`):
`a = 0.02`, `b = 0.98`, `|c| = 1.4 × 10⁻²` (`c = -1.4 × 10⁻²`, tuned via `c⁻¹` per table
footnote `†`), `λ = 0.03` (`n = 1.03`), `klog = -1.25`. -/
def calibratedVGParams : VGParams := ⟨0.02, 0.98, -1.4e-2, 0.03, -1.25⟩

/-- Conversion from the Natalini–Nitsch viscosity-scaled table entry `c_tab = |c| * μ` (table
footnote `‡`) to signed `c = -c_tab / μ`. -/
noncomputable def nnSignedCFromTable (cTab μ : ℝ) : ℝ := -cTab / μ

/-- Calibrated Natalini–Nitsch parameter vector at final refinement stage (`It = 1`):
`a = 0`, `b = 0.99`, `|c| * μ = 1.78 × 10⁻⁵` (table footnote `‡`), `klog = -6.0`. -/
noncomputable def calibratedNNParams : NNParams :=
  ⟨0, 0.99, nnSignedCFromTable 1.78e-5 waterViscosity, -6.0⟩

/-- Calibrated Bretti–Ceseri–Paoluzzi parameter vector at final refinement stage (`It = 2`):
`a = 0`, `b = 1.0`, `|c| = 1.7 × 10⁻⁵` (`c = -1.7 × 10⁻⁵`), `α = 0.7`, `γ = 1.75`,
`klog = -6.5`. -/
def calibratedBkPParams : BkPParams := ⟨0, 1.0, -1.7e-5, 0.7, 1.75, -6.5⟩

/-- Physical admissibility, boundary-exchange bounds, Robin denominator positivity, and strict
interior diffusivity positivity for all four calibrated benchmark parameter sets. -/
theorem calibratedParams_admissible_and_diffusivity_pos :
    (0 ≤ calibratedBCParams.a ∧ calibratedBCParams.a < calibratedBCParams.b ∧
      calibratedBCParams.b ≤ 1 ∧ calibratedBCParams.klog < 0 ∧
      boundaryExchangeRate calibratedBCParams.klog ∈ Set.Ioo 0 1 ∧
      0 < 3 + 2 * boundaryExchangeRate calibratedBCParams.klog *
        spatialStep brickLength benchmarkGridPoints ∧
      ∀ Θ ∈ Set.Ioo (0 : ℝ) 1,
        0 < calibratedBCParams.diffusivity brickPorosity waterViscosity Θ) ∧
    (0 ≤ calibratedVGParams.a ∧ calibratedVGParams.a < calibratedVGParams.b ∧
      calibratedVGParams.b ≤ 1 ∧ calibratedVGParams.klog < 0 ∧
      boundaryExchangeRate calibratedVGParams.klog ∈ Set.Ioo 0 1 ∧
      0 < 3 + 2 * boundaryExchangeRate calibratedVGParams.klog *
        spatialStep brickLength benchmarkGridPoints ∧
      ∀ Θ ∈ Set.Ioo (0 : ℝ) 1,
        0 < calibratedVGParams.diffusivity brickPorosity waterViscosity Θ) ∧
    (0 ≤ calibratedNNParams.a ∧ calibratedNNParams.a < calibratedNNParams.b ∧
      calibratedNNParams.b ≤ 1 ∧ calibratedNNParams.klog < 0 ∧
      boundaryExchangeRate calibratedNNParams.klog ∈ Set.Ioo 0 1 ∧
      0 < 3 + 2 * boundaryExchangeRate calibratedNNParams.klog *
        spatialStep brickLength benchmarkGridPoints ∧
      ∀ Θ ∈ Set.Ioo (0 : ℝ) 1,
        0 < calibratedNNParams.diffusivity brickPorosity waterViscosity Θ) ∧
    (0 ≤ calibratedBkPParams.a ∧ calibratedBkPParams.a < calibratedBkPParams.b ∧
      calibratedBkPParams.b ≤ 1 ∧ calibratedBkPParams.klog < 0 ∧
      boundaryExchangeRate calibratedBkPParams.klog ∈ Set.Ioo 0 1 ∧
      0 < 3 + 2 * boundaryExchangeRate calibratedBkPParams.klog *
        spatialStep brickLength benchmarkGridPoints ∧
      ∀ Θ ∈ Set.Ioo (0 : ℝ) 1,
        0 < calibratedBkPParams.diffusivity brickPorosity waterViscosity Θ) := by
  have hn₀ : 0 < brickPorosity := by rw [brickPorosity]; norm_num
  have hμ : 0 < waterViscosity := by rw [waterViscosity]; norm_num
  have hdz : 0 ≤ spatialStep brickLength benchmarkGridPoints :=
    spatialStep_nonneg (by rw [brickLength]; norm_num) benchmarkGridPoints
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hk : calibratedBCParams.klog < 0 := by norm_num [calibratedBCParams]
    exact ⟨by norm_num [calibratedBCParams], by norm_num [calibratedBCParams],
      by norm_num [calibratedBCParams], hk,
      ⟨boundaryExchangeRate_pos _, boundaryExchangeRate_lt_one hk⟩,
      robinDenom_pos (boundaryExchangeRate_pos _).le hdz, fun Θ hΘ ↦
        brooksCoreyDiffusivity_pos zero_lt_one (by norm_num [calibratedBCParams]) hμ
          (mul_lt_mul_of_pos_left (by norm_num [calibratedBCParams]) hn₀)
          (by norm_num [calibratedBCParams]) hΘ.1⟩
  · have hk : calibratedVGParams.klog < 0 := by norm_num [calibratedVGParams]
    exact ⟨by norm_num [calibratedVGParams], by norm_num [calibratedVGParams],
      by norm_num [calibratedVGParams], hk,
      ⟨boundaryExchangeRate_pos _, boundaryExchangeRate_lt_one hk⟩,
      robinDenom_pos (boundaryExchangeRate_pos _).le hdz, fun Θ hΘ ↦
        vanGenuchtenDiffusivity_pos zero_lt_one (by norm_num [calibratedVGParams]) hμ
          (mul_lt_mul_of_pos_left (by norm_num [calibratedVGParams]) hn₀)
          (by norm_num [calibratedVGParams]) hΘ⟩
  · have hk : calibratedNNParams.klog < 0 := by norm_num [calibratedNNParams]
    have hc : calibratedNNParams.c < 0 := by
      norm_num [calibratedNNParams, nnSignedCFromTable, waterViscosity]
    exact ⟨by norm_num [calibratedNNParams], by norm_num [calibratedNNParams],
      by norm_num [calibratedNNParams], hk,
      ⟨boundaryExchangeRate_pos _, boundaryExchangeRate_lt_one hk⟩,
      robinDenom_pos (boundaryExchangeRate_pos _).le hdz, fun Θ hΘ ↦
        nataliniNitschDiffusivity_pos zero_lt_one hc hμ
          (mul_lt_mul_of_pos_left (by norm_num [calibratedNNParams]) hn₀) hΘ⟩
  · have hk : calibratedBkPParams.klog < 0 := by norm_num [calibratedBkPParams]
    exact ⟨by norm_num [calibratedBkPParams], by norm_num [calibratedBkPParams],
      by norm_num [calibratedBkPParams], hk,
      ⟨boundaryExchangeRate_pos _, boundaryExchangeRate_lt_one hk⟩,
      robinDenom_pos (boundaryExchangeRate_pos _).le hdz, fun Θ hΘ ↦
        bkpDiffusivity_pos (γ := calibratedBkPParams.γ) zero_lt_one
          (by norm_num [calibratedBkPParams]) hμ
          (mul_lt_mul_of_pos_left (by norm_num [calibratedBkPParams]) hn₀)
          (by norm_num [calibratedBkPParams]) hΘ⟩

end ParameterVectors

/-! ### 3. Replicate Averaging, Normalized Least-Squares Functional, and Minimizers -/

section CostFunctionalAndCalibration

/-- Arithmetic mean `(∑ i : Fin m, readings i k) / m` across `m` experimental imbibition replicate
series at discrete measurement index `k`. -/
noncomputable def replicateAverage {m : ℕ} (readings : Fin m → ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i : Fin m, readings i k) / m

theorem replicateAverage_def {m : ℕ} (readings : Fin m → ℕ → ℝ) (k : ℕ) :
    replicateAverage readings k = (∑ i : Fin m, readings i k) / m := rfl

/-- Explicit three-replicate average `(Q₁ + Q₂ + Q₃) / 3` used to construct the brick reference
imbibition curve. -/
theorem replicateAverage_fin_three (readings : Fin 3 → ℕ → ℝ) (k : ℕ) :
    replicateAverage readings k = (readings 0 k + readings 1 k + readings 2 k) / 3 := by
  rw [replicateAverage_def, Fin.sum_univ_three]; norm_num

/-- Nonnegativity of `replicateAverage` when every replicate reading at step `k` is nonnegative. -/
theorem replicateAverage_nonneg {m : ℕ} {readings : Fin m → ℕ → ℝ} {k : ℕ}
    (h : ∀ i, 0 ≤ readings i k) : 0 ≤ replicateAverage readings k :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ h i) (Nat.cast_nonneg m)

/-- Strict positivity of `replicateAverage` for `0 < m` when every replicate reading at step `k` is
strictly positive. -/
theorem replicateAverage_pos {m : ℕ} (hm : 0 < m) {readings : Fin m → ℕ → ℝ} {k : ℕ}
    (h : ∀ i, 0 < readings i k) : 0 < replicateAverage readings k :=
  div_pos (Finset.sum_pos (fun i _ ↦ h i)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))) (Nat.cast_pos.mpr hm)

/-- Normalized relative least-squares cost functional
`(1 / (NT + 1)) * ∑ k ∈ range (NT + 1), ((Qhat k - Q k) / Q k) ^ 2` over discrete sampling indices
`k = 0, ..., NT`. -/
noncomputable def normalizedLeastSquares (NT : ℕ) (Qhat Q : ℕ → ℝ) : ℝ :=
  (1 / ((NT : ℝ) + 1)) * ∑ k ∈ Finset.range (NT + 1), ((Qhat k - Q k) / Q k) ^ 2

theorem normalizedLeastSquares_def (NT : ℕ) (Qhat Q : ℕ → ℝ) :
    normalizedLeastSquares NT Qhat Q =
      (1 / ((NT : ℝ) + 1)) * ∑ k ∈ Finset.range (NT + 1), ((Qhat k - Q k) / Q k) ^ 2 := rfl

@[simp, grind =]
theorem normalizedLeastSquares_self (NT : ℕ) (Q : ℕ → ℝ) :
    normalizedLeastSquares NT Q Q = 0 := by simp [normalizedLeastSquares]

/-- `normalizedLeastSquares` is globally nonnegative for all `NT`, `Qhat`, and `Q`. -/
theorem normalizedLeastSquares_nonneg (NT : ℕ) (Qhat Q : ℕ → ℝ) :
    0 ≤ normalizedLeastSquares NT Qhat Q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-loss characterization for `normalizedLeastSquares`: when all reference measurements
`Q k` (`k ≤ NT`) are nonzero, the normalized relative least-squares functional vanishes if and only
if `Qhat k = Q k` for every `k ≤ NT`. -/
theorem normalizedLeastSquares_eq_zero_iff {NT : ℕ} {Qhat Q : ℕ → ℝ}
    (hQ : ∀ k ≤ NT, Q k ≠ 0) :
    normalizedLeastSquares NT Qhat Q = 0 ↔ ∀ k ≤ NT, Qhat k = Q k := by
  have hpre : (1 / ((NT : ℝ) + 1)) ≠ 0 := one_div_ne_zero (by positivity)
  rw [normalizedLeastSquares_def, mul_eq_zero, or_iff_right hpre,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h k hk
    have hmem : k ∈ Finset.range (NT + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rcases div_eq_zero_iff.mp (sq_eq_zero_iff.mp (h k hmem)) with hsub | hzero
    · exact sub_eq_zero.mp hsub
    · exact False.elim (hQ k hk hzero)
  · intro h k hk
    simp [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Sharpness of the nonzero-observation guard `Q k ≠ 0` in `normalizedLeastSquares_eq_zero_iff`. -/
theorem exists_normalizedLeastSquares_eq_zero_of_zero_obs :
    ∃ Qhat Q : ℕ → ℝ, Qhat 0 ≠ Q 0 ∧ normalizedLeastSquares 0 Qhat Q = 0 :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, one_ne_zero, by simp [normalizedLeastSquares]⟩

/-- Multiplicative scale invariance of `normalizedLeastSquares`: rescaling both `Qhat` and `Q` by
any nonzero constant `α ≠ 0` (such as liquid density `ρ > 0`) leaves the relative least-squares
cost unchanged. -/
theorem normalizedLeastSquares_const_mul (NT : ℕ) (Qhat Q : ℕ → ℝ) {α : ℝ} (hα : α ≠ 0) :
    normalizedLeastSquares NT (fun k ↦ α * Qhat k) (fun k ↦ α * Q k) =
      normalizedLeastSquares NT Qhat Q := by
  rw [normalizedLeastSquares_def, normalizedLeastSquares_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_sub, mul_div_mul_left _ _ hα]

/-- Parameter calibration objective `L(p) = normalizedLeastSquares NT (F p) Q`. -/
noncomputable def parameterLoss {P : Type*} (F : P → ℕ → ℝ) (NT : ℕ) (Q : ℕ → ℝ) (p : P) : ℝ :=
  normalizedLeastSquares NT (F p) Q

theorem parameterLoss_def {P : Type*} (F : P → ℕ → ℝ) (NT : ℕ) (Q : ℕ → ℝ) (p : P) :
    parameterLoss F NT Q p = normalizedLeastSquares NT (F p) Q := rfl

/-- Nonnegativity of `parameterLoss` across any parameter type `P`. -/
theorem parameterLoss_nonneg {P : Type*} (F : P → ℕ → ℝ) (NT : ℕ) (Q : ℕ → ℝ) (p : P) :
    0 ≤ parameterLoss F NT Q p :=
  normalizedLeastSquares_nonneg NT (F p) Q

/-- A parameter `p_star` is a calibrated least-squares minimizer over `S : Set P` if `p_star ∈ S`
and `IsMinOn (parameterLoss F NT Q) S p_star`. -/
def IsCalibratedMinimizer {P : Type*} (F : P → ℕ → ℝ) (NT : ℕ) (Q : ℕ → ℝ)
    (S : Set P) (p_star : P) : Prop :=
  p_star ∈ S ∧ IsMinOn (parameterLoss F NT Q) S p_star

theorem isCalibratedMinimizer_def {P : Type*} (F : P → ℕ → ℝ) (NT : ℕ) (Q : ℕ → ℝ)
    (S : Set P) (p_star : P) :
    IsCalibratedMinimizer F NT Q S p_star =
      (p_star ∈ S ∧ IsMinOn (parameterLoss F NT Q) S p_star) := rfl

@[simp, grind =]
theorem isCalibratedMinimizer_iff {P : Type*} {F : P → ℕ → ℝ} {NT : ℕ} {Q : ℕ → ℝ}
    {S : Set P} {p_star : P} :
    IsCalibratedMinimizer F NT Q S p_star ↔
      p_star ∈ S ∧ ∀ p ∈ S, parameterLoss F NT Q p_star ≤ parameterLoss F NT Q p :=
  and_congr_right' isMinOn_iff

/-- Existence of a global calibrated minimizer on any nonempty finite parameter grid `G : Finset P`.
-/
theorem exists_isCalibratedMinimizer_finset {P : Type*} (F : P → ℕ → ℝ) (NT : ℕ) (Q : ℕ → ℝ)
    {G : Finset P} (hG : G.Nonempty) :
    ∃ p_star, IsCalibratedMinimizer F NT Q (G : Set P) p_star := by
  obtain ⟨p_star, hp_mem, hp_min⟩ := G.exists_min_image (parameterLoss F NT Q) hG
  exact ⟨p_star, Finset.mem_coe.mpr hp_mem, fun p hp ↦ hp_min p (Finset.mem_coe.mp hp)⟩

private lemma continuousOn_sum_range {P : Type*} [TopologicalSpace P] {K : Set P}
    (g : ℕ → P → ℝ) :
    ∀ n : ℕ, (∀ k < n, ContinuousOn (g k) K) →
      ContinuousOn (fun p ↦ ∑ k ∈ Finset.range n, g k p) K
  | 0, _ => by simpa using continuousOn_const
  | n + 1, hg => by
    have hprev := continuousOn_sum_range g n (fun k hk ↦ hg k (Nat.lt_succ_of_lt hk))
    have hadd : ContinuousOn (fun p ↦ (∑ k ∈ Finset.range n, g k p) + g n p) K :=
      hprev.add (hg n (Nat.lt_succ_self n))
    exact hadd.congr fun p _ ↦ Finset.sum_range_succ (fun k ↦ g k p) n

/-- Continuity of `parameterLoss F NT Q` on `K : Set P` whenever each `p ↦ F p k` (`k ≤ NT`) is
continuous on `K`. -/
theorem continuousOn_parameterLoss {P : Type*} [TopologicalSpace P] {F : P → ℕ → ℝ}
    {NT : ℕ} {Q : ℕ → ℝ} {K : Set P} (hcont : ∀ k ≤ NT, ContinuousOn (fun p ↦ F p k) K) :
    ContinuousOn (parameterLoss F NT Q) K :=
  continuousOn_const.mul (continuousOn_sum_range (fun k p ↦ ((F p k - Q k) / Q k) ^ 2) (NT + 1)
    fun k hk ↦ (((hcont k (Nat.lt_succ_iff.mp hk)).sub continuousOn_const).div_const (Q k)).pow 2)

/-- Extreme-value existence of a global calibrated minimizer on any nonempty compact admissible
parameter domain `K : Set P` when `p ↦ F p k` is continuous on `K` for all `k ≤ NT`. -/
theorem exists_isCalibratedMinimizer_compact {P : Type*} [TopologicalSpace P] {F : P → ℕ → ℝ}
    {NT : ℕ} {Q : ℕ → ℝ} {K : Set P} (hK : IsCompact K) (hne : K.Nonempty)
    (hcont : ∀ k ≤ NT, ContinuousOn (fun p ↦ F p k) K) :
    ∃ p_star, IsCalibratedMinimizer F NT Q K p_star := by
  obtain ⟨p_star, hp_mem, hp_min⟩ := hK.exists_isMinOn hne (continuousOn_parameterLoss hcont)
  exact ⟨p_star, hp_mem, hp_min⟩

end CostFunctionalAndCalibration

/-! ### 4. Cartesian Product Grids, Exponential Scaling, and Adaptive Refinement -/

section GridSearchAndRefinement

/-- Cartesian product parameter grid `∏ i : Fin d, axes i` over `d` coordinate discretizations. -/
def cartesianParamGrid {d : ℕ} (axes : ∀ _ : Fin d, Finset ℝ) : Finset (Fin d → ℝ) :=
  Fintype.piFinset axes

theorem cartesianParamGrid_def {d : ℕ} (axes : ∀ _ : Fin d, Finset ℝ) :
    cartesianParamGrid axes = Fintype.piFinset axes := rfl

@[simp, grind =]
theorem mem_cartesianParamGrid {d : ℕ} {axes : ∀ _ : Fin d, Finset ℝ} {p : Fin d → ℝ} :
    p ∈ cartesianParamGrid axes ↔ ∀ i, p i ∈ axes i :=
  Fintype.mem_piFinset

/-- Exact multiplicative cardinality formula for a `d`-parameter Cartesian search grid. -/
@[simp, grind =]
theorem card_cartesianParamGrid {d : ℕ} (axes : ∀ _ : Fin d, Finset ℝ) :
    (cartesianParamGrid axes).card = ∏ i : Fin d, (axes i).card :=
  Fintype.card_piFinset axes

/-- Exponential curse of dimensionality: when each of the `d` parameter intervals has uniform
resolution `M`, the Cartesian grid requires `M ^ d` forward evaluations. -/
theorem card_cartesianParamGrid_uniform {d M : ℕ} {axes : ∀ _ : Fin d, Finset ℝ}
    (hunif : ∀ i, (axes i).card = M) : (cartesianParamGrid axes).card = M ^ d := by
  simp [card_cartesianParamGrid, hunif]

/-- Adding one extra calibration parameter discretized at `lastAxis.card` points multiplies the
total number of required forward simulations by `lastAxis.card`. -/
theorem card_cartesianParamGrid_snoc {d : ℕ} (axes : ∀ _ : Fin d, Finset ℝ) (lastAxis : Finset ℝ) :
    (cartesianParamGrid (Fin.snoc (α := fun _ : Fin (d + 1) ↦ Finset ℝ) axes lastAxis)).card =
      (cartesianParamGrid axes).card * lastAxis.card := by
  rw [card_cartesianParamGrid, card_cartesianParamGrid, Fin.prod_univ_castSucc]; simp

/-- A Cartesian parameter grid is nonempty whenever every coordinate axis `axes i` is nonempty. -/
theorem cartesianParamGrid_nonempty {d : ℕ} {axes : ∀ _ : Fin d, Finset ℝ}
    (hne : ∀ i, (axes i).Nonempty) : (cartesianParamGrid axes).Nonempty :=
  ⟨fun i ↦ (hne i).choose, mem_cartesianParamGrid.mpr fun i ↦ (hne i).choose_spec⟩

/-- Single-step progressive adaptive grid refinement: if `p_next` minimizes `parameterLoss` on a
refined localized grid `G_next` and `p_prev ∈ G_next`, the calibrated loss does not increase. -/
theorem parameterLoss_le_of_adaptive_refinement {P : Type*} (F : P → ℕ → ℝ) (NT : ℕ) (Q : ℕ → ℝ)
    {G_next : Finset P} {p_prev p_next : P}
    (hnext : IsCalibratedMinimizer F NT Q (G_next : Set P) p_next) (hretain : p_prev ∈ G_next) :
    parameterLoss F NT Q p_next ≤ parameterLoss F NT Q p_prev :=
  (isCalibratedMinimizer_iff.mp hnext).2 p_prev (Finset.mem_coe.mpr hretain)

/-- Multi-stage adaptive grid refinement monotonicity: along any sequence of finite grids `G r` and
stage minimizers `p r` with `p r ∈ G (r + 1)`, `r ↦ parameterLoss F NT Q (p r)` is antitone. -/
theorem parameterLoss_antitone_of_adaptive_chain {P : Type*} (F : P → ℕ → ℝ) (NT : ℕ) (Q : ℕ → ℝ)
    {G : ℕ → Finset P} {p : ℕ → P}
    (hmin : ∀ r, IsCalibratedMinimizer F NT Q (G r : Set P) (p r))
    (hretain : ∀ r, p r ∈ G (r + 1)) :
    Antitone (fun r ↦ parameterLoss F NT Q (p r)) :=
  antitone_nat_of_succ_le fun r ↦
    parameterLoss_le_of_adaptive_refinement F NT Q (hmin (r + 1)) (hretain r)

/-- Exact Cartesian axis-count factorizations realizing the benchmark grid sizes (`263538`,
`503118`, `732050` for 5D BC; `159720`, `331056` for 5D vG; `114400`, `15840` for 4D NN; `972972`,
`77490` for 6D BkP). -/
theorem optimisationTable_grid_count_factorizations :
    18 * 11 * 11 * 11 * 11 = 263538 ∧ 11 * 11 * 21 * 18 * 11 = 503118 ∧
    11 * 10 * 11 * 55 * 11 = 732050 ∧ 11 * 11 * 15 * 8 * 11 = 159720 ∧
    11 * 9 * 16 * 19 * 11 = 331056 ∧ 16 * 11 * 50 * 13 = 114400 ∧
    16 * 11 * 10 * 9 = 15840 ∧ 11 * 6 * 26 * 9 * 7 * 9 = 972972 ∧
    21 * 6 * 41 * 5 * 1 * 3 = 77490 := by norm_num

/-- Concrete `cartesianParamGrid` witnesses for the 4D Natalini–Nitsch final grid (`It = 1`,
`16 * 11 * 10 * 9 = 15840` configurations) and 5D van Genuchten final grid (`It = 1`,
`11 * 9 * 16 * 19 * 11 = 331056` configurations). -/
theorem exists_optimisationTable_cartesianParamGrids :
    (∃ axesNN : Fin 4 → Finset ℝ, (cartesianParamGrid axesNN).card = 15840) ∧
    ∃ axesVG : Fin 5 → Finset ℝ, (cartesianParamGrid axesVG).card = 331056 := by
  have hcast : ∀ n : ℕ, ((Finset.range n).image (Nat.cast : ℕ → ℝ)).card = n := fun n ↦ by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  refine ⟨⟨![(Finset.range 16).image Nat.cast, (Finset.range 11).image Nat.cast,
      (Finset.range 10).image Nat.cast, (Finset.range 9).image Nat.cast], ?_⟩,
    ⟨![(Finset.range 11).image Nat.cast, (Finset.range 9).image Nat.cast,
      (Finset.range 16).image Nat.cast, (Finset.range 19).image Nat.cast,
      (Finset.range 11).image Nat.cast], ?_⟩⟩
  · rw [card_cartesianParamGrid, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcast]; norm_num
  · rw [card_cartesianParamGrid, Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcast]; norm_num

end GridSearchAndRefinement

/-! ### 5. Headline Structural Identifiability Theorems and Observability of `c = K_s ψ_b` -/

section StructuralIdentifiability

/-- Structural identifiability of a forward observation operator `Φ : ΘParam → Obs` on an
admissible parameter set `Ω : Set ΘParam` (`Set.InjOn Φ Ω`). -/
def IsStructurallyIdentifiableOn {ΘParam Obs : Type*} (Φ : ΘParam → Obs) (Ω : Set ΘParam) : Prop :=
  Set.InjOn Φ Ω

theorem isStructurallyIdentifiableOn_def {ΘParam Obs : Type*} (Φ : ΘParam → Obs)
    (Ω : Set ΘParam) : IsStructurallyIdentifiableOn Φ Ω = Set.InjOn Φ Ω := rfl

@[simp, grind =]
theorem isStructurallyIdentifiableOn_iff {ΘParam Obs : Type*} {Φ : ΘParam → Obs}
    {Ω : Set ΘParam} :
    IsStructurallyIdentifiableOn Φ Ω ↔ ∀ θ₁ ∈ Ω, ∀ θ₂ ∈ Ω, Φ θ₁ = Φ θ₂ → θ₁ = θ₂ := Iff.rfl

/-- A forward operator `Φ : ΘParam → Obs` factors on `Ω` through `π : ΘParam → Invariant` if
`Φ θ = Φ_red (π θ)` for all `θ ∈ Ω`. -/
def FactorsThroughOn {ΘParam Invariant Obs : Type*} (Φ : ΘParam → Obs) (π : ΘParam → Invariant)
    (Ω : Set ΘParam) : Prop :=
  ∃ Φ_red : Invariant → Obs, ∀ θ ∈ Ω, Φ θ = Φ_red (π θ)

theorem factorsThroughOn_def {ΘParam Invariant Obs : Type*} (Φ : ΘParam → Obs)
    (π : ΘParam → Invariant) (Ω : Set ΘParam) :
    FactorsThroughOn Φ π Ω = ∃ Φ_red : Invariant → Obs, ∀ θ ∈ Ω, Φ θ = Φ_red (π θ) := rfl

/-- Observational indistinguishability along fibers of `π` when `Φ` factors through `π` on `Ω`. -/
theorem FactorsThroughOn.obs_eq_of_proj_eq {ΘParam Invariant Obs : Type*} {Φ : ΘParam → Obs}
    {π : ΘParam → Invariant} {Ω : Set ΘParam} (hfac : FactorsThroughOn Φ π Ω)
    {θ₁ θ₂ : ΘParam} (h₁ : θ₁ ∈ Ω) (h₂ : θ₂ ∈ Ω) (hπ : π θ₁ = π θ₂) : Φ θ₁ = Φ θ₂ := by
  obtain ⟨Φ_red, hred⟩ := hfac; rw [hred θ₁ h₁, hred θ₂ h₂, hπ]

/-- General structural non-identifiability theorem: if `Φ` factors on `Ω` through `π` and `π` is
not injective on `Ω` (`θ₁ ≠ θ₂` with `π θ₁ = π θ₂`), then `Φ` is structurally non-identifiable on
`Ω`, `Φ θ₁ = Φ θ₂`, and for any readout `eval` both parameters have identical `parameterLoss` and
equivalent `IsCalibratedMinimizer` status for every dataset `Q` and horizon `NT`. -/
theorem not_isStructurallyIdentifiableOn_of_factorsThroughOn
    {ΘParam Invariant Obs : Type*} {Φ : ΘParam → Obs} {π : ΘParam → Invariant} {Ω : Set ΘParam}
    (hfac : FactorsThroughOn Φ π Ω) {θ₁ θ₂ : ΘParam}
    (h₁ : θ₁ ∈ Ω) (h₂ : θ₂ ∈ Ω) (hne : θ₁ ≠ θ₂) (hπ : π θ₁ = π θ₂) :
    ¬ IsStructurallyIdentifiableOn Φ Ω ∧ Φ θ₁ = Φ θ₂ ∧
    ∀ (eval : Obs → ℕ → ℝ) (NT : ℕ) (Q : ℕ → ℝ),
      parameterLoss (fun θ ↦ eval (Φ θ)) NT Q θ₁ =
        parameterLoss (fun θ ↦ eval (Φ θ)) NT Q θ₂ ∧
      (IsCalibratedMinimizer (fun θ ↦ eval (Φ θ)) NT Q Ω θ₁ ↔
        IsCalibratedMinimizer (fun θ ↦ eval (Φ θ)) NT Q Ω θ₂) := by
  have hobs : Φ θ₁ = Φ θ₂ := hfac.obs_eq_of_proj_eq h₁ h₂ hπ
  refine ⟨fun hinj ↦ hne (hinj h₁ h₂ hobs), hobs, fun eval NT Q ↦ ?_⟩
  have hloss : parameterLoss (fun θ ↦ eval (Φ θ)) NT Q θ₁ =
      parameterLoss (fun θ ↦ eval (Φ θ)) NT Q θ₂ := by
    rw [parameterLoss_def, parameterLoss_def, hobs]
  refine ⟨hloss, ?_⟩
  simp only [isCalibratedMinimizer_iff, hloss]
  exact ⟨fun ⟨_, hmin⟩ ↦ ⟨h₂, hmin⟩, fun ⟨_, hmin⟩ ↦ ⟨h₁, hmin⟩⟩

/-- Admissible physical parameter domain for unreduced Brooks–Corey hydraulic parameters. -/
def bcAdmissibleSet : Set BCHydraulicParams :=
  {h | 0 ≤ h.a ∧ h.a < h.b ∧ h.b ≤ 1 ∧ 0 < h.Ks ∧ h.ψb < 0 ∧ 0 < h.lam}

/-- Admissible physical parameter domain for unreduced van Genuchten–Mualem hydraulic parameters. -/
def vgAdmissibleSet : Set VGHydraulicParams :=
  {h | 0 ≤ h.a ∧ h.a < h.b ∧ h.b ≤ 1 ∧ 0 < h.Ks ∧ h.ψb < 0 ∧ 0 < h.lam}

/-- Admissible physical parameter domain for unreduced Natalini–Nitsch hydraulic parameters. -/
def nnAdmissibleSet : Set NNHydraulicParams :=
  {h | 0 ≤ h.a ∧ h.a < h.b ∧ h.b ≤ 1 ∧ 0 < h.Ks ∧ h.ψb < 0}

/-- Admissible physical parameter domain for unreduced BkP hydraulic parameters. -/
def bkpAdmissibleSet : Set BkPHydraulicParams :=
  {h | 0 ≤ h.a ∧ h.a < h.b ∧ h.b ≤ 1 ∧ 0 < h.Ks ∧ h.ψb < 0 ∧ 0 ≤ h.α ∧ 0 < h.γ}

/-- Positive rescaling `s > 0` preserves `bcAdmissibleSet`, and `s ≠ 1` yields a distinct vector. -/
theorem BCHydraulicParams.rescale_mem_admissible_and_ne {h : BCHydraulicParams}
    (hh : h ∈ bcAdmissibleSet) {s : ℝ} (hs : 0 < s) :
    h.rescale s ∈ bcAdmissibleSet ∧ (s ≠ 1 → h.rescale s ≠ h) := by
  rcases hh with ⟨ha, hab, hb, hKs, hψb, hlam⟩
  exact ⟨⟨ha, hab, hb, mul_pos hs hKs, mul_neg_of_pos_of_neg (inv_pos.mpr hs) hψb, hlam⟩,
    fun hs1 heq ↦ hs1
      (mul_right_cancel₀ hKs.ne' ((congrArg BCHydraulicParams.Ks heq).trans (one_mul _).symm))⟩

/-- Positive rescaling `s > 0` preserves `vgAdmissibleSet`, and `s ≠ 1` yields a distinct vector. -/
theorem VGHydraulicParams.rescale_mem_admissible_and_ne {h : VGHydraulicParams}
    (hh : h ∈ vgAdmissibleSet) {s : ℝ} (hs : 0 < s) :
    h.rescale s ∈ vgAdmissibleSet ∧ (s ≠ 1 → h.rescale s ≠ h) := by
  rcases hh with ⟨ha, hab, hb, hKs, hψb, hlam⟩
  exact ⟨⟨ha, hab, hb, mul_pos hs hKs, mul_neg_of_pos_of_neg (inv_pos.mpr hs) hψb, hlam⟩,
    fun hs1 heq ↦ hs1
      (mul_right_cancel₀ hKs.ne' ((congrArg VGHydraulicParams.Ks heq).trans (one_mul _).symm))⟩

/-- Positive rescaling `s > 0` preserves `nnAdmissibleSet`, and `s ≠ 1` yields a distinct vector. -/
theorem NNHydraulicParams.rescale_mem_admissible_and_ne {h : NNHydraulicParams}
    (hh : h ∈ nnAdmissibleSet) {s : ℝ} (hs : 0 < s) :
    h.rescale s ∈ nnAdmissibleSet ∧ (s ≠ 1 → h.rescale s ≠ h) := by
  rcases hh with ⟨ha, hab, hb, hKs, hψb⟩
  exact ⟨⟨ha, hab, hb, mul_pos hs hKs, mul_neg_of_pos_of_neg (inv_pos.mpr hs) hψb⟩,
    fun hs1 heq ↦ hs1
      (mul_right_cancel₀ hKs.ne' ((congrArg NNHydraulicParams.Ks heq).trans (one_mul _).symm))⟩

/-- Positive rescaling `s > 0` preserves `bkpAdmissibleSet`, and `s ≠ 1` yields a distinct vector.
-/
theorem BkPHydraulicParams.rescale_mem_admissible_and_ne {h : BkPHydraulicParams}
    (hh : h ∈ bkpAdmissibleSet) {s : ℝ} (hs : 0 < s) :
    h.rescale s ∈ bkpAdmissibleSet ∧ (s ≠ 1 → h.rescale s ≠ h) := by
  rcases hh with ⟨ha, hab, hb, hKs, hψb, hα, hγ⟩
  exact ⟨⟨ha, hab, hb, mul_pos hs hKs, mul_neg_of_pos_of_neg (inv_pos.mpr hs) hψb, hα, hγ⟩,
    fun hs1 heq ↦ hs1
      (mul_right_cancel₀ hKs.ne' ((congrArg BkPHydraulicParams.Ks heq).trans (one_mul _).symm))⟩

/-- Complete continuous-and-discrete observational indistinguishability of two parameter vectors
`h'` and `h` under diffusivity map `D` and forward operator `F`: identical diffusivity `D(Θ)`,
identical continuous `IsImbibitionIBVPSol` solution set (hence identical `cumulativeWaterUptake` on
every solution), identical discrete `imbibitionGridSol`, identical forward imbibition curve `F`,
and identical `parameterLoss` for every dataset `Q` and horizon `NT`. -/
def ImbibitionInvariantPair {P : Type*} (D : P → ℝ → ℝ) (F : P → ℕ → ℝ)
    (ρ L T : ℝ) (Nz : ℕ) (dt Kw Θext Θ₀ : ℝ) (h' h : P) : Prop :=
  (∀ Θ, D h' Θ = D h Θ) ∧
  (∀ Θsol : ℝ → ℝ → ℝ,
    (IsImbibitionIBVPSol (D h') L T Θ₀ Kw Θext Θsol ↔
      IsImbibitionIBVPSol (D h) L T Θ₀ Kw Θext Θsol) ∧
    ∀ t, cumulativeWaterUptake ρ L Θsol t = cumulativeWaterUptake ρ L Θsol t) ∧
  (∀ k j,
    imbibitionGridSol (D h') Nz dt (spatialStep L Nz) Kw Θext Θ₀ k j =
      imbibitionGridSol (D h) Nz dt (spatialStep L Nz) Kw Θext Θ₀ k j) ∧
  F h' = F h ∧
  ∀ (NT : ℕ) (Q : ℕ → ℝ), parameterLoss F NT Q h' = parameterLoss F NT Q h

theorem imbibitionInvariantPair_def {P : Type*} (D : P → ℝ → ℝ) (F : P → ℕ → ℝ)
    (ρ L T : ℝ) (Nz : ℕ) (dt Kw Θext Θ₀ : ℝ) (h' h : P) :
    ImbibitionInvariantPair D F ρ L T Nz dt Kw Θext Θ₀ h' h =
      ((∀ Θ, D h' Θ = D h Θ) ∧
      (∀ Θsol : ℝ → ℝ → ℝ,
        (IsImbibitionIBVPSol (D h') L T Θ₀ Kw Θext Θsol ↔
          IsImbibitionIBVPSol (D h) L T Θ₀ Kw Θext Θsol) ∧
        ∀ t, cumulativeWaterUptake ρ L Θsol t = cumulativeWaterUptake ρ L Θsol t) ∧
      (∀ k j,
        imbibitionGridSol (D h') Nz dt (spatialStep L Nz) Kw Θext Θ₀ k j =
          imbibitionGridSol (D h) Nz dt (spatialStep L Nz) Kw Θext Θ₀ k j) ∧
      F h' = F h ∧
      ∀ (NT : ℕ) (Q : ℕ → ℝ), parameterLoss F NT Q h' = parameterLoss F NT Q h) := rfl

private lemma imbibitionInvariantPair_of_diffusivity_eq {P : Type*}
    {D : P → ℝ → ℝ} {F : P → ℕ → ℝ} {h' h : P}
    (hD : ∀ Θ, D h' Θ = D h Θ) (hfwd : F h' = F h)
    (ρ L T : ℝ) (Nz : ℕ) (dt Kw Θext Θ₀ : ℝ) :
    ImbibitionInvariantPair D F ρ L T Nz dt Kw Θext Θ₀ h' h :=
  ⟨hD, fun _ ↦ ⟨isImbibitionIBVPSol_congr hD, fun _ ↦ rfl⟩,
    fun k j ↦ imbibitionGridSol_congr_diffusivity hD Nz dt (spatialStep L Nz) Kw Θext Θ₀ k j,
    hfwd, fun NT Q ↦ by rw [parameterLoss_def, parameterLoss_def, hfwd]⟩

/-- Multiplicative hyperbola invariance for Brooks–Corey across diffusivity, continuous IBVP and
cumulative uptake, discrete grid solution, forward imbibition curve, and calibration loss. -/
theorem bc_hyperbola_invariance (h : BCHydraulicParams) {s : ℝ} (hs : 0 < s)
    (n₀ μ ρ L T : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) :
    ImbibitionInvariantPair (fun p : BCHydraulicParams ↦ p.diffusivity n₀ μ)
      (bcHydraulicForward n₀ μ ρ L Nz dt θext Θ₀) ρ L T Nz dt (boundaryExchangeRate h.klog)
      (effectiveSaturation (n₀ * h.a) (n₀ * h.b) θext) Θ₀ (h.rescale s) h := by
  refine imbibitionInvariantPair_of_diffusivity_eq (fun Θ ↦ ?_) ?_ ρ L T Nz dt _ _ Θ₀
  · rw [BCHydraulicParams.diffusivity_eq_toBCParams, BCHydraulicParams.diffusivity_eq_toBCParams,
      BCHydraulicParams.toBCParams_rescale hs.ne']
  · rw [bcHydraulicForward_eq_bcForward, bcHydraulicForward_eq_bcForward,
      BCHydraulicParams.toBCParams_rescale hs.ne']

/-- Multiplicative hyperbola invariance for van Genuchten–Mualem across diffusivity, continuous
IBVP and cumulative uptake, discrete grid solution, forward imbibition curve, and loss. -/
theorem vg_hyperbola_invariance (h : VGHydraulicParams) {s : ℝ} (hs : 0 < s)
    (n₀ μ ρ L T : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) :
    ImbibitionInvariantPair (fun p : VGHydraulicParams ↦ p.diffusivity n₀ μ)
      (vgHydraulicForward n₀ μ ρ L Nz dt θext Θ₀) ρ L T Nz dt (boundaryExchangeRate h.klog)
      (effectiveSaturation (n₀ * h.a) (n₀ * h.b) θext) Θ₀ (h.rescale s) h := by
  refine imbibitionInvariantPair_of_diffusivity_eq (fun Θ ↦ ?_) ?_ ρ L T Nz dt _ _ Θ₀
  · rw [VGHydraulicParams.diffusivity_eq_toVGParams, VGHydraulicParams.diffusivity_eq_toVGParams,
      VGHydraulicParams.toVGParams_rescale hs.ne']
  · rw [vgHydraulicForward_eq_vgForward, vgHydraulicForward_eq_vgForward,
      VGHydraulicParams.toVGParams_rescale hs.ne']

/-- Multiplicative hyperbola invariance for Natalini–Nitsch across diffusivity, continuous IBVP and
cumulative uptake, discrete grid solution, forward imbibition curve, and calibration loss. -/
theorem nn_hyperbola_invariance (h : NNHydraulicParams) {s : ℝ} (hs : 0 < s)
    (n₀ μ ρ L T : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) :
    ImbibitionInvariantPair (fun p : NNHydraulicParams ↦ p.diffusivity n₀ μ)
      (nnHydraulicForward n₀ μ ρ L Nz dt θext Θ₀) ρ L T Nz dt (boundaryExchangeRate h.klog)
      (effectiveSaturation (n₀ * h.a) (n₀ * h.b) θext) Θ₀ (h.rescale s) h := by
  refine imbibitionInvariantPair_of_diffusivity_eq (fun Θ ↦ ?_) ?_ ρ L T Nz dt _ _ Θ₀
  · rw [NNHydraulicParams.diffusivity_eq_toNNParams, NNHydraulicParams.diffusivity_eq_toNNParams,
      NNHydraulicParams.toNNParams_rescale hs.ne']
  · rw [nnHydraulicForward_eq_nnForward, nnHydraulicForward_eq_nnForward,
      NNHydraulicParams.toNNParams_rescale hs.ne']

/-- Multiplicative hyperbola invariance for BkP across diffusivity, continuous IBVP and cumulative
uptake, discrete grid solution, forward imbibition curve, and calibration loss. -/
theorem bkp_hyperbola_invariance (h : BkPHydraulicParams) {s : ℝ} (hs : 0 < s)
    (n₀ μ ρ L T : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) :
    ImbibitionInvariantPair (fun p : BkPHydraulicParams ↦ p.diffusivity n₀ μ)
      (bkpHydraulicForward n₀ μ ρ L Nz dt θext Θ₀) ρ L T Nz dt (boundaryExchangeRate h.klog)
      (effectiveSaturation (n₀ * h.a) (n₀ * h.b) θext) Θ₀ (h.rescale s) h := by
  refine imbibitionInvariantPair_of_diffusivity_eq (fun Θ ↦ ?_) ?_ ρ L T Nz dt _ _ Θ₀
  · rw [BkPHydraulicParams.diffusivity_eq_toBkPParams,
      BkPHydraulicParams.diffusivity_eq_toBkPParams,
      BkPHydraulicParams.toBkPParams_rescale hs.ne']
  · rw [bkpHydraulicForward_eq_bkpForward, bkpHydraulicForward_eq_bkpForward,
      BkPHydraulicParams.toBkPParams_rescale hs.ne']

/-- Structural non-identifiability of `(Ks, ψb)` on `bcAdmissibleSet` for Brooks–Corey. -/
theorem not_isStructurallyIdentifiableOn_bc (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) :
    bcAdmissibleSet.Nonempty ∧
    FactorsThroughOn (bcHydraulicForward n₀ μ ρ L Nz dt θext Θ₀)
      BCHydraulicParams.toBCParams bcAdmissibleSet ∧
    ¬ IsStructurallyIdentifiableOn (bcHydraulicForward n₀ μ ρ L Nz dt θext Θ₀) bcAdmissibleSet := by
  have h₀ : calibratedBCParams.gaugeSection ∈ bcAdmissibleSet := by
    norm_num [bcAdmissibleSet, Set.mem_ofPred_eq, BCParams.gaugeSection, calibratedBCParams]
  have hfac : FactorsThroughOn (bcHydraulicForward n₀ μ ρ L Nz dt θext Θ₀)
      BCHydraulicParams.toBCParams bcAdmissibleSet :=
    ⟨bcForward n₀ μ ρ L Nz dt θext Θ₀, fun h _ ↦ bcHydraulicForward_eq_bcForward _ _ _ _ _ _ _ _ h⟩
  obtain ⟨h₂_mem, hne⟩ := BCHydraulicParams.rescale_mem_admissible_and_ne h₀ (s := 2) zero_lt_two
  have hproj := BCHydraulicParams.toBCParams_rescale two_ne_zero calibratedBCParams.gaugeSection
  exact ⟨⟨_, h₀⟩, hfac, (not_isStructurallyIdentifiableOn_of_factorsThroughOn hfac h₂_mem h₀
    (hne (by norm_num)) hproj).1⟩

/-- Structural non-identifiability of `(Ks, ψb)` on `vgAdmissibleSet` for van Genuchten–Mualem. -/
theorem not_isStructurallyIdentifiableOn_vg (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) :
    vgAdmissibleSet.Nonempty ∧
    FactorsThroughOn (vgHydraulicForward n₀ μ ρ L Nz dt θext Θ₀)
      VGHydraulicParams.toVGParams vgAdmissibleSet ∧
    ¬ IsStructurallyIdentifiableOn (vgHydraulicForward n₀ μ ρ L Nz dt θext Θ₀) vgAdmissibleSet := by
  have h₀ : calibratedVGParams.gaugeSection ∈ vgAdmissibleSet := by
    norm_num [vgAdmissibleSet, Set.mem_ofPred_eq, VGParams.gaugeSection, calibratedVGParams]
  have hfac : FactorsThroughOn (vgHydraulicForward n₀ μ ρ L Nz dt θext Θ₀)
      VGHydraulicParams.toVGParams vgAdmissibleSet :=
    ⟨vgForward n₀ μ ρ L Nz dt θext Θ₀, fun h _ ↦ vgHydraulicForward_eq_vgForward _ _ _ _ _ _ _ _ h⟩
  obtain ⟨h₂_mem, hne⟩ := VGHydraulicParams.rescale_mem_admissible_and_ne h₀ (s := 2) zero_lt_two
  have hproj := VGHydraulicParams.toVGParams_rescale two_ne_zero calibratedVGParams.gaugeSection
  exact ⟨⟨_, h₀⟩, hfac, (not_isStructurallyIdentifiableOn_of_factorsThroughOn hfac h₂_mem h₀
    (hne (by norm_num)) hproj).1⟩

/-- Structural non-identifiability of `(Ks, ψb)` on `nnAdmissibleSet` for Natalini–Nitsch. -/
theorem not_isStructurallyIdentifiableOn_nn (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) :
    nnAdmissibleSet.Nonempty ∧
    FactorsThroughOn (nnHydraulicForward n₀ μ ρ L Nz dt θext Θ₀)
      NNHydraulicParams.toNNParams nnAdmissibleSet ∧
    ¬ IsStructurallyIdentifiableOn (nnHydraulicForward n₀ μ ρ L Nz dt θext Θ₀) nnAdmissibleSet := by
  have h₀ : calibratedNNParams.gaugeSection ∈ nnAdmissibleSet := by
    norm_num [nnAdmissibleSet, Set.mem_ofPred_eq, NNParams.gaugeSection, calibratedNNParams,
      nnSignedCFromTable, waterViscosity]
  have hfac : FactorsThroughOn (nnHydraulicForward n₀ μ ρ L Nz dt θext Θ₀)
      NNHydraulicParams.toNNParams nnAdmissibleSet :=
    ⟨nnForward n₀ μ ρ L Nz dt θext Θ₀, fun h _ ↦ nnHydraulicForward_eq_nnForward _ _ _ _ _ _ _ _ h⟩
  obtain ⟨h₂_mem, hne⟩ := NNHydraulicParams.rescale_mem_admissible_and_ne h₀ (s := 2) zero_lt_two
  have hproj := NNHydraulicParams.toNNParams_rescale two_ne_zero calibratedNNParams.gaugeSection
  exact ⟨⟨_, h₀⟩, hfac, (not_isStructurallyIdentifiableOn_of_factorsThroughOn hfac h₂_mem h₀
    (hne (by norm_num)) hproj).1⟩

/-- Structural non-identifiability of `(Ks, ψb)` on `bkpAdmissibleSet` for BkP. -/
theorem not_isStructurallyIdentifiableOn_bkp (n₀ μ ρ L : ℝ) (Nz : ℕ) (dt θext Θ₀ : ℝ) :
    bkpAdmissibleSet.Nonempty ∧
    FactorsThroughOn (bkpHydraulicForward n₀ μ ρ L Nz dt θext Θ₀)
      BkPHydraulicParams.toBkPParams bkpAdmissibleSet ∧
    ¬ IsStructurallyIdentifiableOn (bkpHydraulicForward n₀ μ ρ L Nz dt θext Θ₀)
      bkpAdmissibleSet := by
  have h₀ : calibratedBkPParams.gaugeSection ∈ bkpAdmissibleSet := by
    norm_num [bkpAdmissibleSet, Set.mem_ofPred_eq, BkPParams.gaugeSection, calibratedBkPParams]
  have hfac : FactorsThroughOn (bkpHydraulicForward n₀ μ ρ L Nz dt θext Θ₀)
      BkPHydraulicParams.toBkPParams bkpAdmissibleSet :=
    ⟨bkpForward n₀ μ ρ L Nz dt θext Θ₀,
      fun h _ ↦ bkpHydraulicForward_eq_bkpForward _ _ _ _ _ _ _ _ h⟩
  obtain ⟨h₂_mem, hne⟩ := BkPHydraulicParams.rescale_mem_admissible_and_ne h₀ (s := 2) zero_lt_two
  have hproj := BkPHydraulicParams.toBkPParams_rescale two_ne_zero calibratedBkPParams.gaugeSection
  exact ⟨⟨_, h₀⟩, hfac, (not_isStructurallyIdentifiableOn_of_factorsThroughOn hfac h₂_mem h₀
    (hne (by norm_num)) hproj).1⟩

/-- Gauge-section uniqueness on every multiplicative `K_s ψ_b = c` fiber: for any `c : ℝ`, there
exists a unique pair `(Ks, ψb) : ℝ × ℝ` with `0 < Ks`, `diffusionScaling Ks ψb = c`, and `Ks = 1`,
namely `(1, c)`. -/
theorem existsUnique_unit_conductivity_rep (c : ℝ) :
    ∃! pair : ℝ × ℝ, 0 < pair.1 ∧ diffusionScaling pair.1 pair.2 = c ∧ pair.1 = 1 := by
  refine ⟨(1, c), ⟨zero_lt_one, by simp [diffusionScaling_def], rfl⟩, ?_⟩
  rintro ⟨Ks, ψb⟩ ⟨_, hc, rfl⟩
  rw [diffusionScaling_def, one_mul] at hc
  exact Prod.ext rfl hc

/-- Constitutive observability of `c`: for fixed admissible porosity (`0 < n₀`, `a < b`), positive
viscosity `0 < μ`, and valid shape parameters, `c ↦ D_c(1 / 2)` is strictly injective across all
four models (BC, vG, NN, BkP). -/
theorem diffusivity_injective_in_c {n₀ μ a b lam α : ℝ} (γ : ℝ)
    (hn₀ : 0 < n₀) (hμ : 0 < μ) (hab : a < b) (hlam : 0 < lam) (hα : 0 ≤ α) :
    Function.Injective (fun c ↦ (BCParams.mk a b c lam 0).diffusivity n₀ μ (1 / 2)) ∧
    Function.Injective (fun c ↦ (VGParams.mk a b c lam 0).diffusivity n₀ μ (1 / 2)) ∧
    Function.Injective (fun c ↦ (NNParams.mk a b c 0).diffusivity n₀ μ (1 / 2)) ∧
    Function.Injective (fun c ↦ (BkPParams.mk a b c α γ 0).diffusivity n₀ μ (1 / 2)) := by
  have hθ : n₀ * a < n₀ * b := mul_lt_mul_of_pos_left hab hn₀
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hBC : brooksCoreyShape μ (n₀ * a) (n₀ * b) lam (1 / 2) ≠ 0 := by
    have hpos := brooksCoreyDiffusivity_pos zero_lt_one neg_one_lt_zero hμ hθ hlam hhalf.1
    rw [brooksCoreyDiffusivity_eq_mul_shape, one_mul, neg_one_mul] at hpos
    exact neg_ne_zero.mp hpos.ne'
  have hVG : vanGenuchtenShape μ (n₀ * a) (n₀ * b) lam (1 / 2) ≠ 0 := by
    have hpos := vanGenuchtenDiffusivity_pos zero_lt_one neg_one_lt_zero hμ hθ hlam hhalf
    rw [vanGenuchtenDiffusivity_eq_mul_shape, one_mul, neg_one_mul] at hpos
    exact neg_ne_zero.mp hpos.ne'
  have hNN : nataliniNitschShape μ (n₀ * a) (n₀ * b) (1 / 2) ≠ 0 := by
    have hpos := nataliniNitschDiffusivity_pos zero_lt_one neg_one_lt_zero hμ hθ hhalf
    rw [nataliniNitschDiffusivity_eq_mul_shape, one_mul, neg_one_mul] at hpos
    exact neg_ne_zero.mp hpos.ne'
  have hBkP : bkpShape μ (n₀ * a) (n₀ * b) α γ (1 / 2) ≠ 0 := by
    have hpos := bkpDiffusivity_pos (γ := γ) zero_lt_one neg_one_lt_zero hμ hθ hα hhalf
    rw [bkpDiffusivity_eq_mul_shape, one_mul, neg_one_mul] at hpos
    exact neg_ne_zero.mp hpos.ne'
  refine ⟨fun c₁ c₂ h ↦ ?_, fun c₁ c₂ h ↦ ?_, fun c₁ c₂ h ↦ ?_, fun c₁ c₂ h ↦ ?_⟩
  · exact mul_right_cancel₀ hBC (by simpa [BCParams.diffusivity_eq_c_mul_shape] using h)
  · exact mul_right_cancel₀ hVG (by simpa [VGParams.diffusivity_eq_c_mul_shape] using h)
  · exact mul_right_cancel₀ hNN (by simpa [NNParams.diffusivity_eq_c_mul_shape] using h)
  · exact mul_right_cancel₀ hBkP (by simpa [BkPParams.diffusivity_eq_c_mul_shape] using h)

/-- Exact closed-form evaluation of `simulatedImbibitionCurve` at the first time step `k = 1` on any
grid with `2 ≤ Nz`: from uniform initial saturation `Θ₀` on `{1, ..., Nz}` and `Θ(0) = 1`, interior
nodes `j ≥ 2` experience zero initial flux, while `j = 1` advances by
`(dt / (2 * dz ^ 2)) * (D 1 + D Θ₀) * (1 - Θ₀)`. -/
theorem simulatedImbibitionCurve_step_one (D : ℝ → ℝ) (ρ L : ℝ) {Nz : ℕ} (hNz : 2 ≤ Nz)
    (dt Kw Θext Θ₀ : ℝ) :
    let dz := spatialStep L Nz
    simulatedImbibitionCurve D ρ L Nz dt Kw Θext Θ₀ 1 =
      ρ * (dz / 2) *
        (1 + 2 * (((Nz - 1 : ℕ) : ℝ) * Θ₀ + (dt / (2 * dz ^ 2)) * (D 1 + D Θ₀) * (1 - Θ₀)) +
          robinTopUpdate Nz dz Kw Θext (initialImbibitionGrid Nz Θ₀)) := by
  intro dz
  have hNz0 : Nz ≠ 0 := by omega
  have h1lt : 1 < Nz := by omega
  let u₀ := initialImbibitionGrid Nz Θ₀
  have hu1 : imbibitionStep D Nz dt dz Kw Θext u₀ 1 =
      Θ₀ + (dt / (2 * dz ^ 2)) * (D 1 + D Θ₀) * (1 - Θ₀) := by
    rw [imbibitionStep_of_pos_of_lt D Nat.zero_lt_one h1lt, numericalFluxRight_def,
      numericalFluxLeft_def, interfaceDiffusivityRight_def, interfaceDiffusivityLeft_def]
    have h0 : u₀ (1 - 1) = 1 := initialImbibitionGrid_zero Nz Θ₀
    have h1 : u₀ 1 = Θ₀ := initialImbibitionGrid_of_pos_of_le Nat.zero_lt_one (by omega) Θ₀
    have h2 : u₀ (1 + 1) = Θ₀ := initialImbibitionGrid_of_pos_of_le (by omega) hNz Θ₀
    rw [h0, h1, h2]; ring
  have hrest : ∀ j ∈ Finset.Ico 2 Nz, imbibitionStep D Nz dt dz Kw Θext u₀ j = Θ₀ := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj2, hjlt⟩
    rw [imbibitionStep_of_pos_of_lt D (by omega) hjlt, numericalFluxRight_def,
      numericalFluxLeft_def]
    have hprev : u₀ (j - 1) = Θ₀ := initialImbibitionGrid_of_pos_of_le (by omega) (by omega) Θ₀
    have hcurr : u₀ j = Θ₀ := initialImbibitionGrid_of_pos_of_le (by omega) (by omega) Θ₀
    have hnext : u₀ (j + 1) = Θ₀ := initialImbibitionGrid_of_pos_of_le (by omega) (by omega) Θ₀
    rw [hprev, hcurr, hnext]; ring
  have hIco : Finset.Ico 1 Nz = insert 1 (Finset.Ico 2 Nz) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hsum : ∑ j ∈ Finset.Ico 1 Nz, imbibitionStep D Nz dt dz Kw Θext u₀ j =
      ((Nz - 1 : ℕ) : ℝ) * Θ₀ + (dt / (2 * dz ^ 2)) * (D 1 + D Θ₀) * (1 - Θ₀) := by
    rw [hIco, Finset.sum_insert (by simp), hu1, Finset.sum_congr rfl hrest, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul]
    have hcard : ((Nz - 2 : ℕ) : ℝ) + 1 = ((Nz - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (Nz - 2) + 1 = Nz - 1 by omega)
    rw [← hcard]; ring
  have hstep : ∀ j, imbibitionGridSol D Nz dt dz Kw Θext Θ₀ 1 j =
      imbibitionStep D Nz dt dz Kw Θext u₀ j :=
    fun j ↦ imbibitionGridSol_succ_time D Nz dt dz Kw Θext Θ₀ 0 j
  rw [simulatedImbibitionCurve_def, discreteWaterUptake_def]
  simp only [show spatialStep L Nz = dz from rfl, hstep, imbibitionStep_zero,
    imbibitionStep_top D hNz0, hsum]
  rfl

/-- Master discrete-observable injectivity lemma for multiplicative diffusivity scaling `c * Dhat`:
for `2 ≤ Nz`, `ρ ≠ 0`, `L ≠ 0`, `dt ≠ 0`, `Θ₀ ≠ 1`, and `Dhat 1 + Dhat Θ₀ ≠ 0`, the single-step
imbibition observable `c ↦ simulatedImbibitionCurve (fun u ↦ c * Dhat u) ρ L Nz dt Kw Θext Θ₀ 1` is
strictly injective in `c`. -/
theorem simulatedImbibitionCurve_scale_injective_step_one {Dhat : ℝ → ℝ}
    {ρ L : ℝ} {Nz : ℕ} (hNz : 2 ≤ Nz) (hρ : ρ ≠ 0) (hL : L ≠ 0)
    {dt : ℝ} (hdt : dt ≠ 0) (Kw Θext : ℝ) {Θ₀ : ℝ} (hΘ₀ : Θ₀ ≠ 1)
    (hDhat : Dhat 1 + Dhat Θ₀ ≠ 0) :
    Function.Injective
      (fun c : ℝ ↦ simulatedImbibitionCurve (fun u ↦ c * Dhat u) ρ L Nz dt Kw Θext Θ₀ 1) := by
  intro c₁ c₂ heq
  have hdz : spatialStep L Nz ≠ 0 := div_ne_zero hL (Nat.cast_ne_zero.mpr (by omega))
  simp only [simulatedImbibitionCurve_step_one _ ρ L hNz dt Kw Θext Θ₀] at heq
  have h1 := mul_left_cancel₀ (mul_ne_zero hρ (div_ne_zero hdz two_ne_zero)) heq
  have hcoef : (dt / (2 * spatialStep L Nz ^ 2)) * (Dhat 1 + Dhat Θ₀) * (1 - Θ₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hdt (mul_ne_zero two_ne_zero (pow_ne_zero 2 hdz)))
      hDhat) (sub_ne_zero.mpr hΘ₀.symm)
  exact mul_right_cancel₀ hcoef (by linarith)

/-- Converse observability of `c = K_s ψ_b` from dry initial condition `Θ₀ = 0` for Brooks–Corey:
with fixed admissible `(a, b, lam, klog)` and `2 ≤ Nz`, `0 < ρ`, `0 < L`, `0 < dt`, distinct values
of `c` produce distinct simulated imbibition curves already at time step `k = 1`. -/
theorem bcForward_injective_c_dry {n₀ μ ρ L : ℝ} {Nz : ℕ} {dt : ℝ} (θext : ℝ)
    {a b lam : ℝ} (klog : ℝ)
    (hn₀ : 0 < n₀) (hμ : 0 < μ) (hρ : 0 < ρ) (hL : 0 < L) (hNz : 2 ≤ Nz) (hdt : 0 < dt)
    (hab : a < b) (hlam : 0 < lam) :
    Function.Injective
      (fun c : ℝ ↦ bcForward n₀ μ ρ L Nz dt θext 0 ⟨a, b, c, lam, klog⟩ 1) := by
  have hθ : n₀ * a < n₀ * b := mul_lt_mul_of_pos_left hab hn₀
  have hshape0 : brooksCoreyShape μ (n₀ * a) (n₀ * b) lam 0 = 0 := by
    rw [brooksCoreyShape_def, Real.zero_rpow (by positivity), mul_zero]
  have hshape1 : brooksCoreyShape μ (n₀ * a) (n₀ * b) lam 1 ≠ 0 := by
    have hpos := brooksCoreyDiffusivity_pos zero_lt_one neg_one_lt_zero hμ hθ hlam zero_lt_one
    rw [brooksCoreyDiffusivity_eq_mul_shape, one_mul, neg_one_mul] at hpos
    exact neg_ne_zero.mp hpos.ne'
  have hsum : brooksCoreyShape μ (n₀ * a) (n₀ * b) lam 1 +
      brooksCoreyShape μ (n₀ * a) (n₀ * b) lam 0 ≠ 0 := by rwa [hshape0, add_zero]
  have hinj := simulatedImbibitionCurve_scale_injective_step_one hNz hρ.ne' hL.ne' hdt.ne'
    (boundaryExchangeRate klog) (effectiveSaturation (n₀ * a) (n₀ * b) θext) zero_ne_one hsum
  exact fun c₁ c₂ heq ↦ hinj
    (by simpa only [bcForward, funext (BCParams.diffusivity_eq_c_mul_shape _ n₀ μ)] using heq)

/-- Converse observability of `c = K_s ψ_b` for Brooks–Corey at any interior initial saturation
`Θ₀ ∈ Set.Ioo 0 1`: `c ↦ bcForward ... ⟨a, b, c, lam, klog⟩ 1` is strictly injective. -/
theorem bcForward_injective_c {n₀ μ ρ L : ℝ} {Nz : ℕ} {dt : ℝ} (θext : ℝ) {Θ₀ : ℝ}
    {a b lam : ℝ} (klog : ℝ)
    (hn₀ : 0 < n₀) (hμ : 0 < μ) (hρ : 0 < ρ) (hL : 0 < L) (hNz : 2 ≤ Nz) (hdt : 0 < dt)
    (hΘ₀ : Θ₀ ∈ Set.Ioo 0 1) (hab : a < b) (hlam : 0 < lam) :
    Function.Injective
      (fun c : ℝ ↦ bcForward n₀ μ ρ L Nz dt θext Θ₀ ⟨a, b, c, lam, klog⟩ 1) := by
  have hθ : n₀ * a < n₀ * b := mul_lt_mul_of_pos_left hab hn₀
  have h1 : brooksCoreyShape μ (n₀ * a) (n₀ * b) lam 1 < 0 := by
    have hpos := brooksCoreyDiffusivity_pos zero_lt_one neg_one_lt_zero hμ hθ hlam zero_lt_one
    rw [brooksCoreyDiffusivity_eq_mul_shape, one_mul, neg_one_mul] at hpos; linarith
  have h2 : brooksCoreyShape μ (n₀ * a) (n₀ * b) lam Θ₀ < 0 := by
    have hpos := brooksCoreyDiffusivity_pos zero_lt_one neg_one_lt_zero hμ hθ hlam hΘ₀.1
    rw [brooksCoreyDiffusivity_eq_mul_shape, one_mul, neg_one_mul] at hpos; linarith
  have hinj := simulatedImbibitionCurve_scale_injective_step_one hNz hρ.ne' hL.ne' hdt.ne'
    (boundaryExchangeRate klog) (effectiveSaturation (n₀ * a) (n₀ * b) θext) hΘ₀.2.ne
    (add_neg h1 h2).ne
  exact fun c₁ c₂ heq ↦ hinj
    (by simpa only [bcForward, funext (BCParams.diffusivity_eq_c_mul_shape _ n₀ μ)] using heq)

/-- Converse observability of `c = K_s ψ_b` for van Genuchten–Mualem at any interior initial
saturation `Θ₀ ∈ Set.Ioo 0 1`: `c ↦ vgForward ... ⟨a, b, c, lam, klog⟩ 1` is strictly injective. -/
theorem vgForward_injective_c {n₀ μ ρ L : ℝ} {Nz : ℕ} {dt : ℝ} (θext : ℝ) {Θ₀ : ℝ}
    {a b lam : ℝ} (klog : ℝ)
    (hn₀ : 0 < n₀) (hμ : 0 < μ) (hρ : 0 < ρ) (hL : 0 < L) (hNz : 2 ≤ Nz) (hdt : 0 < dt)
    (hΘ₀ : Θ₀ ∈ Set.Ioo 0 1) (hab : a < b) (hlam : 0 < lam) :
    Function.Injective
      (fun c : ℝ ↦ vgForward n₀ μ ρ L Nz dt θext Θ₀ ⟨a, b, c, lam, klog⟩ 1) := by
  have hθ : n₀ * a < n₀ * b := mul_lt_mul_of_pos_left hab hn₀
  have h1 : vanGenuchtenShape μ (n₀ * a) (n₀ * b) lam 1 = 0 := by
    rw [vanGenuchtenShape_def, Real.one_rpow, sub_self,
      Real.zero_rpow (neg_ne_zero.mpr (vanGenuchtenM_pos hlam).ne'), mul_zero, mul_zero, zero_div]
  have h2 : vanGenuchtenShape μ (n₀ * a) (n₀ * b) lam Θ₀ < 0 := by
    have hpos := vanGenuchtenDiffusivity_pos zero_lt_one neg_one_lt_zero hμ hθ hlam hΘ₀
    rw [vanGenuchtenDiffusivity_eq_mul_shape, one_mul, neg_one_mul] at hpos; linarith
  have hsum : vanGenuchtenShape μ (n₀ * a) (n₀ * b) lam 1 +
      vanGenuchtenShape μ (n₀ * a) (n₀ * b) lam Θ₀ ≠ 0 := by rw [h1, zero_add]; exact h2.ne
  have hinj := simulatedImbibitionCurve_scale_injective_step_one hNz hρ.ne' hL.ne' hdt.ne'
    (boundaryExchangeRate klog) (effectiveSaturation (n₀ * a) (n₀ * b) θext) hΘ₀.2.ne hsum
  exact fun c₁ c₂ heq ↦ hinj
    (by simpa only [vgForward, funext (VGParams.diffusivity_eq_c_mul_shape _ n₀ μ)] using heq)

/-- Converse observability of `c = K_s ψ_b` for Natalini–Nitsch at any interior initial saturation
`Θ₀ ∈ Set.Ioo 0 1`: `c ↦ nnForward ... ⟨a, b, c, klog⟩ 1` is strictly injective. -/
theorem nnForward_injective_c {n₀ μ ρ L : ℝ} {Nz : ℕ} {dt : ℝ} (θext : ℝ) {Θ₀ : ℝ}
    {a b : ℝ} (klog : ℝ)
    (hn₀ : 0 < n₀) (hμ : 0 < μ) (hρ : 0 < ρ) (hL : 0 < L) (hNz : 2 ≤ Nz) (hdt : 0 < dt)
    (hΘ₀ : Θ₀ ∈ Set.Ioo 0 1) (hab : a < b) :
    Function.Injective
      (fun c : ℝ ↦ nnForward n₀ μ ρ L Nz dt θext Θ₀ ⟨a, b, c, klog⟩ 1) := by
  have hθ : n₀ * a < n₀ * b := mul_lt_mul_of_pos_left hab hn₀
  have h1 : nataliniNitschShape μ (n₀ * a) (n₀ * b) 1 = 0 := by simp [nataliniNitschShape_def]
  have h2 : nataliniNitschShape μ (n₀ * a) (n₀ * b) Θ₀ < 0 := by
    have hpos := nataliniNitschDiffusivity_pos zero_lt_one neg_one_lt_zero hμ hθ hΘ₀
    rw [nataliniNitschDiffusivity_eq_mul_shape, one_mul, neg_one_mul] at hpos; linarith
  have hsum : nataliniNitschShape μ (n₀ * a) (n₀ * b) 1 +
      nataliniNitschShape μ (n₀ * a) (n₀ * b) Θ₀ ≠ 0 := by rw [h1, zero_add]; exact h2.ne
  have hinj := simulatedImbibitionCurve_scale_injective_step_one hNz hρ.ne' hL.ne' hdt.ne'
    (boundaryExchangeRate klog) (effectiveSaturation (n₀ * a) (n₀ * b) θext) hΘ₀.2.ne hsum
  exact fun c₁ c₂ heq ↦ hinj
    (by simpa only [nnForward, funext (NNParams.diffusivity_eq_c_mul_shape _ n₀ μ)] using heq)

/-- Converse observability of `c = K_s ψ_b` for BkP at any interior initial saturation
`Θ₀ ∈ Set.Ioo 0 1`: `c ↦ bkpForward ... ⟨a, b, c, α, γ, klog⟩ 1` is strictly injective. -/
theorem bkpForward_injective_c {n₀ μ ρ L : ℝ} {Nz : ℕ} {dt : ℝ} (θext : ℝ) {Θ₀ : ℝ}
    {a b α : ℝ} (γ klog : ℝ)
    (hn₀ : 0 < n₀) (hμ : 0 < μ) (hρ : 0 < ρ) (hL : 0 < L) (hNz : 2 ≤ Nz) (hdt : 0 < dt)
    (hΘ₀ : Θ₀ ∈ Set.Ioo 0 1) (hab : a < b) (hα : 0 ≤ α) :
    Function.Injective
      (fun c : ℝ ↦ bkpForward n₀ μ ρ L Nz dt θext Θ₀ ⟨a, b, c, α, γ, klog⟩ 1) := by
  have hθ : n₀ * a < n₀ * b := mul_lt_mul_of_pos_left hab hn₀
  have h1 : bkpShape μ (n₀ * a) (n₀ * b) α γ 1 = 0 := by simp [bkpShape_def]
  have h2 : bkpShape μ (n₀ * a) (n₀ * b) α γ Θ₀ < 0 := by
    have hpos := bkpDiffusivity_pos (γ := γ) zero_lt_one neg_one_lt_zero hμ hθ hα hΘ₀
    rw [bkpDiffusivity_eq_mul_shape, one_mul, neg_one_mul] at hpos; linarith
  have hsum : bkpShape μ (n₀ * a) (n₀ * b) α γ 1 +
      bkpShape μ (n₀ * a) (n₀ * b) α γ Θ₀ ≠ 0 := by rw [h1, zero_add]; exact h2.ne
  have hinj := simulatedImbibitionCurve_scale_injective_step_one hNz hρ.ne' hL.ne' hdt.ne'
    (boundaryExchangeRate klog) (effectiveSaturation (n₀ * a) (n₀ * b) θext) hΘ₀.2.ne hsum
  exact fun c₁ c₂ heq ↦ hinj
    (by simpa only [bkpForward, funext (BkPParams.diffusivity_eq_c_mul_shape _ n₀ μ)] using heq)

end StructuralIdentifiability

end

end PorousMedium

end arxiv_2602_23932

end Papers
