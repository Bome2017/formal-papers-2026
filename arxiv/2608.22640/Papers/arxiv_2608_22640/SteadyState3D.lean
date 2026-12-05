module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2608_22640.MonodKinetics
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Compactness
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Three-Dimensional Nondimensionalization and Variational Steady-State Theory

Formalizes the characteristic scales and dimensionless scaling identities of the 3D continuum
bacterial-colony model, the piecewise-constant colony-agar jump diffusion coefficient, and the
Hilbert-Sobolev variational and weak-solution theory (`W1p volume Ω 2`) for steady-state nutrient
concentrations on bounded Lipschitz domains (`arXiv:2608.22640v1`, Sections 2.1–2.2).

## Main declarations

* `charLength`, `charPressure`, `charTime`, `dimlessEta`, `diffRatio`, `dimlessSurfaceTension`.
* `jumpDiffusion`, `jumpDiffusionMatrix`, `uniformlyEllipticOn_jumpDiffusionMatrix`.
* `TestSubspace`, `AdmissibleConc`, `steadyEnergy`, `IsSteadyMinimizer`, `IsSteadyWeakSolution`.
* `exists_steadyEnergy_coercive`, `existsUnique_steadyEnergy_minimizer`,
  `isSteadyMinimizer_iff_isSteadyWeakSolution`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  - Section 2.1 (`\label{ss:3Dmodel}`, lines 808–866).
  - Section 2.2 (`\label{s:SteadyState}`, lines 888–1220).

## Formalization notes

Boundary trace maps `frontierTraceEuclidL` and `partialBoundaryTraceL` wrap canonical
`TauCeti.W1p.frontierTrace` via `PDE.euclideanSplitEquiv` and `PDE.euclideanSurfaceMeasure`
(built on compiling `PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity` and
`VectorSobolev`), avoiding upstream `PaperLib` trace/Poincaré modules that do not compile
on `TauCeti v4.36.0` while keeping `PaperLib/` add-only. Agar `H²` boundary sharpness is
analyzed in `SteadyState3DRegularity.lean`.
-/
public section
noncomputable section
open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
namespace Papers.arxiv_2608_22640
open TauCeti
/-! ### Characteristic scales and nondimensionalization -/
/-- Characteristic length scale `√(Y * K * DPlus / (rho * lambdaB))` of the 3D colony model. -/
def charLength (Y K DPlus rho lambdaB : ℝ) : ℝ := Real.sqrt (Y * K * DPlus / (rho * lambdaB))
/-- Unfolds `charLength`. -/
theorem charLength_def (Y K DPlus rho lambdaB : ℝ) :
    charLength Y K DPlus rho lambdaB = Real.sqrt (Y * K * DPlus / (rho * lambdaB)) := by rfl
/-- Characteristic pressure scale `Y * K * DPlus / (rho * xi)` of the 3D colony model. -/
def charPressure (Y K DPlus rho xi : ℝ) : ℝ := Y * K * DPlus / (rho * xi)
/-- Unfolds `charPressure`. -/
theorem charPressure_def (Y K DPlus rho xi : ℝ) :
    charPressure Y K DPlus rho xi = Y * K * DPlus / (rho * xi) := by rfl
/-- Characteristic growth time scale `1 / lambdaB` of the 3D colony model. -/
def charTime (lambdaB : ℝ) : ℝ := 1 / lambdaB
/-- Unfolds `charTime`. -/
theorem charTime_def (lambdaB : ℝ) : charTime lambdaB = 1 / lambdaB := by rfl
/-- Dimensionless time-derivative parameter `η = Y * K / rho` in the nutrient RDE. -/
def dimlessEta (Y K rho : ℝ) : ℝ := Y * K / rho
/-- Unfolds `dimlessEta`. -/
theorem dimlessEta_def (Y K rho : ℝ) : dimlessEta Y K rho = Y * K / rho := by rfl
/-- Dimensionless substrate-to-colony diffusivity ratio `d₀ = DMinus / DPlus`. -/
def diffRatio (DMinus DPlus : ℝ) : ℝ := DMinus / DPlus
/-- Unfolds `diffRatio`. -/
theorem diffRatio_def (DMinus DPlus : ℝ) : diffRatio DMinus DPlus = DMinus / DPlus := by rfl
/-- Dimensionless surface-tension parameter `ζ = gamma * charTime / charLength ^ 2`. -/
def dimlessSurfaceTension (gamma Y K DPlus rho lambdaB : ℝ) : ℝ :=
  gamma * charTime lambdaB / (charLength Y K DPlus rho lambdaB) ^ 2
/-- Unfolds `dimlessSurfaceTension`. -/
theorem dimlessSurfaceTension_def (gamma Y K DPlus rho lambdaB : ℝ) :
    dimlessSurfaceTension gamma Y K DPlus rho lambdaB =
      gamma * charTime lambdaB / (charLength Y K DPlus rho lambdaB) ^ 2 := by rfl
/-- `charLength` is strictly positive for positive physical parameters. -/
theorem charLength_pos {Y K DPlus rho lambdaB : ℝ} (hY : 0 < Y) (hK : 0 < K) (hD : 0 < DPlus)
    (hrho : 0 < rho) (hlam : 0 < lambdaB) : 0 < charLength Y K DPlus rho lambdaB :=
  Real.sqrt_pos.mpr (by positivity)
/-- `charPressure` is strictly positive for positive physical parameters. -/
theorem charPressure_pos {Y K DPlus rho xi : ℝ} (hY : 0 < Y) (hK : 0 < K) (hD : 0 < DPlus)
    (hrho : 0 < rho) (hxi : 0 < xi) : 0 < charPressure Y K DPlus rho xi := by
  rw [charPressure_def]; positivity
/-- `charTime` is strictly positive for `0 < lambdaB`. -/
theorem charTime_pos {lambdaB : ℝ} (hlam : 0 < lambdaB) : 0 < charTime lambdaB := by
  rw [charTime_def]; positivity
/-- `dimlessEta` is strictly positive for positive `Y`, `K`, and `rho`. -/
theorem dimlessEta_pos {Y K rho : ℝ} (hY : 0 < Y) (hK : 0 < K) (hrho : 0 < rho) :
    0 < dimlessEta Y K rho := by rw [dimlessEta_def]; positivity
/-- `diffRatio` is strictly positive for positive `DMinus` and `DPlus`. -/
theorem diffRatio_pos {DMinus DPlus : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus) :
    0 < diffRatio DMinus DPlus := by rw [diffRatio_def]; positivity
/-- `dimlessSurfaceTension` is strictly positive for positive physical parameters. -/
theorem dimlessSurfaceTension_pos {gamma Y K DPlus rho lambdaB : ℝ} (hgam : 0 < gamma)
    (hY : 0 < Y) (hK : 0 < K) (hD : 0 < DPlus) (hrho : 0 < rho) (hlam : 0 < lambdaB) :
    0 < dimlessSurfaceTension gamma Y K DPlus rho lambdaB := by
  have := charLength_pos hY hK hD hrho hlam; have := charTime_pos hlam
  rw [dimlessSurfaceTension_def]; positivity
/-- Squared characteristic length identity `charLength ^ 2 = Y * K * DPlus / (rho * lambdaB)`. -/
theorem charLength_sq {Y K DPlus rho lambdaB : ℝ} (hY : 0 ≤ Y) (hK : 0 ≤ K) (hD : 0 ≤ DPlus)
    (hrho : 0 ≤ rho) (hlam : 0 ≤ lambdaB) :
    (charLength Y K DPlus rho lambdaB) ^ 2 = Y * K * DPlus / (rho * lambdaB) :=
  Real.sq_sqrt (by positivity)
/-- Characteristic pressure identity `charPressure = lambdaB * charLength ^ 2 / xi`. -/
theorem charPressure_eq_lambdaB_mul_charLength_sq_div {Y K DPlus rho lambdaB : ℝ} (hY : 0 < Y)
    (hK : 0 < K) (hD : 0 < DPlus) (hrho : 0 < rho) (hlam : 0 < lambdaB) (xi : ℝ) :
    charPressure Y K DPlus rho xi = lambdaB * (charLength Y K DPlus rho lambdaB) ^ 2 / xi := by
  rw [charPressure_def, charLength_sq hY.le hK.le hD.le hrho.le hlam.le]
  field_simp [hrho.ne', hlam.ne']
/-- Dimensionless `η` identity `dimlessEta = charLength ^ 2 / (charTime * DPlus)`. -/
theorem dimlessEta_eq_charLength_sq_div {Y K DPlus rho lambdaB : ℝ} (hY : 0 < Y) (hK : 0 < K)
    (hD : 0 < DPlus) (hrho : 0 < rho) (hlam : 0 < lambdaB) :
    dimlessEta Y K rho = (charLength Y K DPlus rho lambdaB) ^ 2 / (charTime lambdaB * DPlus) := by
  rw [dimlessEta_def, charTime_def, charLength_sq hY.le hK.le hD.le hrho.le hlam.le]
  field_simp [hD.ne', hrho.ne', hlam.ne']
/-- Algebraic nondimensionalization identity for the colony nutrient equation. -/
theorem colonyRDE_nondim_scale {Y K DPlus rho lambdaB : ℝ} (hY : 0 < Y) (hK : 0 < K)
    (hD : 0 < DPlus) (hrho : 0 < rho) (hlam : 0 < lambdaB) (dtChat lapChat cHat : ℝ) :
    K / charTime lambdaB * dtChat -
      (DPlus * K / (charLength Y K DPlus rho lambdaB) ^ 2 * lapChat -
        rho / Y * dimMonodRate lambdaB K (K * cHat)) =
      rho * lambdaB / Y * (dimlessEta Y K rho * dtChat - (lapChat - monodRate cHat)) := by
  rw [charTime_def, dimlessEta_def, charLength_sq hY.le hK.le hD.le hrho.le hlam.le,
    dimMonodRate_mul_eq lambdaB hK.ne' cHat]
  field_simp [hY.ne', hK.ne', hD.ne', hrho.ne', hlam.ne']
/-- Algebraic nondimensionalization identity for the Darcy pressure equation. -/
theorem pressure_nondim_scale {Y K DPlus rho lambdaB xi : ℝ} (hY : 0 < Y) (hK : 0 < K)
    (hD : 0 < DPlus) (hrho : 0 < rho) (hlam : 0 < lambdaB) (hxi : 0 < xi) (lapPhat cHat : ℝ) :
    charPressure Y K DPlus rho xi / (charLength Y K DPlus rho lambdaB) ^ 2 * lapPhat +
      1 / xi * dimMonodRate lambdaB K (K * cHat) =
      lambdaB / xi * (lapPhat + monodRate cHat) := by
  rw [charPressure_def, charLength_sq hY.le hK.le hD.le hrho.le hlam.le,
    dimMonodRate_mul_eq lambdaB hK.ne' cHat]
  field_simp [hY.ne', hK.ne', hD.ne', hrho.ne', hlam.ne', hxi.ne']
/-! ### Piecewise-constant colony-agar jump diffusion -/
/-- Piecewise-constant dimensionless diffusion `D_Γ(x) = d₀ + χ_{ΩPlus}(x) * (1 - d₀)`. -/
def jumpDiffusion {X : Type*} (d₀ : ℝ) (ΩPlus : Set X) (x : X) : ℝ :=
  d₀ + ΩPlus.indicator (fun _ ↦ 1 - d₀) x
/-- Unfolds `jumpDiffusion`. -/
theorem jumpDiffusion_def {X : Type*} (d₀ : ℝ) (ΩPlus : Set X) (x : X) :
    jumpDiffusion d₀ ΩPlus x = d₀ + ΩPlus.indicator (fun _ ↦ 1 - d₀) x := by rfl
/-- Inside the colony region `ΩPlus`, `jumpDiffusion d₀ ΩPlus x = 1`. -/
@[simp, grind =] theorem jumpDiffusion_of_mem {X : Type*} (d₀ : ℝ) {ΩPlus : Set X} {x : X}
    (hx : x ∈ ΩPlus) : jumpDiffusion d₀ ΩPlus x = 1 := by
  rw [jumpDiffusion_def, indicator_of_mem hx, add_sub_cancel]
/-- Outside the colony region `ΩPlus`, `jumpDiffusion d₀ ΩPlus x = d₀`. -/
@[simp, grind =] theorem jumpDiffusion_of_notMem {X : Type*} (d₀ : ℝ) {ΩPlus : Set X} {x : X}
    (hx : x ∉ ΩPlus) : jumpDiffusion d₀ ΩPlus x = d₀ := by
  rw [jumpDiffusion_def, indicator_of_notMem hx, add_zero]
/-- Lower bound `min d₀ 1 ≤ jumpDiffusion d₀ ΩPlus x`. -/
theorem min_le_jumpDiffusion {X : Type*} (d₀ : ℝ) (ΩPlus : Set X) (x : X) :
    min d₀ 1 ≤ jumpDiffusion d₀ ΩPlus x := by by_cases hx : x ∈ ΩPlus <;> simp [hx]
/-- Upper bound `jumpDiffusion d₀ ΩPlus x ≤ max d₀ 1`. -/
theorem jumpDiffusion_le_max {X : Type*} (d₀ : ℝ) (ΩPlus : Set X) (x : X) :
    jumpDiffusion d₀ ΩPlus x ≤ max d₀ 1 := by by_cases hx : x ∈ ΩPlus <;> simp [hx]
/-- For `0 < d₀`, `jumpDiffusion d₀ ΩPlus x` is strictly positive everywhere. -/
theorem jumpDiffusion_pos {X : Type*} {d₀ : ℝ} (hd₀ : 0 < d₀) (ΩPlus : Set X) (x : X) :
    0 < jumpDiffusion d₀ ΩPlus x :=
  (lt_min hd₀ zero_lt_one).trans_le (min_le_jumpDiffusion d₀ ΩPlus x)
/-- If `ΩPlus` is measurable, `jumpDiffusion d₀ ΩPlus` is measurable. -/
theorem measurable_jumpDiffusion {X : Type*} [MeasurableSpace X] (d₀ : ℝ) {ΩPlus : Set X}
    (hΩPlus : MeasurableSet ΩPlus) : Measurable (jumpDiffusion d₀ ΩPlus) :=
  measurable_const.add (measurable_const.indicator hΩPlus)
/-- Isotropic principal coefficient matrix `jumpDiffusion d₀ ΩPlus x • 1`. -/
def jumpDiffusionMatrix {X n : Type*} [DecidableEq n] (d₀ : ℝ) (ΩPlus : Set X) (x : X) :
    Matrix n n ℝ := jumpDiffusion d₀ ΩPlus x • (1 : Matrix n n ℝ)
/-- Unfolds `jumpDiffusionMatrix`. -/
theorem jumpDiffusionMatrix_def {X n : Type*} [DecidableEq n] (d₀ : ℝ) (ΩPlus : Set X) (x : X) :
    jumpDiffusionMatrix (n := n) d₀ ΩPlus x = jumpDiffusion d₀ ΩPlus x • (1 : Matrix n n ℝ) := by
  rfl
/-- For `0 < d₀`, `jumpDiffusionMatrix d₀ ΩPlus` is uniformly elliptic with bounds `min d₀ 1` and
`max d₀ 1`. -/
theorem uniformlyEllipticOn_jumpDiffusionMatrix {X n : Type*} [Fintype n] [DecidableEq n]
    (S : Set X) {d₀ : ℝ} (hd₀ : 0 < d₀) (ΩPlus : Set X) :
    PDE.UniformlyEllipticOn S (jumpDiffusionMatrix (n := n) d₀ ΩPlus) (min d₀ 1) (max d₀ 1) :=
  PDE.uniformlyEllipticOn_smul_one S (jumpDiffusion d₀ ΩPlus) (lt_min hd₀ zero_lt_one)
    ((min_le_left d₀ 1).trans (le_max_left d₀ 1)) fun x _ ↦
      ⟨min_le_jumpDiffusion d₀ ΩPlus x, jumpDiffusion_le_max d₀ ΩPlus x⟩
/-! ### Mixed-Dirichlet Sobolev spaces, positive truncation, and energy functional -/
section LinearHelpers
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
private theorem value_add_ae (u v : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value (u + v) x = W1p.value u x + W1p.value v x :=
  (by simp [← W1p.valueL_apply] : W1p.value (u + v) = W1p.value u + W1p.value v) ▸
    Lp.coeFn_add (W1p.value u) (W1p.value v)
private theorem value_sub_ae (u v : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value (u - v) x = W1p.value u x - W1p.value v x :=
  (by simp [← W1p.valueL_apply] : W1p.value (u - v) = W1p.value u - W1p.value v) ▸
    Lp.coeFn_sub (W1p.value u) (W1p.value v)
private theorem value_smul_ae (a : ℝ) (u : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value (a • u) x = a * W1p.value u x :=
  (by simp [← W1p.valueL_apply] : W1p.value (a • u) = a • W1p.value u) ▸
    Lp.coeFn_smul a (W1p.value u)
private theorem gradient_add_ae (u v : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict ↑Ω, W1p.gradient (u + v) x = W1p.gradient u x + W1p.gradient v x :=
  (by simp [← W1p.gradientL_apply] : W1p.gradient (u + v) = W1p.gradient u + W1p.gradient v) ▸
    Lp.coeFn_add (W1p.gradient u) (W1p.gradient v)
private theorem gradient_sub_ae (u v : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict ↑Ω, W1p.gradient (u - v) x = W1p.gradient u x - W1p.gradient v x :=
  (by simp [← W1p.gradientL_apply] : W1p.gradient (u - v) = W1p.gradient u - W1p.gradient v) ▸
    Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v)
private theorem gradient_smul_ae (a : ℝ) (u : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict ↑Ω, W1p.gradient (a • u) x = a • W1p.gradient u x :=
  (by simp [← W1p.gradientL_apply] : W1p.gradient (a • u) = a • W1p.gradient u) ▸
    Lp.coeFn_smul a (W1p.gradient u)
end LinearHelpers
section TraceAdapters

private def lp2MeasureRestrictL {α : Type*} [MeasurableSpace α] (μ : Measure α) (Γ : Set α) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict Γ) :=
  Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ))

private theorem coeFn_lp2MeasureRestrictL {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Γ : Set α) (f : Lp ℝ 2 μ) : lp2MeasureRestrictL μ Γ f =ᵐ[μ.restrict Γ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ)) f

private theorem norm_lp2MeasureRestrictL_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Γ : Set α) (f : Lp ℝ 2 μ) : ‖lp2MeasureRestrictL μ Γ f‖ ≤ ‖f‖ := by
  have hop : ‖lp2MeasureRestrictL μ Γ‖ ≤ 1 := by
    simpa [lp2MeasureRestrictL] using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2)
      (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ))
  exact ((lp2MeasureRestrictL μ Γ).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg f)).trans_eq (one_mul _))

private abbrev splitOpens {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨PDE.euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
    (PDE.euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private theorem splitOpens_eq_preimage {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  (PDE.euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _

private theorem measurePreserving_euclideanSplitEquiv_surface {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (PDE.euclideanSplitEquiv hd)
      (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))) := by
  have hmp_all : MeasurePreserving (PDE.euclideanSplitEquiv hd)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    refine ⟨(PDE.euclideanSplitEquiv hd).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (PDE.euclideanSplitEquiv hd).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : PDE.euclideanSplitEquiv hd ⁻¹' s = (PDE.euclideanSplitEquiv hd).symm '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨PDE.euclideanSplitEquiv hd x, hx,
          (PDE.euclideanSplitEquiv hd).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by
          rw [← hyx, Set.mem_preimage, (PDE.euclideanSplitEquiv hd).apply_symm_apply]; exact hy⟩
    rw [hpre]
    exact (PDE.euclideanSplitEquiv hd).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : (PDE.euclideanSplitEquiv hd) ⁻¹'
      frontier (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    change (PDE.euclideanSplitEquiv hd) ⁻¹'
        frontier ((PDE.euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _)) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    rw [← (PDE.euclideanSplitEquiv hd).toHomeomorph.image_frontier]
    exact (PDE.euclideanSplitEquiv hd).injective.preimage_image _
  rw [PDE.euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

section FrontierTrace

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Canonical Euclidean boundary trace `W^{1,2}(Ω) →L[ℝ] L²(∂Ω, σ_∂)` on a bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`), conjugating `TauCeti.W1p.frontierTrace` by `PDE.euclideanSplitEquiv`. -/
def frontierTraceEuclidL :
    W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let hLD := PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let pullL := W1p.compAffineIsometryEquivL (p := 2)
    (PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv.symm (splitOpens_eq_preimage hd Ω)
  let tr' := W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
    hLD.choose_spec.1 hLD.choose_spec.2
  let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (PDE.euclideanSplitEquiv hd)
    (measurePreserving_euclideanSplitEquiv_surface hd Ω)).toContinuousLinearMap
  backL.comp (tr'.comp pullL)

/-- On a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if `u ∈ W^{1,2}(Ω)` agrees a.e. on `Ω`
with `f` continuous on `closure Ω`, then `frontierTraceEuclidL hd hΩ u =ᵐ[σ_∂] f`. -/
theorem frontierTraceEuclidL_ae_eq_of_continuousOn {u : W1p volume Ω 2}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    frontierTraceEuclidL hd hΩ u =ᵐ[
      PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
  let e := (PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let hmp := measurePreserving_euclideanSplitEquiv_surface hd Ω
  let u' := W1p.compAffineIsometryEquivL e.symm (splitOpens_eq_preimage hd Ω) u
  have hsymm : ∀ x, e.symm (PDE.euclideanSplitEquiv hd x) = x := fun x ↦ e.symm_apply_apply x
  have hcl : MapsTo e.symm
      (closure (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun y hy ↦ by
    change y ∈ closure ((PDE.euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _)) at hy
    rw [← (PDE.euclideanSplitEquiv hd).toHomeomorph.image_closure] at hy
    rcases hy with ⟨x, hx, rfl⟩
    change e.symm (PDE.euclideanSplitEquiv hd x) ∈ _; rwa [hsymm x]
  have hmp_vol : MeasurePreserving e.symm
      (volume.restrict (splitOpens hd Ω :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have h1 := e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    rwa [(splitOpens_eq_preimage hd Ω).symm] at h1
  have hu' : W1p.value u' =ᵐ[volume.restrict (splitOpens hd Ω : Set _)]
      fun y ↦ f (e.symm y) :=
    (W1p.value_compAffineIsometryEquivL_ae e.symm (splitOpens_eq_preimage hd Ω) u).trans
      (hmp_vol.quasiMeasurePreserving.ae hu)
  have htr' := W1p.frontierTrace_ae_eq_of_continuousOn (Ω := splitOpens hd Ω) (p := 2) (by simp)
    hLD.choose_spec.1 hLD.choose_spec.2 (hf.comp e.symm.continuous.continuousOn hcl) hu'
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
        hLD.choose_spec.1 hLD.choose_spec.2 u') hmp,
    hmp.quasiMeasurePreserving.ae htr'] with x hx1 hx2
  change (Lp.compMeasurePreserving (PDE.euclideanSplitEquiv hd) hmp
    (W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
      hLD.choose_spec.1 hLD.choose_spec.2 u')) x = f x
  rw [hx1, Function.comp_apply, hx2, Function.comp_apply, hsymm x]

/-- Kernel characterization: `u ∈ W^{1,2}_0(Ω)` iff `frontierTraceEuclidL hd hΩ u = 0`. -/
theorem mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero (u : W1p volume Ω 2) :
    u ∈ w1p0Submodule volume Ω 2 ↔ frontierTraceEuclidL hd hΩ u = 0 := by
  let e := (PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let backLI := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (PDE.euclideanSplitEquiv hd)
    (measurePreserving_euclideanSplitEquiv_surface hd Ω)
  have hdef : frontierTraceEuclidL hd hΩ u =
      backLI (W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
        hLD.choose_spec.1 hLD.choose_spec.2
        (W1p.compAffineIsometryEquivL e.symm (splitOpens_eq_preimage hd Ω) u)) := rfl
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (Ω := splitOpens hd Ω) (p := 2) (by simp)
    hLD.choose_spec.1 hLD.choose_spec.2 e (splitOpens_eq_preimage hd Ω) u, hdef]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ backLI.injective (by simpa using h)⟩

/-- Scalar partial boundary trace `γ_Γ : W^{1,2}(Ω) →L[ℝ] L²(Γ, σ_∂ ⌞ Γ)` onto `Γ ⊆ ℝ^d`. -/
def partialBoundaryTraceL (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 ((PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) :=
  (lp2MeasureRestrictL
    (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) Γ).comp
    (frontierTraceEuclidL hd hΩ)

/-- Almost everywhere for `σ_∂ ⌞ Γ`, `partialBoundaryTraceL` agrees with
`frontierTraceEuclidL`. -/
theorem partialBoundaryTraceL_ae_eq (Γ : Set (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    partialBoundaryTraceL hd hΩ Γ u =ᵐ[
      (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      frontierTraceEuclidL hd hΩ u :=
  coeFn_lp2MeasureRestrictL _ Γ (frontierTraceEuclidL hd hΩ u)

/-- Restricting the scalar frontier trace to `Γ` does not increase the `L²` norm. -/
theorem norm_partialBoundaryTraceL_le (Γ : Set (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    ‖partialBoundaryTraceL hd hΩ Γ u‖ ≤ ‖frontierTraceEuclidL hd hΩ u‖ :=
  norm_lp2MeasureRestrictL_le _ Γ (frontierTraceEuclidL hd hΩ u)

/-- On any bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), `PDE.constW1p hfin c` has frontier
trace equal to `c` a.e. -/
theorem frontierTraceEuclidL_constW1p_ae
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    frontierTraceEuclidL hd hΩ (PDE.constW1p hfin c) =ᵐ[
      PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c :=
  frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ continuousOn_const
    (PDE.value_constW1p_ae hfin c)

end FrontierTrace

end TraceAdapters
section VariationalSetup
variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
include hd hΩ in
/-- Restrictions of smooth compactly supported test functions on `ℝ^d` are dense in `H¹(Ω)`. -/
theorem denseRange_restrict_testFunction :
    DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
  let e := (PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨PDE.euclideanSplitEquiv hd '' ↑Ω,
      (PDE.euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'pre : (Ω' : Set _) = e.symm ⁻¹' ↑Ω :=
    (PDE.euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _
  have htop_pre : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) =
      e ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) : Set _) := by ext; simp
  have hLD := PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  obtain ⟨T', hT'⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := Ω') (p := 2)
    hLD.choose_spec.1 hLD.choose_spec.2
  let T : W1p volume Ω 2 →L[ℝ] W1p volume ⊤ 2 :=
    (W1p.compAffineIsometryEquivL e htop_pre).comp
      (T'.comp (W1p.compAffineIsometryEquivL e.symm hΩ'pre))
  have hsurj : Function.Surjective (W1p.restrictL (p := 2) (mu := volume) (le_top : Ω ≤ ⊤)) := by
    intro u; refine ⟨T u, W1p.ext_value (Lp.ext ?_)⟩
    have hres : W1p.restrictL (le_top : Ω' ≤ ⊤)
        (T' (W1p.compAffineIsometryEquivL e.symm hΩ'pre u)) =
        W1p.compAffineIsometryEquivL e.symm hΩ'pre u := by
      simpa using congrArg (· (W1p.compAffineIsometryEquivL e.symm hΩ'pre u)) hT'.1
    have hmp : MeasurePreserving e (volume.restrict ↑Ω) (volume.restrict ↑Ω') := by
      have h1 := (PDE.euclideanSplitEquiv hd).measurePreserving.restrict_preimage
        Ω'.isOpen.measurableSet
      have hpre : PDE.euclideanSplitEquiv hd ⁻¹' ↑Ω' = ↑Ω :=
        (PDE.euclideanSplitEquiv hd).injective.preimage_image _
      change MeasurePreserving (PDE.euclideanSplitEquiv hd) _ _; rwa [hpre] at h1
    have hv1 : W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) (T u)) =ᵐ[volume.restrict ↑Ω]
        fun x ↦ W1p.value (T' (W1p.compAffineIsometryEquivL e.symm hΩ'pre u)) (e x) :=
      (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (T u)).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤))
          (W1p.value_compAffineIsometryEquivL_ae e htop_pre _))
    have hv2 : (fun x ↦ W1p.value (T' (W1p.compAffineIsometryEquivL e.symm hΩ'pre u)) (e x))
        =ᵐ[volume.restrict ↑Ω]
          fun x ↦ W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ'pre u) (e x) :=
      hmp.quasiMeasurePreserving.ae ((W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) _).symm.trans
        (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) (congrArg W1p.value hres))))
    have hv3 : (fun x ↦ W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ'pre u) (e x))
        =ᵐ[volume.restrict ↑Ω] W1p.value u :=
      (hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae e.symm hΩ'pre u)).mono
        fun x hx ↦ by simpa using hx
    exact hv1.trans (hv2.trans hv3)
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top (by simp))
    (W1p.restrictL le_top).continuous
/-- Scalar mixed-Dirichlet test subspace `𝒜₀ = {ξ ∈ H¹(Ω) : γ_{Γ_D} ξ = 0}`. -/
def TestSubspace (ΓD : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (W1p volume Ω 2) :=
  LinearMap.ker (partialBoundaryTraceL hd hΩ ΓD).toLinearMap
/-- Membership in `TestSubspace` is vanishing of `partialBoundaryTraceL` on `ΓD`. -/
@[simp] theorem mem_testSubspace_iff (ΓD : Set (EuclideanSpace ℝ (Fin d))) (ξ : W1p volume Ω 2) :
    ξ ∈ TestSubspace hd hΩ ΓD ↔ partialBoundaryTraceL hd hΩ ΓD ξ = 0 := Iff.rfl
/-- `TestSubspace hd hΩ ΓD` is norm-closed in `W1p volume Ω 2`. -/
theorem isClosed_testSubspace (ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (TestSubspace hd hΩ ΓD : Set (W1p volume Ω 2)) :=
  (partialBoundaryTraceL hd hΩ ΓD).isClosed_ker
/-- Every `H¹₀(Ω)` function lies in `TestSubspace hd hΩ ΓD`. -/
theorem w1p0Submodule_le_testSubspace (ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    (w1p0Submodule volume Ω 2).toSubmodule ≤ TestSubspace hd hΩ ΓD := fun u hu ↦ by
  rw [ClosedSubmodule.mem_toSubmodule_iff,
    mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ] at hu; rw [mem_testSubspace_iff]
  exact norm_eq_zero.mp (le_antisymm ((norm_partialBoundaryTraceL_le hd hΩ ΓD u).trans_eq
    (by rw [hu, norm_zero])) (norm_nonneg _))
/-- Admissible nutrient concentrations `𝒜 = {u ∈ H¹(Ω) : u ≥ 0 a.e. ∧ γ_{Γ_D} u = γ_{Γ_D} c₀}`. -/
def AdmissibleConc (ΓD : Set (EuclideanSpace ℝ (Fin d))) (c₀ : W1p volume Ω 2) :
    Set (W1p volume Ω 2) :=
  {u | (∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value u x) ∧
    partialBoundaryTraceL hd hΩ ΓD u = partialBoundaryTraceL hd hΩ ΓD c₀}
/-- Unfolds membership in `AdmissibleConc`. -/
@[simp] theorem mem_admissibleConc_iff (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (c₀ u : W1p volume Ω 2) : u ∈ AdmissibleConc hd hΩ ΓD c₀ ↔
      (∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value u x) ∧
        partialBoundaryTraceL hd hΩ ΓD u = partialBoundaryTraceL hd hΩ ΓD c₀ := Iff.rfl
/-- If `c₀ ≥ 0` a.e. on `Ω`, then `c₀` itself belongs to `AdmissibleConc hd hΩ ΓD c₀`. -/
theorem self_mem_admissibleConc (ΓD : Set (EuclideanSpace ℝ (Fin d))) {c₀ : W1p volume Ω 2}
    (hc₀ : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value c₀ x) :
    c₀ ∈ AdmissibleConc hd hΩ ΓD c₀ := ⟨hc₀, rfl⟩
/-- The difference of any two elements of `AdmissibleConc` belongs to `TestSubspace`. -/
theorem sub_mem_testSubspace_of_mem_admissibleConc {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {c₀ u v : W1p volume Ω 2} (hu : u ∈ AdmissibleConc hd hΩ ΓD c₀)
    (hv : v ∈ AdmissibleConc hd hΩ ΓD c₀) : u - v ∈ TestSubspace hd hΩ ΓD := by
  rw [mem_testSubspace_iff, map_sub, hu.2, hv.2, sub_self]
/-- `AdmissibleConc hd hΩ ΓD c₀` is convex in `W1p volume Ω 2`. -/
theorem convex_admissibleConc (ΓD : Set (EuclideanSpace ℝ (Fin d))) (c₀ : W1p volume Ω 2) :
    Convex ℝ (AdmissibleConc hd hΩ ΓD c₀) := by
  rintro u ⟨hu0, hutr⟩ v ⟨hv0, hvtr⟩ a b ha hb hab
  refine ⟨?_, by rw [map_add, map_smul, map_smul, hutr, hvtr, ← add_smul, hab, one_smul]⟩
  filter_upwards [value_add_ae (a • u) (b • v), value_smul_ae a u, value_smul_ae b v, hu0, hv0]
    with x h1 h2 h3 hx hy; rw [h1, h2, h3]; positivity
private theorem ae_nonneg_iff_posPart_eq_self (u : W1p volume Ω 2) :
    (∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value u x) ↔ W1p.posPart (by norm_num) u = u := by
  refine ⟨W1p.posPart_eq_self_of_ae_nonneg (by norm_num), fun h ↦ ?_⟩
  have hv : (W1p.value u : _ → ℝ) =ᵐ[volume.restrict ↑Ω] Lp.posPart (W1p.value u) :=
    EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ))
      (by conv_lhs => rw [← h, W1p.value_posPart]))
  exact (hv.trans (Lp.coeFn_posPart (W1p.value u))).mono fun _ hx ↦ hx.symm ▸ le_max_right _ _
/-- `AdmissibleConc hd hΩ ΓD c₀` is norm-closed in `W1p volume Ω 2`. -/
theorem isClosed_admissibleConc (ΓD : Set (EuclideanSpace ℝ (Fin d))) (c₀ : W1p volume Ω 2) :
    IsClosed (AdmissibleConc hd hΩ ΓD c₀) := by
  have heq : AdmissibleConc hd hΩ ΓD c₀ = {u | W1p.posPart (by norm_num) u = u} ∩
      {u | partialBoundaryTraceL hd hΩ ΓD u = partialBoundaryTraceL hd hΩ ΓD c₀} := by
    ext u; simp [AdmissibleConc, ae_nonneg_iff_posPart_eq_self]
  rw [heq]; exact (isClosed_eq (W1p.continuous_posPart (by norm_num)) continuous_id).inter
    (isClosed_eq (partialBoundaryTraceL hd hΩ ΓD).continuous continuous_const)
/-- The Euclidean frontier trace commutes with Sobolev positive truncation `W1p.posPart`. -/
theorem frontierTraceEuclidL_posPart (u : W1p volume Ω 2) :
    frontierTraceEuclidL hd hΩ (W1p.posPart (by norm_num) u) =
      Lp.posPart (frontierTraceEuclidL hd hΩ u) := by
  refine (denseRange_restrict_testFunction hd hΩ).induction_on u
    (isClosed_eq ((frontierTraceEuclidL hd hΩ).continuous.comp
      (W1p.continuous_posPart (by norm_num)))
      (Lp.continuous_posPart.comp (frontierTraceEuclidL hd hΩ).continuous)) fun φ ↦ ?_
  set uφ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have huφ_tr := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ φ.continuous.continuousOn
    (W1p.value_restrictL_ofTestFunctionₗ_ae (U := Ω) (p := 2) le_top φ)
  have hpos_val : W1p.value (W1p.posPart (by norm_num) uφ) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ max (φ x) 0 := by
    rw [W1p.value_posPart]; filter_upwards [Lp.coeFn_posPart (W1p.value uφ),
      W1p.value_restrictL_ofTestFunctionₗ_ae (U := Ω) (p := 2) le_top φ] with x h1 h2; rw [h1, h2]
  refine Lp.ext ((frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
    (φ.continuous.max continuous_const).continuousOn hpos_val).trans ?_)
  filter_upwards [Lp.coeFn_posPart (frontierTraceEuclidL hd hΩ uφ), huφ_tr] with x h1 h2
  rw [h1, h2]
/-- `partialBoundaryTraceL` commutes with Sobolev positive truncation `W1p.posPart`. -/
theorem partialBoundaryTraceL_posPart (ΓD : Set (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    partialBoundaryTraceL hd hΩ ΓD (W1p.posPart (by norm_num) u) =
      Lp.posPart (partialBoundaryTraceL hd hΩ ΓD u) := by
  refine Lp.ext ?_
  filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ ΓD (W1p.posPart (by norm_num) u),
    ae_restrict_of_ae (frontierTraceEuclidL_posPart hd hΩ u ▸
      Lp.coeFn_posPart (frontierTraceEuclidL hd hΩ u)),
    Lp.coeFn_posPart (partialBoundaryTraceL hd hΩ ΓD u),
    partialBoundaryTraceL_ae_eq hd hΩ ΓD u] with x h1 h2 h3 h4; rw [h1, h2, h3, h4]
/-- Stampacchia boundary compatibility: if `c₀ ≥ 0` a.e. on `Ω` and `u` matches `c₀` on `ΓD`, then
`u⁺ ∈ AdmissibleConc hd hΩ ΓD c₀`. -/
theorem posPart_mem_admissibleConc (ΓD : Set (EuclideanSpace ℝ (Fin d))) {c₀ u : W1p volume Ω 2}
    (hc₀ : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value c₀ x)
    (hutr : partialBoundaryTraceL hd hΩ ΓD u = partialBoundaryTraceL hd hΩ ΓD c₀) :
    W1p.posPart (by norm_num) u ∈ AdmissibleConc hd hΩ ΓD c₀ :=
  ⟨(W1p.value_posPart (by norm_num) u ▸ Lp.coeFn_posPart (W1p.value u)).mono fun _ hx ↦
      hx.symm ▸ le_max_right _ _,
    by rw [partialBoundaryTraceL_posPart, hutr, ← partialBoundaryTraceL_posPart,
      W1p.posPart_eq_self_of_ae_nonneg (by norm_num) hc₀]⟩
end VariationalSetup
/-! ### Steady-state energy functional, minimizers, and weak solutions -/
section EnergySetup
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
/-- Steady-state nutrient energy `ℰ[u] = ∫_Ω (D_Γ/2 * ‖∇u‖² + χ_{ΩPlus} * Λ_+(u))`. -/
def steadyEnergy (d₀ : ℝ) (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient u x‖ ^ 2 +
      ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x)
/-- Unfolds `steadyEnergy`. -/
theorem steadyEnergy_def (d₀ : ℝ) (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    steadyEnergy d₀ ΩPlus u = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient u x‖ ^ 2 +
        ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x) := by rfl
private theorem integrable_grad_jumpDiffusion (d₀ : ℝ) {ΩPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hΩPlus : MeasurableSet ΩPlus) (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set _)) := by
  refine ((L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient v)).norm.const_mul
    (max |d₀| 1)).mono' ((measurable_jumpDiffusion d₀ hΩPlus).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (W1p.gradient u)).inner (Lp.aestronglyMeasurable (W1p.gradient v))))
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hx : x ∈ ΩPlus <;> simp [hx]
private theorem integrable_grad_sq_jumpDiffusion (d₀ : ℝ) {ΩPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hΩPlus : MeasurableSet ΩPlus) (u : W1p volume Ω 2) :
    Integrable (fun x ↦ jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (Ω : Set _)) :=
  ((integrable_grad_jumpDiffusion d₀ hΩPlus u u).const_mul (1 / 2)).congr
    (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_self_eq_norm_sq]; ring)
private theorem integrable_indicator_monodPotentialClamp {ΩPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hΩPlus : MeasurableSet ΩPlus) (u : W1p volume Ω 2) :
    Integrable (fun x ↦ ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x)
      (volume.restrict (Ω : Set _)) := by
  have hcont : Continuous monodPotentialClamp :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_monodPotentialClamp t).continuousAt
  refine ((Lp.memLp (W1p.value u)).integrable_sq.div_const 2).mono'
    ((hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.value u))).indicator hΩPlus)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ ΩPlus
  · rw [indicator_of_mem hx, Real.norm_of_nonneg (monodPotentialClamp_nonneg _)]
    rcases le_or_gt (W1p.value u x) 0 with hs | hs
    · rw [monodPotentialClamp_of_nonpos hs]; positivity
    · rw [monodPotentialClamp_of_nonneg hs.le]; exact monodPotential_le_sq_div_two hs.le
  · rw [indicator_of_notMem hx, norm_zero]; positivity
private theorem integrable_indicator_monodRate_mul
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {ΩPlus : Set (EuclideanSpace ℝ (Fin d))} (hΩPlus : MeasurableSet ΩPlus) {c : W1p volume Ω 2}
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value c x) (ξ : W1p volume Ω 2) :
    Integrable (fun x ↦ ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value ξ x) x)
      (volume.restrict (Ω : Set _)) := by
  refine (((Lp.memLp (W1p.value ξ)).integrable one_le_two).norm).mono'
    (((continuous_monodRateClamp.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.value c))).mul
      (Lp.aestronglyMeasurable (W1p.value ξ))).indicator hΩPlus |>.congr (hc.mono fun x hcx ↦ by
        by_cases hx : x ∈ ΩPlus <;> simp [hx, monodRateClamp_of_nonneg hcx]))
    (hc.mono fun x hcx ↦ ?_)
  by_cases hx : x ∈ ΩPlus
  · rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_monodRate_le_one hcx)
  · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
private theorem integrable_energyIntegrand (d₀ : ℝ) {ΩPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hΩPlus : MeasurableSet ΩPlus) (u : W1p volume Ω 2) :
    Integrable (fun x ↦ jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient u x‖ ^ 2 +
      ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x)
      (volume.restrict (Ω : Set _)) :=
  ((integrable_grad_sq_jumpDiffusion d₀ hΩPlus u).add
    (integrable_indicator_monodPotentialClamp hΩPlus u)).congr (Eventually.of_forall fun _ ↦ rfl)
/-- Integrability of the weak-formulation integrand for nonnegative `c ∈ W1p volume Ω 2`. -/
theorem integrable_weakIntegrand
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (d₀ : ℝ) {ΩPlus : Set (EuclideanSpace ℝ (Fin d))} (hΩPlus : MeasurableSet ΩPlus)
    {c : W1p volume Ω 2} (hc : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value c x)
    (ξ : W1p volume Ω 2) :
    Integrable (fun x ↦ jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x, W1p.gradient ξ x⟫_ℝ +
      ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value ξ x) x)
      (volume.restrict (Ω : Set _)) :=
  ((integrable_grad_jumpDiffusion d₀ hΩPlus c ξ).add
    (integrable_indicator_monodRate_mul hΩPlus hc ξ)).congr (Eventually.of_forall fun _ ↦ rfl)
/-- For `0 ≤ d₀`, `steadyEnergy d₀ ΩPlus u` is nonnegative. -/
theorem steadyEnergy_nonneg {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) : 0 ≤ steadyEnergy d₀ ΩPlus u := by
  rw [steadyEnergy_def]; refine integral_nonneg fun x ↦ add_nonneg (mul_nonneg ?_ (sq_nonneg _)) ?_
  · linarith [le_min hd₀ zero_le_one, min_le_jumpDiffusion d₀ ΩPlus x]
  · by_cases hx : x ∈ ΩPlus <;> simp [hx, monodPotentialClamp_nonneg]
/-- On `AdmissibleConc`, `steadyEnergy` agrees with the unclamped Monod potential integral. -/
theorem steadyEnergy_eq_unclamped_of_mem_admissibleConc (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (d₀ : ℝ)
    (ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))) {c₀ u : W1p volume Ω 2}
    (hu : u ∈ AdmissibleConc hd hΩ ΓD c₀) :
    steadyEnergy d₀ ΩPlus u = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient u x‖ ^ 2 +
        ΩPlus.indicator (fun _ ↦ monodPotential (W1p.value u x)) x) := by
  rw [steadyEnergy_def]; refine integral_congr_ae (hu.1.mono fun x hx ↦ ?_)
  by_cases hxP : x ∈ ΩPlus <;> simp [hxP, monodPotentialClamp_of_nonneg hx]
/-- Positive truncation `u ↦ u⁺` does not increase `steadyEnergy` for `0 ≤ d₀`. -/
theorem steadyEnergy_posPart_le {d₀ : ℝ} (hd₀ : 0 ≤ d₀) {ΩPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hΩPlus : MeasurableSet ΩPlus) (u : W1p volume Ω 2) :
    steadyEnergy d₀ ΩPlus (W1p.posPart (by norm_num) u) ≤ steadyEnergy d₀ ΩPlus u := by
  rw [steadyEnergy_def, steadyEnergy_def]
  refine integral_mono_ae (integrable_energyIntegrand d₀ hΩPlus _)
    (integrable_energyIntegrand d₀ hΩPlus u) ?_
  filter_upwards [W1p.gradient_posPart_ae (by norm_num) u,
    W1p.value_posPart (by norm_num) u ▸ Lp.coeFn_posPart (W1p.value u)] with x hg hv
  have hjd : 0 ≤ jumpDiffusion d₀ ΩPlus x / 2 :=
    by linarith [le_min hd₀ zero_le_one, min_le_jumpDiffusion d₀ ΩPlus x]
  have hgnorm : ‖W1p.gradient (W1p.posPart (by norm_num) u) x‖ ^ 2 ≤ ‖W1p.gradient u x‖ ^ 2 := by
    rw [hg]; by_cases hpos : 0 < W1p.value u x <;> simp [hpos]
  have hpot : ΩPlus.indicator (fun _ ↦
        monodPotentialClamp (W1p.value (W1p.posPart (by norm_num) u) x)) x =
      ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x := by
    rw [hv]; by_cases hxP : x ∈ ΩPlus <;> simp [hxP, monodPotentialClamp_def]
  linarith [mul_le_mul_of_nonneg_left hgnorm hjd]
/-- Extended-domain (`𝒜̃ = {u > -1 a.e.}`) truncation monotonicity: whenever `u > -1` a.e. on `Ω`
and the unclamped Monod potential term is integrable, `steadyEnergy d₀ ΩPlus u⁺` is at most the
unclamped energy of `u`. -/
theorem steadyEnergy_posPart_le_unclamped {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    {ΩPlus : Set (EuclideanSpace ℝ (Fin d))} (hΩPlus : MeasurableSet ΩPlus) {u : W1p volume Ω 2}
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), -1 < W1p.value u x)
    (hint : Integrable (fun x ↦ ΩPlus.indicator (fun _ ↦ monodPotential (W1p.value u x)) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    steadyEnergy d₀ ΩPlus (W1p.posPart (by norm_num) u) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient u x‖ ^ 2 +
          ΩPlus.indicator (fun _ ↦ monodPotential (W1p.value u x)) x) := by
  refine (steadyEnergy_posPart_le hd₀ hΩPlus u).trans ?_; rw [steadyEnergy_def]
  refine integral_mono_ae (integrable_energyIntegrand d₀ hΩPlus u)
    (((integrable_grad_sq_jumpDiffusion d₀ hΩPlus u).add hint).congr
      (Eventually.of_forall fun _ ↦ rfl)) (hu.mono fun x hx ↦ ?_)
  have hpot : ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x ≤
      ΩPlus.indicator (fun _ ↦ monodPotential (W1p.value u x)) x := by
    by_cases hxP : x ∈ ΩPlus
    · simp only [indicator_of_mem hxP, monodPotentialClamp_def]; exact monodPotential_max_zero_le hx
    · simp [hxP]
  linarith
/-- On any bounded open set `Ω`, `steadyEnergy d₀ ΩPlus` is continuous in the `H¹(Ω)` norm. -/
theorem continuous_steadyEnergy (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (d₀ : ℝ)
    {ΩPlus : Set (EuclideanSpace ℝ (Fin d))} (hΩPlus : MeasurableSet ΩPlus) :
    Continuous (steadyEnergy (Ω := Ω) d₀ ΩPlus) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
  set M := max |d₀| 1; set V := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
  have hlip : ∀ u v : W1p volume Ω 2, |steadyEnergy d₀ ΩPlus v - steadyEnergy d₀ ΩPlus u| ≤
      (M / 2 * ‖v + u‖ + √V) * ‖v - u‖ := fun u v ↦ by
    rw [steadyEnergy_def, steadyEnergy_def, ← integral_sub
      (integrable_energyIntegrand d₀ hΩPlus v) (integrable_energyIntegrand d₀ hΩPlus u)]
    have hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set _),
        ‖(jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient v x‖ ^ 2 +
            ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value v x)) x) -
          (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient u x‖ ^ 2 +
            ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x)‖ ≤
          M / 2 * (‖W1p.gradient (v + u) x‖ * ‖W1p.gradient (v - u) x‖) +
            ‖W1p.value (v - u) x‖ := by
      filter_upwards [gradient_add_ae v u, gradient_sub_ae v u, value_sub_ae v u]
        with x ha hs hv_s
      have hjd : |jumpDiffusion d₀ ΩPlus x| ≤ M := by by_cases hx : x ∈ ΩPlus <;> simp [hx, M]
      have hgsq : |‖W1p.gradient v x‖ ^ 2 - ‖W1p.gradient u x‖ ^ 2| ≤
          ‖W1p.gradient (v + u) x‖ * ‖W1p.gradient (v - u) x‖ := by
        have hdiff : ‖W1p.gradient v x‖ ^ 2 - ‖W1p.gradient u x‖ ^ 2 =
            ⟪W1p.gradient v x + W1p.gradient u x, W1p.gradient v x - W1p.gradient u x⟫_ℝ := by
          rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, real_inner_comm (W1p.gradient u x)]; ring
        rw [hdiff, ha, hs]; exact abs_real_inner_le_norm _ _
      have hpot : |ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value v x)) x -
          ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x| ≤
          ‖W1p.value (v - u) x‖ := by
        rw [hv_s, Real.norm_eq_abs]; by_cases hx : x ∈ ΩPlus
        · simp only [indicator_of_mem hx]; exact abs_monodPotentialClamp_sub_le _ _
        · simp [hx]
      rw [Real.norm_eq_abs, show (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient v x‖ ^ 2 +
            ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value v x)) x) -
          (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient u x‖ ^ 2 +
            ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x) =
          jumpDiffusion d₀ ΩPlus x / 2 * (‖W1p.gradient v x‖ ^ 2 - ‖W1p.gradient u x‖ ^ 2) +
          (ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value v x)) x -
            ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ hpot); rw [abs_mul, abs_div, abs_two]
      exact mul_le_mul (div_le_div_of_nonneg_right hjd zero_le_two) hgsq (abs_nonneg _)
        (by positivity)
    have hint_g := (Lp.memLp (W1p.gradient (v + u))).norm.integrable_mul
      (Lp.memLp (W1p.gradient (v - u))).norm
    have hint_v := ((Lp.memLp (W1p.value (v - u))).integrable one_le_two).norm
    have hgu2 : MemLp (W1p.gradient (v + u)) (ENNReal.ofReal 2) (volume.restrict (Ω : Set _)) := by
      simpa using Lp.memLp (W1p.gradient (v + u))
    have hgs2 : MemLp (W1p.gradient (v - u)) (ENNReal.ofReal 2) (volume.restrict (Ω : Set _)) := by
      simpa using Lp.memLp (W1p.gradient (v - u))
    have hvs2 : MemLp (W1p.value (v - u)) (ENNReal.ofReal 2) (volume.restrict (Ω : Set _)) := by
      simpa using Lp.memLp (W1p.value (v - u))
    have hg_cs : (∫ x in (Ω : Set _), ‖W1p.gradient (v + u) x‖ * ‖W1p.gradient (v - u) x‖) ≤
        ‖W1p.gradient (v + u)‖ * ‖W1p.gradient (v - u)‖ := by
      simpa only [Real.rpow_two, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)] using
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hgu2 hgs2
    have hv_cs : (∫ x in (Ω : Set _), ‖W1p.value (v - u) x‖) ≤ √V * ‖W1p.value (v - u)‖ := by
      have hv_sq : (∫ x in (Ω : Set _), ‖W1p.value (v - u) x‖ ^ 2) = ‖W1p.value (v - u)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)
      simpa only [norm_one, one_mul, one_pow, Real.one_rpow, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real, Real.rpow_two, hv_sq, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (norm_nonneg _), V] using
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (memLp_const (1 : ℝ)) hvs2
    have h1 := ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      (integral_mono_ae (((integrable_energyIntegrand d₀ hΩPlus v).sub
        (integrable_energyIntegrand d₀ hΩPlus u)).norm.congr (Eventually.of_forall fun _ ↦ rfl))
        (((hint_g.const_mul (M / 2)).add hint_v).congr (Eventually.of_forall fun _ ↦ rfl)) hpoint)
    have hsum : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((fun x ↦ M / 2 * (‖W1p.gradient (v + u) x‖ * ‖W1p.gradient (v - u) x‖)) +
            fun x ↦ ‖W1p.value (v - u) x‖) x) =
        M / 2 * (∫ x in (Ω : Set _), ‖W1p.gradient (v + u) x‖ * ‖W1p.gradient (v - u) x‖) +
          ∫ x in (Ω : Set _), ‖W1p.value (v - u) x‖ := by
      have hadd := integral_add (hint_g.const_mul (M / 2)) hint_v; rwa [integral_const_mul] at hadd
    replace h1 := h1.trans_eq hsum; have hM : 0 ≤ M / 2 := by positivity
    have hgu := W1p.norm_gradient_le (v + u); have hgs := W1p.norm_gradient_le (v - u)
    have hvs := W1p.norm_value_le (v - u)
    exact h1.trans ((by gcongr : _ ≤ M / 2 * (‖W1p.gradient (v + u)‖ * ‖W1p.gradient (v - u)‖) +
      √V * ‖W1p.value (v - u)‖).trans ((by gcongr : _ ≤ M / 2 * (‖v + u‖ * ‖v - u‖) +
        √V * ‖v - u‖).trans_eq (by ring)))
  rw [continuous_iff_continuousAt]; intro u; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun v ↦ by simpa [Real.norm_eq_abs] using hlip u v) ?_
  simpa using (show Continuous fun v : W1p volume Ω 2 ↦ (M / 2 * ‖v + u‖ + √V) * ‖v - u‖ from
    ((continuous_const.mul (continuous_id.add continuous_const).norm).add continuous_const).mul
      (continuous_id.sub continuous_const).norm).tendsto u
/-- `c` minimizes `steadyEnergy d₀ ΩPlus` over `AdmissibleConc hd hΩ ΓD c₀`. -/
def IsSteadyMinimizer (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (d₀ : ℝ)
    (ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))) (c₀ c : W1p volume Ω 2) : Prop :=
  c ∈ AdmissibleConc hd hΩ ΓD c₀ ∧
    ∀ u ∈ AdmissibleConc hd hΩ ΓD c₀, steadyEnergy d₀ ΩPlus c ≤ steadyEnergy d₀ ΩPlus u
/-- Unfolds `IsSteadyMinimizer`. -/
theorem isSteadyMinimizer_iff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (d₀ : ℝ)
    (ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))) (c₀ c : W1p volume Ω 2) :
    IsSteadyMinimizer hd hΩ d₀ ΩPlus ΓD c₀ c ↔ c ∈ AdmissibleConc hd hΩ ΓD c₀ ∧
      ∀ u ∈ AdmissibleConc hd hΩ ΓD c₀, steadyEnergy d₀ ΩPlus c ≤ steadyEnergy d₀ ΩPlus u := Iff.rfl
/-- `c` is a weak solution of the steady-state reaction-diffusion boundary-value problem on `Ω`. -/
def IsSteadyWeakSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (d₀ : ℝ)
    (ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))) (c₀ c : W1p volume Ω 2) : Prop :=
  c ∈ AdmissibleConc hd hΩ ΓD c₀ ∧ ∀ ξ ∈ TestSubspace hd hΩ ΓD,
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x, W1p.gradient ξ x⟫_ℝ +
        ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value ξ x) x) = 0
/-- Unfolds `IsSteadyWeakSolution`. -/
theorem isSteadyWeakSolution_iff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (d₀ : ℝ)
    (ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))) (c₀ c : W1p volume Ω 2) :
    IsSteadyWeakSolution hd hΩ d₀ ΩPlus ΓD c₀ c ↔
      c ∈ AdmissibleConc hd hΩ ΓD c₀ ∧ ∀ ξ ∈ TestSubspace hd hΩ ΓD,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x, W1p.gradient ξ x⟫_ℝ +
            ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value ξ x) x) = 0 := Iff.rfl
end EnergySetup
/-! ### Partial-boundary Poincaré, coercivity, unique minimizer, and `(i) ↔ (ii)` -/
section MinimizerAndEulerLagrange
variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
/-- Rellich--Kondrachov compactness of `W^{1,2}(Ω) → L²(Ω)` on a bounded Lipschitz domain. -/
private theorem isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  obtain ⟨L, hLD, hbdd'⟩ := PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'Ω : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    e.toEquiv.image_eq_preimage_symm _
  have hK' : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω') (p := 2)) :=
    W1p.isCompactOperator_valueL_of_isLipschitzDomainWith hLD hbdd'
  have hmp : MeasurePreserving (PDE.euclideanSplitEquiv hd)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set _)) := by
    have h1 := (PDE.measurePreserving_euclideanSplitEquiv hd).restrict_preimage
      Ω'.isOpen.measurableSet
    have hpre : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
        (PDE.euclideanSplitEquiv hd) ⁻¹' (Ω' : Set _) :=
      ((PDE.euclideanSplitEquiv hd).injective.preimage_image _).symm
    rwa [hpre.symm] at h1
  let pullL : W1p volume Ω 2 →L[ℝ] W1p volume Ω' 2 := W1p.compAffineIsometryEquivL e.symm hΩ'Ω
  let pushLpL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (PDE.euclideanSplitEquiv hd)
    hmp).toContinuousLinearMap
  have hfactor : W1p.valueL (mu := volume) (Omega := Ω) (p := 2) =
      pushLpL.comp ((W1p.valueL (mu := volume) (Omega := Ω') (p := 2)).comp pullL) := by
    ext u; simp only [ContinuousLinearMap.comp_apply, W1p.valueL_apply]
    filter_upwards [Lp.coeFn_compMeasurePreserving (W1p.value (pullL u)) hmp,
      hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae e.symm hΩ'Ω u)]
      with x hx1 hx2
    rw [show (pushLpL (W1p.value (pullL u))) x =
        (Lp.compMeasurePreserving (PDE.euclideanSplitEquiv hd) hmp (W1p.value (pullL u))) x
        from rfl,
      hx1, Function.comp_apply, hx2]
    exact congrArg (W1p.value u) (e.symm_apply_apply x).symm
  rw [hfactor]
  exact (hK'.comp_clm pullL).clm_comp pushLpL
/-- Partial-boundary Poincaré inequality on `TestSubspace`: when `Ω` is preconnected and
`euclideanSurfaceMeasure Ω ΓD > 0`, `∃ C > 0, ∀ ξ ∈ TestSubspace, ‖ξ‖² ≤ C * ‖∇ξ‖²`. -/
theorem exists_norm_sq_le_grad_sq_of_mem_testSubspace
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ TestSubspace hd hΩ ΓD, ‖ξ‖ ^ 2 ≤ C * ‖W1p.gradient ξ‖ ^ 2 := by
  have hK := isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ
  have hbound : ∀ u : W1p volume Ω 2, ‖u‖ ≤ (1 : ℝ) * ‖W1p.gradientL u‖ + ‖W1p.valueL u‖ :=
    fun u ↦ by rw [one_mul, W1p.gradientL_apply, W1p.valueL_apply, add_comm]; exact
      W1p.norm_le_norm_value_add_norm_gradient u
  have hdisj : Disjoint W1p.gradientL.ker (TestSubspace hd hΩ ΓD) := by
    rw [Submodule.disjoint_def]; intro u hgrad htr
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, W1p.gradientL_apply] at hgrad
    rw [mem_testSubspace_iff] at htr
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
    let ν := (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD
    have htr0 : (partialBoundaryTraceL hd hΩ ΓD u : _ → ℝ) =ᵐ[ν] 0 :=
      (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 ν ↦ (f : _ → ℝ)) htr)).trans
        (Lp.coeFn_zero ℝ 2 ν)
    have hc0_ae : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) =ᵐ[ν] 0 :=
      ((frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ continuousOn_const
        hc).symm.filter_mono (ae_mono Measure.restrict_le_self)).trans
        ((partialBoundaryTraceL_ae_eq hd hΩ ΓD u).symm.trans htr0)
    have hc0 : c = 0 := by
      by_contra hne_c; have hnull : ν univ = 0 := by simpa [hne_c] using ae_iff.mp hc0_ae
      rw [Measure.restrict_apply_univ] at hnull; exact hΓD.ne' hnull
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [hc, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hx hx0
    rw [← W1p.valueL_apply 0, map_zero, hx, hc0, hx0, Pi.zero_apply]
  obtain ⟨c, hc, hce⟩ := W1p.gradientL.exists_pos_mul_norm_le_of_compact_estimate (C := 1)
    hK hbound (isClosed_testSubspace hd hΩ ΓD) hdisj
  refine ⟨c⁻¹ ^ 2, by positivity, fun ξ hξ ↦ ?_⟩
  have h1 : ‖ξ‖ ≤ c⁻¹ * ‖W1p.gradient ξ‖ := by
    rw [← W1p.gradientL_apply, le_inv_mul_iff₀ hc]; exact hce ξ hξ
  exact (pow_le_pow_left₀ (norm_nonneg ξ) h1 2).trans_eq (mul_pow _ _ 2)
/-- Coercivity of `steadyEnergy` over `AdmissibleConc`: `∃ K₁ > 0, ∃ K₂, K₁ * ‖u‖² + K₂ ≤ ℰ[u]`. -/
theorem exists_steadyEnergy_coercive (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {d₀ : ℝ} (hd₀ : 0 < d₀) {ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΩPlus : MeasurableSet ΩPlus)
    (hΓD : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    (c₀ : W1p volume Ω 2) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, ∀ u ∈ AdmissibleConc hd hΩ ΓD c₀,
      K₁ * ‖u‖ ^ 2 + K₂ ≤ steadyEnergy d₀ ΩPlus u := by
  obtain ⟨Cp, hCp, hpoinc⟩ := exists_norm_sq_le_grad_sq_of_mem_testSubspace hd hΩ hconn hΓD
  set m := min d₀ 1; have hm : 0 < m := lt_min hd₀ zero_lt_one
  refine ⟨m / (8 * Cp), by positivity, -(m / (4 * Cp) * ‖c₀‖ ^ 2 + m / 2 * ‖c₀‖ ^ 2), fun u hu ↦ ?_⟩
  have hp := hpoinc (u - c₀) (by rw [mem_testSubspace_iff, map_sub, hu.2, sub_self])
  have hu_norm : ‖u‖ ^ 2 ≤ 2 * ‖u - c₀‖ ^ 2 + 2 * ‖c₀‖ ^ 2 := by
    have htri : ‖u‖ ≤ ‖u - c₀‖ + ‖c₀‖ := by simpa [sub_add_cancel] using norm_add_le (u - c₀) c₀
    nlinarith [pow_le_pow_left₀ (norm_nonneg u) htri 2, sq_nonneg (‖u - c₀‖ - ‖c₀‖)]
  have hg_sub : ‖W1p.gradient (u - c₀)‖ ^ 2 ≤ 2 * ‖W1p.gradient u‖ ^ 2 + 2 * ‖c₀‖ ^ 2 := by
    have htri : ‖W1p.gradient (u - c₀)‖ ≤ ‖W1p.gradient u‖ + ‖W1p.gradient c₀‖ :=
      W1p.gradient_sub u c₀ ▸ norm_sub_le _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, W1p.norm_gradient_le c₀,
      sq_nonneg (‖W1p.gradient u‖ - ‖W1p.gradient c₀‖), norm_nonneg c₀,
      norm_nonneg (W1p.gradient c₀)]
  have hE_lower : m / 2 * ‖W1p.gradient u‖ ^ 2 ≤ steadyEnergy d₀ ΩPlus u := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul, steadyEnergy_def]
    refine integral_mono_ae ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul _)
      (integrable_energyIntegrand d₀ hΩPlus u) (Eventually.of_forall fun x ↦ ?_)
    have hpot : 0 ≤ ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x := by
      by_cases hx : x ∈ ΩPlus <;> simp [hx, monodPotentialClamp_nonneg]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_jumpDiffusion d₀ ΩPlus x)
      zero_le_two) (sq_nonneg _)).trans (le_add_of_nonneg_right hpot)
  have h1 := mul_le_mul_of_nonneg_left hu_norm (by positivity : 0 ≤ m / (8 * Cp))
  have h2 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ m / (4 * Cp))
  have h2' : m / (4 * Cp) * (Cp * ‖W1p.gradient (u - c₀)‖ ^ 2) =
      m / 4 * ‖W1p.gradient (u - c₀)‖ ^ 2 := by field_simp [hCp.ne']
  have h3 := mul_le_mul_of_nonneg_left hg_sub (by positivity : 0 ≤ m / 4)
  linarith [show m / (8 * Cp) * (2 * ‖u - c₀‖ ^ 2 + 2 * ‖c₀‖ ^ 2) =
    m / (4 * Cp) * ‖u - c₀‖ ^ 2 + m / (4 * Cp) * ‖c₀‖ ^ 2 by ring,
    show m / 4 * (2 * ‖W1p.gradient u‖ ^ 2 + 2 * ‖c₀‖ ^ 2) =
      m / 2 * ‖W1p.gradient u‖ ^ 2 + m / 2 * ‖c₀‖ ^ 2 by ring]
/-- Quantitative strong midpoint convexity of `steadyEnergy` on `AdmissibleConc`. -/
theorem steadyEnergy_midpoint_add_norm_sub_sq_le
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) {d₀ : ℝ} (hd₀ : 0 < d₀)
    {ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΩPlus : MeasurableSet ΩPlus)
    (hΓD : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    (c₀ : W1p volume Ω 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u ∈ AdmissibleConc hd hΩ ΓD c₀, ∀ v ∈ AdmissibleConc hd hΩ ΓD c₀,
      steadyEnergy d₀ ΩPlus ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) + κ * ‖u - v‖ ^ 2 ≤
        (steadyEnergy d₀ ΩPlus u + steadyEnergy d₀ ΩPlus v) / 2 := by
  obtain ⟨Cp, hCp, hpoinc⟩ := exists_norm_sq_le_grad_sq_of_mem_testSubspace hd hΩ hconn hΓD
  set m := min d₀ 1; have hm : 0 < m := lt_min hd₀ zero_lt_one
  refine ⟨m / (8 * Cp), by positivity, fun u hu v hv ↦ ?_⟩
  let w := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hp := hpoinc (u - v) (sub_mem_testSubspace_of_mem_admissibleConc hd hΩ hu hv)
  have hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient w x‖ ^ 2 +
        ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value w x)) x) +
        m / 8 * ‖W1p.gradient (u - v) x‖ ^ 2 ≤
      ((jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient u x‖ ^ 2 +
          ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x) +
        (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient v x‖ ^ 2 +
          ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value v x)) x)) / 2 := by
    filter_upwards [gradient_add_ae ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • v),
      gradient_smul_ae (1 / 2 : ℝ) u, gradient_smul_ae (1 / 2 : ℝ) v, gradient_sub_ae u v,
      value_add_ae ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • v),
      value_smul_ae (1 / 2 : ℝ) u, value_smul_ae (1 / 2 : ℝ) v]
      with x hgw hg1 hg2 hgs hvw hv1 hv2
    let gu := W1p.gradient u x; let gv := W1p.gradient v x
    have hpar : ‖W1p.gradient w x‖ ^ 2 + ‖W1p.gradient (u - v) x‖ ^ 2 / 4 =
        (‖gu‖ ^ 2 + ‖gv‖ ^ 2) / 2 := by
      have h1 : W1p.gradient w x = (1 / 2 : ℝ) • (gu + gv) := by
        change W1p.gradient ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) x = _; rw [hgw, hg1, hg2, smul_add]
      rw [h1, hgs, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow]
      linarith [parallelogram_law_with_norm ℝ gu gv]
    have hpot : ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value w x)) x ≤
        (ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x +
          ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value v x)) x) / 2 := by
      by_cases hx : x ∈ ΩPlus
      · simp only [indicator_of_mem hx]; change monodPotentialClamp (W1p.value
          ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) x) ≤ _; rw [hvw, hv1, hv2]
        let ux := W1p.value u x; let vx := W1p.value v x; let mx := 1 / 2 * ux + 1 / 2 * vx
        linarith [monodRateClamp_mul_sub_le_monodPotentialClamp_sub mx ux,
          monodRateClamp_mul_sub_le_monodPotentialClamp_sub mx vx,
          show monodRateClamp mx * (ux - mx) + monodRateClamp mx * (vx - mx) = 0 by
            dsimp [mx]; ring]
      · simp [hx]
    nlinarith [min_le_jumpDiffusion d₀ ΩPlus x, sq_nonneg ‖W1p.gradient (u - v) x‖]
  have hint_w := integrable_energyIntegrand d₀ hΩPlus w
  have hint_u := integrable_energyIntegrand d₀ hΩPlus u
  have hint_v := integrable_energyIntegrand d₀ hΩPlus v
  have hint_sub := (Lp.memLp (W1p.gradient (u - v))).norm.integrable_sq.const_mul (m / 8)
  have hint_le : steadyEnergy d₀ ΩPlus w + m / 8 * ‖W1p.gradient (u - v)‖ ^ 2 ≤
      (steadyEnergy d₀ ΩPlus u + steadyEnergy d₀ ΩPlus v) / 2 := by
    rw [steadyEnergy_def, steadyEnergy_def, steadyEnergy_def,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul,
      ← integral_add hint_w hint_sub, ← integral_add hint_u hint_v, ← integral_div]
    exact integral_mono_ae ((hint_w.add hint_sub).congr (Eventually.of_forall fun _ ↦ rfl))
      (((hint_u.add hint_v).div_const 2).congr (Eventually.of_forall fun _ ↦ rfl)) hpoint
  have hkp := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ m / (8 * Cp))
  have hkp' : m / (8 * Cp) * (Cp * ‖W1p.gradient (u - v)‖ ^ 2) =
      m / 8 * ‖W1p.gradient (u - v)‖ ^ 2 := by field_simp [hCp.ne']
  linarith
/-- Existence and uniqueness of the steady-state energy minimizer in `AdmissibleConc`. -/
theorem existsUnique_steadyEnergy_minimizer
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) {d₀ : ℝ} (hd₀ : 0 < d₀)
    {ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΩPlus : MeasurableSet ΩPlus)
    (hΓD : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {c₀ : W1p volume Ω 2}
    (hc₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value c₀ x) :
    ∃! c, IsSteadyMinimizer hd hΩ d₀ ΩPlus ΓD c₀ c := by
  have hbdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨κ, hκ, hmid⟩ := steadyEnergy_midpoint_add_norm_sub_sq_le hd hΩ hconn hd₀ hΩPlus hΓD c₀
  set S := steadyEnergy d₀ ΩPlus '' AdmissibleConc hd hΩ ΓD c₀
  have hSne : S.Nonempty := ⟨_, c₀, self_mem_admissibleConc hd hΩ ΓD hc₀, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨u, -, rfl⟩; exact steadyEnergy_nonneg hd₀.le ΩPlus u⟩
  set β := sInf S
  choose u hu_mem hu_lt using fun n : ℕ ↦
    let ⟨_, ⟨u, hu, heq⟩, hy⟩ := Real.lt_sInf_add_pos hSne (by positivity : 0 < 1 / ((n : ℝ) + 1))
    (⟨u, hu, heq ▸ hy⟩ : ∃ u ∈ AdmissibleConc hd hΩ ΓD c₀,
      steadyEnergy d₀ ΩPlus u < β + 1 / ((n : ℝ) + 1))
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (κ * ε ^ 2)); refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_mid := convex_admissibleConc hd hΩ ΓD c₀ (hu_mem m) (hu_mem n)
      (a := 1 / 2) (b := 1 / 2) (by positivity) (by positivity) (by norm_num)
    have hβ_le := csInf_le hSbdd ⟨_, hm_mid, rfl⟩
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_le (α := ℝ)).mpr hm])
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_le (α := ℝ)).mpr hn])
    have hsq : κ * ‖u m - u n‖ ^ 2 < 1 / ((N : ℝ) + 1) :=
      by linarith [hmid (u m) (hu_mem m) (u n) (hu_mem n), hu_lt m, hu_lt n]
    have hNlt : 1 / ((N : ℝ) + 1) < κ * ε ^ 2 := (div_lt_iff₀ (by positivity)).mpr
      (mul_comm _ ((N : ℝ) + 1) ▸ (div_lt_iff₀ (by positivity)).mp (hN.trans (lt_add_one (N : ℝ))))
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left (hsq.trans hNlt) hκ.le)
  obtain ⟨c, hc_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hc_mem := (isClosed_admissibleConc hd hΩ ΓD c₀).mem_of_tendsto hc_tend
    (Eventually.of_forall hu_mem)
  have hβ_tend : Tendsto (fun n : ℕ ↦ β + 1 / ((n : ℝ) + 1)) atTop (𝓝 β) := by
    simpa [add_zero] using Tendsto.add (tendsto_const_nhds (x := β))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hc_eq : steadyEnergy d₀ ΩPlus c = β := tendsto_nhds_unique
    (((continuous_steadyEnergy hbdd d₀ hΩPlus).tendsto c).comp hc_tend)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hβ_tend
      (fun n ↦ csInf_le hSbdd ⟨u n, hu_mem n, rfl⟩) fun n ↦ (hu_lt n).le)
  have hc_min : IsSteadyMinimizer hd hΩ d₀ ΩPlus ΓD c₀ c :=
    ⟨hc_mem, fun w hw ↦ hc_eq ▸ csInf_le hSbdd ⟨w, hw, rfl⟩⟩
  refine ⟨c, hc_min, fun c' hc' ↦ ?_⟩
  have hm_ge := hc_min.2 _ (convex_admissibleConc hd hΩ ΓD c₀ hc'.1 hc_mem
    (a := 1 / 2) (b := 1 / 2) (by positivity) (by positivity) (by norm_num))
  have hzero : ‖c' - c‖ ^ 2 ≤ 0 :=
    by nlinarith [hm_ge, hmid c' hc'.1 c hc_mem, hc'.2 c hc_mem, hc_min.2 c' hc'.1]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))

/-- `(i) → (ii)`: every energy minimizer over `AdmissibleConc` is a weak solution. -/
theorem isSteadyWeakSolution_of_isSteadyMinimizer {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    {ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΩPlus : MeasurableSet ΩPlus)
    {c₀ c : W1p volume Ω 2} (hc : IsSteadyMinimizer hd hΩ d₀ ΩPlus ΓD c₀ c) :
    IsSteadyWeakSolution hd hΩ d₀ ΩPlus ΓD c₀ c := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
  refine ⟨hc.1, fun ξ hξ ↦ ?_⟩
  have hmin : ∀ t : ℝ, steadyEnergy d₀ ΩPlus c ≤ steadyEnergy d₀ ΩPlus (c + t • ξ) := fun t ↦ by
    have htr : partialBoundaryTraceL hd hΩ ΓD (c + t • ξ) =
        partialBoundaryTraceL hd hΩ ΓD c := by
      rw [map_add, map_smul, (mem_testSubspace_iff hd hΩ ΓD ξ).mp hξ, smul_zero, add_zero]
    have hpos := posPart_mem_admissibleConc hd hΩ ΓD hc.1.1 htr; rw [AdmissibleConc, hc.1.2] at hpos
    exact (hc.2 _ hpos).trans (steadyEnergy_posPart_le hd₀ hΩPlus (c + t • ξ))
  set A := ∫ x in (Ω : Set _), jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient c x‖ ^ 2
  set L := ∫ x in (Ω : Set _), jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x, W1p.gradient ξ x⟫_ℝ
  set B := ∫ x in (Ω : Set _), jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient ξ x‖ ^ 2
  have hgrad_poly : ∀ t : ℝ,
      (∫ x in (Ω : Set _), jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient (c + t • ξ) x‖ ^ 2) =
      A + t * L + t ^ 2 * B := fun t ↦ by
    have hae : (fun x ↦ jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient (c + t • ξ) x‖ ^ 2)
        =ᵐ[volume.restrict (Ω : Set _)] fun x ↦
          (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient c x‖ ^ 2 +
            t * (jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x, W1p.gradient ξ x⟫_ℝ)) +
          t ^ 2 * (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient ξ x‖ ^ 2) := by
      filter_upwards [gradient_add_ae c (t • ξ), gradient_smul_ae t ξ] with x h1 h2
      rw [h1, h2, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hint_cl := ((integrable_grad_sq_jumpDiffusion d₀ hΩPlus c).add
      ((integrable_grad_jumpDiffusion d₀ hΩPlus c ξ).const_mul t)).congr
      (Eventually.of_forall fun _ ↦ rfl)
    have hsum : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient c x‖ ^ 2 +
              t * (jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x, W1p.gradient ξ x⟫_ℝ)) +
            t ^ 2 * (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient ξ x‖ ^ 2))) =
        A + t * L + t ^ 2 * B := by
      have h12 := (integral_add hint_cl
        ((integrable_grad_sq_jumpDiffusion d₀ hΩPlus ξ).const_mul (t ^ 2))).trans
        (congrArg (· + _) (integral_add (integrable_grad_sq_jumpDiffusion d₀ hΩPlus c)
          ((integrable_grad_jumpDiffusion d₀ hΩPlus c ξ).const_mul t)))
      simpa [A, L, B, integral_const_mul] using h12
    exact (integral_congr_ae hae).trans hsum
  let F (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value c x + t * W1p.value ξ x)) x
  let F' (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ΩPlus.indicator (fun _ ↦ monodRateClamp (W1p.value c x + t * W1p.value ξ x) * W1p.value ξ x) x
  have hpot_ae (t : ℝ) : (fun x ↦
      ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value (c + t • ξ) x)) x) =ᵐ[
        volume.restrict (Ω : Set _)] F t := by
    filter_upwards [value_add_ae c (t • ξ), value_smul_ae t ξ] with x h1 h2
    by_cases hx : x ∈ ΩPlus
    · simp only [F, indicator_of_mem hx, h1, h2]
    · simp [F, hx]
  have hF_deriv : HasDerivAt (fun t ↦ ∫ x in (Ω : Set _), F t x)
      (∫ x in (Ω : Set _), F' 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball (0 : ℝ) 1)
      (bound := fun x ↦ ‖W1p.value ξ x‖) (ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun t ↦ (integrable_indicator_monodPotentialClamp hΩPlus
        (c + t • ξ)).aestronglyMeasurable.congr (hpot_ae t))
      (by simpa [F, zero_mul, add_zero] using integrable_indicator_monodPotentialClamp hΩPlus c)
      (((continuous_monodRateClamp.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable
        (W1p.value c)).add ((Lp.aestronglyMeasurable (W1p.value ξ)).const_mul 0))).mul
        (Lp.aestronglyMeasurable (W1p.value ξ))).indicator hΩPlus) ?_
      ((Lp.memLp (W1p.value ξ)).integrable one_le_two).norm ?_).2
    · refine Eventually.of_forall fun x t _ ↦ ?_; by_cases hx : x ∈ ΩPlus
      · simp only [F', indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (monodRateClamp_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (monodRateClamp_lt_one _).le
      · simp [F', hx]
    · refine Eventually.of_forall fun x t _ ↦ ?_; by_cases hx : x ∈ ΩPlus
      · simp only [F, F', indicator_of_mem hx]; exact (hasDerivAt_monodPotentialClamp _).comp t
          (by simpa using ((hasDerivAt_id t).mul_const (W1p.value ξ x)).const_add (W1p.value c x))
      · simp only [F, F', indicator_of_notMem hx]; exact hasDerivAt_const t 0
  have hpoly_deriv : HasDerivAt (fun t : ℝ ↦ A + t * L + t ^ 2 * B) L 0 := by
    simpa [add_zero] using (((hasDerivAt_id (0 : ℝ)).mul_const L).const_add A).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const B)
  have htot_eq : (fun t : ℝ ↦ steadyEnergy d₀ ΩPlus (c + t • ξ)) =
      fun t : ℝ ↦ (A + t * L + t ^ 2 * B) + ∫ x in (Ω : Set _), F t x := by
    ext t; rw [steadyEnergy_def, integral_add (integrable_grad_sq_jumpDiffusion d₀ hΩPlus
      (c + t • ξ)) (integrable_indicator_monodPotentialClamp hΩPlus (c + t • ξ)), hgrad_poly t,
      integral_congr_ae (hpot_ae t)]
  have hzero : L + ∫ x in (Ω : Set _), F' 0 x = 0 :=
    (htot_eq ▸ (hpoly_deriv.fun_add hF_deriv)).deriv ▸
      (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t ↦ by simpa using hmin t))
  have hF'0_eq : (∫ x in (Ω : Set _), F' 0 x) =
      ∫ x in (Ω : Set _), ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value ξ x) x :=
    integral_congr_ae (hc.1.1.mono fun x hcx ↦ by
      by_cases hx : x ∈ ΩPlus <;> simp [F', hx, monodRateClamp_of_nonneg hcx])
  rwa [hF'0_eq, ← integral_add (integrable_grad_jumpDiffusion d₀ hΩPlus c ξ)
    (integrable_indicator_monodRate_mul hΩPlus hc.1.1 ξ)] at hzero
/-- `(ii) → (i)`: every weak solution in `AdmissibleConc` minimizes `steadyEnergy`. -/
theorem isSteadyMinimizer_of_isSteadyWeakSolution {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    {ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΩPlus : MeasurableSet ΩPlus)
    {c₀ c : W1p volume Ω 2} (hc : IsSteadyWeakSolution hd hΩ d₀ ΩPlus ΓD c₀ c) :
    IsSteadyMinimizer hd hΩ d₀ ΩPlus ΓD c₀ c := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
  refine ⟨hc.1, fun u hu ↦ ?_⟩; set ξ := u - c
  have hweak := hc.2 ξ (sub_mem_testSubspace_of_mem_admissibleConc hd hΩ hu hc.1)
  have hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x, W1p.gradient ξ x⟫_ℝ +
        ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value ξ x) x ≤
      (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient u x‖ ^ 2 +
          ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x) -
        (jumpDiffusion d₀ ΩPlus x / 2 * ‖W1p.gradient c x‖ ^ 2 +
          ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value c x)) x) := by
    filter_upwards [hc.1.1, gradient_sub_ae u c, value_sub_ae u c] with x hcx hg hv
    have hjd : 0 ≤ jumpDiffusion d₀ ΩPlus x :=
      by linarith [le_min hd₀ zero_le_one, min_le_jumpDiffusion d₀ ΩPlus x]
    have hg_ineq : ⟪W1p.gradient c x, W1p.gradient ξ x⟫_ℝ ≤
        (‖W1p.gradient u x‖ ^ 2 - ‖W1p.gradient c x‖ ^ 2) / 2 := by
      rw [show ξ = u - c from rfl, hg, inner_sub_right, real_inner_self_eq_norm_sq]
      linarith [norm_sub_sq_real (W1p.gradient c x) (W1p.gradient u x),
        sq_nonneg ‖W1p.gradient c x - W1p.gradient u x‖]
    have hpot_ineq : ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value ξ x) x ≤
        ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value u x)) x -
          ΩPlus.indicator (fun _ ↦ monodPotentialClamp (W1p.value c x)) x := by
      by_cases hx : x ∈ ΩPlus
      · simp only [indicator_of_mem hx, ← monodRateClamp_of_nonneg hcx]
        rw [show ξ = u - c from rfl, hv]
        exact monodRateClamp_mul_sub_le_monodPotentialClamp_sub _ _
      · simp [hx]
    nlinarith [mul_le_mul_of_nonneg_left hg_ineq hjd]
  have hint_le : (∫ x in (Ω : Set _),
        (jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x, W1p.gradient ξ x⟫_ℝ +
          ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value ξ x) x)) ≤
      steadyEnergy d₀ ΩPlus u - steadyEnergy d₀ ΩPlus c := by
    rw [steadyEnergy_def, steadyEnergy_def, ← integral_sub
      (integrable_energyIntegrand d₀ hΩPlus u) (integrable_energyIntegrand d₀ hΩPlus c)]
    exact integral_mono_ae (integrable_weakIntegrand d₀ hΩPlus hc.1.1 ξ)
      (((integrable_energyIntegrand d₀ hΩPlus u).sub
        (integrable_energyIntegrand d₀ hΩPlus c)).congr (Eventually.of_forall fun _ ↦ rfl)) hpoint
  linarith
/-- Uniqueness of weak solutions in `AdmissibleConc`. -/
theorem eq_of_isSteadyWeakSolution (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {d₀ : ℝ} (hd₀ : 0 < d₀) {ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΩPlus : MeasurableSet ΩPlus)
    (hΓD : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {c₀ c₁ c₂ : W1p volume Ω 2} (hc₁ : IsSteadyWeakSolution hd hΩ d₀ ΩPlus ΓD c₀ c₁)
    (hc₂ : IsSteadyWeakSolution hd hΩ d₀ ΩPlus ΓD c₀ c₂) : c₁ = c₂ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
  obtain ⟨_, _, hpoinc⟩ := exists_norm_sq_le_grad_sq_of_mem_testSubspace hd hΩ hconn hΓD
  set u := c₁ - c₂; have hu := sub_mem_testSubspace_of_mem_admissibleConc hd hΩ hc₁.1 hc₂.1
  have hdiff_zero : ∫ x in (Ω : Set _),
      ((jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c₁ x, W1p.gradient u x⟫_ℝ +
          ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c₁ x) * W1p.value u x) x) -
        (jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c₂ x, W1p.gradient u x⟫_ℝ +
          ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c₂ x) * W1p.value u x) x)) = 0 := by
    rw [integral_sub (integrable_weakIntegrand d₀ hΩPlus hc₁.1.1 u)
      (integrable_weakIntegrand d₀ hΩPlus hc₂.1.1 u), hc₁.2 u hu, hc₂.2 u hu, sub_self]
  set m := min d₀ 1; have hm : 0 < m := lt_min hd₀ zero_lt_one
  have hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set _), m * ‖W1p.gradient u x‖ ^ 2 ≤
      (jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c₁ x, W1p.gradient u x⟫_ℝ +
          ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c₁ x) * W1p.value u x) x) -
        (jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c₂ x, W1p.gradient u x⟫_ℝ +
          ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c₂ x) * W1p.value u x) x) := by
    filter_upwards [hc₁.1.1, hc₂.1.1, gradient_sub_ae c₁ c₂, value_sub_ae c₁ c₂]
      with x hx1 hx2 hg hv
    have hgn : jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c₁ x, W1p.gradient u x⟫_ℝ -
        jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c₂ x, W1p.gradient u x⟫_ℝ =
        jumpDiffusion d₀ ΩPlus x * ‖W1p.gradient u x‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, show u = c₁ - c₂ from rfl, ← hg, real_inner_self_eq_norm_sq]
    have hmon : 0 ≤ ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c₁ x) * W1p.value u x) x -
        ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c₂ x) * W1p.value u x) x := by
      by_cases hx : x ∈ ΩPlus
      · simp only [indicator_of_mem hx, ← sub_mul]
        rw [monodRate_sub_monodRate (by linarith) (by linarith), show u = c₁ - c₂ from rfl, hv,
          div_mul_eq_mul_div]
        exact div_nonneg (mul_self_nonneg _) (by positivity)
      · simp [hx]
    linarith [mul_le_mul_of_nonneg_right (min_le_jumpDiffusion d₀ ΩPlus x)
      (sq_nonneg ‖W1p.gradient u x‖)]
  have hle : m * ‖W1p.gradient u‖ ^ 2 ≤ 0 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul, ← hdiff_zero]
    exact integral_mono_ae ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul m)
      (((integrable_weakIntegrand d₀ hΩPlus hc₁.1.1 u).sub
        (integrable_weakIntegrand d₀ hΩPlus hc₂.1.1 u)).congr (Eventually.of_forall fun _ ↦ rfl))
      hpoint
  have hgrad0 := le_antisymm (nonpos_of_mul_nonpos_right hle hm) (sq_nonneg _)
  have hu0 : ‖u‖ ^ 2 ≤ 0 := (hpoinc u hu).trans (by rw [hgrad0, mul_zero])
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hu0 (sq_nonneg _))))
/-- Variational Euler--Lagrange equivalence `(i) ↔ (ii)`. -/
theorem isSteadyMinimizer_iff_isSteadyWeakSolution {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    {ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΩPlus : MeasurableSet ΩPlus)
    (c₀ c : W1p volume Ω 2) :
    IsSteadyMinimizer hd hΩ d₀ ΩPlus ΓD c₀ c ↔ IsSteadyWeakSolution hd hΩ d₀ ΩPlus ΓD c₀ c :=
  ⟨isSteadyWeakSolution_of_isSteadyMinimizer hd hΩ hd₀ hΩPlus,
    isSteadyMinimizer_of_isSteadyWeakSolution hd hΩ hd₀ hΩPlus⟩
end MinimizerAndEulerLagrange
end Papers.arxiv_2608_22640
