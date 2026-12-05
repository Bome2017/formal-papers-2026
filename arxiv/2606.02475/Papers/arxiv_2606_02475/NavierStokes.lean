module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Kasumba, Ronald Katende,
   "Physics-Informed Residuals for Adaptive Mesh Refinement in Finite-Difference PDE Solvers",
   arXiv:2606.02475, https://arxiv.org/abs/2606.02475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HelmholtzDecomposition.Basic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2606_02475.Framework
public import Papers.arxiv_2606_02475.Metrics
public import Papers.arxiv_2606_02475.Refinement

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Three-Dimensional Incompressible Navier–Stokes Manufactured Proxy Experiment

This module formalizes under standard Lean axioms the three-dimensional manufactured
incompressible Navier–Stokes proxy experiment from Section 2.9 of Henry Kasumba and Ronald
Katende, *"Physics-Informed Residuals for Adaptive Mesh Refinement in Finite-Difference PDE
Solvers"* (`arXiv:2606.02475`):

1. **Domain, horizon, and physical/indicator parameters**: the open cube
   `nsDomain = (0, 2π)^3`, time horizon `nsTimeHorizon = 1`, kinematic viscosity
   `nsViscosity = 0.05`, temporal decay `nsDecay = 0.2`, and continuity residual weight
   `nsContinuityWeight = 1`, together with `IsPdeDomain 3 nsDomain nsTimeHorizon`.
2. **Manufactured velocity and pressure**: `nsVelocityRef` and `nsPressureRef`, proved jointly
   smooth (`ContDiff ℝ ⊤`) on space-time and on spatial/temporal slices.
3. **Exact differential identities and Navier–Stokes solution verification**: closed-form
   temporal derivative, pointwise divergence vanishing (`IsClassicalDivergenceFreeOn`), nonlinear
   convection `(v* · ∇) v*`, pressure gradient `∇ p*`, vector Laplacian `Δ v* = -3 v*`, explicit
   componentwise forcing `nsForcing` matching the substituted PDE operator identically, and direct
   verification of `TauCeti.PDE.IsClassicalNavierStokesOn`.
4. **Momentum, incompressibility, and combined cellwise residuals**: `nsMomentumResidual`,
   `nsContinuityResidual`, `nsCombinedResidual`, and `nsIndicatorSq` bridged to
   `Framework.cellIndicatorSq` (`d = 3`, `q = 4`) at `α_c = 1`.
5. **Exact vanishing, positive perturbation witnesses, non-collapse, and benchmark grid counts**:
   exact vanishing on `(nsVelocityRef, nsPressureRef)`, positive indicator and non-collapse
   velocity/pressure relative errors under radial-dilation and pressure-scaling perturbations on a
   concrete octree cell, and the `4 × 4 × 4` -> `512` cell and `8 × 8 × 8` -> `729` vertex
   benchmark counts.

## Main declarations

* **Domain & parameters**: `nsDomain`, `nsTimeHorizon`, `nsViscosity`, `nsDecay`,
  `nsContinuityWeight`, `isOpen_nsDomain`, `nonempty_nsDomain`, `isBounded_nsDomain`,
  `isPdeDomain_nsDomain`, `mem_frontier_nsDomain_iff`, `nsRef_initial_data`,
  `nsRef_boundary_data`.
* **Manufactured fields**: `nsVelocityRef`, `nsPressureRef`, `contDiff_nsVelocityRef`,
  `contDiff_nsPressureRef`.
* **Differential identities & forcing**: `deriv_nsVelocityRef`, `pointwiseDiv_nsVelocityRef`,
  `isClassicalDivergenceFreeOn_nsVelocityRef`, `directionalConvection_nsVelocityRef`,
  `gradient_nsPressureRef`, `laplacian_nsVelocityRef`, `nsForcing`,
  `nsForcing_eq_pde_operator`, `isClassicalNavierStokesOn_nsRef`.
* **Residuals & cell indicator**: `nsMomentumResidual`, `nsContinuityResidual`,
  `nsCombinedResidual`, `nsDifferentialOp`, `nsCombinedForcing`, `nsPackState`, `nsIndicatorSq`,
  `nsIndicatorSq_eq_cellIndicatorSq`, `nsIndicatorSq_ref_eq_zero`,
  `isGeneralPdeSolution_nsRef`.
* **Witnesses & benchmark grid**: `nsInitGridPerAxis`, `nsProxyTime`, `nsProxyEvalCount`,
  `ns_positive_indicator_and_noncollapse_witness`, `ns_uniform_octree_card_512`,
  `ns_uniform_grid_vertex_count_729`.

## Source correspondence

From `arxiv_final_copy.tex` (§2.9):

* Domain `(0, 2π)^3`, `T_NS = 1`: `nsDomain`, `nsTimeHorizon`, `isPdeDomain_nsDomain`.
* `\eqref{eq:exp_ns_momentum}`–`\eqref{eq:exp_ns_incompressibility}`:
  `isClassicalNavierStokesOn_nsRef`, `isClassicalDivergenceFreeOn_nsVelocityRef`.
* `\eqref{eq:exp_ns_viscosity}` (`ν_NS = 0.05`), `\eqref{eq:exp_ns_decay}` (`μ = 0.2`),
  `\eqref{eq:exp_ns_continuity_weight}` (`α_c = 1`): `nsViscosity`, `nsDecay`,
  `nsContinuityWeight`.
* `\eqref{eq:exp_ns_reference}`: `nsVelocityRef`, `nsPressureRef`.
* `\eqref{eq:exp_ns_data}`: `nsRef_initial_data`, `nsRef_boundary_data`.
* `\eqref{eq:exp_ns_forcing_general}`–`\eqref{eq:exp_ns_forcing_3}`: `nsForcing`,
  `nsForcing_eq_pde_operator`.
* `\eqref{eq:exp_ns_momentum_residual}`–`\eqref{eq:exp_ns_indicator}`:
  `nsMomentumResidual`, `nsContinuityResidual`, `nsCombinedResidual`, `nsIndicatorSq`,
  `nsIndicatorSq_eq_cellIndicatorSq`.
* §2.9 mesh/evaluation parameters (`4 × 4 × 4`, octree split, `t₀ = 0.5`, `1200` points,
  `512` cells, `729` vertices): `nsInitGridPerAxis`, `nsProxyTime`, `nsProxyEvalCount`,
  `ns_uniform_octree_card_512`, `ns_uniform_grid_vertex_count_729`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02475

open EuclideanSpace InnerProductSpace MeasureTheory Metric Set
open scoped Gradient Laplacian

/-! ### 1. Domain, Time Horizon, and Experiment Parameters -/
section DomainAndParameters

/-- Spatial domain `Ω_NS = (0, 2π)^3` for the 3D incompressible Navier–Stokes proxy test. -/
noncomputable def nsDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, 0 < x i ∧ x i < 2 * Real.pi}

/-- Definitional expansion of `nsDomain`. -/
lemma nsDomain_def :
    nsDomain = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 < x i ∧ x i < 2 * Real.pi} := rfl

/-- Membership characterization for `nsDomain`. -/
@[simp, grind =]
lemma mem_nsDomain_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ nsDomain ↔ ∀ i : Fin 3, 0 < x i ∧ x i < 2 * Real.pi := Iff.rfl

/-- Time horizon `T_NS = 1` for the 3D Navier–Stokes proxy test. -/
def nsTimeHorizon : ℝ := 1

/-- Definitional expansion of `nsTimeHorizon`. -/
lemma nsTimeHorizon_def : nsTimeHorizon = 1 := rfl

/-- Kinematic viscosity `ν_NS = 0.05` for the 3D Navier–Stokes proxy test. -/
def nsViscosity : ℝ := 0.05

/-- Definitional expansion of `nsViscosity`. -/
lemma nsViscosity_def : nsViscosity = 0.05 := rfl

/-- Temporal decay rate `μ = 0.2` in the manufactured velocity and pressure fields. -/
def nsDecay : ℝ := 0.2

/-- Definitional expansion of `nsDecay`. -/
lemma nsDecay_def : nsDecay = 0.2 := rfl

/-- Weight `α_c = 1` on the squared continuity residual in the cell indicator. -/
def nsContinuityWeight : ℝ := 1

/-- Definitional expansion of `nsContinuityWeight`. -/
lemma nsContinuityWeight_def : nsContinuityWeight = 1 := rfl

/-- Initial uniform grid cell count `4` per axis (`4 × 4 × 4 = 64` cells). -/
def nsInitGridPerAxis : ℕ := 4

/-- Definitional expansion of `nsInitGridPerAxis`. -/
lemma nsInitGridPerAxis_def : nsInitGridPerAxis = 4 := rfl

/-- Evaluation time `t₀ = 0.5` for the Navier–Stokes cell-proxy error. -/
def nsProxyTime : ℝ := 0.5

/-- Definitional expansion of `nsProxyTime`. -/
lemma nsProxyTime_def : nsProxyTime = 0.5 := rfl

/-- Number `1200` of random spatial evaluation points used in the Navier–Stokes proxy error. -/
def nsProxyEvalCount : ℕ := 1200

/-- Definitional expansion of `nsProxyEvalCount`. -/
lemma nsProxyEvalCount_def : nsProxyEvalCount = 1200 := rfl

/-- The Navier–Stokes spatial domain `nsDomain` is open in `ℝ^3`. -/
theorem isOpen_nsDomain : IsOpen nsDomain := by
  have heq : nsDomain =
      ⋂ i : Fin 3, {x : EuclideanSpace ℝ (Fin 3) | 0 < x i ∧ x i < 2 * Real.pi} := by
    ext x
    simp [nsDomain_def]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hproj : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x i :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  exact (isOpen_lt continuous_const hproj).inter (isOpen_lt hproj continuous_const)

/-- The point `(π/4, π/4, π/4)` lies in `nsDomain`, so `nsDomain` is nonempty. -/
theorem quarter_pi_mem_nsDomain :
    WithLp.toLp 2 (fun _ : Fin 3 ↦ Real.pi / 4) ∈ nsDomain := by
  intro i
  change 0 < Real.pi / 4 ∧ Real.pi / 4 < 2 * Real.pi
  exact ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- `nsDomain` is nonempty. -/
theorem nonempty_nsDomain : nsDomain.Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin 3 ↦ Real.pi / 4), quarter_pi_mem_nsDomain⟩

/-- `nsDomain` is bounded in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isBounded_nsDomain : Bornology.IsBounded nsDomain := by
  refine isBounded_iff_forall_norm_le.mpr ⟨3 * (2 * Real.pi) + 1, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ (3 * (2 * Real.pi) + 1) ^ 2 := by
    have hle : ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, (2 * Real.pi) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi := hx i
      rw [Real.norm_eq_abs, abs_of_pos hxi.1]
      exact pow_le_pow_left₀ hxi.1.le hxi.2.le 2
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    calc ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ 3 * (2 * Real.pi) ^ 2 := by simpa using hle
      _ ≤ (3 * (2 * Real.pi) + 1) ^ 2 := by nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩

/-- `nsDomain` and `nsTimeHorizon` satisfy the admissible PDE domain predicate `IsPdeDomain 3`. -/
theorem isPdeDomain_nsDomain : IsPdeDomain 3 nsDomain nsTimeHorizon := by
  rw [isPdeDomain_iff]
  exact ⟨by norm_num, by norm_num, isBounded_nsDomain, by norm_num [nsTimeHorizon_def]⟩

/-- `nsDomain` has strictly positive Lebesgue volume. -/
theorem volume_nsDomain_ne_zero : MeasureTheory.volume nsDomain ≠ 0 :=
  isOpen_nsDomain.measure_ne_zero MeasureTheory.volume nonempty_nsDomain

/-- `nsDomain` has finite Lebesgue volume. -/
theorem volume_nsDomain_lt_top : MeasureTheory.volume nsDomain < ⊤ :=
  isBounded_nsDomain.measure_lt_top

/-- Whole-domain `AxisBox 3` covering `(0, 2π)^3`. -/
noncomputable def nsDomainBox : AxisBox 3 where
  lower := fun _ ↦ 0
  upper := fun _ ↦ 2 * Real.pi
  lower_lt_upper _ := by positivity

/-- The open interior of `nsDomainBox` equals `nsDomain`. -/
theorem nsDomainBox_toOpens_eq :
    (nsDomainBox.toOpens : Set (EuclideanSpace ℝ (Fin 3))) = nsDomain := by
  ext x
  rw [SetLike.mem_coe, AxisBox.mem_toOpens_iff, mem_nsDomain_iff]
  rfl

end DomainAndParameters

/-! ### 2. Manufactured Velocity and Pressure Fields and Smoothness -/
section ManufacturedFields

/-- Manufactured divergence-free 3D velocity field
`v*(x, t) = exp (-μ t) (sin x₀ cos x₁ cos x₂, -cos x₀ sin x₁ cos x₂, 0)`. -/
noncomputable def nsVelocityRef (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2),
    -(Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)),
    0]

/-- Definitional expansion of `nsVelocityRef`. -/
lemma nsVelocityRef_def (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nsVelocityRef x t = WithLp.toLp 2 ![
      Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2),
      -(Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)),
      0] := rfl

/-- First component of `nsVelocityRef`. -/
@[simp, grind =]
lemma nsVelocityRef_apply_zero (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nsVelocityRef x t 0 =
      Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2) := rfl

/-- Second component of `nsVelocityRef`. -/
@[simp, grind =]
lemma nsVelocityRef_apply_one (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nsVelocityRef x t 1 =
      -(Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) := rfl

/-- Third component of `nsVelocityRef`. -/
@[simp, grind =]
lemma nsVelocityRef_apply_two (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nsVelocityRef x t 2 = 0 := rfl

/-- Manufactured pressure field `p*(x, t) = exp (-μ t) sin x₀ sin x₁ sin x₂`. -/
noncomputable def nsPressureRef (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)

/-- Definitional expansion of `nsPressureRef`. -/
lemma nsPressureRef_def (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nsPressureRef x t =
      Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2) := rfl

/-- Evaluation lemma for `nsPressureRef`. -/
@[simp, grind =]
lemma nsPressureRef_apply (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nsPressureRef x t =
      Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2) := rfl

/-- Joint `C^∞` smoothness of `nsVelocityRef` on `ℝ^3 × ℝ`. -/
theorem contDiff_nsVelocityRef :
    ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 3) × ℝ ↦ nsVelocityRef xt.1 xt.2) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  have hx : ∀ j : Fin 3, ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 3) × ℝ ↦ xt.1 j) :=
    fun j ↦ (proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hexp : ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      Real.exp (-nsDecay * xt.2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  fin_cases i
  · exact ((hexp.mul (Real.contDiff_sin.comp (hx 0))).mul
      (Real.contDiff_cos.comp (hx 1))).mul (Real.contDiff_cos.comp (hx 2))
  · exact (((hexp.mul (Real.contDiff_cos.comp (hx 0))).mul
      (Real.contDiff_sin.comp (hx 1))).mul (Real.contDiff_cos.comp (hx 2))).neg
  · exact contDiff_const

/-- Spatial `C^∞` smoothness of `nsVelocityRef (·, t)` at any time `t`. -/
theorem contDiff_nsVelocityRef_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ nsVelocityRef x t) :=
  contDiff_nsVelocityRef.comp (contDiff_id.prodMk contDiff_const)

/-- Temporal `C^∞` smoothness of `nsVelocityRef x` at any spatial point `x`. -/
theorem contDiff_nsVelocityRef_time (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ nsVelocityRef x t) :=
  contDiff_nsVelocityRef.comp (contDiff_const.prodMk contDiff_id)

/-- Joint `C^∞` smoothness of `nsPressureRef` on `ℝ^3 × ℝ`. -/
theorem contDiff_nsPressureRef :
    ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 3) × ℝ ↦ nsPressureRef xt.1 xt.2) := by
  have hx : ∀ j : Fin 3, ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 3) × ℝ ↦ xt.1 j) :=
    fun j ↦ (proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hexp : ContDiff ℝ ⊤ (fun xt : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      Real.exp (-nsDecay * xt.2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  exact ((hexp.mul (Real.contDiff_sin.comp (hx 0))).mul
    (Real.contDiff_sin.comp (hx 1))).mul (Real.contDiff_sin.comp (hx 2))

/-- Spatial `C^∞` smoothness of `nsPressureRef (·, t)` at any time `t`. -/
theorem contDiff_nsPressureRef_space (t : ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ nsPressureRef x t) :=
  contDiff_nsPressureRef.comp (contDiff_id.prodMk contDiff_const)

/-- Temporal `C^∞` smoothness of `nsPressureRef x` at any spatial point `x`. -/
theorem contDiff_nsPressureRef_time (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ nsPressureRef x t) :=
  contDiff_nsPressureRef.comp (contDiff_const.prodMk contDiff_id)

end ManufacturedFields

/-! ### 3. Exact Derivatives, Divergence-Freeness, Forcing, and Solution Proof -/
section DerivativesAndSolution

private lemma hasDerivAt_exp_neg_decay (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-nsDecay * s)) (-nsDecay * Real.exp (-nsDecay * t)) t := by
  have hm : HasDerivAt (fun s : ℝ ↦ -nsDecay * s) (-nsDecay) t := by
    simpa using (hasDerivAt_id t).const_mul (-nsDecay)
  simpa [mul_comm] using hm.exp

/-- Exact temporal derivative `∂_t v*(x, t) = -μ v*(x, t)`. -/
theorem deriv_nsVelocityRef (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s ↦ nsVelocityRef x s) t = (-nsDecay) • nsVelocityRef x t := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![
    Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2),
    -(Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)),
    0]
  have hfn : (fun s ↦ nsVelocityRef x s) = fun s ↦ Real.exp (-nsDecay * s) • v₀ := by
    ext s i
    fin_cases i <;> simp [nsVelocityRef_def, v₀, mul_assoc]
  have hd : HasDerivAt (fun s ↦ nsVelocityRef x s)
      ((-nsDecay * Real.exp (-nsDecay * t)) • v₀) t := by
    rw [hfn]
    exact (hasDerivAt_exp_neg_decay t).smul_const v₀
  rw [hd.deriv]
  ext i
  fin_cases i <;> simp [nsVelocityRef_def, v₀, mul_assoc]

private lemma hasFDerivAt_coord_proj (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j)
      (proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
  (proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_sin_coord (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (y j))
      (Real.cos (x j) • (proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
  have h := (Real.hasDerivAt_sin (x j)).comp_hasFDerivAt x (hasFDerivAt_coord_proj x j)
  exact h

private lemma hasFDerivAt_cos_coord (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (y j))
      ((-Real.sin (x j)) • (proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
  have h := (Real.hasDerivAt_cos (x j)).comp_hasFDerivAt x (hasFDerivAt_coord_proj x j)
  exact h

private lemma hasFDerivAt_nsVelocityRef_zero (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ nsVelocityRef y t 0)
      ((Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.cos (x 1) * Real.cos (x 2)) •
          (proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (-(Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2))) •
          (proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (-(Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2))) •
          (proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
  have hs0 := hasFDerivAt_sin_coord x 0
  have hc1 := hasFDerivAt_cos_coord x 1
  have hc2 := hasFDerivAt_cos_coord x 2
  have h12 := (hs0.const_mul (Real.exp (-nsDecay * t))).mul hc1
  have h123 := h12.mul hc2
  refine (h123.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [nsVelocityRef_apply_zero, mul_assoc]
  · ext v
    change ((Real.exp (-nsDecay * t) * Real.sin (x 0)) * Real.cos (x 1)) *
          (-Real.sin (x 2) * v 2) +
        Real.cos (x 2) * ((Real.exp (-nsDecay * t) * Real.sin (x 0)) * (-Real.sin (x 1) * v 1) +
          Real.cos (x 1) * (Real.exp (-nsDecay * t) * (Real.cos (x 0) * v 0))) = _
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring

private lemma hasFDerivAt_nsVelocityRef_one (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ nsVelocityRef y t 1)
      ((Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) •
          (proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (-(Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.cos (x 1) * Real.cos (x 2))) •
          (proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) •
          (proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
  have hc0 := hasFDerivAt_cos_coord x 0
  have hs1 := hasFDerivAt_sin_coord x 1
  have hc2 := hasFDerivAt_cos_coord x 2
  have h12 := ((hc0.const_mul (Real.exp (-nsDecay * t))).mul hs1).mul hc2 |>.neg
  refine (h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [nsVelocityRef_apply_one, mul_assoc]
  · ext v
    change -(((Real.exp (-nsDecay * t) * Real.cos (x 0)) * Real.sin (x 1)) *
          (-Real.sin (x 2) * v 2) +
        Real.cos (x 2) * ((Real.exp (-nsDecay * t) * Real.cos (x 0)) * (Real.cos (x 1) * v 1) +
          Real.sin (x 1) * (Real.exp (-nsDecay * t) * (-Real.sin (x 0) * v 0)))) = _
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring

/-- Pointwise spatial divergence of `nsVelocityRef (·, t)` vanishes everywhere on `ℝ^3`. -/
theorem pointwiseDiv_nsVelocityRef (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ nsVelocityRef y t) x = 0 := by
  have hd : DifferentiableAt ℝ (fun y ↦ nsVelocityRef y t) x :=
    (contDiff_nsVelocityRef_space t).differentiable (by simp) x
  rw [← PaperLib.PDE.spatialDiv_eq_pointwiseDiv hd,
    IncompressibleNavierStokes.spatialDiv_apply, Fin.sum_univ_three]
  rw [(hasFDerivAt_nsVelocityRef_zero x t).fderiv, (hasFDerivAt_nsVelocityRef_one x t).fderiv,
    show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ nsVelocityRef y t 2) x = 0 from by
      simp [nsVelocityRef_apply_two]]
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, zero_apply, smul_eq_mul]
  norm_num

/-- `nsVelocityRef (·, t)` is classically divergence-free on all of `ℝ^3`. -/
theorem isClassicalDivergenceFreeOn_univ_nsVelocityRef (t : ℝ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (fun y ↦ nsVelocityRef y t) :=
  ⟨((contDiff_nsVelocityRef_space t).differentiable (by simp)).differentiableOn,
    fun x _ ↦ pointwiseDiv_nsVelocityRef x t⟩

/-- `nsVelocityRef (·, t)` is classically divergence-free on `nsDomain`. -/
theorem isClassicalDivergenceFreeOn_nsVelocityRef (t : ℝ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn nsDomain (fun y ↦ nsVelocityRef y t) :=
  (isClassicalDivergenceFreeOn_univ_nsVelocityRef t).mono (Set.subset_univ _)

private lemma fderiv_coord_eq_gradient_inner {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  have hi : ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp
  rw [hi, inner_gradient_left]

/-- Exact convective term `(v* · ∇) v*(x, t)`:
component `0` is `exp(-2μt) sin x₀ cos x₀ cos² x₂`,
component `1` is `exp(-2μt) sin x₁ cos x₁ cos² x₂`,
component `2` is `0`. -/
theorem directionalConvection_nsVelocityRef (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    TauCeti.PDE.directionalConvection (fun y ↦ nsVelocityRef y t)
      (fun y ↦ nsVelocityRef y t) x = WithLp.toLp 2 ![
        Real.exp (-2 * nsDecay * t) * Real.sin (x 0) * Real.cos (x 0) * Real.cos (x 2) ^ 2,
        Real.exp (-2 * nsDecay * t) * Real.sin (x 1) * Real.cos (x 1) * Real.cos (x 2) ^ 2,
        0] := by
  have hd : DifferentiableAt ℝ (fun y ↦ nsVelocityRef y t) x :=
    (contDiff_nsVelocityRef_space t).differentiable (by simp) x
  rw [← PaperLib.PDE.spatialConvection_eq_directionalConvection hd]
  have hhexp : Real.exp (-nsDecay * t) * Real.exp (-nsDecay * t) = Real.exp (-2 * nsDecay * t) := by
    rw [← Real.exp_add]
    ring_nf
  ext i
  rw [IncompressibleNavierStokes.spatialConvection_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, fderiv_coord_eq_gradient_inner]
  fin_cases i
  · change (fderiv ℝ (fun y ↦ nsVelocityRef y t 0) x) (single 0 1) * nsVelocityRef x t 0 +
        (fderiv ℝ (fun y ↦ nsVelocityRef y t 0) x) (single 1 1) * nsVelocityRef x t 1 +
        (fderiv ℝ (fun y ↦ nsVelocityRef y t 0) x) (single 2 1) * nsVelocityRef x t 2 =
      Real.exp (-2 * nsDecay * t) * Real.sin (x 0) * Real.cos (x 0) * Real.cos (x 2) ^ 2
    rw [(hasFDerivAt_nsVelocityRef_zero x t).fderiv]
    simp only [nsVelocityRef_apply_zero, nsVelocityRef_apply_one, nsVelocityRef_apply_two,
      add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply, smul_eq_mul]
    norm_num
    have htrig : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
    have hpow : Real.exp (-(nsDecay * t)) ^ 2 = Real.exp (-(2 * nsDecay * t)) := by
      rw [sq]
      simpa [neg_mul] using hhexp
    calc Real.exp (-(nsDecay * t)) * Real.cos (x 0) * Real.cos (x 1) * Real.cos (x 2) *
            (Real.exp (-(nsDecay * t)) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) +
          Real.exp (-(nsDecay * t)) * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2) *
            (Real.exp (-(nsDecay * t)) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) =
        Real.exp (-(nsDecay * t)) ^ 2 * Real.sin (x 0) * Real.cos (x 0) * Real.cos (x 2) ^ 2 *
          (Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2) := by ring
      _ = Real.exp (-(2 * nsDecay * t)) * Real.sin (x 0) * Real.cos (x 0) * Real.cos (x 2) ^ 2 := by
        rw [htrig, mul_one, hpow]
  · change (fderiv ℝ (fun y ↦ nsVelocityRef y t 1) x) (single 0 1) * nsVelocityRef x t 0 +
        (fderiv ℝ (fun y ↦ nsVelocityRef y t 1) x) (single 1 1) * nsVelocityRef x t 1 +
        (fderiv ℝ (fun y ↦ nsVelocityRef y t 1) x) (single 2 1) * nsVelocityRef x t 2 =
      Real.exp (-2 * nsDecay * t) * Real.sin (x 1) * Real.cos (x 1) * Real.cos (x 2) ^ 2
    rw [(hasFDerivAt_nsVelocityRef_one x t).fderiv]
    simp only [nsVelocityRef_apply_zero, nsVelocityRef_apply_one, nsVelocityRef_apply_two,
      add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply, smul_eq_mul]
    norm_num
    have htrig : Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 0)
    have hpow : Real.exp (-(nsDecay * t)) ^ 2 = Real.exp (-(2 * nsDecay * t)) := by
      rw [sq]
      simpa [neg_mul] using hhexp
    calc Real.exp (-(nsDecay * t)) * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2) *
            (Real.exp (-(nsDecay * t)) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) +
          Real.exp (-(nsDecay * t)) * Real.cos (x 0) * Real.cos (x 1) * Real.cos (x 2) *
            (Real.exp (-(nsDecay * t)) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) =
        Real.exp (-(nsDecay * t)) ^ 2 * Real.sin (x 1) * Real.cos (x 1) * Real.cos (x 2) ^ 2 *
          (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2) := by ring
      _ = Real.exp (-(2 * nsDecay * t)) * Real.sin (x 1) * Real.cos (x 1) * Real.cos (x 2) ^ 2 := by
        rw [htrig, mul_one, hpow]
  · change (fderiv ℝ (fun y ↦ nsVelocityRef y t 2) x) (single 0 1) * nsVelocityRef x t 0 +
        (fderiv ℝ (fun y ↦ nsVelocityRef y t 2) x) (single 1 1) * nsVelocityRef x t 1 +
        (fderiv ℝ (fun y ↦ nsVelocityRef y t 2) x) (single 2 1) * nsVelocityRef x t 2 = 0
    rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ nsVelocityRef y t 2) x = 0 from by
      simp [nsVelocityRef_apply_two]]
    simp

private lemma hasFDerivAt_nsPressureRef (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ nsPressureRef y t)
      ((Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) •
          (proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) •
          (proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) •
          (proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
  have hs0 := hasFDerivAt_sin_coord x 0
  have hs1 := hasFDerivAt_sin_coord x 1
  have hs2 := hasFDerivAt_sin_coord x 2
  have h123 := ((hs0.const_mul (Real.exp (-nsDecay * t))).mul hs1).mul hs2
  refine (h123.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [nsPressureRef_apply, mul_assoc]
  · ext v
    change ((Real.exp (-nsDecay * t) * Real.sin (x 0)) * Real.sin (x 1)) *
          (Real.cos (x 2) * v 2) +
        Real.sin (x 2) * ((Real.exp (-nsDecay * t) * Real.sin (x 0)) * (Real.cos (x 1) * v 1) +
          Real.sin (x 1) * (Real.exp (-nsDecay * t) * (Real.cos (x 0) * v 0))) = _
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring

/-- Exact spatial gradient `∇ p*(x, t)` of the manufactured pressure field. -/
theorem gradient_nsPressureRef (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ∇ (fun y ↦ nsPressureRef y t) x = WithLp.toLp 2 ![
      Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2),
      Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2),
      Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)] := by
  ext i
  rw [fderiv_coord_eq_gradient_inner, (hasFDerivAt_nsPressureRef x t).fderiv]
  fin_cases i <;>
    · simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      norm_num

private lemma fderiv_nsVelocityRef_zero_basis (t : ℝ) (j : Fin 3) :
    (fun y : EuclideanSpace ℝ (Fin 3) ↦
      fderiv ℝ (fun z ↦ nsVelocityRef z t 0) y (basisFun (Fin 3) ℝ j)) =
      fun y ↦ match j with
        | 0 => Real.exp (-nsDecay * t) * Real.cos (y 0) * Real.cos (y 1) * Real.cos (y 2)
        | 1 => -(Real.exp (-nsDecay * t) * Real.sin (y 0) * Real.sin (y 1) * Real.cos (y 2))
        | 2 => -(Real.exp (-nsDecay * t) * Real.sin (y 0) * Real.cos (y 1) * Real.sin (y 2)) := by
  ext y
  rw [(hasFDerivAt_nsVelocityRef_zero y t).fderiv]
  have hbj : basisFun (Fin 3) ℝ j = single j 1 := by simp
  rw [hbj]
  fin_cases j <;>
    · simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      norm_num

private lemma fderiv_nsVelocityRef_one_basis (t : ℝ) (j : Fin 3) :
    (fun y : EuclideanSpace ℝ (Fin 3) ↦
      fderiv ℝ (fun z ↦ nsVelocityRef z t 1) y (basisFun (Fin 3) ℝ j)) =
      fun y ↦ match j with
        | 0 => Real.exp (-nsDecay * t) * Real.sin (y 0) * Real.sin (y 1) * Real.cos (y 2)
        | 1 => -(Real.exp (-nsDecay * t) * Real.cos (y 0) * Real.cos (y 1) * Real.cos (y 2))
        | 2 => Real.exp (-nsDecay * t) * Real.cos (y 0) * Real.sin (y 1) * Real.sin (y 2) := by
  ext y
  rw [(hasFDerivAt_nsVelocityRef_one y t).fderiv]
  have hbj : basisFun (Fin 3) ℝ j = single j 1 := by simp
  rw [hbj]
  fin_cases j <;>
    · simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      norm_num

private lemma hasFDerivAt_trig_prod (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (c : ℝ)
    (g0 g1 g2 : ℝ → ℝ) (dg0 dg1 dg2 : ℝ)
    (h0 : HasDerivAt g0 dg0 (x 0)) (h1 : HasDerivAt g1 dg1 (x 1)) (h2 : HasDerivAt g2 dg2 (x 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ c * g0 (y 0) * g1 (y 1) * g2 (y 2)) x
      (basisFun (Fin 3) ℝ j) =
      match j with
        | 0 => c * dg0 * g1 (x 1) * g2 (x 2)
        | 1 => c * g0 (x 0) * dg1 * g2 (x 2)
        | 2 => c * g0 (x 0) * g1 (x 1) * dg2 := by
  have hd0 := h0.comp_hasFDerivAt x (hasFDerivAt_coord_proj x 0)
  have hd1 := h1.comp_hasFDerivAt x (hasFDerivAt_coord_proj x 1)
  have hd2 := h2.comp_hasFDerivAt x (hasFDerivAt_coord_proj x 2)
  have h123 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ c * g0 (y 0) * g1 (y 1) * g2 (y 2))
      (((fun y ↦ c * g0 (y 0) * g1 (y 1)) x) • (dg2 • (proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
        g2 (x 2) • ((c * g0 (x 0)) • (dg1 • (proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
          g1 (x 1) • (c • (dg0 • (proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))))) x := by
    refine (((hd0.const_mul c).mul hd1).mul hd2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [mul_assoc]
  rw [h123.fderiv]
  have hbj : basisFun (Fin 3) ℝ j = single j 1 := by simp
  rw [hbj]
  fin_cases j
  · simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; norm_num; ring
  · simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; norm_num; ring
  · simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; norm_num

/-- Exact vector Laplacian `Δ v*(x, t) = -3 v*(x, t)`. -/
theorem laplacian_nsVelocityRef (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Δ (fun y ↦ nsVelocityRef y t) x = (-3 : ℝ) • nsVelocityRef x t := by
  have hv_cd : ContDiff ℝ 2 (fun y ↦ nsVelocityRef y t) :=
    (contDiff_nsVelocityRef_space t).of_le (by simp)
  have hvc : ∀ i : Fin 3, ContDiff ℝ 2 (fun y ↦ nsVelocityRef y t i) :=
    fun i ↦ (proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hv_cd
  have hvc_d : ∀ i : Fin 3, DifferentiableAt ℝ (fderiv ℝ (fun y ↦ nsVelocityRef y t i)) x :=
    fun i ↦ ((hvc i).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  let b := basisFun (Fin 3) ℝ
  ext i
  have hclm := (hv_cd.contDiffAt (x := x)).laplacian_CLM_comp_left
    (l := (proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
  have hcomp : (⇑(proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ fun y ↦ nsVelocityRef y t) =
      fun y ↦ nsVelocityRef y t i := rfl
  change (⇑(proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ Δ (fun y ↦ nsVelocityRef y t)) x = _
  rw [← hclm, hcomp, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hvc_d i), Fin.sum_univ_three,
    PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · have hfn0 : ∀ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 0) y (b j)) x
        (b j) = match j with
          | 0 => -(Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2))
          | 1 => -(Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2))
          | 2 => -(Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) := by
      intro j
      fin_cases j
      · change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 0) y (b 0)) x (b 0) = _
        rw [fderiv_nsVelocityRef_zero_basis t 0]
        rw [hasFDerivAt_trig_prod x 0 (Real.exp (-nsDecay * t)) Real.cos Real.cos Real.cos
          (-Real.sin (x 0)) (-Real.sin (x 1)) (-Real.sin (x 2))
          (Real.hasDerivAt_cos (x 0)) (Real.hasDerivAt_cos (x 1)) (Real.hasDerivAt_cos (x 2))]
        ring
      · change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 0) y (b 1)) x (b 1) = _
        rw [show (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 0) y (b 1)) =
            fun y ↦ (-Real.exp (-nsDecay * t)) * Real.sin (y 0) * Real.sin (y 1) * Real.cos (y 2)
            from (fderiv_nsVelocityRef_zero_basis t 1).trans (funext fun y ↦ by dsimp; ring)]
        rw [hasFDerivAt_trig_prod x 1 (-Real.exp (-nsDecay * t)) Real.sin Real.sin Real.cos
          (Real.cos (x 0)) (Real.cos (x 1)) (-Real.sin (x 2))
          (Real.hasDerivAt_sin (x 0)) (Real.hasDerivAt_sin (x 1)) (Real.hasDerivAt_cos (x 2))]
        ring
      · change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 0) y (b 2)) x (b 2) = _
        rw [show (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 0) y (b 2)) =
            fun y ↦ (-Real.exp (-nsDecay * t)) * Real.sin (y 0) * Real.cos (y 1) * Real.sin (y 2)
            from (fderiv_nsVelocityRef_zero_basis t 2).trans (funext fun y ↦ by dsimp; ring)]
        rw [hasFDerivAt_trig_prod x 2 (-Real.exp (-nsDecay * t)) Real.sin Real.cos Real.sin
          (Real.cos (x 0)) (-Real.sin (x 1)) (Real.cos (x 2))
          (Real.hasDerivAt_sin (x 0)) (Real.hasDerivAt_cos (x 1)) (Real.hasDerivAt_sin (x 2))]
        ring
    change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 0) y (b 0)) x (b 0) +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 0) y (b 1)) x (b 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 0) y (b 2)) x (b 2) =
      -3 * nsVelocityRef x t 0
    rw [hfn0 0, hfn0 1, hfn0 2, nsVelocityRef_apply_zero]
    ring
  · have hfn1 : ∀ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 1) y (b j)) x
        (b j) = match j with
          | 0 => Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)
          | 1 => Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)
          | 2 => Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2) := by
      intro j
      fin_cases j
      · change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 1) y (b 0)) x (b 0) = _
        rw [fderiv_nsVelocityRef_one_basis t 0]
        rw [hasFDerivAt_trig_prod x 0 (Real.exp (-nsDecay * t)) Real.sin Real.sin Real.cos
          (Real.cos (x 0)) (Real.cos (x 1)) (-Real.sin (x 2))
          (Real.hasDerivAt_sin (x 0)) (Real.hasDerivAt_sin (x 1)) (Real.hasDerivAt_cos (x 2))]
      · change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 1) y (b 1)) x (b 1) = _
        rw [show (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 1) y (b 1)) =
            fun y ↦ (-Real.exp (-nsDecay * t)) * Real.cos (y 0) * Real.cos (y 1) * Real.cos (y 2)
            from (fderiv_nsVelocityRef_one_basis t 1).trans (funext fun y ↦ by dsimp; ring)]
        rw [hasFDerivAt_trig_prod x 1 (-Real.exp (-nsDecay * t)) Real.cos Real.cos Real.cos
          (-Real.sin (x 0)) (-Real.sin (x 1)) (-Real.sin (x 2))
          (Real.hasDerivAt_cos (x 0)) (Real.hasDerivAt_cos (x 1)) (Real.hasDerivAt_cos (x 2))]
        ring
      · change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 1) y (b 2)) x (b 2) = _
        rw [fderiv_nsVelocityRef_one_basis t 2]
        rw [hasFDerivAt_trig_prod x 2 (Real.exp (-nsDecay * t)) Real.cos Real.sin Real.sin
          (-Real.sin (x 0)) (Real.cos (x 1)) (Real.cos (x 2))
          (Real.hasDerivAt_cos (x 0)) (Real.hasDerivAt_sin (x 1)) (Real.hasDerivAt_sin (x 2))]
    change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 1) y (b 0)) x (b 0) +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 1) y (b 1)) x (b 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nsVelocityRef z t 1) y (b 2)) x (b 2) =
      -3 * nsVelocityRef x t 1
    rw [hfn1 0, hfn1 1, hfn1 2, nsVelocityRef_apply_one]
    ring
  · simp [nsVelocityRef_apply_two]

/-- Explicit manufactured forcing term `f = (f₁, f₂, f₃)` defined componentwise from the closed-form
expressions of the Navier–Stokes experiment. -/
noncomputable def nsForcing (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    (-nsDecay + 3 * nsViscosity) * nsVelocityRef x t 0 +
      Real.exp (-2 * nsDecay * t) * Real.sin (x 0) * Real.cos (x 0) * Real.cos (x 2) ^ 2 +
      Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2),
    (-nsDecay + 3 * nsViscosity) * nsVelocityRef x t 1 +
      Real.exp (-2 * nsDecay * t) * Real.sin (x 1) * Real.cos (x 1) * Real.cos (x 2) ^ 2 +
      Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2),
    Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)]

/-- Definitional expansion of `nsForcing`. -/
lemma nsForcing_def (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nsForcing x t = WithLp.toLp 2 ![
      (-nsDecay + 3 * nsViscosity) * nsVelocityRef x t 0 +
        Real.exp (-2 * nsDecay * t) * Real.sin (x 0) * Real.cos (x 0) * Real.cos (x 2) ^ 2 +
        Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2),
      (-nsDecay + 3 * nsViscosity) * nsVelocityRef x t 1 +
        Real.exp (-2 * nsDecay * t) * Real.sin (x 1) * Real.cos (x 1) * Real.cos (x 2) ^ 2 +
        Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2),
      Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)] := rfl

/-- First component `f₁` of `nsForcing`. -/
@[simp, grind =]
lemma nsForcing_apply_zero (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nsForcing x t 0 =
      (-nsDecay + 3 * nsViscosity) * nsVelocityRef x t 0 +
        Real.exp (-2 * nsDecay * t) * Real.sin (x 0) * Real.cos (x 0) * Real.cos (x 2) ^ 2 +
        Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2) := rfl

/-- Second component `f₂` of `nsForcing`. -/
@[simp, grind =]
lemma nsForcing_apply_one (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nsForcing x t 1 =
      (-nsDecay + 3 * nsViscosity) * nsVelocityRef x t 1 +
        Real.exp (-2 * nsDecay * t) * Real.sin (x 1) * Real.cos (x 1) * Real.cos (x 2) ^ 2 +
        Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2) := rfl

/-- Third component `f₃` of `nsForcing`. -/
@[simp, grind =]
lemma nsForcing_apply_two (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nsForcing x t 2 =
      Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2) := rfl

/-- Exact equality between the substituted Navier–Stokes momentum operator
`∂_t v* + (v* · ∇) v* + ∇ p* - ν_NS Δ v*` and the closed-form forcing `nsForcing`. -/
theorem nsForcing_eq_pde_operator (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s ↦ nsVelocityRef x s) t +
      TauCeti.PDE.directionalConvection (fun y ↦ nsVelocityRef y t)
        (fun y ↦ nsVelocityRef y t) x -
      nsViscosity • Δ (fun y ↦ nsVelocityRef y t) x +
      ∇ (fun y ↦ nsPressureRef y t) x = nsForcing x t := by
  rw [deriv_nsVelocityRef, directionalConvection_nsVelocityRef, laplacian_nsVelocityRef,
    gradient_nsPressureRef]
  ext i
  fin_cases i <;> simp [nsForcing_def] <;> ring

/-- The manufactured pair `(nsVelocityRef, nsPressureRef)` is a classical incompressible
Navier–Stokes solution in the sense of `TauCeti.PDE.IsClassicalNavierStokesOn` on
`(0, 1] × nsDomain` with viscosity `nsViscosity` and forcing `nsForcing`. -/
theorem isClassicalNavierStokesOn_nsRef :
    TauCeti.PDE.IsClassicalNavierStokesOn nsViscosity
      (fun tx ↦ nsForcing tx.2 tx.1) (Set.Ioc 0 nsTimeHorizon) nsDomain
      (fun tx ↦ nsVelocityRef tx.2 tx.1) (fun tx ↦ nsPressureRef tx.2 tx.1) := by
  rw [TauCeti.PDE.isClassicalNavierStokesOn_iff]
  intro t _
  refine ⟨((contDiff_nsVelocityRef_space t).of_le (by simp)).contDiffOn,
    isClassicalDivergenceFreeOn_nsVelocityRef t,
    ((contDiff_nsPressureRef_space t).differentiable (by simp)).differentiableOn,
    fun x _ ↦ ⟨((contDiff_nsVelocityRef_time x).differentiable (by simp)) t, ?_⟩⟩
  exact nsForcing_eq_pde_operator x t

/-- Initial condition agreement `v*(x, 0) = v*(x, 0)` on `nsDomain`. -/
theorem nsRef_initial_data (x : EuclideanSpace ℝ (Fin 3)) :
    nsVelocityRef x 0 = WithLp.toLp 2 ![
      Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2),
      -(Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)),
      0] := by
  ext i
  fin_cases i <;> simp [nsVelocityRef_def]

/-- Exact characterization of the boundary `frontier nsDomain` of `(0, 2π)^3`. -/
theorem mem_frontier_nsDomain_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ frontier nsDomain ↔
      (∀ i : Fin 3, x i ∈ Set.Icc 0 (2 * Real.pi)) ∧
        ∃ i : Fin 3, x i = 0 ∨ x i = 2 * Real.pi := by
  have hclosed :
      IsClosed {y : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 ≤ y i ∧ y i ≤ 2 * Real.pi} := by
    rw [show {y : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 ≤ y i ∧ y i ≤ 2 * Real.pi} =
        ⋂ i : Fin 3, {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y i ∧ y i ≤ 2 * Real.pi} by ext y; simp]
    refine isClosed_iInter fun i ↦ ?_
    have hp := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
    exact (isClosed_le continuous_const hp).inter (isClosed_le hp continuous_const)
  rw [frontier, Set.mem_sdiff, isOpen_nsDomain.interior_eq]
  constructor
  · rintro ⟨hx_cl, hx_nmem⟩
    have hx_box : ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 2 * Real.pi :=
      (hclosed.closure_subset_iff.mpr fun y hy i ↦ ⟨(hy i).1.le, (hy i).2.le⟩) hx_cl
    refine ⟨hx_box, ?_⟩
    by_contra hnone
    push Not at hnone
    exact hx_nmem fun i ↦
      ⟨lt_of_le_of_ne (hx_box i).1 (hnone i).1.symm, lt_of_le_of_ne (hx_box i).2 (hnone i).2⟩
  · rintro ⟨hx_box, i₀, hface⟩
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hmem ↦ ?_⟩
    · let δ : ℝ := min (ε / (4 * Real.pi)) (1 / 4)
      have hpi : 0 < Real.pi := Real.pi_pos
      have hδ : 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ ε / (4 * Real.pi) :=
        ⟨lt_min (by positivity) (by positivity), min_le_right _ _, min_le_left _ _⟩
      let y : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 (fun i ↦ (1 - δ) * x i + δ * Real.pi)
      refine ⟨y, fun i ↦ ?_, ?_⟩
      · change 0 < (1 - δ) * x i + δ * Real.pi ∧ (1 - δ) * x i + δ * Real.pi < 2 * Real.pi
        exact ⟨by nlinarith [(hx_box i).1], by nlinarith [(hx_box i).2]⟩
      · rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin 3, dist (x i) (y i) ^ 2 ≤ (ε / 2) ^ 2 := by
          have hterm : ∀ i : Fin 3, dist (x i) (y i) ^ 2 ≤ (ε / 4) ^ 2 := fun i ↦ by
            have hdiff : x i - y i = δ * (x i - Real.pi) := by
              change x i - ((1 - δ) * x i + δ * Real.pi) = δ * (x i - Real.pi); ring
            rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hδ.1]
            have hmul : δ * |x i - Real.pi| ≤ ε / 4 := by
              calc δ * |x i - Real.pi| ≤ (ε / (4 * Real.pi)) * Real.pi :=
                    mul_le_mul hδ.2.2
                      (abs_sub_le_iff.mpr ⟨by linarith [(hx_box i).2], by linarith [(hx_box i).1]⟩)
                      (abs_nonneg _) (by positivity)
                _ = ε / 4 := by field_simp
            exact pow_le_pow_left₀ (by positivity) hmul 2
          calc ∑ i : Fin 3, dist (x i) (y i) ^ 2
              ≤ ∑ _i : Fin 3, (ε / 4) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
            _ = 3 * (ε / 4) ^ 2 := by simp
            _ ≤ (ε / 2) ^ 2 := by nlinarith [sq_nonneg ε]
        exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩).trans_lt (by linarith)
    · rcases hface with h | h
      · exact (hmem i₀).1.ne' h
      · exact (hmem i₀).2.ne h

/-- Explicit boundary properties of `(nsVelocityRef, nsPressureRef)` on `frontier nsDomain`:
every boundary point lies on one of the six faces `x i ∈ {0, 2π}`, the reference pressure
`nsPressureRef` vanishes identically across the entire boundary `frontier nsDomain`, and the
normal velocity components satisfy homogeneous no-penetration on each coordinate face. -/
theorem nsRef_boundary_data (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ frontier nsDomain)
    (t : ℝ) :
    (∃ i : Fin 3, x i = 0 ∨ x i = 2 * Real.pi) ∧
    nsPressureRef x t = 0 ∧
    ((x 0 = 0 ∨ x 0 = 2 * Real.pi) → nsVelocityRef x t 0 = 0) ∧
    ((x 1 = 0 ∨ x 1 = 2 * Real.pi) → nsVelocityRef x t 1 = 0) ∧
    nsVelocityRef x t 2 = 0 := by
  obtain ⟨i₀, hface⟩ := (mem_frontier_nsDomain_iff.mp hx).2
  have hdisj : (x 0 = 0 ∨ x 0 = 2 * Real.pi) ∨ (x 1 = 0 ∨ x 1 = 2 * Real.pi) ∨
      (x 2 = 0 ∨ x 2 = 2 * Real.pi) := by
    fin_cases i₀
    · exact Or.inl hface
    · exact Or.inr (Or.inl hface)
    · exact Or.inr (Or.inr hface)
  have hp : nsPressureRef x t = 0 := by
    rw [nsPressureRef_apply]
    rcases hdisj with (h | h) | (h | h) | (h | h) <;> simp [h]
  refine ⟨⟨i₀, hface⟩, hp, ?_, ?_, rfl⟩
  · rintro (h | h) <;> simp [nsVelocityRef_apply_zero, h]
  · rintro (h | h) <;> simp [nsVelocityRef_apply_one, h]

end DerivativesAndSolution

/-! ### 4. Momentum, Incompressibility, and Cellwise Residual Indicators -/
section ResidualsAndIndicator

/-- Pack a 3D velocity field `v` and scalar pressure field `p` into the 4-component state
`u = (v₁, v₂, v₃, p)` on space-time. -/
def nsPackState
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![v xt 0, v xt 1, v xt 2, p xt]

/-- Definitional expansion of `nsPackState`. -/
lemma nsPackState_def
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsPackState v p xt = WithLp.toLp 2 ![v xt 0, v xt 1, v xt 2, p xt] := rfl

/-- Extract the 3D velocity field from a 4-component state `u`. -/
def nsExtractVelocity
    (u : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u xt 0, u xt 1, u xt 2]

/-- Definitional expansion of `nsExtractVelocity`. -/
lemma nsExtractVelocity_def
    (u : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsExtractVelocity u xt = WithLp.toLp 2 ![u xt 0, u xt 1, u xt 2] := rfl

/-- Extract the scalar pressure field from a 4-component state `u`. -/
def nsExtractPressure
    (u : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
  u xt 3

/-- Definitional expansion of `nsExtractPressure`. -/
lemma nsExtractPressure_def
    (u : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsExtractPressure u xt = u xt 3 := rfl

@[simp, grind =]
lemma nsExtractVelocity_nsPackState
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    nsExtractVelocity (nsPackState v p) = v := by
  ext xt i
  fin_cases i <;> rfl

@[simp, grind =]
lemma nsExtractPressure_nsPackState
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    nsExtractPressure (nsPackState v p) = p :=
  rfl

/-- Pointwise Navier–Stokes momentum residual
`r^m = ∂_t v + (v · ∇) v + ∇ p - ν Δ v - f`. -/
noncomputable def nsMomentumResidual (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  deriv (fun s ↦ v (xt.1, s)) xt.2 +
    TauCeti.PDE.directionalConvection (fun y ↦ v (y, xt.2)) (fun y ↦ v (y, xt.2)) xt.1 +
    ∇ (fun y ↦ p (y, xt.2)) xt.1 -
    ν • Δ (fun y ↦ v (y, xt.2)) xt.1 -
    f xt

/-- Definitional expansion of `nsMomentumResidual`. -/
lemma nsMomentumResidual_def (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsMomentumResidual ν f v p xt =
      deriv (fun s ↦ v (xt.1, s)) xt.2 +
        TauCeti.PDE.directionalConvection (fun y ↦ v (y, xt.2)) (fun y ↦ v (y, xt.2)) xt.1 +
        ∇ (fun y ↦ p (y, xt.2)) xt.1 -
        ν • Δ (fun y ↦ v (y, xt.2)) xt.1 -
        f xt := rfl

/-- Evaluation lemma for `nsMomentumResidual`. -/
@[simp, grind =]
lemma nsMomentumResidual_apply (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsMomentumResidual ν f v p xt =
      deriv (fun s ↦ v (xt.1, s)) xt.2 +
        TauCeti.PDE.directionalConvection (fun y ↦ v (y, xt.2)) (fun y ↦ v (y, xt.2)) xt.1 +
        ∇ (fun y ↦ p (y, xt.2)) xt.1 -
        ν • Δ (fun y ↦ v (y, xt.2)) xt.1 -
        f xt := rfl

/-- Pointwise Navier–Stokes incompressibility residual `r^c = ∇ · v`. -/
noncomputable def nsContinuityResidual
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
  TauCeti.PDE.pointwiseDiv (fun y ↦ v (y, xt.2)) xt.1

/-- Definitional expansion of `nsContinuityResidual`. -/
lemma nsContinuityResidual_def
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsContinuityResidual v xt =
      TauCeti.PDE.pointwiseDiv (fun y ↦ v (y, xt.2)) xt.1 := rfl

/-- Evaluation lemma for `nsContinuityResidual`. -/
@[simp, grind =]
lemma nsContinuityResidual_apply
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsContinuityResidual v xt =
      TauCeti.PDE.pointwiseDiv (fun y ↦ v (y, xt.2)) xt.1 := rfl

/-- Combined 4-component Navier–Stokes residual `(r^m_0, r^m_1, r^m_2, r^c)` on space-time. -/
noncomputable def nsCombinedResidual (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    nsMomentumResidual ν f v p xt 0,
    nsMomentumResidual ν f v p xt 1,
    nsMomentumResidual ν f v p xt 2,
    nsContinuityResidual v xt]

/-- Definitional expansion of `nsCombinedResidual`. -/
lemma nsCombinedResidual_def (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsCombinedResidual ν f v p xt = WithLp.toLp 2 ![
      nsMomentumResidual ν f v p xt 0,
      nsMomentumResidual ν f v p xt 1,
      nsMomentumResidual ν f v p xt 2,
      nsContinuityResidual v xt] := rfl

/-- Squared norm of `nsCombinedResidual` equals `‖r^m‖₂^2 + |r^c|^2`. -/
theorem norm_sq_nsCombinedResidual (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ‖nsCombinedResidual ν f v p xt‖ ^ 2 =
      ‖nsMomentumResidual ν f v p xt‖ ^ 2 + |nsContinuityResidual v xt| ^ 2 := by
  rw [nsCombinedResidual_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecTail, Matrix.vecHead, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, sq_abs]

/-- 4-component Navier–Stokes differential operator `N_NS[u]` acting on `u = (v, p)`. -/
noncomputable def nsDifferentialOp (ν : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let v := nsExtractVelocity u
  let p := nsExtractPressure u
  let m := deriv (fun s ↦ v (xt.1, s)) xt.2 +
    TauCeti.PDE.directionalConvection (fun y ↦ v (y, xt.2)) (fun y ↦ v (y, xt.2)) xt.1 +
    ∇ (fun y ↦ p (y, xt.2)) xt.1 - ν • Δ (fun y ↦ v (y, xt.2)) xt.1
  WithLp.toLp 2 ![m 0, m 1, m 2, TauCeti.PDE.pointwiseDiv (fun y ↦ v (y, xt.2)) xt.1]

/-- Definitional expansion of `nsDifferentialOp`. -/
lemma nsDifferentialOp_def (ν : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsDifferentialOp ν u xt =
      let v := nsExtractVelocity u
      let p := nsExtractPressure u
      let m := deriv (fun s ↦ v (xt.1, s)) xt.2 +
        TauCeti.PDE.directionalConvection (fun y ↦ v (y, xt.2)) (fun y ↦ v (y, xt.2)) xt.1 +
        ∇ (fun y ↦ p (y, xt.2)) xt.1 - ν • Δ (fun y ↦ v (y, xt.2)) xt.1
      WithLp.toLp 2 ![m 0, m 1, m 2, TauCeti.PDE.pointwiseDiv (fun y ↦ v (y, xt.2)) xt.1] := rfl

/-- 4-component combined forcing `(f₁, f₂, f₃, 0)` embedding momentum forcing with zero divergence
target. -/
def nsCombinedForcing
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![f xt 0, f xt 1, f xt 2, 0]

/-- Definitional expansion of `nsCombinedForcing`. -/
lemma nsCombinedForcing_def
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsCombinedForcing f xt = WithLp.toLp 2 ![f xt 0, f xt 1, f xt 2, 0] := rfl

/-- `nsCombinedResidual` coincides with `Framework.pointwiseResidual` for `nsDifferentialOp` and
`nsCombinedForcing`. -/
theorem nsCombinedResidual_eq_pointwiseResidual (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsCombinedResidual ν f v p xt =
      pointwiseResidual (nsDifferentialOp ν) (nsCombinedForcing f) (nsPackState v p) xt := by
  rw [pointwiseResidual_apply, nsCombinedResidual_def, nsDifferentialOp_def, nsCombinedForcing_def,
    nsExtractVelocity_nsPackState, nsExtractPressure_nsPackState]
  ext i
  fin_cases i
  · change nsMomentumResidual ν f v p xt 0 = _ - f xt 0
    simp
  · change nsMomentumResidual ν f v p xt 1 = _ - f xt 1
    simp
  · change nsMomentumResidual ν f v p xt 2 = _ - f xt 2
    simp
  · simp

/-- Cellwise squared Navier–Stokes refinement indicator
`(η_K^{NS})^2 = |K| ∑_m ω_m (‖r^m(pts m)‖₂^2 + α_c |r^c(pts m)|^2)`. -/
noncomputable def nsIndicatorSq {ι : Type*} [Fintype ι] (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)) (α_c : ℝ)
    (K : AxisBox 3) (pts : ι → EuclideanSpace ℝ (Fin 3) × ℝ) (ω : ι → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : ℝ :=
  K.volume * ∑ m : ι, ω m *
    (‖nsMomentumResidual ν f v p (pts m)‖ ^ 2 + α_c * |nsContinuityResidual v (pts m)| ^ 2)

/-- Definitional expansion of `nsIndicatorSq`. -/
lemma nsIndicatorSq_def {ι : Type*} [Fintype ι] (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)) (α_c : ℝ)
    (K : AxisBox 3) (pts : ι → EuclideanSpace ℝ (Fin 3) × ℝ) (ω : ι → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    nsIndicatorSq ν f α_c K pts ω v p = K.volume * ∑ m : ι, ω m *
      (‖nsMomentumResidual ν f v p (pts m)‖ ^ 2 +
        α_c * |nsContinuityResidual v (pts m)| ^ 2) := rfl

/-- At `α_c = nsContinuityWeight` (`1`), `nsIndicatorSq` equals `Framework.cellIndicatorSq`
applied to `pointwiseResidual (nsDifferentialOp ν) (nsCombinedForcing f) (nsPackState v p)` for
`d = 3, q = 4`. -/
theorem nsIndicatorSq_eq_cellIndicatorSq {ι : Type*} [Fintype ι] (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (K : AxisBox 3) (pts : ι → EuclideanSpace ℝ (Fin 3) × ℝ) (ω : ι → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    nsIndicatorSq ν f nsContinuityWeight K pts ω v p =
      cellIndicatorSq K.toOpens pts ω
        (pointwiseResidual (nsDifferentialOp ν) (nsCombinedForcing f) (nsPackState v p)) := by
  rw [nsIndicatorSq_def, cellIndicatorSq_def, K.volume_eq_measureReal, nsContinuityWeight_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← nsCombinedResidual_eq_pointwiseResidual, norm_sq_nsCombinedResidual, one_mul]

/-- Exact vanishing of the momentum residual for `(nsVelocityRef, nsPressureRef)`. -/
theorem nsMomentumResidual_ref_eq_zero (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsMomentumResidual nsViscosity (fun z ↦ nsForcing z.1 z.2)
      (fun z ↦ nsVelocityRef z.1 z.2) (fun z ↦ nsPressureRef z.1 z.2) xt = 0 := by
  rw [nsMomentumResidual_def]
  have h := nsForcing_eq_pde_operator xt.1 xt.2
  have h2 : deriv (fun s ↦ nsVelocityRef xt.1 s) xt.2 +
      TauCeti.PDE.directionalConvection (fun y ↦ nsVelocityRef y xt.2)
        (fun y ↦ nsVelocityRef y xt.2) xt.1 +
      ∇ (fun y ↦ nsPressureRef y xt.2) xt.1 -
      nsViscosity • Δ (fun y ↦ nsVelocityRef y xt.2) xt.1 = nsForcing xt.1 xt.2 := by
    rw [← h]
    abel
  rw [h2, sub_self]

/-- Exact vanishing of the continuity residual for `nsVelocityRef`. -/
theorem nsContinuityResidual_ref_eq_zero (xt : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nsContinuityResidual (fun z ↦ nsVelocityRef z.1 z.2) xt = 0 :=
  pointwiseDiv_nsVelocityRef xt.1 xt.2

/-- Exact vanishing of the cellwise Navier–Stokes indicator for `(nsVelocityRef, nsPressureRef)`. -/
theorem nsIndicatorSq_ref_eq_zero {ι : Type*} [Fintype ι] (α_c : ℝ) (K : AxisBox 3)
    (pts : ι → EuclideanSpace ℝ (Fin 3) × ℝ) (ω : ι → ℝ) :
    nsIndicatorSq nsViscosity (fun z ↦ nsForcing z.1 z.2) α_c K pts ω
      (fun z ↦ nsVelocityRef z.1 z.2) (fun z ↦ nsPressureRef z.1 z.2) = 0 := by
  rw [nsIndicatorSq_def]
  have hz : ∀ m, ω m * (‖nsMomentumResidual nsViscosity (fun z ↦ nsForcing z.1 z.2)
      (fun z ↦ nsVelocityRef z.1 z.2) (fun z ↦ nsPressureRef z.1 z.2) (pts m)‖ ^ 2 +
      α_c * |nsContinuityResidual (fun z ↦ nsVelocityRef z.1 z.2) (pts m)| ^ 2) = 0 := by
    intro m
    rw [nsMomentumResidual_ref_eq_zero, nsContinuityResidual_ref_eq_zero]
    simp
  rw [Finset.sum_eq_zero fun m _ ↦ hz m, mul_zero]

/-- The packed manufactured reference field `(v*, p*)` satisfies `Framework.IsGeneralPdeSolution`
on `nsDomain × (0, nsTimeHorizon]` for `nsDifferentialOp nsViscosity`. -/
theorem isGeneralPdeSolution_nsRef :
    let uRef := nsPackState (fun z ↦ nsVelocityRef z.1 z.2) (fun z ↦ nsPressureRef z.1 z.2)
    IsGeneralPdeSolution nsDomain nsTimeHorizon (nsDifferentialOp nsViscosity) id
      (nsCombinedForcing (fun z ↦ nsForcing z.1 z.2)) uRef (fun x ↦ uRef (x, 0)) uRef := by
  intro uRef
  rw [isGeneralPdeSolution_iff]
  refine ⟨fun x _ t _ ↦ ?_, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hres : nsCombinedResidual nsViscosity (fun z ↦ nsForcing z.1 z.2)
      (fun z ↦ nsVelocityRef z.1 z.2) (fun z ↦ nsPressureRef z.1 z.2) (x, t) = 0 := by
    rw [nsCombinedResidual_def, nsMomentumResidual_ref_eq_zero, nsContinuityResidual_ref_eq_zero]
    ext i
    fin_cases i <;> simp
  rw [nsCombinedResidual_eq_pointwiseResidual, pointwiseResidual_apply, sub_eq_zero] at hres
  exact hres

end ResidualsAndIndicator

/-! ### 5. Positive Witnesses, Non-Collapse, and Benchmark Octree Grid Counts -/
section WitnessesAndBenchmarks

private lemma l2NormOn_pos_of_memLp_continuous_ne_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg_cont : Continuous g)
    (hg_mem : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict Ω))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_mem : x₀ ∈ Ω) (hx₀_ne : g x₀ ≠ 0) :
    0 < l2NormOn Ω g := by
  refine lt_of_le_of_ne (l2NormOn_nonneg Ω g) (fun h0 ↦ ?_)
  have h0' := h0.symm
  rw [l2NormOn_def, ENNReal.toReal_eq_zero_iff] at h0'
  have he_zero : MeasureTheory.eLpNorm g 2 (MeasureTheory.volume.restrict Ω) = 0 :=
    h0'.resolve_right hg_mem.eLpNorm_lt_top.ne
  rw [MeasureTheory.eLpNorm_eq_zero_iff (by norm_num)] at he_zero
  have hU_open : IsOpen (Ω ∩ {x | g x ≠ 0}) :=
    hΩ_open.inter (isOpen_ne_fun hg_cont continuous_const)
  have hU_pos : 0 < MeasureTheory.volume (Ω ∩ {x | g x ≠ 0}) :=
    hU_open.measure_pos MeasureTheory.volume ⟨x₀, hx₀_mem, hx₀_ne⟩
  have hae : MeasureTheory.volume.restrict Ω {x | g x ≠ 0} = 0 := MeasureTheory.ae_iff.mp he_zero
  rw [MeasureTheory.Measure.restrict_apply' hΩ_open.measurableSet] at hae
  have hsub : Ω ∩ {x | g x ≠ 0} ⊆ {x | g x ≠ 0} ∩ Ω := (Set.inter_comm _ _).subset
  have hle := (MeasureTheory.measure_mono hsub).trans_eq hae
  exact absurd hle (not_le_of_gt hU_pos)

private lemma memLp_nsVelocityRef (t : ℝ) :
    MeasureTheory.MemLp (fun x ↦ nsVelocityRef x t) 2 (MeasureTheory.volume.restrict nsDomain) := by
  have _ : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict nsDomain) :=
    ⟨by simpa [MeasureTheory.Measure.restrict_apply_univ] using volume_nsDomain_lt_top⟩
  refine MeasureTheory.MemLp.of_bound
    (contDiff_nsVelocityRef_space t).continuous.aestronglyMeasurable
    (Real.sqrt 2 * Real.exp (-nsDecay * t)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [nsVelocityRef_apply_zero, nsVelocityRef_apply_one, nsVelocityRef_apply_two, sq]
  have hs0 : Real.sin (x 0) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 0)
  have hc0 : Real.cos (x 0) ^ 2 ≤ 1 := Real.cos_sq_le_one (x 0)
  have hs1 : Real.sin (x 1) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 1)
  have hc1 : Real.cos (x 1) ^ 2 ≤ 1 := Real.cos_sq_le_one (x 1)
  have hc2 : Real.cos (x 2) ^ 2 ≤ 1 := Real.cos_sq_le_one (x 2)
  have h1 : (Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) *
      (Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) ≤
      Real.exp (-nsDecay * t) ^ 2 := by
    have h12 : (Real.sin (x 0) * Real.cos (x 1)) ^ 2 ≤ 1 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (Real.sin (x 0)), sq_nonneg (Real.cos (x 1))]
    have hsq : (Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) ^ 2 ≤ 1 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (Real.sin (x 0) * Real.cos (x 1)), sq_nonneg (Real.cos (x 2))]
    have heq : (Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) *
        (Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) =
        Real.exp (-nsDecay * t) ^ 2 * (Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) ^ 2 := by
      ring
    rw [heq]
    nlinarith [sq_nonneg (Real.exp (-nsDecay * t))]
  have h2 : -(Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) *
      -(Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) ≤
      Real.exp (-nsDecay * t) ^ 2 := by
    have h12 : (Real.cos (x 0) * Real.sin (x 1)) ^ 2 ≤ 1 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (Real.cos (x 0)), sq_nonneg (Real.sin (x 1))]
    have hsq : (Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) ^ 2 ≤ 1 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (Real.cos (x 0) * Real.sin (x 1)), sq_nonneg (Real.cos (x 2))]
    have heq : -(Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) *
        -(Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) =
        Real.exp (-nsDecay * t) ^ 2 * (Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) ^ 2 := by
      ring
    rw [heq]
    nlinarith [sq_nonneg (Real.exp (-nsDecay * t))]
  have hsum : (Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) *
        (Real.exp (-nsDecay * t) * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2)) +
      (-(Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) *
        -(Real.exp (-nsDecay * t) * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2)) +
      0 * 0) ≤ (Real.sqrt 2 * Real.exp (-nsDecay * t)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hsq_eq : Real.sqrt ((Real.sqrt 2 * Real.exp (-nsDecay * t)) ^ 2) =
      Real.sqrt 2 * Real.exp (-nsDecay * t) :=
    Real.sqrt_sq (by positivity)
  have hle := Real.sqrt_le_sqrt hsum
  simpa only [add_assoc, hsq_eq] using hle

private lemma memLp_nsPressureRef (t : ℝ) :
    MeasureTheory.MemLp (fun x ↦ nsPressureRef x t) 2 (MeasureTheory.volume.restrict nsDomain) := by
  have _ : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict nsDomain) :=
    ⟨by simpa [MeasureTheory.Measure.restrict_apply_univ] using volume_nsDomain_lt_top⟩
  refine MeasureTheory.MemLp.of_bound
    (contDiff_nsPressureRef_space t).continuous.aestronglyMeasurable
    (Real.exp (-nsDecay * t)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [nsPressureRef_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hs0 : Real.sin (x 0) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 0)
  have hs1 : Real.sin (x 1) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 1)
  have hs2 : Real.sin (x 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 2)
  have h12 : (Real.sin (x 0) * Real.sin (x 1)) ^ 2 ≤ 1 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (Real.sin (x 0)), sq_nonneg (Real.sin (x 1))]
  have hsq : (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 ≤ 1 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (Real.sin (x 0) * Real.sin (x 1)), sq_nonneg (Real.sin (x 2))]
  have habs : |Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)| ≤ 1 := by
    rw [← sq_le_one_iff₀ (abs_nonneg _), sq_abs]
    exact hsq
  rw [abs_mul, abs_mul] at habs
  nlinarith [Real.exp_pos (-nsDecay * t)]

private lemma memLp_id_nsDomain :
    MeasureTheory.MemLp (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) 2
      (MeasureTheory.volume.restrict nsDomain) := by
  have _ : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict nsDomain) :=
    ⟨by simpa [MeasureTheory.Measure.restrict_apply_univ] using volume_nsDomain_lt_top⟩
  have hbdd := isBounded_iff_forall_norm_le.mp isBounded_nsDomain
  obtain ⟨C, hC⟩ := hbdd
  refine MeasureTheory.MemLp.of_bound continuous_id.aestronglyMeasurable (max C 0) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem isOpen_nsDomain.measurableSet] with x hx
  exact (hC x hx).trans (le_max_left C 0)

private lemma pointwiseDiv_id_vec3 (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.pointwiseDiv (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 3 := by
  rw [TauCeti.PDE.pointwiseDiv_apply]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 3
  rw [fderiv_fun_id]
  simp [LinearMap.trace_id]

/-- Joint positive-indicator and non-collapse witness on the `4 × 4 × 4` uniform octree cell
`(0, π/2)^3` at probe point `((π/4, π/4, π/4), 0.5)`:
1. Adding the radial dilation `x` to `v*` breaks incompressibility (`r^c = 3 ≠ 0`), giving
   strictly positive `nsIndicatorSq` and `0 < nsVelocityRelError`, while `nsPressureRelError = 0`.
2. Doubling the reference pressure (`2 * p*`) preserves incompressibility (`r^c = 0`) yet breaks
   momentum balance (`‖r^m‖ > 0`), giving strictly positive `nsIndicatorSq`,
   `nsVelocityRelError = 0`, and `nsPressureRelError = 1`. -/
theorem ns_positive_indicator_and_noncollapse_witness :
    let a : Fin 3 → ℝ := fun _ ↦ 0
    let b : Fin 3 → ℝ := fun _ ↦ 2 * Real.pi
    let hab : ∀ i : Fin 3, a i < b i := fun _ ↦ by positivity
    let K₀ : AxisBox 3 :=
      uniformGridCell a b hab nsInitGridPerAxis (by decide) (fun _ ↦ ⟨0, by decide⟩)
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ Real.pi / 4)
    let pts : Fin 1 → EuclideanSpace ℝ (Fin 3) × ℝ := fun _ ↦ (x₀, nsProxyTime)
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let v_rad : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun z ↦ nsVelocityRef z.1 z.2 + z.1
    let p_dbl : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ :=
      fun z ↦ 2 * nsPressureRef z.1 z.2
    x₀ ∈ K₀.toOpens ∧ x₀ ∈ nsDomain ∧
    0 < nsIndicatorSq nsViscosity (fun z ↦ nsForcing z.1 z.2) nsContinuityWeight K₀ pts ω
      v_rad (fun z ↦ nsPressureRef z.1 z.2) ∧
    0 < nsVelocityRelError nsDomain (fun x ↦ v_rad (x, nsProxyTime))
      (fun x ↦ nsVelocityRef x nsProxyTime) ∧
    nsPressureRelError nsDomain (fun x ↦ nsPressureRef x nsProxyTime)
      (fun x ↦ nsPressureRef x nsProxyTime) = 0 ∧
    0 < nsIndicatorSq nsViscosity (fun z ↦ nsForcing z.1 z.2) nsContinuityWeight K₀ pts ω
      (fun z ↦ nsVelocityRef z.1 z.2) p_dbl ∧
    nsVelocityRelError nsDomain (fun x ↦ nsVelocityRef x nsProxyTime)
      (fun x ↦ nsVelocityRef x nsProxyTime) = 0 ∧
    nsPressureRelError nsDomain (fun x ↦ p_dbl (x, nsProxyTime))
      (fun x ↦ nsPressureRef x nsProxyTime) = 1 := by
  intro a b hab K₀ x₀ pts ω v_rad p_dbl
  have hx₀_K₀ : x₀ ∈ K₀.toOpens := by
    rw [AxisBox.mem_toOpens_iff]
    intro i
    change 0 + ((0 : ℕ) : ℝ) * ((2 * Real.pi - 0) / (nsInitGridPerAxis : ℝ)) < Real.pi / 4 ∧
      Real.pi / 4 < 0 + (((0 : ℕ) : ℝ) + 1) * ((2 * Real.pi - 0) / (nsInitGridPerAxis : ℝ))
    rw [nsInitGridPerAxis_def]
    norm_num
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hx₀_dom : x₀ ∈ nsDomain := quarter_pi_mem_nsDomain
  have hv_ref_pos : 0 < l2NormOn nsDomain (fun x ↦ nsVelocityRef x nsProxyTime) := by
    refine l2NormOn_pos_of_memLp_continuous_ne_zero isOpen_nsDomain
      (contDiff_nsVelocityRef_space nsProxyTime).continuous (memLp_nsVelocityRef nsProxyTime)
      hx₀_dom fun h0 ↦ ?_
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp only [nsVelocityRef_apply_zero, PiLp.zero_apply, x₀] at h00
    change Real.exp (-nsDecay * nsProxyTime) * Real.sin (Real.pi / 4) *
      Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) = 0 at h00
    have hexp : 0 < Real.exp (-nsDecay * nsProxyTime) := Real.exp_pos _
    have hsin : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hcos : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    nlinarith [mul_pos (mul_pos (mul_pos hexp hsin) hcos) hcos]
  have hp_ref_pos : 0 < l2NormOn nsDomain (fun x ↦ nsPressureRef x nsProxyTime) := by
    refine l2NormOn_pos_of_memLp_continuous_ne_zero isOpen_nsDomain
      (contDiff_nsPressureRef_space nsProxyTime).continuous (memLp_nsPressureRef nsProxyTime)
      hx₀_dom fun h0 ↦ ?_
    simp only [nsPressureRef_apply, x₀] at h0
    change Real.exp (-nsDecay * nsProxyTime) * Real.sin (Real.pi / 4) *
      Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4) = 0 at h0
    have hexp : 0 < Real.exp (-nsDecay * nsProxyTime) := Real.exp_pos _
    have hsin : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    nlinarith [mul_pos (mul_pos (mul_pos hexp hsin) hsin) hsin]
  have hid_pos :
      0 < l2NormOn nsDomain (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := by
    refine l2NormOn_pos_of_memLp_continuous_ne_zero isOpen_nsDomain continuous_id memLp_id_nsDomain
      hx₀_dom fun h0 ↦ ?_
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    change Real.pi / 4 = 0 at h00
    linarith [Real.pi_pos]
  have hcont_rad : nsContinuityResidual v_rad (x₀, nsProxyTime) = 3 := by
    rw [nsContinuityResidual_apply]
    have h1 : DifferentiableAt ℝ (fun y ↦ nsVelocityRef y nsProxyTime) x₀ :=
      (contDiff_nsVelocityRef_space nsProxyTime).differentiable (by simp) x₀
    have h2 : DifferentiableAt ℝ (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x₀ :=
      differentiableAt_id
    change TauCeti.PDE.pointwiseDiv ((fun y ↦ nsVelocityRef y nsProxyTime) + id) x₀ = 3
    rw [← PaperLib.PDE.spatialDiv_eq_pointwiseDiv (h1.add h2),
      PaperLib.PDE.spatialDiv_add h1 h2, PaperLib.PDE.spatialDiv_eq_pointwiseDiv h1,
      PaperLib.PDE.spatialDiv_eq_pointwiseDiv h2, pointwiseDiv_nsVelocityRef,
      pointwiseDiv_id_vec3, zero_add]
  have hind_rad : 0 < nsIndicatorSq nsViscosity (fun z ↦ nsForcing z.1 z.2) nsContinuityWeight
      K₀ pts ω v_rad (fun z ↦ nsPressureRef z.1 z.2) := by
    rw [nsIndicatorSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hω0 : ω 0 = 1 := rfl
    have hpts0 : pts 0 = (x₀, nsProxyTime) := rfl
    rw [hω0, hpts0, one_mul, hcont_rad, nsContinuityWeight_def]
    have hvol := K₀.volume_pos
    have hsq : (0 : ℝ) < ‖nsMomentumResidual nsViscosity (fun z ↦ nsForcing z.1 z.2)
        v_rad (fun z ↦ nsPressureRef z.1 z.2) (x₀, nsProxyTime)‖ ^ 2 + 1 * |(3 : ℝ)| ^ 2 := by
      positivity
    exact mul_pos hvol hsq
  have hvel_err_rad : 0 < nsVelocityRelError nsDomain (fun x ↦ v_rad (x, nsProxyTime))
      (fun x ↦ nsVelocityRef x nsProxyTime) := by
    rw [nsVelocityRelError_def, relL2Error_def]
    have hsub : (fun x ↦ v_rad (x, nsProxyTime)) - (fun x ↦ nsVelocityRef x nsProxyTime) = id := by
      ext x i
      simp [v_rad]
    rw [hsub]
    exact div_pos hid_pos hv_ref_pos
  have hmom_dbl : nsMomentumResidual nsViscosity (fun z ↦ nsForcing z.1 z.2)
      (fun z ↦ nsVelocityRef z.1 z.2) p_dbl (x₀, nsProxyTime) =
      ∇ (fun y ↦ nsPressureRef y nsProxyTime) x₀ := by
    rw [nsMomentumResidual_def]
    have hgrad : ∇ (fun y ↦ p_dbl (y, nsProxyTime)) x₀ =
        (2 : ℝ) • ∇ (fun y ↦ nsPressureRef y nsProxyTime) x₀ := by
      have hfn : (fun y ↦ p_dbl (y, nsProxyTime)) =
          (2 : ℝ) • fun y ↦ nsPressureRef y nsProxyTime := rfl
      rw [hfn, TauCeti.gradient_const_smul]
      simp
    have hfor := nsForcing_eq_pde_operator x₀ nsProxyTime
    rw [hgrad, ← hfor]
    module
  have hind_dbl : 0 < nsIndicatorSq nsViscosity (fun z ↦ nsForcing z.1 z.2) nsContinuityWeight
      K₀ pts ω (fun z ↦ nsVelocityRef z.1 z.2) p_dbl := by
    rw [nsIndicatorSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hω0 : ω 0 = 1 := rfl
    have hpts0 : pts 0 = (x₀, nsProxyTime) := rfl
    rw [hω0, hpts0, one_mul, hmom_dbl]
    have hgnz : ∇ (fun y ↦ nsPressureRef y nsProxyTime) x₀ ≠ 0 := by
      intro h0
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      rw [gradient_nsPressureRef] at h00
      simp only [Matrix.cons_val_zero, PiLp.zero_apply, x₀] at h00
      change Real.exp (-nsDecay * nsProxyTime) * Real.cos (Real.pi / 4) *
        Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4) = 0 at h00
      have hexp : 0 < Real.exp (-nsDecay * nsProxyTime) := Real.exp_pos _
      have hsin : 0 < Real.sin (Real.pi / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have hcos : 0 < Real.cos (Real.pi / 4) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      nlinarith [mul_pos (mul_pos (mul_pos hexp hcos) hsin) hsin]
    have hnorm : 0 < ‖∇ (fun y ↦ nsPressureRef y nsProxyTime) x₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hgnz)
    have hcont_nn : 0 ≤ nsContinuityWeight *
        |nsContinuityResidual (fun z ↦ nsVelocityRef z.1 z.2) (x₀, nsProxyTime)| ^ 2 := by
      rw [nsContinuityWeight_def]; positivity
    exact mul_pos K₀.volume_pos (lt_of_lt_of_le hnorm (le_add_of_nonneg_right hcont_nn))
  have hpress_err_dbl : nsPressureRelError nsDomain (fun x ↦ p_dbl (x, nsProxyTime))
      (fun x ↦ nsPressureRef x nsProxyTime) = 1 := by
    rw [nsPressureRelError_def, relL2Error_def]
    have hsub : (fun x ↦ p_dbl (x, nsProxyTime)) - (fun x ↦ nsPressureRef x nsProxyTime) =
        fun x ↦ nsPressureRef x nsProxyTime := by
      ext x
      simp only [Pi.sub_apply, p_dbl]
      ring
    rw [hsub, div_self hp_ref_pos.ne']
  exact ⟨hx₀_K₀, hx₀_dom, hind_rad, hvel_err_rad, nsPressureRelError_self nsDomain _,
    hind_dbl, nsVelocityRelError_self nsDomain _, hpress_err_dbl⟩

/-- Uniform octree refinement of the `4 × 4 × 4` initial grid on `(0, 2π)^3` by `1` step yields
`512` hexahedral cells. -/
theorem ns_uniform_octree_card_512 :
    let a : Fin 3 → ℝ := fun _ ↦ 0
    let b : Fin 3 → ℝ := fun _ ↦ 2 * Real.pi
    ((fun T ↦ refineMesh T T)^[1]
      (uniformGrid a b (fun _ ↦ by positivity) nsInitGridPerAxis (by decide))).card = 512 := by
  intro a b
  rw [card_refineMesh_uniform_iterate, nsInitGridPerAxis_def]
  norm_num

/-- Uniform `8 × 8 × 8` hexahedral mesh vertex count equals `729`. -/
theorem ns_uniform_grid_vertex_count_729 :
    uniformGridVertexCount 3 (2 * nsInitGridPerAxis) = 729 := by
  rw [nsInitGridPerAxis_def]
  exact uniformGridVertexCount_ns_3d

end WitnessesAndBenchmarks

end Papers.arxiv_2606_02475
