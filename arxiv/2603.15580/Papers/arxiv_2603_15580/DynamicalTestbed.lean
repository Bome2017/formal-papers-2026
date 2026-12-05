module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leticia Becher, "A Data-Constrained
   Framework for Marine Biogeochemistry Modeling with Applications to the Paranaguá Estuarine
   Complex", arXiv:2603.15580 (v1), https://arxiv.org/abs/2603.15580. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15580.CalibrationMisfit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dynamical-Systems Calibration Testbed (§§4.0–4.1.3)

Formalization of the ODE testbed systems, exact analytical solutions, attracting fixed points,
finite-time equilibrium bias, limit-cycle asymptotics and finite-spinup trajectory residuals, and
sinusoidal aliasing non-identifiability and Riemann-sum bias from `chapterFramework.tex` §§4.0–4.1.3
under standard Lean axioms. The §4.1.4 Sel'kov glycolysis Hopf feasibility analysis and PEC
stationary nitrate calibration bridge live in `Papers/arxiv-2603.15580/SelkovCalibration.lean`.

## Main declarations

* **Fixed points, attraction, and periodic trajectories**:
  `Papers.«arxiv-2603.15580».IsODEFixedPoint`,
  `Papers.«arxiv-2603.15580».hasDerivAt_const_iff_isODEFixedPoint`,
  `Papers.«arxiv-2603.15580».IsAttractingFixedPoint`,
  `Papers.«arxiv-2603.15580».IsAttractingFixedPoint.of_isLocallyAsymptoticallyStable`,
  `Papers.«arxiv-2603.15580».IsPeriodicTrajectory`.
* **Scalar linear equilibrium test**:
  `Papers.«arxiv-2603.15580».scalarLinearRHS`, `Papers.«arxiv-2603.15580».scalarLinearSol`,
  `Papers.«arxiv-2603.15580».IsScalarLinearSolution`,
  `Papers.«arxiv-2603.15580».eq_scalarLinearSol_of_Ici`,
  `Papers.«arxiv-2603.15580».IsScalarLinearSolution.eq_scalarLinearSol`,
  `Papers.«arxiv-2603.15580».IsScalarLinearSolution.eqOn_Ici`,
  `Papers.«arxiv-2603.15580».IsScalarLinearSolution.tendsto_equil`,
  `Papers.«arxiv-2603.15580».isLyapunovStable_scalarLinearRHS`,
  `Papers.«arxiv-2603.15580».isLocallyAsymptoticallyStable_scalarLinearRHS`,
  `Papers.«arxiv-2603.15580».isGloballyAsymptoticallyStableIn_scalarLinearRHS`,
  `Papers.«arxiv-2603.15580».isAttractingFixedPoint_scalarLinearRHS`,
  `Papers.«arxiv-2603.15580».scalarLinearTimeResidual`,
  `Papers.«arxiv-2603.15580».abs_scalarLinearSol_sub_equil`,
  `Papers.«arxiv-2603.15580».tendsto_scalarLinearTimeResidual`,
  `Papers.«arxiv-2603.15580».scalarLinearSol_ne_equil`,
  `Papers.«arxiv-2603.15580».isConstrainedGlobalMinimizer_scalarLinearEquilResidual_iff`.
* **Cyclic-equilibrium 1- and 2-parameter ODE systems**:
  `Papers.«arxiv-2603.15580».printedCyclicRHS`, `Papers.«arxiv-2603.15580».cyclicRHS`,
  `Papers.«arxiv-2603.15580».cyclicSolX`, `Papers.«arxiv-2603.15580».cyclicSolY`,
  `Papers.«arxiv-2603.15580».hasDerivAt_cyclicSol`,
  `Papers.«arxiv-2603.15580».printedCyclicRHS_not_solved_by_cyclicSol`,
  `Papers.«arxiv-2603.15580».printedCyclicRHS1_not_solved_by_cyclicSol`,
  `Papers.«arxiv-2603.15580».printedCyclicRHS_not_solved_on_Ioi`,
  `Papers.«arxiv-2603.15580».printedCyclicRHS1_not_solved_on_Ioi`,
  `Papers.«arxiv-2603.15580».cyclicRHS_solution_eq_cyclicSol_of_pos`,
  `Papers.«arxiv-2603.15580».cyclicRHS_solution_eq_cyclicSol`,
  `Papers.«arxiv-2603.15580».cyclicSolX_tendsto_limitCycle`,
  `Papers.«arxiv-2603.15580».cyclicSolY_tendsto_limitCycle`,
  `Papers.«arxiv-2603.15580».cyclicSol_tendsto_limitCycle`,
  `Papers.«arxiv-2603.15580».cyclicTrajectoryResidual`,
  `Papers.«arxiv-2603.15580».cyclicTrajectoryResidual_obs_pos_at`,
  `Papers.«arxiv-2603.15580».leastSquaresMisfit_cyclicTrajectoryResidual_obs_pos`,
  `Papers.«arxiv-2603.15580».tendsto_leastSquaresMisfit_cyclicTrajectoryResidual_shift`,
  `Papers.«arxiv-2603.15580».isPeriodicTrajectory_cyclicLimitCycle_rescaled`,
  `Papers.«arxiv-2603.15580».not_periodic_cyclicLimitCycle_div_pi`,
  `Papers.«arxiv-2603.15580».leastSquaresMisfit_cyclicLimitResidual_eq_zero_iff`.
* **Sinusoidal non-identifiability, weighted two-type misfit, and Riemann-sum bias**:
  `Papers.«arxiv-2603.15580».sinCosSol`, `Papers.«arxiv-2603.15580».hasDerivAt_sinCosSol`,
  `Papers.«arxiv-2603.15580».IsSinCosSolution`,
  `Papers.«arxiv-2603.15580».isSinCosSolution_sinCosSol`,
  `Papers.«arxiv-2603.15580».IsSinCosSolution.eq_sinCosSol`,
  `Papers.«arxiv-2603.15580».sinCosSol_shift_counterexample`,
  `Papers.«arxiv-2603.15580».sinCosSol_add_two_pi_int_mul_int`,
  `Papers.«arxiv-2603.15580».sinCosSol_one_eq_iff`,
  `Papers.«arxiv-2603.15580».sinCosSol_eq_on_intGrid_iff_of_diam_lt`,
  `Papers.«arxiv-2603.15580».weightedTwoTypeResidual`,
  `Papers.«arxiv-2603.15580».isConstrainedGlobalMinimizer_sinCosWeighted_iff`,
  `Papers.«arxiv-2603.15580».sinCosWeighted_alpha_zero_nonidentifiable_counterexample`,
  `Papers.«arxiv-2603.15580».sinHalfPeriodIntegral`,
  `Papers.«arxiv-2603.15580».sinHalfPeriodIntegral_eq`,
  `Papers.«arxiv-2603.15580».sinMidpointRiemannSum`,
  `Papers.«arxiv-2603.15580».sinMidpointRiemannSum_zero_ne_sinHalfPeriodIntegral`,
  `Papers.«arxiv-2603.15580».sinMidpointRiemannSum_one_ne_sinHalfPeriodIntegral`.

## Source correspondence

* `chapterFramework.tex` §4.0–4.1, Example 4.2 (`ex:const_equil`, Eq. `dfolstest1.0`), and
  Subsections 4.1.1–4.1.3 (`subsec:ODE001`, `subsec:ODE002`, `odeSinCos`, Eqs. `edo21label`,
  `Soledo21label`, `Limitedo21label`, `edo2label`, `Soledo2label`, `Limitedo2label`,
  `SolodeSinCos`, and `equivSolodeSinCos`) in `arXiv:2603.15580v1`.

## Formalization notes

* In `chapterFramework.tex` Eqs. (`edo21label`) and (`edo2label`) (§4.1.1 and §4.1.2), the `y'`
  equation is printed with `+ \ln(e^a + (t+c)^{-1})` instead of `- \ln(e^a + (t+c)^{-1})`.
  `printedCyclicRHS_not_solved_by_cyclicSol` proves that the stated analytical trajectory fails to
  solve the printed `y'` equation for every `a ≥ 0`, `c > 0`, and `t > 0`, while
  `printedCyclicRHS_not_solved_on_Ioi` refutes global solvability on `(0, ∞)` for all
  `a, b, x0, y0 : ℝ` and `c > 0`, and `hasDerivAt_cyclicSol` and `cyclicRHS_solution_eq_cyclicSol`
  establish exact solvability and uniqueness for the sign-corrected system `cyclicRHS`.
* In `chapterFramework.tex` §4.1.1 (repeated in §4.1.2), the prose writes `s = \pi t` to obtain a
  period-2 rescaling of the `2\pi`-periodic limit cycle; the substitution giving period 2 in `s`
  is `t = \pi s` (`isPeriodicTrajectory_cyclicLimitCycle_rescaled`), whereas `s = \pi t` (i.e.
  `t = s / \pi`) has period `2\pi^2` and is not 2-periodic
  (`not_periodic_cyclicLimitCycle_div_pi`).
* In `chapterFramework.tex` §4.1.3 Eq. (`equivSolodeSinCos`), shifting the frequency by
  `2\pi k` preserves `(\sin(a t), \cos(a t))` at integer sample instants `t \in \mathbb{Z}`
  (`sinCosSol_add_two_pi_int_mul_int`), not at arbitrary real times
  (`sinCosSol_shift_counterexample`).
-/

public section

namespace Papers.arxiv_2603_15580

/-! ### Autonomous Fixed Points and Periodic Trajectories -/

/-- Equilibrium (fixed point) `xStar` of an autonomous vector field `F`, satisfying `F xStar = 0`.
-/
def IsODEFixedPoint {E : Type*} [Zero E] (F : E → E) (xStar : E) : Prop := F xStar = 0
/-- Unapplied definitional equality for `IsODEFixedPoint`. -/
theorem isODEFixedPoint_def {E : Type*} [Zero E] (F : E → E) :
    IsODEFixedPoint F = fun xStar ↦ F xStar = 0 := by rfl
/-- Pointwise characterization of `IsODEFixedPoint`. -/
@[simp] theorem isODEFixedPoint_iff {E : Type*} [Zero E] (F : E → E) (xStar : E) :
    IsODEFixedPoint F xStar ↔ F xStar = 0 := Iff.rfl

/-- A constant trajectory `t ↦ xStar` solves `x' = F(x)` on `ℝ` iff `xStar` is a fixed point. -/
theorem hasDerivAt_const_iff_isODEFixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (xStar : E) :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ xStar) (F xStar) t) ↔ IsODEFixedPoint F xStar := by
  rw [isODEFixedPoint_iff]
  exact ⟨fun h ↦ (h 0).unique (hasDerivAt_const (0 : ℝ) xStar),
    fun h t ↦ h ▸ hasDerivAt_const t xStar⟩

/-- Locally attracting fixed point `xStar` of an autonomous vector field `F`: `xStar` is a fixed
point and every forward solution on `[0, ∞)` starting within some `δ > 0` of `xStar` converges to
`xStar` as `t → ∞`. -/
def IsAttractingFixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → E)
    (xStar : E) : Prop :=
  IsODEFixedPoint F xStar ∧
    ∃ δ > 0, ∀ x : ℝ → E, (∀ t ≥ 0, HasDerivAt x (F (x t)) t) →
      ‖x 0 - xStar‖ < δ → Filter.Tendsto x Filter.atTop (nhds xStar)
/-- Unapplied definitional equality for `IsAttractingFixedPoint`. -/
theorem isAttractingFixedPoint_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) :
    IsAttractingFixedPoint F = fun xStar ↦
      IsODEFixedPoint F xStar ∧
        ∃ δ > 0, ∀ x : ℝ → E, (∀ t ≥ 0, HasDerivAt x (F (x t)) t) →
          ‖x 0 - xStar‖ < δ → Filter.Tendsto x Filter.atTop (nhds xStar) := by rfl
/-- Pointwise characterization of `IsAttractingFixedPoint`. -/
@[simp] theorem isAttractingFixedPoint_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (xStar : E) :
    IsAttractingFixedPoint F xStar ↔
      IsODEFixedPoint F xStar ∧
        ∃ δ > 0, ∀ x : ℝ → E, (∀ t ≥ 0, HasDerivAt x (F (x t)) t) →
          ‖x 0 - xStar‖ < δ → Filter.Tendsto x Filter.atTop (nhds xStar) := Iff.rfl

/-- Any locally asymptotically stable equilibrium in `ODE.IsLocallyAsymptoticallyStable` is an
attracting fixed point in `IsAttractingFixedPoint`. -/
theorem IsAttractingFixedPoint.of_isLocallyAsymptoticallyStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {xStar : E}
    (h : ODE.IsLocallyAsymptoticallyStable F xStar) : IsAttractingFixedPoint F xStar := by
  obtain ⟨hstab, δ, hδ, hattr⟩ := h
  refine ⟨hstab.apply_eq_zero, δ, hδ, fun x hx hinit ↦ ?_⟩
  have hglobal : ODE.IsGlobalForwardODESol F Set.univ (x 0) x :=
    ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ (hx t ht).hasDerivWithinAt⟩
  exact hattr x hglobal hinit

/-- A trajectory `γ : ℝ → E` is periodic with positive period `T > 0`. -/
def IsPeriodicTrajectory {E : Type*} (γ : ℝ → E) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T
/-- Unapplied definitional equality for `IsPeriodicTrajectory`. -/
theorem isPeriodicTrajectory_def {E : Type*} (γ : ℝ → E) :
    IsPeriodicTrajectory γ = fun T ↦ 0 < T ∧ Function.Periodic γ T := by rfl
/-- Pointwise characterization of `IsPeriodicTrajectory`. -/
@[simp] theorem isPeriodicTrajectory_iff {E : Type*} (γ : ℝ → E) (T : ℝ) :
    IsPeriodicTrajectory γ T ↔ 0 < T ∧ Function.Periodic γ T := Iff.rfl

/-! ### Scalar Linear Equilibrium Test -/

/-- Right-hand side `a - b * x` of the scalar linear calibration ODE. -/
def scalarLinearRHS (a b x : ℝ) : ℝ := a - b * x
/-- Unapplied definitional equality for `scalarLinearRHS`. -/
theorem scalarLinearRHS_def : scalarLinearRHS = fun a b x ↦ a - b * x := by rfl
/-- Pointwise evaluation of `scalarLinearRHS`. -/
@[simp] theorem scalarLinearRHS_apply (a b x : ℝ) : scalarLinearRHS a b x = a - b * x := by rfl

/-- Closed-form trajectory `a / b + (x0 - a / b) * exp (-b * t)` of the scalar linear ODE. -/
noncomputable def scalarLinearSol (a b x0 t : ℝ) : ℝ :=
  a / b + (x0 - a / b) * Real.exp (-b * t)
/-- Unapplied definitional equality for `scalarLinearSol`. -/
theorem scalarLinearSol_def :
    scalarLinearSol = fun a b x0 t ↦ a / b + (x0 - a / b) * Real.exp (-b * t) := by rfl
/-- Pointwise evaluation of `scalarLinearSol`. -/
@[simp] theorem scalarLinearSol_apply (a b x0 t : ℝ) :
    scalarLinearSol a b x0 t = a / b + (x0 - a / b) * Real.exp (-b * t) := by rfl

/-- Trajectory predicate for global solutions of `x' = a - b * x` on `ℝ`. -/
def IsScalarLinearSolution (a b : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (scalarLinearRHS a b (x t)) t
/-- Unapplied definitional equality for `IsScalarLinearSolution`. -/
theorem isScalarLinearSolution_def :
    IsScalarLinearSolution = fun a b x ↦ ∀ t : ℝ, HasDerivAt x (scalarLinearRHS a b (x t)) t := by
  rfl
/-- Pointwise characterization of `IsScalarLinearSolution`. -/
@[simp] theorem isScalarLinearSolution_iff (a b : ℝ) (x : ℝ → ℝ) :
    IsScalarLinearSolution a b x ↔ ∀ t : ℝ, HasDerivAt x (scalarLinearRHS a b (x t)) t := Iff.rfl

/-- For `b ≠ 0`, `a / b` is the unique fixed point of `scalarLinearRHS a b`. -/
theorem isODEFixedPoint_scalarLinearRHS_iff {a b xStar : ℝ} (hb : b ≠ 0) :
    IsODEFixedPoint (scalarLinearRHS a b) xStar ↔ xStar = a / b := by
  rw [isODEFixedPoint_iff, scalarLinearRHS_apply, sub_eq_zero, eq_div_iff hb]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Initial condition `scalarLinearSol a b x0 0 = x0`. -/
theorem scalarLinearSol_zero (a b x0 : ℝ) : scalarLinearSol a b x0 0 = x0 := by
  simp [scalarLinearSol_apply]

/-- For `b ≠ 0`, `scalarLinearSol a b x0` solves `x' = a - b * x` globally on `ℝ`. -/
theorem isScalarLinearSolution_scalarLinearSol {a b : ℝ} (hb : b ≠ 0) (x0 : ℝ) :
    IsScalarLinearSolution a b (scalarLinearSol a b x0) := by
  rw [isScalarLinearSolution_iff]
  intro t
  have hlin : HasDerivAt (fun s : ℝ ↦ -b * s) (-b) t := by
    simpa using (hasDerivAt_id t).const_mul (-b)
  have hfull : HasDerivAt (fun s : ℝ ↦ a / b + (x0 - a / b) * Real.exp (-b * s))
      ((x0 - a / b) * (Real.exp (-b * t) * (-b))) t :=
    (hlin.exp.const_mul (x0 - a / b)).const_add (a / b)
  have hrhs : (x0 - a / b) * (Real.exp (-b * t) * (-b)) =
      scalarLinearRHS a b (scalarLinearSol a b x0 t) := by
    rw [scalarLinearRHS_apply, scalarLinearSol_apply]
    have hba : b * (a / b) = a := mul_div_cancel₀ a hb
    linarith [show b * (a / b + (x0 - a / b) * Real.exp (-b * t)) =
      b * (a / b) + b * ((x0 - a / b) * Real.exp (-b * t)) by ring]
  rwa [hrhs] at hfull

private lemma hasDerivWithinAt_scalarLinear_integratingFactor {a b s : ℝ} {x : ℝ → ℝ}
    {S : Set ℝ} (hb : b ≠ 0) (hx : HasDerivWithinAt x (scalarLinearRHS a b (x s)) S s) :
    HasDerivWithinAt (fun u ↦ (x u - a / b) * Real.exp (b * u)) 0 S s := by
  have h2 : HasDerivWithinAt (fun u ↦ Real.exp (b * u)) (Real.exp (b * s) * b) S s := by
    simpa using ((hasDerivAt_id s).const_mul b).exp.hasDerivWithinAt
  have hprod := (hx.sub_const (a / b)).mul h2
  rw [scalarLinearRHS_apply] at hprod
  have hzero :
      (a - b * x s) * Real.exp (b * s) + (x s - a / b) * (Real.exp (b * s) * b) = 0 := by
    calc (a - b * x s) * Real.exp (b * s) + (x s - a / b) * (Real.exp (b * s) * b)
        = (a - b * (a / b)) * Real.exp (b * s) := by ring
      _ = 0 := by rw [mul_div_cancel₀ a hb, sub_self, zero_mul]
  rwa [hzero] at hprod

/-- Forward uniqueness on `[0, ∞)` for any trajectory solving `x' = a - b * x` on `[0, ∞)` when
`b ≠ 0`. -/
theorem eq_scalarLinearSol_of_Ici {a b : ℝ} {x : ℝ → ℝ} (hb : b ≠ 0)
    (hx : ∀ t ≥ 0, HasDerivAt x (scalarLinearRHS a b (x t)) t) {t : ℝ} (ht : 0 ≤ t) :
    x t = scalarLinearSol a b (x 0) t := by
  let g : ℝ → ℝ := fun s ↦ (x s - a / b) * Real.exp (b * s)
  have hg : ∀ s ≥ 0, HasDerivAt g 0 s := fun s hs ↦
    (hasDerivWithinAt_scalarLinear_integratingFactor hb (hx s hs).hasDerivWithinAt).hasDerivAt
      Filter.univ_mem
  have hcont : ContinuousOn g (Set.Icc 0 t) := fun s hs ↦
    (hg s hs.1).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt g 0 (Set.Ici s) s := fun s hs ↦
    (hg s hs.1).hasDerivWithinAt
  have hconst : (x t - a / b) * Real.exp (b * t) = x 0 - a / b := by
    have h := constant_of_has_deriv_right_zero hcont hderiv t (Set.right_mem_Icc.mpr ht)
    simpa [g] using h
  have hexp_mul : Real.exp (b * t) * Real.exp (-b * t) = 1 := by rw [← Real.exp_add]; simp
  have hmul : (x t - a / b) * (Real.exp (b * t) * Real.exp (-b * t)) =
      (x 0 - a / b) * Real.exp (-b * t) := by rw [← mul_assoc, hconst]
  rw [hexp_mul, mul_one] at hmul
  rw [scalarLinearSol_apply]; linarith

/-- Global uniqueness of trajectories solving `x' = a - b * x` when `b ≠ 0`. -/
theorem IsScalarLinearSolution.eq_scalarLinearSol {a b : ℝ} {x : ℝ → ℝ} (hb : b ≠ 0)
    (hx : IsScalarLinearSolution a b x) (t : ℝ) :
    x t = scalarLinearSol a b (x 0) t := by
  let g : ℝ → ℝ := fun s ↦ (x s - a / b) * Real.exp (b * s)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦
    (hasDerivWithinAt_scalarLinear_integratingFactor hb (hx s).hasDerivWithinAt).hasDerivAt
      Filter.univ_mem
  have hconst : (x t - a / b) * Real.exp (b * t) = x 0 - a / b := by
    simpa [g] using is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
      (fun s ↦ (hg s).deriv) t 0
  have hexp_mul : Real.exp (b * t) * Real.exp (-b * t) = 1 := by rw [← Real.exp_add]; simp
  have hmul : (x t - a / b) * (Real.exp (b * t) * Real.exp (-b * t)) =
      (x 0 - a / b) * Real.exp (-b * t) := by rw [← mul_assoc, hconst]
  rw [hexp_mul, mul_one] at hmul
  rw [scalarLinearSol_apply]; linarith

/-- Forward `[0, ∞)` agreement between a global scalar linear solution and `scalarLinearSol`. -/
theorem IsScalarLinearSolution.eqOn_Ici {a b : ℝ} {x : ℝ → ℝ} (hb : b ≠ 0)
    (hx : IsScalarLinearSolution a b x) :
    Set.EqOn x (scalarLinearSol a b (x 0)) (Set.Ici 0) :=
  fun _ ht ↦ eq_scalarLinearSol_of_Ici hb (fun s _ ↦ hx s) ht

/-- Convergence of the closed-form scalar linear trajectory `scalarLinearSol a b x0` to `a / b`
for `0 < b`. -/
theorem scalarLinearSol_tendsto_equil {a b : ℝ} (hb : 0 < b) (x0 : ℝ) :
    Filter.Tendsto (scalarLinearSol a b x0) Filter.atTop (nhds (a / b)) := by
  rw [scalarLinearSol_def]
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -b * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) Filter.tendsto_id
  simpa using ((Real.tendsto_exp_atBot.comp hlin).const_mul (x0 - a / b)).const_add (a / b)

/-- Global asymptotic stability of the equilibrium `a / b` when `0 < b`. -/
theorem IsScalarLinearSolution.tendsto_equil {a b : ℝ} {x : ℝ → ℝ} (hb : 0 < b)
    (hx : IsScalarLinearSolution a b x) : Filter.Tendsto x Filter.atTop (nhds (a / b)) := by
  have heq : x = scalarLinearSol a b (x 0) := funext (hx.eq_scalarLinearSol hb.ne')
  rw [heq]
  exact scalarLinearSol_tendsto_equil hb (x 0)

private lemma abs_sub_equil_le_of_localForwardODESol {a b T : ℝ} {x : ℝ → ℝ}
    (hb : 0 < b) (hx : ODE.IsLocalForwardODESol (scalarLinearRHS a b) Set.univ (x 0) T x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |x t - a / b| ≤ |x 0 - a / b| := by
  let g : ℝ → ℝ := fun s ↦ (x s - a / b) * Real.exp (b * s)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    ((hx.continuousOn.sub continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mono
      (Set.Icc_subset_Icc_right ht.2)
  have hg_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt g 0 (Set.Ici s) s := fun s hs ↦
    hasDerivWithinAt_scalarLinear_integratingFactor hb.ne'
      (hx.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le ht.2⟩)
  have hconst : (x t - a / b) * Real.exp (b * t) = x 0 - a / b := by
    have h := constant_of_has_deriv_right_zero hg_cont hg_deriv t (Set.right_mem_Icc.mpr ht.1)
    simpa [g] using h
  have hexp_mul : Real.exp (b * t) * Real.exp (-b * t) = 1 := by rw [← Real.exp_add]; simp
  have hsol_t : x t - a / b = (x 0 - a / b) * Real.exp (-b * t) := by
    calc x t - a / b = (x t - a / b) * (Real.exp (b * t) * Real.exp (-b * t)) := by
          rw [hexp_mul, mul_one]
      _ = ((x t - a / b) * Real.exp (b * t)) * Real.exp (-b * t) := by rw [mul_assoc]
      _ = (x 0 - a / b) * Real.exp (-b * t) := by rw [hconst]
  rw [hsol_t, abs_mul, abs_of_pos (Real.exp_pos (-b * t))]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))

/-- For `0 < b`, `a / b` is Lyapunov stable for `scalarLinearRHS a b`. -/
theorem isLyapunovStable_scalarLinearRHS {a b : ℝ} (hb : 0 < b) :
    ODE.IsLyapunovStable (scalarLinearRHS a b) (a / b) := by
  refine ODE.isLyapunovStable_iff.mpr
    ⟨(isODEFixedPoint_scalarLinearRHS_iff hb.ne').mpr rfl, fun ε hε ↦ ⟨ε, hε, ?_⟩⟩
  intro T _ x hx h0 t ht
  exact (abs_sub_equil_le_of_localForwardODESol hb hx ht).trans_lt h0

/-- For `0 < b`, `a / b` is globally asymptotically stable in `Set.univ` for
`scalarLinearRHS a b`. -/
theorem isGloballyAsymptoticallyStableIn_scalarLinearRHS {a b : ℝ} (hb : 0 < b) :
    ODE.IsGloballyAsymptoticallyStableIn (scalarLinearRHS a b) Set.univ (a / b) := by
  refine ODE.isGloballyAsymptoticallyStableIn_iff.mpr
    ⟨Set.mem_univ _, isLyapunovStable_scalarLinearRHS hb, fun x hx _ ↦ ?_⟩
  have hsol : ODE.IsGlobalODESolutionIci (fun _ ↦ scalarLinearRHS a b) (x 0) x :=
    ODE.isGlobalForwardODESol_univ_iff.mp hx
  have hderiv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ x s - a / b)
      (-b * (x t - a / b)) (Set.Ici 0) t := fun t ht ↦ by
    have hd := (hsol.hasDerivWithinAt ht).sub_const (a / b)
    have hrhs : scalarLinearRHS a b (x t) = -b * (x t - a / b) := by
      rw [scalarLinearRHS_apply]
      have hba : b * (a / b) = a := mul_div_cancel₀ a hb.ne'
      linarith
    rwa [hrhs] at hd
  have htend := ODE.tendsto_zero_of_hasDerivWithinAt_mul_neg (neg_lt_zero.mpr hb) hderiv
  simpa using htend.add_const (a / b)

/-- For `0 < b`, `a / b` is locally asymptotically stable for `scalarLinearRHS a b`. -/
theorem isLocallyAsymptoticallyStable_scalarLinearRHS {a b : ℝ} (hb : 0 < b) :
    ODE.IsLocallyAsymptoticallyStable (scalarLinearRHS a b) (a / b) :=
  (isGloballyAsymptoticallyStableIn_scalarLinearRHS hb).isLocallyAsymptoticallyStable
    Filter.univ_mem

/-- For `0 < b`, `a / b` is an attracting fixed point of `scalarLinearRHS a b`. -/
theorem isAttractingFixedPoint_scalarLinearRHS {a b : ℝ} (hb : 0 < b) :
    IsAttractingFixedPoint (scalarLinearRHS a b) (a / b) :=
  IsAttractingFixedPoint.of_isLocallyAsymptoticallyStable
    (isLocallyAsymptoticallyStable_scalarLinearRHS hb)

/-- Single-component equilibrium calibration residual `a / b - xBar` for `b = ω 0`. -/
noncomputable def scalarLinearEquilResidual (a xBar : ℝ) (ω : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![a / ω 0 - xBar]
/-- Unapplied definitional equality for `scalarLinearEquilResidual`. -/
theorem scalarLinearEquilResidual_def (a xBar : ℝ) :
    scalarLinearEquilResidual a xBar = fun ω ↦ WithLp.toLp 2 ![a / ω 0 - xBar] := by rfl
/-- Coordinate evaluation of `scalarLinearEquilResidual`. -/
@[simp] theorem scalarLinearEquilResidual_apply (a xBar : ℝ) (ω : EuclideanSpace ℝ (Fin 1))
    (i : Fin 1) : scalarLinearEquilResidual a xBar ω i = a / ω 0 - xBar := by
  fin_cases i; rfl

/-- Finite-time scalar linear calibration residual `x(tMax; b) - xBar` for `b = ω 0`. -/
noncomputable def scalarLinearTimeResidual (a x0 tMax xBar : ℝ) (ω : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![scalarLinearSol a (ω 0) x0 tMax - xBar]
/-- Unapplied definitional equality for `scalarLinearTimeResidual`. -/
theorem scalarLinearTimeResidual_def (a x0 tMax xBar : ℝ) :
    scalarLinearTimeResidual a x0 tMax xBar =
      fun ω ↦ WithLp.toLp 2 ![scalarLinearSol a (ω 0) x0 tMax - xBar] := by rfl
/-- Coordinate evaluation of `scalarLinearTimeResidual`. -/
@[simp] theorem scalarLinearTimeResidual_apply (a x0 tMax xBar : ℝ)
    (ω : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    scalarLinearTimeResidual a x0 tMax xBar ω i =
      scalarLinearSol a (ω 0) x0 tMax - xBar := by
  fin_cases i; rfl

/-- Exact exponential deviation of `scalarLinearSol a b x0 t` from equilibrium `a / b`. -/
theorem abs_scalarLinearSol_sub_equil (a b x0 t : ℝ) :
    |scalarLinearSol a b x0 t - a / b| = |x0 - a / b| * Real.exp (-b * t) := by
  rw [scalarLinearSol_apply, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos (-b * t))]

/-- As the integration horizon `tMax → ∞`, the finite-time scalar linear residual converges to the
equilibrium residual when `0 < ω 0`. -/
theorem tendsto_scalarLinearTimeResidual {a x0 xBar : ℝ} {ω : EuclideanSpace ℝ (Fin 1)}
    (hω : 0 < ω 0) :
    Filter.Tendsto (fun tMax ↦ scalarLinearTimeResidual a x0 tMax xBar ω)
      Filter.atTop (nhds (scalarLinearEquilResidual a xBar ω)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ ?_)
  fin_cases i
  simpa [scalarLinearEquilResidual_apply] using (scalarLinearSol_tendsto_equil hω x0).sub_const xBar

/-- Non-equilibrium finite-time bias: whenever `x0 ≠ a / b`, the analytical scalar linear
trajectory `scalarLinearSol a b x0 t` never attains the equilibrium `a / b` at any finite time
`t`. -/
theorem scalarLinearSol_ne_equil {a b x0 : ℝ} (hx0 : x0 ≠ a / b) (t : ℝ) :
    scalarLinearSol a b x0 t ≠ a / b := by
  rw [scalarLinearSol_apply]
  intro h
  have hmul : (x0 - a / b) * Real.exp (-b * t) = 0 := by linarith
  exact hx0 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (Real.exp_pos _).ne'))

/-- On positive decay rates `0 < ω 0`, the equilibrium least-squares misfit vanishes iff
`ω 0 = a / xBar`. -/
theorem leastSquaresMisfit_scalarLinearEquilResidual_eq_zero_iff {a xBar : ℝ} (ha : 0 < a)
    (hxBar : 0 < xBar) {ω : EuclideanSpace ℝ (Fin 1)} (hω : 0 < ω 0) :
    leastSquaresMisfit (scalarLinearEquilResidual a xBar) ω = 0 ↔ ω 0 = a / xBar := by
  rw [leastSquaresMisfit_eq_zero_iff]
  constructor
  · intro h
    have h0 : a / ω 0 - xBar = 0 := by simpa using congrArg (fun v ↦ v 0) h
    have hmul : a = xBar * ω 0 := (div_eq_iff hω.ne').mp (sub_eq_zero.mp h0)
    exact (eq_div_iff hxBar.ne').mpr (by linarith)
  · intro h
    ext i
    simp [scalarLinearEquilResidual_apply, h, div_div_cancel₀ ha.ne']

/-- On `{u | 0 < u 0}`, `a / xBar` is the unique constrained global minimizer of the equilibrium
least-squares misfit for positive `a` and `xBar`. -/
theorem isConstrainedGlobalMinimizer_scalarLinearEquilResidual_iff {a xBar : ℝ} (ha : 0 < a)
    (hxBar : 0 < xBar) (ω : EuclideanSpace ℝ (Fin 1)) :
    IsConstrainedGlobalMinimizer (leastSquaresMisfit (scalarLinearEquilResidual a xBar))
        {u | 0 < u 0} ω ↔ ω = WithLp.toLp 2 ![a / xBar] := by
  set ωStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![a / xBar]
  have hωStar_pos : 0 < ωStar 0 := div_pos ha hxBar
  have hωStar_zero : leastSquaresMisfit (scalarLinearEquilResidual a xBar) ωStar = 0 :=
    (leastSquaresMisfit_scalarLinearEquilResidual_eq_zero_iff ha hxBar hωStar_pos).mpr rfl
  constructor
  · intro hmin
    obtain ⟨hmem, hle⟩ := isConstrainedGlobalMinimizer_iff.mp hmin
    have h0 : leastSquaresMisfit (scalarLinearEquilResidual a xBar) ω = 0 :=
      le_antisymm ((hle ωStar hωStar_pos).trans hωStar_zero.le) (leastSquaresMisfit_nonneg _ ω)
    have hcoord := (leastSquaresMisfit_scalarLinearEquilResidual_eq_zero_iff ha hxBar hmem).mp h0
    ext i; fin_cases i; simpa [ωStar] using hcoord
  · rintro rfl
    exact isConstrainedGlobalMinimizer_leastSquaresMisfit_of_eq_zero hωStar_pos
      (leastSquaresMisfit_eq_zero_iff.mp hωStar_zero)

/-- Benchmark specialization at `a = 2` and `xBar = 1 / 5` uniquely recovers `b = 10`. -/
theorem scalarLinear_benchmark_minimizer :
    IsConstrainedGlobalMinimizer (leastSquaresMisfit (scalarLinearEquilResidual 2 (1 / 5)))
      {u | 0 < u 0} (WithLp.toLp 2 ![10]) := by
  refine (isConstrainedGlobalMinimizer_scalarLinearEquilResidual_iff (a := 2) (xBar := 1 / 5)
    (by norm_num) (by norm_num) _).mpr ?_
  ext i; fin_cases i; norm_num

/-! ### Cyclic-Equilibrium 1- and 2-Parameter ODE Systems -/

/-- Unedited printed two-parameter cyclic vector field (with `+ log (exp a + (t + c)⁻¹)` in its
second component). -/
noncomputable def printedCyclicRHS (a b c x0 y0 t x y : ℝ) : ℝ × ℝ :=
  (-y - (t + c) ^ (-2 : ℤ) / (Real.exp a + (t + c)⁻¹) + Real.log (Real.exp b + (t + c)⁻¹) + y0,
    x - (t + c) ^ (-2 : ℤ) / (Real.exp b + (t + c)⁻¹) + Real.log (Real.exp a + (t + c)⁻¹) - x0)
/-- Unapplied definitional equality for `printedCyclicRHS`. -/
theorem printedCyclicRHS_def :
    printedCyclicRHS = fun a b c x0 y0 t x y ↦
      (-y - (t + c) ^ (-2 : ℤ) / (Real.exp a + (t + c)⁻¹) +
          Real.log (Real.exp b + (t + c)⁻¹) + y0,
        x - (t + c) ^ (-2 : ℤ) / (Real.exp b + (t + c)⁻¹) +
          Real.log (Real.exp a + (t + c)⁻¹) - x0) := by rfl
/-- Pointwise evaluation of `printedCyclicRHS`. -/
@[simp] theorem printedCyclicRHS_apply (a b c x0 y0 t x y : ℝ) :
    printedCyclicRHS a b c x0 y0 t x y =
      (-y - (t + c) ^ (-2 : ℤ) / (Real.exp a + (t + c)⁻¹) +
          Real.log (Real.exp b + (t + c)⁻¹) + y0,
        x - (t + c) ^ (-2 : ℤ) / (Real.exp b + (t + c)⁻¹) +
          Real.log (Real.exp a + (t + c)⁻¹) - x0) := by rfl

/-- Unedited printed one-parameter cyclic vector field (`b = a`). -/
noncomputable def printedCyclicRHS1 (a c x0 y0 t x y : ℝ) : ℝ × ℝ :=
  printedCyclicRHS a a c x0 y0 t x y
/-- Unapplied definitional equality for `printedCyclicRHS1`. -/
theorem printedCyclicRHS1_def :
    printedCyclicRHS1 = fun a c x0 y0 t x y ↦ printedCyclicRHS a a c x0 y0 t x y := by rfl
/-- Pointwise evaluation of `printedCyclicRHS1`. -/
@[simp] theorem printedCyclicRHS1_apply (a c x0 y0 t x y : ℝ) :
    printedCyclicRHS1 a c x0 y0 t x y = printedCyclicRHS a a c x0 y0 t x y := by rfl

/-- Sign-corrected two-parameter cyclic vector field (with `- log (exp a + (t + c)⁻¹)` in its
second component). -/
noncomputable def cyclicRHS (a b c x0 y0 t x y : ℝ) : ℝ × ℝ :=
  (-y - (t + c) ^ (-2 : ℤ) / (Real.exp a + (t + c)⁻¹) + Real.log (Real.exp b + (t + c)⁻¹) + y0,
    x - (t + c) ^ (-2 : ℤ) / (Real.exp b + (t + c)⁻¹) - Real.log (Real.exp a + (t + c)⁻¹) - x0)
/-- Unapplied definitional equality for `cyclicRHS`. -/
theorem cyclicRHS_def :
    cyclicRHS = fun a b c x0 y0 t x y ↦
      (-y - (t + c) ^ (-2 : ℤ) / (Real.exp a + (t + c)⁻¹) +
          Real.log (Real.exp b + (t + c)⁻¹) + y0,
        x - (t + c) ^ (-2 : ℤ) / (Real.exp b + (t + c)⁻¹) -
          Real.log (Real.exp a + (t + c)⁻¹) - x0) := by rfl
/-- Pointwise evaluation of `cyclicRHS`. -/
@[simp] theorem cyclicRHS_apply (a b c x0 y0 t x y : ℝ) :
    cyclicRHS a b c x0 y0 t x y =
      (-y - (t + c) ^ (-2 : ℤ) / (Real.exp a + (t + c)⁻¹) +
          Real.log (Real.exp b + (t + c)⁻¹) + y0,
        x - (t + c) ^ (-2 : ℤ) / (Real.exp b + (t + c)⁻¹) -
          Real.log (Real.exp a + (t + c)⁻¹) - x0) := by rfl

/-- Sign-corrected one-parameter cyclic vector field (`b = a`). -/
noncomputable def cyclicRHS1 (a c x0 y0 t x y : ℝ) : ℝ × ℝ := cyclicRHS a a c x0 y0 t x y
/-- Unapplied definitional equality for `cyclicRHS1`. -/
theorem cyclicRHS1_def :
    cyclicRHS1 = fun a c x0 y0 t x y ↦ cyclicRHS a a c x0 y0 t x y := by rfl
/-- Pointwise evaluation of `cyclicRHS1`. -/
@[simp] theorem cyclicRHS1_apply (a c x0 y0 t x y : ℝ) :
    cyclicRHS1 a c x0 y0 t x y = cyclicRHS a a c x0 y0 t x y := by rfl

/-- Analytical first coordinate `log (exp a + (t + c)⁻¹) + cos t + x0` of the cyclic ODE. -/
noncomputable def cyclicSolX (a c x0 t : ℝ) : ℝ :=
  Real.log (Real.exp a + (t + c)⁻¹) + Real.cos t + x0
/-- Unapplied definitional equality for `cyclicSolX`. -/
theorem cyclicSolX_def :
    cyclicSolX = fun a c x0 t ↦ Real.log (Real.exp a + (t + c)⁻¹) + Real.cos t + x0 := by rfl
/-- Pointwise evaluation of `cyclicSolX`. -/
@[simp] theorem cyclicSolX_apply (a c x0 t : ℝ) :
    cyclicSolX a c x0 t = Real.log (Real.exp a + (t + c)⁻¹) + Real.cos t + x0 := by rfl

/-- Analytical second coordinate `log (exp b + (t + c)⁻¹) + sin t + y0` of the cyclic ODE. -/
noncomputable def cyclicSolY (b c y0 t : ℝ) : ℝ :=
  Real.log (Real.exp b + (t + c)⁻¹) + Real.sin t + y0
/-- Unapplied definitional equality for `cyclicSolY`. -/
theorem cyclicSolY_def :
    cyclicSolY = fun b c y0 t ↦ Real.log (Real.exp b + (t + c)⁻¹) + Real.sin t + y0 := by rfl
/-- Pointwise evaluation of `cyclicSolY`. -/
@[simp] theorem cyclicSolY_apply (b c y0 t : ℝ) :
    cyclicSolY b c y0 t = Real.log (Real.exp b + (t + c)⁻¹) + Real.sin t + y0 := by rfl

private theorem hasDerivAt_log_exp_add_inv {p c t : ℝ} (htc : 0 < t + c) :
    HasDerivAt (fun s : ℝ ↦ Real.log (Real.exp p + (s + c)⁻¹))
      (-((t + c) ^ (-2 : ℤ) / (Real.exp p + (t + c)⁻¹))) t := by
  have hadd : HasDerivAt (fun s : ℝ ↦ Real.exp p + (s + c)⁻¹) (-(1 : ℝ) / (t + c) ^ 2) t :=
    (((hasDerivAt_id t).add_const c).inv htc.ne').const_add (Real.exp p)
  have hlog := hadd.log (by positivity : (0 : ℝ) < Real.exp p + (t + c)⁻¹).ne'
  have hpow : (t + c) ^ (-2 : ℤ) = (1 : ℝ) / (t + c) ^ 2 := by rw [zpow_neg, zpow_ofNat, one_div]
  have heq : (-(1 : ℝ) / (t + c) ^ 2) / (Real.exp p + (t + c)⁻¹) =
      -((t + c) ^ (-2 : ℤ) / (Real.exp p + (t + c)⁻¹)) := by rw [hpow]; ring
  rwa [heq] at hlog

/-- Exact analytical ODE verification for the sign-corrected two-parameter cyclic system whenever
`0 < t + c`. -/
theorem hasDerivAt_cyclicSol {a b c x0 y0 t : ℝ} (htc : 0 < t + c) :
    HasDerivAt (cyclicSolX a c x0)
        (cyclicRHS a b c x0 y0 t (cyclicSolX a c x0 t) (cyclicSolY b c y0 t)).1 t ∧
      HasDerivAt (cyclicSolY b c y0)
        (cyclicRHS a b c x0 y0 t (cyclicSolX a c x0 t) (cyclicSolY b c y0 t)).2 t := by
  have hx := ((hasDerivAt_log_exp_add_inv (p := a) htc).add (Real.hasDerivAt_cos t)).add_const x0
  have hy := ((hasDerivAt_log_exp_add_inv (p := b) htc).add (Real.hasDerivAt_sin t)).add_const y0
  have hxeq : -((t + c) ^ (-2 : ℤ) / (Real.exp a + (t + c)⁻¹)) + -Real.sin t =
      (cyclicRHS a b c x0 y0 t (cyclicSolX a c x0 t) (cyclicSolY b c y0 t)).1 := by
    simp only [cyclicRHS_apply, cyclicSolX_apply, cyclicSolY_apply]; ring
  have hyeq : -((t + c) ^ (-2 : ℤ) / (Real.exp b + (t + c)⁻¹)) + Real.cos t =
      (cyclicRHS a b c x0 y0 t (cyclicSolX a c x0 t) (cyclicSolY b c y0 t)).2 := by
    simp only [cyclicRHS_apply, cyclicSolX_apply, cyclicSolY_apply]; ring
  rw [hxeq] at hx; rw [hyeq] at hy
  exact ⟨hx, hy⟩

/-- Exact analytical ODE verification for the sign-corrected one-parameter cyclic system
(`b = a`). -/
theorem hasDerivAt_cyclicSol_oneParam {a c x0 y0 t : ℝ} (htc : 0 < t + c) :
    HasDerivAt (cyclicSolX a c x0)
        (cyclicRHS1 a c x0 y0 t (cyclicSolX a c x0 t) (cyclicSolY a c y0 t)).1 t ∧
      HasDerivAt (cyclicSolY a c y0)
        (cyclicRHS1 a c x0 y0 t (cyclicSolX a c x0 t) (cyclicSolY a c y0 t)).2 t := by
  simpa [cyclicRHS1_apply] using hasDerivAt_cyclicSol (a := a) (b := a) (x0 := x0) (y0 := y0) htc

/-- Counterexample showing that for every `a ≥ 0`, `c > 0`, and `t > 0`, the stated analytical
trajectory fails to solve the unedited printed second equation `printedCyclicRHS`. -/
theorem printedCyclicRHS_not_solved_by_cyclicSol {a b c x0 y0 t : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (ht : 0 < t) :
    ¬ HasDerivAt (cyclicSolY b c y0)
        (printedCyclicRHS a b c x0 y0 t (cyclicSolX a c x0 t) (cyclicSolY b c y0 t)).2 t := by
  intro hprinted
  have htc : 0 < t + c := by linarith
  have heq := hprinted.unique (hasDerivAt_cyclicSol (a := a) (b := b) (x0 := x0) (y0 := y0) htc).2
  simp only [printedCyclicRHS_apply, cyclicRHS_apply] at heq
  have hgt1 : 1 < Real.exp a + (t + c)⁻¹ := by
    linarith [Real.one_le_exp ha, inv_pos.mpr htc]
  linarith [Real.log_pos hgt1]

/-- One-parameter specialization (`b = a`) of `printedCyclicRHS_not_solved_by_cyclicSol`. -/
theorem printedCyclicRHS1_not_solved_by_cyclicSol {a c x0 y0 t : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (ht : 0 < t) :
    ¬ HasDerivAt (cyclicSolY a c y0)
        (printedCyclicRHS1 a c x0 y0 t (cyclicSolX a c x0 t) (cyclicSolY a c y0 t)).2 t := by
  simpa [printedCyclicRHS1_apply] using
    printedCyclicRHS_not_solved_by_cyclicSol (a := a) (b := a) (x0 := x0) (y0 := y0) ha hc ht

/-- Unrestricted refutation on `(0, ∞)` of the unedited printed second equation `printedCyclicRHS`:
for all `a, b, c, x0, y0 : ℝ` with `0 < c`, the stated analytical trajectory fails to solve
`printedCyclicRHS` globally on `(0, ∞)`. -/
theorem printedCyclicRHS_not_solved_on_Ioi {a b c x0 y0 : ℝ} (hc : 0 < c) :
    ¬ ∀ t > 0, HasDerivAt (cyclicSolY b c y0)
        (printedCyclicRHS a b c x0 y0 t (cyclicSolX a c x0 t) (cyclicSolY b c y0 t)).2 t := by
  intro hprinted
  by_cases ha : 0 ≤ a
  · exact printedCyclicRHS_not_solved_by_cyclicSol ha hc one_pos (hprinted 1 one_pos)
  · push Not at ha
    have hexp_lt : Real.exp a < 1 := Real.exp_lt_one_iff.mpr ha
    let d : ℝ := (1 - Real.exp a) / 2
    have hd_pos : 0 < d := by dsimp [d]; linarith
    let t : ℝ := max 1 (d⁻¹ - c + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
    have htc : 0 < t + c := by linarith
    have hinv_lt : (t + c)⁻¹ < d := by
      have hd_inv_lt : d⁻¹ < t + c := by dsimp [t]; linarith [le_max_right 1 (d⁻¹ - c + 1)]
      exact (inv_lt_comm₀ hd_pos htc).mp hd_inv_lt
    have hsum_pos : 0 < Real.exp a + (t + c)⁻¹ := by positivity
    have hsum_lt : Real.exp a + (t + c)⁻¹ < 1 := by
      have hd_lt : Real.exp a + d < 1 := by dsimp [d]; linarith
      linarith
    have hlog_neg : Real.log (Real.exp a + (t + c)⁻¹) < 0 :=
      Real.log_neg hsum_pos hsum_lt
    have heq := (hprinted t ht_pos).unique
      (hasDerivAt_cyclicSol (a := a) (b := b) (x0 := x0) (y0 := y0) htc).2
    simp only [printedCyclicRHS_apply, cyclicRHS_apply] at heq
    linarith

/-- One-parameter specialization (`b = a`) of `printedCyclicRHS_not_solved_on_Ioi`. -/
theorem printedCyclicRHS1_not_solved_on_Ioi {a c x0 y0 : ℝ} (hc : 0 < c) :
    ¬ ∀ t > 0, HasDerivAt (cyclicSolY a c y0)
        (printedCyclicRHS1 a c x0 y0 t (cyclicSolX a c x0 t) (cyclicSolY a c y0 t)).2 t := by
  simpa [printedCyclicRHS1_apply] using
    printedCyclicRHS_not_solved_on_Ioi (a := a) (b := a) (x0 := x0) (y0 := y0) hc

/-- Complete trajectory uniqueness on `(0, ∞)` for the sign-corrected cyclic ODE system starting
from any initial instant `t₀ > 0`. -/
theorem cyclicRHS_solution_eq_cyclicSol_of_pos {a b c x0 y0 t₀ : ℝ} {x y : ℝ → ℝ}
    (hc : 0 < c) (ht₀ : 0 < t₀)
    (hsol : ∀ t > 0,
      HasDerivAt x (cyclicRHS a b c x0 y0 t (x t) (y t)).1 t ∧
        HasDerivAt y (cyclicRHS a b c x0 y0 t (x t) (y t)).2 t)
    (hx0 : x t₀ = cyclicSolX a c x0 t₀) (hy0 : y t₀ = cyclicSolY b c y0 t₀)
    {t : ℝ} (ht : 0 < t) :
    x t = cyclicSolX a c x0 t ∧ y t = cyclicSolY b c y0 t := by
  let u : ℝ → ℝ := fun s ↦ x s - cyclicSolX a c x0 s
  let v : ℝ → ℝ := fun s ↦ y s - cyclicSolY b c y0 s
  let E : ℝ → ℝ := fun s ↦ u s ^ 2 + v s ^ 2
  have hE : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt E 0 s := fun s hs ↦ by
    have hsc : 0 < s + c := by linarith [Set.mem_Ioi.mp hs]
    have h1 := hsol s hs
    have h2 := hasDerivAt_cyclicSol (a := a) (b := b) (x0 := x0) (y0 := y0) hsc
    have hu : HasDerivAt u (-v s) s := by
      have hsub := h1.1.sub h2.1
      have hdiff : (cyclicRHS a b c x0 y0 s (x s) (y s)).1 -
          (cyclicRHS a b c x0 y0 s (cyclicSolX a c x0 s) (cyclicSolY b c y0 s)).1 = -v s := by
        simp only [cyclicRHS_apply, v]; ring
      rwa [hdiff] at hsub
    have hv : HasDerivAt v (u s) s := by
      have hsub := h1.2.sub h2.2
      have hdiff : (cyclicRHS a b c x0 y0 s (x s) (y s)).2 -
          (cyclicRHS a b c x0 y0 s (cyclicSolX a c x0 s) (cyclicSolY b c y0 s)).2 = u s := by
        simp only [cyclicRHS_apply, u]; ring
      rwa [hdiff] at hsub
    have hsq := (hu.pow 2).add (hv.pow 2)
    have hzero : ((2 : ℕ) : ℝ) * u s ^ (2 - 1) * (-v s) +
        ((2 : ℕ) : ℝ) * v s ^ (2 - 1) * u s = 0 := by push_cast; ring
    rwa [hzero] at hsq
  have hconst : E t = E t₀ :=
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi (convex_Ioi (0 : ℝ)).isPreconnected
      (fun s hs ↦ (hE s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hE s hs).deriv) ht ht₀
  have hEt : u t ^ 2 + v t ^ 2 = 0 := by
    have hEt₀ : E t₀ = 0 := by simp [E, u, v, hx0, hy0]
    simpa [E] using hconst.trans hEt₀
  exact ⟨sub_eq_zero.mp (by nlinarith [sq_nonneg (u t), sq_nonneg (v t)]),
    sub_eq_zero.mp (by nlinarith [sq_nonneg (u t), sq_nonneg (v t)])⟩

/-- Complete trajectory uniqueness on `(0, ∞)` for the sign-corrected cyclic ODE system. -/
theorem cyclicRHS_solution_eq_cyclicSol {a b c x0 y0 : ℝ} {x y : ℝ → ℝ} (hc : 0 < c)
    (hsol : ∀ t > 0,
      HasDerivAt x (cyclicRHS a b c x0 y0 t (x t) (y t)).1 t ∧
        HasDerivAt y (cyclicRHS a b c x0 y0 t (x t) (y t)).2 t)
    (hx1 : x 1 = cyclicSolX a c x0 1) (hy1 : y 1 = cyclicSolY b c y0 1) {t : ℝ} (ht : 0 < t) :
    x t = cyclicSolX a c x0 t ∧ y t = cyclicSolY b c y0 t :=
  cyclicRHS_solution_eq_cyclicSol_of_pos hc one_pos hsol hx1 hy1 ht

private theorem tendsto_log_exp_add_inv_sub (p c : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ Real.log (Real.exp p + (t + c)⁻¹) - p) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun t : ℝ ↦ (t + c)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop c Filter.tendsto_id)
  have harg : Filter.Tendsto (fun t : ℝ ↦ Real.exp p + (t + c)⁻¹) Filter.atTop
      (nhds (Real.exp p)) := by simpa using hinv.const_add (Real.exp p)
  have hlog : Filter.Tendsto (fun t : ℝ ↦ Real.log (Real.exp p + (t + c)⁻¹)) Filter.atTop
      (nhds p) := by
    have hcomp := (Real.continuousAt_log (Real.exp_pos p).ne').tendsto.comp harg
    simpa [Function.comp_def, Real.log_exp] using hcomp
  simpa using hlog.sub_const p

/-- Asymptotic convergence of `cyclicSolX a c 0` to the limit-cycle first coordinate `a + cos t`.
-/
theorem cyclicSolX_tendsto_limitCycle (a c : ℝ) :
    Filter.Tendsto (fun t ↦ cyclicSolX a c 0 t - (a + Real.cos t)) Filter.atTop (nhds 0) := by
  have hfun : (fun t ↦ cyclicSolX a c 0 t - (a + Real.cos t)) =
      fun t ↦ Real.log (Real.exp a + (t + c)⁻¹) - a := by
    ext t; simp only [cyclicSolX_apply]; ring
  rw [hfun]; exact tendsto_log_exp_add_inv_sub a c

/-- Asymptotic convergence of `cyclicSolY b c 0` to the limit-cycle second coordinate `b + sin t`.
-/
theorem cyclicSolY_tendsto_limitCycle (b c : ℝ) :
    Filter.Tendsto (fun t ↦ cyclicSolY b c 0 t - (b + Real.sin t)) Filter.atTop (nhds 0) := by
  have hfun : (fun t ↦ cyclicSolY b c 0 t - (b + Real.sin t)) =
      fun t ↦ Real.log (Real.exp b + (t + c)⁻¹) - b := by
    ext t; simp only [cyclicSolY_apply]; ring
  rw [hfun]; exact tendsto_log_exp_add_inv_sub b c

/-- Asymptotic periodic limit cycle `(a + cos t, b + sin t)`. -/
noncomputable def cyclicLimitCycle (a b t : ℝ) : ℝ × ℝ := (a + Real.cos t, b + Real.sin t)
/-- Unapplied definitional equality for `cyclicLimitCycle`. -/
theorem cyclicLimitCycle_def :
    cyclicLimitCycle = fun a b t ↦ (a + Real.cos t, b + Real.sin t) := by rfl
/-- Pointwise evaluation of `cyclicLimitCycle`. -/
@[simp] theorem cyclicLimitCycle_apply (a b t : ℝ) :
    cyclicLimitCycle a b t = (a + Real.cos t, b + Real.sin t) := by rfl

/-- The asymptotic limit cycle `cyclicLimitCycle a b` is `2π`-periodic. -/
theorem isPeriodicTrajectory_cyclicLimitCycle (a b : ℝ) :
    IsPeriodicTrajectory (cyclicLimitCycle a b) (2 * Real.pi) :=
  ⟨mul_pos two_pos Real.pi_pos, fun t ↦ by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]⟩

/-- Under the time rescaling `t = π * s`, the limit cycle is 2-periodic in `s`. -/
theorem isPeriodicTrajectory_cyclicLimitCycle_rescaled (a b : ℝ) :
    IsPeriodicTrajectory (fun s ↦ cyclicLimitCycle a b (Real.pi * s)) 2 := by
  refine ⟨by norm_num, fun s ↦ ?_⟩
  simp only [cyclicLimitCycle_apply]
  have h : Real.pi * (s + 2) = Real.pi * s + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Counterexample showing that the inverted scaling `t = s / π` (corresponding to `s = π * t`)
does not yield a 2-periodic limit cycle. -/
theorem not_periodic_cyclicLimitCycle_div_pi (a b : ℝ) :
    ¬ Function.Periodic (fun s ↦ cyclicLimitCycle a b (s / Real.pi)) 2 := by
  intro hper
  have h0 := congrArg Prod.fst (hper 0)
  simp only [cyclicLimitCycle_apply, zero_add, zero_div, Real.cos_zero, add_right_inj] at h0
  have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hlt_pi : 2 / Real.pi < Real.pi := by
    rw [div_lt_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_three]
  have hcos_lt : Real.cos (2 / Real.pi) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpos.le, hlt_pi.le⟩ hpos
  rw [Real.cos_zero] at hcos_lt; linarith

/-- Pointwise Euclidean residual vector comparing `cyclicLimitCycle (ω 0) (ω 1)` against
`cyclicLimitCycle aObs bObs` at `N + 1` sample instants `tSample`. -/
noncomputable def cyclicLimitResidual {N : ℕ} (aObs bObs : ℝ) (tSample : Fin (N + 1) → ℝ)
    (ω : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun i ↦
    ‖WithLp.toLp 2 ![(cyclicLimitCycle (ω 0) (ω 1) (tSample i)).1 -
          (cyclicLimitCycle aObs bObs (tSample i)).1,
        (cyclicLimitCycle (ω 0) (ω 1) (tSample i)).2 -
          (cyclicLimitCycle aObs bObs (tSample i)).2]‖
/-- Unapplied definitional equality for `cyclicLimitResidual`. -/
theorem cyclicLimitResidual_def {N : ℕ} (aObs bObs : ℝ) (tSample : Fin (N + 1) → ℝ) :
    cyclicLimitResidual aObs bObs tSample = fun ω ↦
      WithLp.toLp 2 fun i ↦
        ‖WithLp.toLp 2 ![(cyclicLimitCycle (ω 0) (ω 1) (tSample i)).1 -
              (cyclicLimitCycle aObs bObs (tSample i)).1,
            (cyclicLimitCycle (ω 0) (ω 1) (tSample i)).2 -
              (cyclicLimitCycle aObs bObs (tSample i)).2]‖ := by rfl
/-- Pointwise evaluation of `cyclicLimitResidual` at sample index `i`. -/
@[simp] theorem cyclicLimitResidual_apply {N : ℕ} (aObs bObs : ℝ) (tSample : Fin (N + 1) → ℝ)
    (ω : EuclideanSpace ℝ (Fin 2)) (i : Fin (N + 1)) :
    cyclicLimitResidual aObs bObs tSample ω i =
      ‖WithLp.toLp 2 ![(cyclicLimitCycle (ω 0) (ω 1) (tSample i)).1 -
            (cyclicLimitCycle aObs bObs (tSample i)).1,
          (cyclicLimitCycle (ω 0) (ω 1) (tSample i)).2 -
            (cyclicLimitCycle aObs bObs (tSample i)).2]‖ := by rfl

/-- Closed-form sum-of-squares expansion of the asymptotic limit-cycle least-squares misfit. -/
theorem leastSquaresMisfit_cyclicLimitResidual_eq {N : ℕ} (aObs bObs : ℝ)
    (tSample : Fin (N + 1) → ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
    leastSquaresMisfit (cyclicLimitResidual aObs bObs tSample) ω =
      ∑ _i : Fin (N + 1), ((ω 0 - aObs) ^ 2 + (ω 1 - bObs) ^ 2) := by
  rw [leastSquaresMisfit_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cyclicLimitResidual_apply, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, cyclicLimitCycle_apply,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Limit-cycle parameter identifiability: the asymptotic least-squares misfit vanishes iff
`ω 0 = aObs` and `ω 1 = bObs`. -/
theorem leastSquaresMisfit_cyclicLimitResidual_eq_zero_iff {N : ℕ} (aObs bObs : ℝ)
    (tSample : Fin (N + 1) → ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
    leastSquaresMisfit (cyclicLimitResidual aObs bObs tSample) ω = 0 ↔
      ω 0 = aObs ∧ ω 1 = bObs := by
  rw [leastSquaresMisfit_cyclicLimitResidual_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hN : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
  have hsum : (ω 0 - aObs) ^ 2 + (ω 1 - bObs) ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left hN.ne'
  exact ⟨by nlinarith [sq_nonneg (ω 0 - aObs), sq_nonneg (ω 1 - bObs)],
    by nlinarith [sq_nonneg (ω 0 - aObs), sq_nonneg (ω 1 - bObs)]⟩

/-- General `(x0, y0)` Euclidean convergence of `(cyclicSolX a c x0, cyclicSolY b c y0)` to the
shifted asymptotic limit cycle `(x0 + (cyclicLimitCycle a b).1, y0 + (cyclicLimitCycle a b).2)`.
-/
theorem cyclicSol_tendsto_limitCycle (a b c x0 y0 : ℝ) :
    Filter.Tendsto
      (fun t ↦ ‖WithLp.toLp 2
        ![cyclicSolX a c x0 t - (x0 + (cyclicLimitCycle a b t).1),
          cyclicSolY b c y0 t - (y0 + (cyclicLimitCycle a b t).2)]‖)
      Filter.atTop (nhds 0) := by
  have hx : Filter.Tendsto (fun t ↦ cyclicSolX a c x0 t - (x0 + (cyclicLimitCycle a b t).1))
      Filter.atTop (nhds 0) := by
    have hfun : (fun t ↦ cyclicSolX a c x0 t - (x0 + (cyclicLimitCycle a b t).1)) =
        fun t ↦ Real.log (Real.exp a + (t + c)⁻¹) - a := by
      ext t; simp only [cyclicSolX_apply, cyclicLimitCycle_apply]; ring
    rw [hfun]; exact tendsto_log_exp_add_inv_sub a c
  have hy : Filter.Tendsto (fun t ↦ cyclicSolY b c y0 t - (y0 + (cyclicLimitCycle a b t).2))
      Filter.atTop (nhds 0) := by
    have hfun : (fun t ↦ cyclicSolY b c y0 t - (y0 + (cyclicLimitCycle a b t).2)) =
        fun t ↦ Real.log (Real.exp b + (t + c)⁻¹) - b := by
      ext t; simp only [cyclicSolY_apply, cyclicLimitCycle_apply]; ring
    rw [hfun]; exact tendsto_log_exp_add_inv_sub b c
  have hvec : Filter.Tendsto
      (fun t ↦ WithLp.toLp 2
        ![cyclicSolX a c x0 t - (x0 + (cyclicLimitCycle a b t).1),
          cyclicSolY b c y0 t - (y0 + (cyclicLimitCycle a b t).2)])
      Filter.atTop (nhds (WithLp.toLp 2 ![0, 0])) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    fin_cases i
    · simpa using hx
    · simpa using hy
  have hzero : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> rfl
  simpa [hzero] using hvec.norm

/-- Finite-spinup pointwise Euclidean residual vector comparing the analytical cyclic ODE
trajectory `(cyclicSolX (ω 0) c x0, cyclicSolY (ω 1) c y0)` against the shifted limit cycle
`(x0 + (cyclicLimitCycle aObs bObs).1, y0 + (cyclicLimitCycle aObs bObs).2)` at `N + 1` sample
instants `tSample`. -/
noncomputable def cyclicTrajectoryResidual {N : ℕ} (c x0 y0 aObs bObs : ℝ)
    (tSample : Fin (N + 1) → ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun i ↦
    ‖WithLp.toLp 2 ![cyclicSolX (ω 0) c x0 (tSample i) -
          (x0 + (cyclicLimitCycle aObs bObs (tSample i)).1),
        cyclicSolY (ω 1) c y0 (tSample i) -
          (y0 + (cyclicLimitCycle aObs bObs (tSample i)).2)]‖
/-- Unapplied definitional equality for `cyclicTrajectoryResidual`. -/
theorem cyclicTrajectoryResidual_def {N : ℕ} (c x0 y0 aObs bObs : ℝ)
    (tSample : Fin (N + 1) → ℝ) :
    cyclicTrajectoryResidual c x0 y0 aObs bObs tSample = fun ω ↦
      WithLp.toLp 2 fun i ↦
        ‖WithLp.toLp 2 ![cyclicSolX (ω 0) c x0 (tSample i) -
              (x0 + (cyclicLimitCycle aObs bObs (tSample i)).1),
            cyclicSolY (ω 1) c y0 (tSample i) -
              (y0 + (cyclicLimitCycle aObs bObs (tSample i)).2)]‖ := by rfl
/-- Pointwise evaluation of `cyclicTrajectoryResidual` at sample index `i`. -/
@[simp] theorem cyclicTrajectoryResidual_apply {N : ℕ} (c x0 y0 aObs bObs : ℝ)
    (tSample : Fin (N + 1) → ℝ) (ω : EuclideanSpace ℝ (Fin 2)) (i : Fin (N + 1)) :
    cyclicTrajectoryResidual c x0 y0 aObs bObs tSample ω i =
      ‖WithLp.toLp 2 ![cyclicSolX (ω 0) c x0 (tSample i) -
            (x0 + (cyclicLimitCycle aObs bObs (tSample i)).1),
          cyclicSolY (ω 1) c y0 (tSample i) -
            (y0 + (cyclicLimitCycle aObs bObs (tSample i)).2)]‖ := by rfl

/-- Finite-spinup residual positivity at the true observational parameter `(aObs, bObs)`:
whenever `0 < c` and `0 < tSample i`, `log (exp aObs + (tSample i + c)⁻¹) > aObs`, so the
spinup error at sample `i` is strictly positive for arbitrary `aObs, bObs, x0, y0 : ℝ`. -/
theorem cyclicTrajectoryResidual_obs_pos_at {N : ℕ} {c x0 y0 aObs bObs : ℝ}
    {tSample : Fin (N + 1) → ℝ} {i : Fin (N + 1)} (hc : 0 < c) (ht : 0 < tSample i) :
    0 < cyclicTrajectoryResidual c x0 y0 aObs bObs tSample (WithLp.toLp 2 ![aObs, bObs]) i := by
  rw [cyclicTrajectoryResidual_apply]
  refine norm_pos_iff.mpr fun hzero ↦ ?_
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
  simp only [Matrix.cons_val_zero, PiLp.zero_apply, cyclicSolX_apply, cyclicLimitCycle_apply] at h0
  have htc : 0 < tSample i + c := by linarith
  have hexp : Real.exp aObs < Real.exp aObs + (tSample i + c)⁻¹ := by
    linarith [inv_pos.mpr htc]
  have hlog : aObs < Real.log (Real.exp aObs + (tSample i + c)⁻¹) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos aObs) hexp
  linarith

/-- Finite-spinup least-squares misfit positivity at `(aObs, bObs)` when `0 < c` and
`∀ i, 0 < tSample i` (as in Fig. `fig:018`). -/
theorem leastSquaresMisfit_cyclicTrajectoryResidual_obs_pos {N : ℕ} {c x0 y0 aObs bObs : ℝ}
    {tSample : Fin (N + 1) → ℝ} (hc : 0 < c) (ht : ∀ i : Fin (N + 1), 0 < tSample i) :
    0 < leastSquaresMisfit (cyclicTrajectoryResidual c x0 y0 aObs bObs tSample)
      (WithLp.toLp 2 ![aObs, bObs]) := by
  rw [leastSquaresMisfit_eq_sum_sq]
  have h0 : 0 < cyclicTrajectoryResidual c x0 y0 aObs bObs tSample
      (WithLp.toLp 2 ![aObs, bObs]) 0 :=
    cyclicTrajectoryResidual_obs_pos_at hc (ht 0)
  have hle : (cyclicTrajectoryResidual c x0 y0 aObs bObs tSample
        (WithLp.toLp 2 ![aObs, bObs]) 0) ^ 2 ≤
      ∑ i : Fin (N + 1), (cyclicTrajectoryResidual c x0 y0 aObs bObs tSample
        (WithLp.toLp 2 ![aObs, bObs]) i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (N + 1)))
  exact lt_of_lt_of_le (sq_pos_of_pos h0) hle

/-- Under spinup time shift `t ↦ t + T`, the finite-spinup least-squares misfit converges to the
asymptotic limit-cycle least-squares misfit as `T → ∞`. -/
theorem tendsto_leastSquaresMisfit_cyclicTrajectoryResidual_shift {N : ℕ}
    (c x0 y0 aObs bObs : ℝ) (tSample : Fin (N + 1) → ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto
      (fun T ↦ leastSquaresMisfit
        (cyclicTrajectoryResidual c x0 y0 aObs bObs (fun i ↦ tSample i + T)) ω)
      Filter.atTop (nhds (leastSquaresMisfit (cyclicLimitResidual aObs bObs tSample) ω)) := by
  have hfun : (fun T ↦ leastSquaresMisfit
        (cyclicTrajectoryResidual c x0 y0 aObs bObs (fun i ↦ tSample i + T)) ω) =
      fun T ↦ ∑ i : Fin (N + 1),
        ((Real.log (Real.exp (ω 0) + (T + (tSample i + c))⁻¹) - aObs) ^ 2 +
          (Real.log (Real.exp (ω 1) + (T + (tSample i + c))⁻¹) - bObs) ^ 2) := by
    ext T
    rw [leastSquaresMisfit_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cyclicTrajectoryResidual_apply, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, cyclicSolX_apply,
      cyclicSolY_apply, cyclicLimitCycle_apply, Real.norm_eq_abs, sq_abs]
    have hadd : tSample i + T + c = T + (tSample i + c) := by ring
    rw [hadd]
    ring
  rw [hfun, leastSquaresMisfit_cyclicLimitResidual_eq]
  have hterm : ∀ i : Fin (N + 1), Filter.Tendsto
      (fun T ↦ (Real.log (Real.exp (ω 0) + (T + (tSample i + c))⁻¹) - aObs) ^ 2 +
        (Real.log (Real.exp (ω 1) + (T + (tSample i + c))⁻¹) - bObs) ^ 2)
      Filter.atTop (nhds ((ω 0 - aObs) ^ 2 + (ω 1 - bObs) ^ 2)) := fun i ↦ by
    have hx : Filter.Tendsto
        (fun T ↦ Real.log (Real.exp (ω 0) + (T + (tSample i + c))⁻¹) - aObs)
        Filter.atTop (nhds (ω 0 - aObs)) := by
      have h0 := (tendsto_log_exp_add_inv_sub (ω 0) (tSample i + c)).add_const (ω 0 - aObs)
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h0
    have hy : Filter.Tendsto
        (fun T ↦ Real.log (Real.exp (ω 1) + (T + (tSample i + c))⁻¹) - bObs)
        Filter.atTop (nhds (ω 1 - bObs)) := by
      have h0 := (tendsto_log_exp_add_inv_sub (ω 1) (tSample i + c)).add_const (ω 1 - bObs)
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h0
    exact (hx.pow 2).add (hy.pow 2)
  have hsum : ∀ s : Finset (Fin (N + 1)), Filter.Tendsto
      (fun T ↦ ∑ i ∈ s,
        ((Real.log (Real.exp (ω 0) + (T + (tSample i + c))⁻¹) - aObs) ^ 2 +
          (Real.log (Real.exp (ω 1) + (T + (tSample i + c))⁻¹) - bObs) ^ 2))
      Filter.atTop (nhds (∑ _i ∈ s, ((ω 0 - aObs) ^ 2 + (ω 1 - bObs) ^ 2))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hterm i).add ih
  exact hsum Finset.univ

/-! ### Sinusoidal System, Aliasing Non-Identifiability, and Two-Type Misfit -/

/-- Analytical solution `(sin (a * t), cos (a * t))` of the sinusoidal calibration testbed. -/
noncomputable def sinCosSol (a t : ℝ) : ℝ × ℝ := (Real.sin (a * t), Real.cos (a * t))
/-- Unapplied definitional equality for `sinCosSol`. -/
theorem sinCosSol_def : sinCosSol = fun a t ↦ (Real.sin (a * t), Real.cos (a * t)) := by rfl
/-- Pointwise evaluation of `sinCosSol`. -/
@[simp] theorem sinCosSol_apply (a t : ℝ) :
    sinCosSol a t = (Real.sin (a * t), Real.cos (a * t)) := by rfl

/-- Exact ODE verification `x' = a * y` and `y' = -a * x` for `sinCosSol a`. -/
theorem hasDerivAt_sinCosSol (a t : ℝ) :
    HasDerivAt (fun s ↦ (sinCosSol a s).1) (a * (sinCosSol a t).2) t ∧
      HasDerivAt (fun s ↦ (sinCosSol a s).2) (-a * (sinCosSol a t).1) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  refine ⟨by simpa [sinCosSol_apply, mul_comm] using hlin.sin, ?_⟩
  have hc := hlin.cos
  have heq : -Real.sin (a * t) * a = -a * (sinCosSol a t).1 := by
    simp only [sinCosSol_apply]; ring
  rwa [heq] at hc

/-- Trajectory predicate for global solutions of `x' = a * y, y' = -a * x` on `ℝ`. -/
def IsSinCosSolution (a : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (a * y t) t ∧ HasDerivAt y (-a * x t) t
/-- Unapplied definitional equality for `IsSinCosSolution`. -/
theorem isSinCosSolution_def (a : ℝ) :
    IsSinCosSolution a =
      fun x y ↦ ∀ t : ℝ, HasDerivAt x (a * y t) t ∧ HasDerivAt y (-a * x t) t := by rfl
/-- Pointwise characterization of `IsSinCosSolution`. -/
@[simp] theorem isSinCosSolution_iff (a : ℝ) (x y : ℝ → ℝ) :
    IsSinCosSolution a x y ↔
      ∀ t : ℝ, HasDerivAt x (a * y t) t ∧ HasDerivAt y (-a * x t) t := Iff.rfl

/-- `sinCosSol a` is a global solution of `IsSinCosSolution a`. -/
theorem isSinCosSolution_sinCosSol (a : ℝ) :
    IsSinCosSolution a (fun t ↦ (sinCosSol a t).1) (fun t ↦ (sinCosSol a t).2) :=
  fun t ↦ hasDerivAt_sinCosSol a t

/-- Global Cauchy uniqueness: any solution `(x, y)` of `x' = a * y, y' = -a * x` with `x 0 = 0`
and `y 0 = 1` equals `sinCosSol a` for all `t : ℝ`. -/
theorem IsSinCosSolution.eq_sinCosSol {a : ℝ} {x y : ℝ → ℝ} (hxy : IsSinCosSolution a x y)
    (hx0 : x 0 = 0) (hy0 : y 0 = 1) (t : ℝ) :
    x t = (sinCosSol a t).1 ∧ y t = (sinCosSol a t).2 := by
  let u : ℝ → ℝ := fun s ↦ x s - (sinCosSol a s).1
  let v : ℝ → ℝ := fun s ↦ y s - (sinCosSol a s).2
  let E : ℝ → ℝ := fun s ↦ u s ^ 2 + v s ^ 2
  have hE : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ by
    have h1 := hxy s
    have h2 := hasDerivAt_sinCosSol a s
    have hu : HasDerivAt u (a * v s) s := by
      have hsub := h1.1.sub h2.1
      have heq : a * y s - a * (sinCosSol a s).2 = a * v s := by simp only [v]; ring
      rwa [heq] at hsub
    have hv : HasDerivAt v (-a * u s) s := by
      have hsub := h1.2.sub h2.2
      have heq : -a * x s - -a * (sinCosSol a s).1 = -a * u s := by simp only [u]; ring
      rwa [heq] at hsub
    have hsq := (hu.pow 2).add (hv.pow 2)
    have hzero : ((2 : ℕ) : ℝ) * u s ^ (2 - 1) * (a * v s) +
        ((2 : ℕ) : ℝ) * v s ^ (2 - 1) * (-a * u s) = 0 := by push_cast; ring
    rwa [hzero] at hsq
  have hconst : E t = E 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hE s).differentiableAt) (fun s ↦ (hE s).deriv) t 0
  have hEt : u t ^ 2 + v t ^ 2 = 0 := by
    have hE0 : E 0 = 0 := by simp [E, u, v, hx0, hy0, sinCosSol_apply]
    simpa [E] using hconst.trans hE0
  exact ⟨sub_eq_zero.mp (by nlinarith [sq_nonneg (u t), sq_nonneg (v t)]),
    sub_eq_zero.mp (by nlinarith [sq_nonneg (u t), sq_nonneg (v t)])⟩

/-- Counterexample showing that frequency shifts by `2π * k` do not preserve `sinCosSol` at
non-integer times (evaluated at `aObs = 1`, `k = 1`, `t = 1 / 2`). -/
theorem sinCosSol_shift_counterexample :
    sinCosSol (1 + 2 * Real.pi * (1 : ℤ)) (1 / 2 : ℝ) ≠ sinCosSol 1 (1 / 2 : ℝ) := by
  intro h
  have harg : (1 + 2 * Real.pi * ((1 : ℤ) : ℝ)) * (1 / 2 : ℝ) = (1 / 2 : ℝ) + Real.pi := by
    push_cast; ring
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [sinCosSol_apply, harg, one_mul, Real.sin_add_pi, Real.cos_add_pi] at h1 h2
  have hpyth := Real.sin_sq_add_cos_sq (1 / 2 : ℝ)
  have hs : Real.sin (1 / 2 : ℝ) = 0 := by linarith
  have hc : Real.cos (1 / 2 : ℝ) = 0 := by linarith
  rw [hs, hc] at hpyth; norm_num at hpyth

/-- Exact integer-grid aliasing identity: shifting the frequency by any integer multiple of `2π`
leaves `sinCosSol` invariant at every integer instant `m : ℤ`. -/
theorem sinCosSol_add_two_pi_int_mul_int (aObs : ℝ) (k m : ℤ) :
    sinCosSol (aObs + 2 * Real.pi * (k : ℝ)) (m : ℝ) = sinCosSol aObs (m : ℝ) := by
  have harg : (aObs + 2 * Real.pi * (k : ℝ)) * (m : ℝ) =
      aObs * (m : ℝ) + ((k * m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  simp only [sinCosSol_apply, harg, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- Sharp identifiability at `t = 1`: `sinCosSol aBar 1 = sinCosSol aObs 1` iff `aBar` and `aObs`
differ by an integer multiple of `2π`. -/
theorem sinCosSol_one_eq_iff (aBar aObs : ℝ) :
    sinCosSol aBar 1 = sinCosSol aObs 1 ↔ ∃ k : ℤ, aBar = aObs + 2 * Real.pi * (k : ℝ) := by
  constructor
  · intro h
    have hsin : Real.sin aBar = Real.sin aObs := by
      simpa [sinCosSol_apply] using congrArg Prod.fst h
    have hcos : Real.cos aBar = Real.cos aObs := by
      simpa [sinCosSol_apply] using congrArg Prod.snd h
    have hcos_sub : Real.cos (aBar - aObs) = Real.cos 0 := by
      rw [Real.cos_sub, hcos, hsin, Real.cos_zero]
      linarith [Real.sin_sq_add_cos_sq aObs, sq (Real.sin aObs), sq (Real.cos aObs)]
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos_sub.symm <;> exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    simpa using sinCosSol_add_two_pi_int_mul_int aObs k 1

/-- Constrained frequency search interval `[0.001, 2π - 0.001]` of diameter strictly below `2π`.
-/
noncomputable def sinCosFeasibleInterval : Set ℝ := Set.Icc (0.001 : ℝ) (2 * Real.pi - 0.001)
/-- Unapplied definitional equality for `sinCosFeasibleInterval`. -/
theorem sinCosFeasibleInterval_def :
    sinCosFeasibleInterval = Set.Icc (0.001 : ℝ) (2 * Real.pi - 0.001) := by rfl
/-- Membership characterization for `sinCosFeasibleInterval`. -/
@[simp] theorem mem_sinCosFeasibleInterval_iff (a : ℝ) :
    a ∈ sinCosFeasibleInterval ↔ (0.001 : ℝ) ≤ a ∧ a ≤ 2 * Real.pi - 0.001 := Iff.rfl

/-- The benchmark target parameter `aObs = 1` lies inside `sinCosFeasibleInterval`. -/
theorem one_mem_sinCosFeasibleInterval : (1 : ℝ) ∈ sinCosFeasibleInterval := by
  rw [mem_sinCosFeasibleInterval_iff]
  constructor <;> linarith [Real.pi_gt_three]

/-- Any two points in `sinCosFeasibleInterval` differ by strictly less than `2π`. -/
theorem sinCosFeasibleInterval_diam_lt {x y : ℝ} (hx : x ∈ sinCosFeasibleInterval)
    (hy : y ∈ sinCosFeasibleInterval) : |x - y| < 2 * Real.pi := by
  rw [mem_sinCosFeasibleInterval_iff] at hx hy; rw [abs_lt]; constructor <;> linarith

/-- Identifiability on any parameter set `U` of diameter strictly less than `2π` whenever integer
sample times include `1`. -/
theorem sinCosSol_eq_on_intGrid_iff_of_diam_lt {m1 : ℕ} {U : Set ℝ}
    (hU : ∀ x ∈ U, ∀ y ∈ U, |x - y| < 2 * Real.pi)
    {aBar aObs : ℝ} (haBar : aBar ∈ U) (haObs : aObs ∈ U)
    {tSample : Fin m1 → ℤ} (h1 : ∃ i, tSample i = 1) :
    (∀ i : Fin m1, sinCosSol aBar (tSample i) = sinCosSol aObs (tSample i)) ↔ aBar = aObs := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  obtain ⟨i, hi⟩ := h1
  obtain ⟨k, hk⟩ := (sinCosSol_one_eq_iff aBar aObs).mp (by simpa [hi] using h i)
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hdiff : |aBar - aObs| = |(k : ℝ)| * (2 * Real.pi) := by
    rw [show aBar - aObs = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul, abs_of_pos h2pi]
  have hlt : |(k : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    simpa [hdiff] using hU aBar haBar aObs haObs
  have hk_int : |k| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt h2pi.le
  rw [abs_lt] at hk_int
  have hk0 : k = 0 := by omega
  simp [hk, hk0]

/-- Pointwise Type-1 Euclidean sinusoidal residual at integer sample times `tSample`. -/
noncomputable def sinCosType1Residual {m1 : ℕ} (aObs : ℝ) (tSample : Fin m1 → ℤ)
    (ω : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin m1) :=
  WithLp.toLp 2 fun i ↦
    ‖WithLp.toLp 2 ![(sinCosSol (ω 0) (tSample i)).1 - (sinCosSol aObs (tSample i)).1,
        (sinCosSol (ω 0) (tSample i)).2 - (sinCosSol aObs (tSample i)).2]‖
/-- Unapplied definitional equality for `sinCosType1Residual`. -/
theorem sinCosType1Residual_def {m1 : ℕ} (aObs : ℝ) (tSample : Fin m1 → ℤ) :
    sinCosType1Residual aObs tSample = fun ω ↦
      WithLp.toLp 2 fun i ↦
        ‖WithLp.toLp 2 ![(sinCosSol (ω 0) (tSample i)).1 - (sinCosSol aObs (tSample i)).1,
            (sinCosSol (ω 0) (tSample i)).2 - (sinCosSol aObs (tSample i)).2]‖ := by rfl
/-- Pointwise evaluation of `sinCosType1Residual` at index `i`. -/
@[simp] theorem sinCosType1Residual_apply {m1 : ℕ} (aObs : ℝ) (tSample : Fin m1 → ℤ)
    (ω : EuclideanSpace ℝ (Fin 1)) (i : Fin m1) :
    sinCosType1Residual aObs tSample ω i =
      ‖WithLp.toLp 2 ![(sinCosSol (ω 0) (tSample i)).1 - (sinCosSol aObs (tSample i)).1,
          (sinCosSol (ω 0) (tSample i)).2 - (sinCosSol aObs (tSample i)).2]‖ := by rfl

/-- Type-2 block-averaged residual formed by averaging Type-1 residuals over index subsets
`blocks`. -/
noncomputable def blockAverageResidual {n m1 m2 : ℕ}
    (r1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m1))
    (blocks : Fin m2 → Finset (Fin m1)) (ω : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m2) :=
  WithLp.toLp 2 fun j ↦ (∑ i ∈ blocks j, r1 ω i) / ((blocks j).card : ℝ)
/-- Unapplied definitional equality for `blockAverageResidual`. -/
theorem blockAverageResidual_def {n m1 m2 : ℕ}
    (r1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m1))
    (blocks : Fin m2 → Finset (Fin m1)) :
    blockAverageResidual r1 blocks =
      fun ω ↦ WithLp.toLp 2 fun j ↦ (∑ i ∈ blocks j, r1 ω i) / ((blocks j).card : ℝ) := by rfl
/-- Pointwise evaluation of `blockAverageResidual` at block index `j`. -/
@[simp] theorem blockAverageResidual_apply {n m1 m2 : ℕ}
    (r1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m1))
    (blocks : Fin m2 → Finset (Fin m1)) (ω : EuclideanSpace ℝ (Fin n)) (j : Fin m2) :
    blockAverageResidual r1 blocks ω j = (∑ i ∈ blocks j, r1 ω i) / ((blocks j).card : ℝ) := by
  rfl

/-- Combined weighted residual concatenating `(α ^ 2 / m1) • r1` and `((1 - α) ^ 2 / m2) • r2`. -/
noncomputable def weightedTwoTypeResidual {n m1 m2 : ℕ} (α : ℝ)
    (r1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m1))
    (r2 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m2))
    (ω : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (m1 + m2)) :=
  WithLp.toLp 2 fun i ↦
    if h : i.val < m1 then (α ^ 2 / (m1 : ℝ)) * r1 ω ⟨i.val, h⟩
    else ((1 - α) ^ 2 / (m2 : ℝ)) * r2 ω ⟨i.val - m1, by omega⟩
/-- Unapplied definitional equality for `weightedTwoTypeResidual`. -/
theorem weightedTwoTypeResidual_def {n m1 m2 : ℕ} (α : ℝ)
    (r1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m1))
    (r2 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m2)) :
    weightedTwoTypeResidual α r1 r2 = fun ω ↦
      WithLp.toLp 2 fun i ↦
        if h : i.val < m1 then (α ^ 2 / (m1 : ℝ)) * r1 ω ⟨i.val, h⟩
        else ((1 - α) ^ 2 / (m2 : ℝ)) * r2 ω ⟨i.val - m1, by omega⟩ := by rfl

/-- Evaluation of `weightedTwoTypeResidual` on the first `m1` Type-1 coordinates. -/
@[simp] theorem weightedTwoTypeResidual_first {n m1 m2 : ℕ} (α : ℝ)
    (r1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m1))
    (r2 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m2))
    (ω : EuclideanSpace ℝ (Fin n)) (k : Fin m1) :
    weightedTwoTypeResidual α r1 r2 ω (Fin.castAdd m2 k) = (α ^ 2 / (m1 : ℝ)) * r1 ω k := by
  change (if h : (Fin.castAdd m2 k).val < m1 then _ else _) = _
  split_ifs with h
  · rfl
  · exact absurd k.isLt h

/-- Evaluation of `weightedTwoTypeResidual` on the last `m2` Type-2 coordinates. -/
@[simp] theorem weightedTwoTypeResidual_last {n m1 m2 : ℕ} (α : ℝ)
    (r1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m1))
    (r2 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m2))
    (ω : EuclideanSpace ℝ (Fin n)) (k : Fin m2) :
    weightedTwoTypeResidual α r1 r2 ω (Fin.natAdd m1 k) =
      ((1 - α) ^ 2 / (m2 : ℝ)) * r2 ω k := by
  change (if h : (Fin.natAdd m1 k).val < m1 then _ else _) = _
  split_ifs with h
  · exfalso; simp at h
  · have hk : (⟨(Fin.natAdd m1 k).val - m1, by omega⟩ : Fin m2) = k := by ext; simp
    rw [hk]

/-- Decomposition of the least-squares misfit of `weightedTwoTypeResidual` into weighted Type-1
and Type-2 least-squares misfits. -/
theorem leastSquaresMisfit_weightedTwoTypeResidual_eq {n m1 m2 : ℕ} (α : ℝ)
    (r1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m1))
    (r2 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m2))
    (ω : EuclideanSpace ℝ (Fin n)) :
    leastSquaresMisfit (weightedTwoTypeResidual α r1 r2) ω =
      (α ^ 2 / (m1 : ℝ)) ^ 2 * leastSquaresMisfit r1 ω +
        ((1 - α) ^ 2 / (m2 : ℝ)) ^ 2 * leastSquaresMisfit r2 ω := by
  rw [leastSquaresMisfit_eq_sum_sq, Fin.sum_univ_add, leastSquaresMisfit_eq_sum_sq,
    leastSquaresMisfit_eq_sum_sq, Finset.mul_sum, Finset.mul_sum]
  simp [mul_pow]

/-- Exact-recovery characterization for `sinCosType1Residual`. -/
theorem leastSquaresMisfit_sinCosType1Residual_eq_zero_iff {m1 : ℕ} (aObs : ℝ)
    (tSample : Fin m1 → ℤ) (ω : EuclideanSpace ℝ (Fin 1)) :
    leastSquaresMisfit (sinCosType1Residual aObs tSample) ω = 0 ↔
      ∀ i : Fin m1, sinCosSol (ω 0) (tSample i) = sinCosSol aObs (tSample i) := by
  rw [leastSquaresMisfit_eq_zero_iff]
  constructor
  · intro h i
    have hi : ‖WithLp.toLp 2 ![(sinCosSol (ω 0) (tSample i)).1 - (sinCosSol aObs (tSample i)).1,
        (sinCosSol (ω 0) (tSample i)).2 - (sinCosSol aObs (tSample i)).2]‖ = 0 := by
      simpa using congrArg (fun v ↦ v i) h
    have hv := norm_eq_zero.mp hi
    exact Prod.ext (sub_eq_zero.mp (by simpa using congrArg (fun v ↦ v 0) hv))
      (sub_eq_zero.mp (by simpa using congrArg (fun v ↦ v 1) hv))
  · intro h
    ext i
    rw [sinCosType1Residual_apply, h i]
    simp

/-- On `sinCosFeasibleInterval`, the weighted Type-1/Type-2 sinusoidal misfit with `0 < α`,
`0 < m1`, and integer sample times including `1` attains its unique constrained global minimum at
`aObs`. -/
theorem isConstrainedGlobalMinimizer_sinCosWeighted_iff {m1 m2 : ℕ} (hm1 : 0 < m1) {α aObs : ℝ}
    (hα : 0 < α) (haObs : aObs ∈ sinCosFeasibleInterval) {tSample : Fin m1 → ℤ}
    (h1 : ∃ i, tSample i = 1) (blocks : Fin m2 → Finset (Fin m1))
    (ω : EuclideanSpace ℝ (Fin 1)) :
    IsConstrainedGlobalMinimizer
        (leastSquaresMisfit (weightedTwoTypeResidual α (sinCosType1Residual aObs tSample)
          (blockAverageResidual (sinCosType1Residual aObs tSample) blocks)))
        {u | u 0 ∈ sinCosFeasibleInterval} ω ↔ ω = WithLp.toLp 2 ![aObs] := by
  set r1 := sinCosType1Residual aObs tSample
  set r2 := blockAverageResidual r1 blocks
  set r := weightedTwoTypeResidual α r1 r2
  set ωStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![aObs]
  have hr1_star : r1 ωStar = 0 := by
    rw [← leastSquaresMisfit_eq_zero_iff, leastSquaresMisfit_sinCosType1Residual_eq_zero_iff]
    intro i; rfl
  have hr2_star : r2 ωStar = 0 := by ext j; simp [r2, blockAverageResidual_apply, hr1_star]
  have hr_star : leastSquaresMisfit r ωStar = 0 := by
    rw [leastSquaresMisfit_weightedTwoTypeResidual_eq,
      leastSquaresMisfit_eq_zero_iff.mpr hr1_star, leastSquaresMisfit_eq_zero_iff.mpr hr2_star]
    ring
  constructor
  · intro hmin
    obtain ⟨hmem, hle⟩ := isConstrainedGlobalMinimizer_iff.mp hmin
    have hzero : leastSquaresMisfit r ω = 0 :=
      le_antisymm ((hle ωStar haObs).trans hr_star.le) (leastSquaresMisfit_nonneg r ω)
    rw [leastSquaresMisfit_weightedTwoTypeResidual_eq] at hzero
    have hterm1 : (α ^ 2 / (m1 : ℝ)) ^ 2 * leastSquaresMisfit r1 ω = 0 :=
      (add_eq_zero_iff_of_nonneg
        (mul_nonneg (sq_nonneg _) (leastSquaresMisfit_nonneg r1 ω))
        (mul_nonneg (sq_nonneg _) (leastSquaresMisfit_nonneg r2 ω))).mp hzero |>.1
    have hcoeff : (α ^ 2 / (m1 : ℝ)) ^ 2 ≠ 0 := by
      have hm1_pos : (0 : ℝ) < (m1 : ℝ) := by exact_mod_cast hm1
      positivity
    have hgrid := (leastSquaresMisfit_sinCosType1Residual_eq_zero_iff aObs tSample ω).mp
      ((mul_eq_zero.mp hterm1).resolve_left hcoeff)
    have hcoord := (sinCosSol_eq_on_intGrid_iff_of_diam_lt
      (fun _ hx _ hy ↦ sinCosFeasibleInterval_diam_lt hx hy) hmem haObs h1).mp hgrid
    ext i; fin_cases i; simpa [ωStar] using hcoord
  · rintro rfl
    exact isConstrainedGlobalMinimizer_leastSquaresMisfit_of_eq_zero haObs
      (leastSquaresMisfit_eq_zero_iff.mp hr_star)

/-- Non-identifiability counterexample at `α = 0` on `sinCosFeasibleInterval`: when `α = 0` and
the single Type-2 block averages only index `1` (`tSample 1 = 2`), both `1` and `1 + π` belong to
`sinCosFeasibleInterval`, differ, and are constrained global minimizers of the weighted two-type
misfit. -/
theorem sinCosWeighted_alpha_zero_nonidentifiable_counterexample :
    let aObs : ℝ := 1
    let aBar : ℝ := 1 + Real.pi
    let tSample : Fin 2 → ℤ := ![1, 2]
    let blocks : Fin 1 → Finset (Fin 2) := ![{1}]
    let f := leastSquaresMisfit (weightedTwoTypeResidual 0 (sinCosType1Residual aObs tSample)
      (blockAverageResidual (sinCosType1Residual aObs tSample) blocks))
    aObs ∈ sinCosFeasibleInterval ∧ aBar ∈ sinCosFeasibleInterval ∧ aBar ≠ aObs ∧
      IsConstrainedGlobalMinimizer f {u | u 0 ∈ sinCosFeasibleInterval}
        (WithLp.toLp 2 ![aObs]) ∧
      IsConstrainedGlobalMinimizer f {u | u 0 ∈ sinCosFeasibleInterval}
        (WithLp.toLp 2 ![aBar]) := by
  intro aObs aBar tSample blocks f
  have haObs : aObs ∈ sinCosFeasibleInterval := one_mem_sinCosFeasibleInterval
  have haBar : aBar ∈ sinCosFeasibleInterval := by
    rw [mem_sinCosFeasibleInterval_iff]
    constructor <;> linarith [Real.pi_gt_three]
  have hne : aBar ≠ aObs := by linarith [Real.pi_pos]
  set r1 := sinCosType1Residual aObs tSample
  set r2 := blockAverageResidual r1 blocks
  set r := weightedTwoTypeResidual 0 r1 r2
  have hmin_of_r2_zero : ∀ {a : ℝ}, a ∈ sinCosFeasibleInterval →
      r2 (WithLp.toLp 2 ![a]) = 0 →
      IsConstrainedGlobalMinimizer f {u | u 0 ∈ sinCosFeasibleInterval}
        (WithLp.toLp 2 ![a]) := by
    intro a ha hr2
    refine isConstrainedGlobalMinimizer_leastSquaresMisfit_of_eq_zero ha ?_
    rw [← leastSquaresMisfit_eq_zero_iff]
    change leastSquaresMisfit r (WithLp.toLp 2 ![a]) = 0
    rw [leastSquaresMisfit_weightedTwoTypeResidual_eq, leastSquaresMisfit_eq_zero_iff.mpr hr2]
    ring
  have hr2_obs : r2 (WithLp.toLp 2 ![aObs]) = 0 := by
    ext j; fin_cases j
    have hr1_one : r1 (WithLp.toLp 2 ![aObs]) 1 = 0 := by
      rw [sinCosType1Residual_apply]
      simp
    simp [r2, blockAverageResidual_apply, blocks, hr1_one]
  have hr2_bar : r2 (WithLp.toLp 2 ![aBar]) = 0 := by
    ext j; fin_cases j
    have harg : aBar * ((tSample 1 : ℤ) : ℝ) =
        aObs * ((tSample 1 : ℤ) : ℝ) + 2 * Real.pi := by
      have ht1 : tSample 1 = 2 := rfl
      rw [ht1]
      simp only [aBar, aObs]
      push_cast
      ring
    have hsol : sinCosSol aBar (tSample 1) = sinCosSol aObs (tSample 1) := by
      simp [sinCosSol_apply, harg, Real.sin_add_two_pi, Real.cos_add_two_pi]
    have hr1_one : r1 (WithLp.toLp 2 ![aBar]) 1 = 0 := by
      rw [sinCosType1Residual_apply]
      have hcoord : (WithLp.toLp 2 ![aBar] : EuclideanSpace ℝ (Fin 1)) 0 = aBar := rfl
      rw [hcoord, hsol]
      simp
    simp [r2, blockAverageResidual_apply, blocks, hr1_one]
  exact ⟨haObs, haBar, hne, hmin_of_r2_zero haObs hr2_obs, hmin_of_r2_zero haBar hr2_bar⟩

/-- Exact half-period integral `∫ t in 0..(π / a), sin (a * t)` of the first sinusoidal
coordinate. -/
noncomputable def sinHalfPeriodIntegral (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(Real.pi / a), Real.sin (a * t)
/-- Unapplied definitional equality for `sinHalfPeriodIntegral`. -/
theorem sinHalfPeriodIntegral_def :
    sinHalfPeriodIntegral = fun a ↦ ∫ t in (0 : ℝ)..(Real.pi / a), Real.sin (a * t) := by rfl
/-- Pointwise evaluation of `sinHalfPeriodIntegral`. -/
@[simp] theorem sinHalfPeriodIntegral_apply (a : ℝ) :
    sinHalfPeriodIntegral a = ∫ t in (0 : ℝ)..(Real.pi / a), Real.sin (a * t) := by rfl

/-- Closed-form value `2 / a` of the half-period sine integral for `0 < a`. -/
theorem sinHalfPeriodIntegral_eq {a : ℝ} (ha : 0 < a) : sinHalfPeriodIntegral a = 2 / a := by
  rw [sinHalfPeriodIntegral_apply]
  have hmul : a * ∫ t in (0 : ℝ)..(Real.pi / a), Real.sin (a * t) =
      ∫ t in (a * (0 : ℝ))..(a * (Real.pi / a)), Real.sin t :=
    intervalIntegral.mul_integral_comp_mul_left (f := Real.sin) (a := 0) (b := Real.pi / a) a
  rw [mul_zero, mul_div_cancel₀ Real.pi ha.ne', integral_sin, Real.cos_zero, Real.cos_pi] at hmul
  exact (eq_div_iff ha.ne').mpr (by linarith)

/-- `(N + 1)`-panel midpoint Riemann sum approximating `sinHalfPeriodIntegral a`. -/
noncomputable def sinMidpointRiemannSum (a : ℝ) (N : ℕ) : ℝ :=
  (Real.pi / (a * (N + 1))) *
    ∑ k : Fin (N + 1), Real.sin (a * (((k : ℝ) + 1 / 2) * (Real.pi / (a * (N + 1)))))
/-- Unapplied definitional equality for `sinMidpointRiemannSum`. -/
theorem sinMidpointRiemannSum_def :
    sinMidpointRiemannSum = fun a N ↦
      (Real.pi / (a * (N + 1))) *
        ∑ k : Fin (N + 1), Real.sin (a * (((k : ℝ) + 1 / 2) * (Real.pi / (a * (N + 1))))) := by
  rfl
/-- Pointwise evaluation of `sinMidpointRiemannSum`. -/
@[simp] theorem sinMidpointRiemannSum_apply (a : ℝ) (N : ℕ) :
    sinMidpointRiemannSum a N =
      (Real.pi / (a * (N + 1))) *
        ∑ k : Fin (N + 1), Real.sin (a * (((k : ℝ) + 1 / 2) * (Real.pi / (a * (N + 1))))) := by
  rfl

/-- Exact evaluation of the 1-panel midpoint Riemann sum `sinMidpointRiemannSum a 0 = π / a` for
`0 < a`. -/
theorem sinMidpointRiemannSum_zero {a : ℝ} (ha : 0 < a) :
    sinMidpointRiemannSum a 0 = Real.pi / a := by
  rw [sinMidpointRiemannSum_apply, Fin.sum_univ_one]
  have harg : a * (((((0 : Fin 1) : ℕ) : ℝ) + 1 / 2) *
      (Real.pi / (a * ((0 : ℕ) + 1)))) = Real.pi / 2 := by
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_add]
    field_simp [ha.ne']
  rw [harg, Real.sin_pi_div_two]
  simp only [CharP.cast_eq_zero, zero_add, mul_one]

/-- Exact evaluation of the 2-panel midpoint Riemann sum
`sinMidpointRiemannSum a 1 = π * √2 / (2 * a)` for `0 < a`. -/
theorem sinMidpointRiemannSum_one {a : ℝ} (ha : 0 < a) :
    sinMidpointRiemannSum a 1 = Real.pi * Real.sqrt 2 / (2 * a) := by
  rw [sinMidpointRiemannSum_apply, Fin.sum_univ_two]
  have harg0 : a * (((((0 : Fin 2) : ℕ) : ℝ) + 1 / 2) *
      (Real.pi / (a * ((1 : ℕ) + 1)))) = Real.pi / 4 := by
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_add, Nat.cast_one]
    field_simp [ha.ne']
    ring
  have harg1 : a * (((((1 : Fin 2) : ℕ) : ℝ) + 1 / 2) *
      (Real.pi / (a * ((1 : ℕ) + 1)))) = Real.pi - Real.pi / 4 := by
    simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_one]
    field_simp [ha.ne']
    ring
  rw [harg0, harg1, Real.sin_pi_sub, Real.sin_pi_div_four]
  simp only [Nat.cast_one]
  field_simp [ha.ne']

/-- The 1-panel midpoint Riemann sum strictly exceeds and differs from `sinHalfPeriodIntegral a`
for every `0 < a`. -/
theorem sinMidpointRiemannSum_zero_ne_sinHalfPeriodIntegral {a : ℝ} (ha : 0 < a) :
    sinMidpointRiemannSum a 0 ≠ sinHalfPeriodIntegral a := by
  rw [sinMidpointRiemannSum_zero ha, sinHalfPeriodIntegral_eq ha]
  exact ne_of_gt (div_lt_div_of_pos_right (by linarith [Real.pi_gt_three]) ha)

/-- The 2-panel midpoint Riemann sum strictly exceeds and differs from `sinHalfPeriodIntegral a`
for every `0 < a`, witnessing coarse Riemann-sum bias against exact half-period integrals. -/
theorem sinMidpointRiemannSum_one_ne_sinHalfPeriodIntegral {a : ℝ} (ha : 0 < a) :
    sinMidpointRiemannSum a 1 ≠ sinHalfPeriodIntegral a := by
  rw [sinMidpointRiemannSum_one ha, sinHalfPeriodIntegral_eq ha]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt1 : 4 < 3 * Real.sqrt 2 := by nlinarith
  have hlt2 : 3 * Real.sqrt 2 < Real.pi * Real.sqrt 2 :=
    mul_lt_mul_of_pos_right Real.pi_gt_three hsqrt
  have h2a : (2 : ℝ) / a = 4 / (2 * a) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_div_mul_left _ _ two_ne_zero]
  have hlt : 2 / a < Real.pi * Real.sqrt 2 / (2 * a) := by
    rw [h2a]
    exact div_lt_div_of_pos_right (lt_trans hlt1 hlt2) (by positivity)
  exact ne_of_gt hlt

end Papers.arxiv_2603_15580
