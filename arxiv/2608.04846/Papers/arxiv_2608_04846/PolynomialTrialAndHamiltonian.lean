module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Samanta, S. Sahoo, Vijil Kumar, Rajib
   Mia, "Qualitative analysis, chaotic structure and exact solution of the nonlinear
   seventh-order Caudrey-Dodd-Gibbon-KP equation", arXiv:2608.04846,
   https://arxiv.org/abs/2608.04846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2608_04846.Equation
public import TauCeti.Geometry.Symplectic.Hamiltonian.Stability
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial Trial Method, Hamiltonian Structure, and Bifurcation Analysis

This module formalizes the polynomial trial equation reduction, exact algebraic solution,
planar Hamiltonian dynamical system, Jacobian classification, and nonlinear Lagrange–Dirichlet
Lyapunov stability analysis for the `(2 + 1)`-dimensional seventh-order Caudrey-Dodd-Gibbon-KP
(sCDG-KP) equation under standard Lean axioms.

## Main declarations

* `trialPolyEq0`, `trialPolyEq1`, `trialPolyEq2`, `trialPolyEq3`, `trialPolyEq4`,
  `SatisfiesTrialAlgebraicSystem`: the five polynomial compatibility equations resulting from
  substituting the quadratic trial equation `u'' = p_0 + p_1 u + p_2 u^2` into `sCDGKPOde6`.
* `IsQuadTrialODESolOn`, `printedTrialRhs34`, `contDiffAt_of_isQuadTrialODESolOn`,
  `sCDGKPOde6_eq_trialPoly`, `isSCDGKPSolutionOn_of_isQuadTrialODESolOn`: smoothness bootstrap,
  exact polynomial identity for `sCDGKPOde6`, and lifting of quadratic trial ODE solutions to
  traveling-wave PDE solutions.
* `realCbrt`, `trialRateR`, `trialParamP0`, `trialParamP1`, `trialParamP2`, `trialParamD0`,
  `satisfiesTrialAlgebraicSystem_of_cube`, `satisfiesTrialAlgebraicSystem_eq36`,
  `trialPolyEq4_eq_zero_iff`, `satisfiesTrialAlgebraicSystem_unique_of_p2_eq`,
  `satisfiesTrialAlgebraicSystem_dichotomy_of_p2_eq`: exact real cube-root solution family,
  root classification `p_2 ∈ {-3/2, -1, -3}`, and uniqueness/dichotomy on the `p_2 = -3/2` branch.
* `planarWaveField`, `waveHamiltonian`, `IsPlanarWaveSolOn`,
  `planarWaveField_eq_hamiltonianVectorField`, `waveHamiltonian_const_along_orbit`,
  `isSCDGKPOde6SolOn_of_isPlanarWaveSolOn`, `isSCDGKPSolutionOn_of_isPlanarWaveSolOn`:
  Hamiltonian formulation with respect to `TauCeti.stdSymplecticForm`, energy conservation,
  and lifting of planar integral curves on the `H = 2 R^3` level set to PDE solutions.
* `planarWaveJacobian`, `planarWaveJacobian_trace`, `planarWaveJacobian_det`, `eqDiscriminant`,
  `eqPoint1`, `eqPoint2`, `equilibria_classification_of_neg_p2`, `lyapunovStable_eqPoint2`,
  `quadrant1_root_signs`, `quadrant2_root_signs`, `quadrant3_root_signs`, `quadrant4_root_signs`,
  `eqPoint1_eq_eqPoint2_of_disc_eq_zero`, `not_exists_equilibrium_of_disc_neg`,
  `eqDiscriminant_eq36`: equilibrium classification, nonlinear Lyapunov stability of the center
  `E_2` via `TauCeti.SymplecticForm.eventually_forall_mem_of_strictLocalMin`, sign quadrants,
  and saddle-node bifurcation.

## Source correspondence

* Formalized from Section 3 and Subsection 3.1 of `arXiv:2608.04846v1` (`paper3.3.tex`),
  covering the quadratic trial ODE, its integrated form, the polynomial algebraic system, the
  exact parameter solution, the planar 2D dynamical system, its Hamiltonian, the Jacobian
  determinant, and the four parameter-sign
  quadrants.

## Formalization Notes

* In `arXiv:2608.04846v1`, `\label{3.4}` misprints `(u')^2 = 2 p_0 u + p_1 u^2 + (2 p_2 / 3) u^3
  + d_0` as `u' = \sqrt{2 p_0 u + p_1 u^2 + (2 p_2 / 3) u^3} + d_0` (recorded in
  `printedTrialRhs34` and `printedTrialRhs34_sq_ne`).
* In `\label{3.5}`, setting `p_2 = -3/2` and `p_1 = 0` yields an additional Weierstrass elliptic
  solution branch `p_0 = 0`, `d_0 = (-σ + α ω^2) / 39`
  (`satisfiesTrialAlgebraicSystem_weierstrass_branch`), so uniqueness of `\label{3.6}`
  (`satisfiesTrialAlgebraicSystem_unique_of_p2_eq`) requires `p_1 ≠ 0` when `-σ + α ω^2 ≠ 0`.
* In Subsection 3.1, the Jacobian determinant is misprinted with symbols
  `s_1, s_2` instead of `p_1, p_2`, and in Case 2 (`p_0, p_1 < 0` with `p_2 < 0` and
  `0 < p_1^2 - 4 p_2 p_0`), both equilibrium coordinates `(eqPoint1 p0 p1 p2).1` and
  `(eqPoint2 p0 p1 p2).1` are strictly negative (`quadrant2_root_signs`), with `E_1` always a
  saddle and `E_2` always a center (`equilibria_classification_of_neg_p2`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_04846

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Polynomial Trial Algebraic System and Traveling-Wave Reduction -/

/-- Degree-`0` coefficient in the polynomial trial expansion of `sCDGKPOde6` for parameters
`p0`, `p1`, `p2`, and integration constant `d0`. -/
def trialPolyEq0 (p0 p1 p2 d0 : ℝ) : ℝ :=
  p0 * p1 ^ 2 + 10 * d0 * p1 * p2 + p0 ^ 2 * (35 + 6 * p2)

/-- Definitional unfolding of `trialPolyEq0` for `p0`, `p1`, `p2`, `d0`. -/
theorem trialPolyEq0_def (p0 p1 p2 d0 : ℝ) :
    trialPolyEq0 p0 p1 p2 d0 = p0 * p1 ^ 2 + 10 * d0 * p1 * p2 + p0 ^ 2 * (35 + 6 * p2) := rfl

/-- Degree-`1` coefficient in the polynomial trial expansion of `sCDGKPOde6` for `p0`, `p1`, `p2`,
`d0`, and PDE/wave parameters `α`, `ω`, `σ`. -/
def trialPolyEq1 (p0 p1 p2 d0 α ω σ : ℝ) : ℝ :=
  -σ + α * ω ^ 2 + p1 ^ 3 + 4 * d0 * p2 * (14 + 5 * p2) + 2 * p0 * p1 * (49 + 18 * p2)

/-- Definitional unfolding of `trialPolyEq1` for `p0`, `p1`, `p2`, `d0`, `α`, `ω`, `σ`. -/
theorem trialPolyEq1_def (p0 p1 p2 d0 α ω σ : ℝ) :
    trialPolyEq1 p0 p1 p2 d0 α ω σ =
      -σ + α * ω ^ 2 + p1 ^ 3 + 4 * d0 * p2 * (14 + 5 * p2) +
        2 * p0 * p1 * (49 + 18 * p2) := rfl

/-- Degree-`2` coefficient in the polynomial trial expansion of `sCDGKPOde6` for `p0`, `p1`,
`p2`. -/
def trialPolyEq2 (p0 p1 p2 : ℝ) : ℝ :=
  21 * p1 ^ 2 * (3 + p2) + 14 * p0 * (15 + 17 * p2 + 4 * p2 ^ 2)

/-- Definitional unfolding of `trialPolyEq2` for `p0`, `p1`, `p2`. -/
theorem trialPolyEq2_def (p0 p1 p2 : ℝ) :
    trialPolyEq2 p0 p1 p2 = 21 * p1 ^ 2 * (3 + p2) + 14 * p0 * (15 + 17 * p2 + 4 * p2 ^ 2) := rfl

/-- Degree-`3` coefficient in the polynomial trial expansion of `sCDGKPOde6` for `p1`, `p2`. -/
def trialPolyEq3 (p1 p2 : ℝ) : ℝ :=
  (70 / 3 : ℝ) * p1 * (9 + 9 * p2 + 2 * p2 ^ 2)

/-- Definitional unfolding of `trialPolyEq3` for `p1`, `p2`. -/
theorem trialPolyEq3_def (p1 p2 : ℝ) :
    trialPolyEq3 p1 p2 = (70 / 3 : ℝ) * p1 * (9 + 9 * p2 + 2 * p2 ^ 2) := rfl

/-- Degree-`4` coefficient in the polynomial trial expansion of `sCDGKPOde6` for `p2`. -/
def trialPolyEq4 (p2 : ℝ) : ℝ :=
  (35 / 3 : ℝ) * (9 + 18 * p2 + 11 * p2 ^ 2 + 2 * p2 ^ 3)

/-- Definitional unfolding of `trialPolyEq4` for `p2`. -/
theorem trialPolyEq4_def (p2 : ℝ) :
    trialPolyEq4 p2 = (35 / 3 : ℝ) * (9 + 18 * p2 + 11 * p2 ^ 2 + 2 * p2 ^ 3) := rfl

/-- Predicate that `(p0, p1, p2, d0)` solves the five-equation polynomial trial algebraic system
for parameters `α`, `ω`, `σ`. -/
def SatisfiesTrialAlgebraicSystem (p0 p1 p2 d0 α ω σ : ℝ) : Prop :=
  trialPolyEq0 p0 p1 p2 d0 = 0 ∧
    trialPolyEq1 p0 p1 p2 d0 α ω σ = 0 ∧
    trialPolyEq2 p0 p1 p2 = 0 ∧
    trialPolyEq3 p1 p2 = 0 ∧
    trialPolyEq4 p2 = 0

/-- Definitional unfolding of `SatisfiesTrialAlgebraicSystem`. -/
theorem satisfiesTrialAlgebraicSystem_def (p0 p1 p2 d0 α ω σ : ℝ) :
    SatisfiesTrialAlgebraicSystem p0 p1 p2 d0 α ω σ =
      (trialPolyEq0 p0 p1 p2 d0 = 0 ∧
        trialPolyEq1 p0 p1 p2 d0 α ω σ = 0 ∧
        trialPolyEq2 p0 p1 p2 = 0 ∧
        trialPolyEq3 p1 p2 = 0 ∧
        trialPolyEq4 p2 = 0) := rfl

/-- Characterization of `SatisfiesTrialAlgebraicSystem`. -/
@[simp, grind =]
theorem satisfiesTrialAlgebraicSystem_iff (p0 p1 p2 d0 α ω σ : ℝ) :
    SatisfiesTrialAlgebraicSystem p0 p1 p2 d0 α ω σ ↔
      trialPolyEq0 p0 p1 p2 d0 = 0 ∧
        trialPolyEq1 p0 p1 p2 d0 α ω σ = 0 ∧
        trialPolyEq2 p0 p1 p2 = 0 ∧
        trialPolyEq3 p1 p2 = 0 ∧
        trialPolyEq4 p2 = 0 := Iff.rfl

/-- Predicate that `U : ℝ → ℝ` is `C^2` on `I` and solves both `U'' = p0 + p1 * U + p2 * U ^ 2`
and its integrated first-order relation `(U')^2 = 2 * p0 * U + p1 * U^2 + (2/3) * p2 * U^3 + d0`
on `I`. -/
def IsQuadTrialODESolOn (p0 p1 p2 d0 : ℝ) (I : Set ℝ) (U : ℝ → ℝ) : Prop :=
  (∀ ξ ∈ I, ContDiffAt ℝ 2 U ξ) ∧
    (∀ ξ ∈ I, iteratedDeriv 2 U ξ = p0 + p1 * U ξ + p2 * U ξ ^ 2) ∧
    (∀ ξ ∈ I, deriv U ξ ^ 2 = 2 * p0 * U ξ + p1 * U ξ ^ 2 + (2 / 3 : ℝ) * p2 * U ξ ^ 3 + d0)

/-- Definitional unfolding of `IsQuadTrialODESolOn`. -/
theorem isQuadTrialODESolOn_def (p0 p1 p2 d0 : ℝ) (I : Set ℝ) (U : ℝ → ℝ) :
    IsQuadTrialODESolOn p0 p1 p2 d0 I U =
      ((∀ ξ ∈ I, ContDiffAt ℝ 2 U ξ) ∧
        (∀ ξ ∈ I, iteratedDeriv 2 U ξ = p0 + p1 * U ξ + p2 * U ξ ^ 2) ∧
        (∀ ξ ∈ I, deriv U ξ ^ 2 =
          2 * p0 * U ξ + p1 * U ξ ^ 2 + (2 / 3 : ℝ) * p2 * U ξ ^ 3 + d0)) := rfl

/-- Characterization of `IsQuadTrialODESolOn`. -/
@[simp, grind =]
theorem isQuadTrialODESolOn_iff (p0 p1 p2 d0 : ℝ) (I : Set ℝ) (U : ℝ → ℝ) :
    IsQuadTrialODESolOn p0 p1 p2 d0 I U ↔
      (∀ ξ ∈ I, ContDiffAt ℝ 2 U ξ) ∧
        (∀ ξ ∈ I, iteratedDeriv 2 U ξ = p0 + p1 * U ξ + p2 * U ξ ^ 2) ∧
        (∀ ξ ∈ I, deriv U ξ ^ 2 =
          2 * p0 * U ξ + p1 * U ξ ^ 2 + (2 / 3 : ℝ) * p2 * U ξ ^ 3 + d0) := Iff.rfl

/-- Monotonicity of `IsQuadTrialODESolOn` under subset inclusion `I ⊆ J`. -/
theorem isQuadTrialODESolOn_mono {p0 p1 p2 d0 : ℝ} {I J : Set ℝ} {U : ℝ → ℝ}
    (hIJ : I ⊆ J) (hU : IsQuadTrialODESolOn p0 p1 p2 d0 J U) :
    IsQuadTrialODESolOn p0 p1 p2 d0 I U :=
  ⟨fun ξ hξ ↦ hU.1 ξ (hIJ hξ), fun ξ hξ ↦ hU.2.1 ξ (hIJ hξ), fun ξ hξ ↦ hU.2.2 ξ (hIJ hξ)⟩

/-- Misprinted right-hand side `Real.sqrt (2 * p0 * u + p1 * u^2 + (2 * p2 / 3) * u^3) + d0`
from the source preprint, placing `+ d0` outside the square root. -/
def printedTrialRhs34 (p0 p1 p2 d0 u : ℝ) : ℝ :=
  Real.sqrt (2 * p0 * u + p1 * u ^ 2 + (2 * p2 / 3) * u ^ 3) + d0

/-- Definitional unfolding of `printedTrialRhs34`. -/
theorem printedTrialRhs34_def (p0 p1 p2 d0 u : ℝ) :
    printedTrialRhs34 p0 p1 p2 d0 u =
      Real.sqrt (2 * p0 * u + p1 * u ^ 2 + (2 * p2 / 3) * u ^ 3) + d0 := rfl

/-- Counterexample showing that squaring `printedTrialRhs34` differs from
`2 * p0 * u + p1 * u^2 + (2 / 3) * p2 * u^3 + d0` (at `p0 = 1, p1 = 0, p2 = 0, d0 = 2, u = 1`). -/
theorem printedTrialRhs34_sq_ne :
    printedTrialRhs34 1 0 0 2 1 ^ 2 ≠
      2 * (1 : ℝ) * 1 + 0 * 1 ^ 2 + (2 / 3 : ℝ) * 0 * 1 ^ 3 + 2 := by
  rw [printedTrialRhs34_def]
  have h1 : (2 : ℝ) * 1 * 1 + 0 * 1 ^ 2 + (2 * 0 / 3) * 1 ^ 3 = 2 := by ring
  have h2 : (2 : ℝ) * 1 * 1 + 0 * 1 ^ 2 + (2 / 3 : ℝ) * 0 * 1 ^ 3 + 2 = 4 := by ring
  rw [h1, h2]
  intro hsq
  have hs : Real.sqrt 2 > 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- Any solution of `IsQuadTrialODESolOn` on an open set `I` is `C^n` for every `n : ℕ`. -/
theorem contDiffAt_of_isQuadTrialODESolOn {p0 p1 p2 d0 : ℝ} {I : Set ℝ} {U : ℝ → ℝ}
    (hI : IsOpen I) (hU : IsQuadTrialODESolOn p0 p1 p2 d0 I U) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ I) : ContDiffAt ℝ n U ξ := by
  have hOn : ∀ k : ℕ, ContDiffOn ℝ k U I := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | m
      · exact fun η hη ↦ ((hU.1 η hη).of_le (by norm_num)).contDiffWithinAt
      · exact fun η hη ↦ ((hU.1 η hη).of_le (by norm_num)).contDiffWithinAt
      · have hm : ContDiffOn ℝ m U I := ih m (by omega)
        have hpoly : ContDiffOn ℝ m (fun η ↦ p0 + p1 * U η + p2 * U η ^ 2) I :=
          (contDiffOn_const.add (contDiffOn_const.mul hm)).add
            (contDiffOn_const.mul (hm.pow 2))
        have hd2 : ContDiffOn ℝ m (deriv (deriv U)) I := by
          refine hpoly.congr fun η hη ↦ ?_
          have h2 : deriv (deriv U) η = iteratedDeriv 2 U η := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [h2]
          exact hU.2.1 η hη
        have hdU_diff : DifferentiableOn ℝ (deriv U) I := fun η hη ↦
          ((hU.1 η hη).derivWithin (by norm_num)).differentiableAt one_ne_zero
            |>.differentiableWithinAt
        have hd1 : ContDiffOn ℝ (m + 1) (deriv U) I :=
          (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr ⟨hdU_diff, by simp, hd2⟩
        have hU_diff : DifferentiableOn ℝ U I := fun η hη ↦
          ((hU.1 η hη).differentiableAt (by norm_num)).differentiableWithinAt
        rw [show ((m + 2 : ℕ) : WithTop ℕ∞) = ((m + 1 : ℕ) : WithTop ℕ∞) + 1 by
          push_cast; ring]
        exact (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr ⟨hU_diff, by simp, hd1⟩
  exact (hOn n ξ hξ).contDiffAt (hI.mem_nhds hξ)

private lemma hasDerivAt_of_contDiffAt_two {U : ℝ → ℝ} {ξ : ℝ} (hU : ContDiffAt ℝ 2 U ξ) :
    HasDerivAt U (deriv U ξ) ξ :=
  (hU.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffAt_two {U : ℝ → ℝ} {ξ : ℝ} (hU : ContDiffAt ℝ 2 U ξ) :
    HasDerivAt (deriv U) (iteratedDeriv 2 U ξ) ξ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hU.derivWithin (by norm_num)).differentiableAt one_ne_zero).hasDerivAt

private lemma iteratedDeriv_three_of_isQuadTrialODESolOn {p0 p1 p2 d0 : ℝ} {I : Set ℝ}
    {U : ℝ → ℝ} (hI : IsOpen I) (hU : IsQuadTrialODESolOn p0 p1 p2 d0 I U) {ξ : ℝ}
    (hξ : ξ ∈ I) :
    iteratedDeriv 3 U ξ = (p1 + 2 * p2 * U ξ) * deriv U ξ := by
  have hev : iteratedDeriv 2 U =ᶠ[nhds ξ] fun η ↦ p0 + p1 * U η + p2 * U η ^ 2 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds hξ, fun η hη ↦ hU.2.1 η hη⟩
  have du := hasDerivAt_of_contDiffAt_two (hU.1 ξ hξ)
  have hd : HasDerivAt (fun η ↦ p0 + p1 * U η + p2 * U η ^ 2)
      ((p1 + 2 * p2 * U ξ) * deriv U ξ) ξ := by
    have h := ((hasDerivAt_const ξ p0).add (du.const_mul p1)).add ((du.pow 2).const_mul p2)
    refine h.congr_deriv ?_
    ring
  rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]

private lemma iteratedDeriv_four_of_isQuadTrialODESolOn {p0 p1 p2 d0 : ℝ} {I : Set ℝ}
    {U : ℝ → ℝ} (hI : IsOpen I) (hU : IsQuadTrialODESolOn p0 p1 p2 d0 I U) {ξ : ℝ}
    (hξ : ξ ∈ I) :
    iteratedDeriv 4 U ξ =
      (2 * p2 * d0 + p0 * p1) + (6 * p0 * p2 + p1 ^ 2) * U ξ + 5 * p1 * p2 * U ξ ^ 2 +
        (10 / 3 : ℝ) * p2 ^ 2 * U ξ ^ 3 := by
  have hev : iteratedDeriv 3 U =ᶠ[nhds ξ] fun η ↦ (p1 + 2 * p2 * U η) * deriv U η :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨I, hI.mem_nhds hξ, fun η hη ↦ iteratedDeriv_three_of_isQuadTrialODESolOn hI hU hη⟩
  have du := hasDerivAt_of_contDiffAt_two (hU.1 ξ hξ)
  have ddu := hasDerivAt_deriv_of_contDiffAt_two (hU.1 ξ hξ)
  have hf : HasDerivAt (fun η ↦ p1 + 2 * p2 * U η) (2 * p2 * deriv U ξ) ξ := by
    have h := (hasDerivAt_const ξ p1).add (du.const_mul (2 * p2))
    refine h.congr_deriv ?_
    ring
  have hd : HasDerivAt (fun η ↦ (p1 + 2 * p2 * U η) * deriv U η)
      (2 * p2 * deriv U ξ ^ 2 + (p1 + 2 * p2 * U ξ) * iteratedDeriv 2 U ξ) ξ := by
    have h := hf.mul ddu
    refine h.congr_deriv ?_
    ring
  rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, hU.2.2 ξ hξ, hU.2.1 ξ hξ]
  ring

private lemma iteratedDeriv_six_of_isQuadTrialODESolOn {p0 p1 p2 d0 : ℝ} {I : Set ℝ}
    {U : ℝ → ℝ} (hI : IsOpen I) (hU : IsQuadTrialODESolOn p0 p1 p2 d0 I U) {ξ : ℝ}
    (hξ : ξ ∈ I) :
    iteratedDeriv 6 U ξ =
      (p0 * p1 ^ 2 + 10 * d0 * p1 * p2 + 6 * p0 ^ 2 * p2) +
        (p1 ^ 3 + 20 * d0 * p2 ^ 2 + 36 * p0 * p1 * p2) * U ξ +
        (21 * p1 ^ 2 * p2 + 56 * p0 * p2 ^ 2) * U ξ ^ 2 +
        (140 / 3 : ℝ) * p1 * p2 ^ 2 * U ξ ^ 3 +
        (70 / 3 : ℝ) * p2 ^ 3 * U ξ ^ 4 := by
  let c0 : ℝ := 2 * p2 * d0 + p0 * p1
  let c1 : ℝ := 6 * p0 * p2 + p1 ^ 2
  let c2 : ℝ := 5 * p1 * p2
  let c3 : ℝ := (10 / 3 : ℝ) * p2 ^ 2
  have h5 : ∀ η ∈ I, iteratedDeriv 5 U η = (c1 + 2 * c2 * U η + 3 * c3 * U η ^ 2) * deriv U η := by
    intro η hη
    have hev4 : iteratedDeriv 4 U =ᶠ[nhds η]
        fun ζ ↦ c0 + c1 * U ζ + c2 * U ζ ^ 2 + c3 * U ζ ^ 3 :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨I, hI.mem_nhds hη, fun ζ hζ ↦ iteratedDeriv_four_of_isQuadTrialODESolOn hI hU hζ⟩
    have du := hasDerivAt_of_contDiffAt_two (hU.1 η hη)
    have hd : HasDerivAt (fun ζ ↦ c0 + c1 * U ζ + c2 * U ζ ^ 2 + c3 * U ζ ^ 3)
        ((c1 + 2 * c2 * U η + 3 * c3 * U η ^ 2) * deriv U η) η := by
      have h := (((hasDerivAt_const η c0).add (du.const_mul c1)).add
        ((du.pow 2).const_mul c2)).add ((du.pow 3).const_mul c3)
      refine h.congr_deriv ?_
      ring
    rw [iteratedDeriv_succ, hev4.deriv_eq, hd.deriv]
  have hev5 : iteratedDeriv 5 U =ᶠ[nhds ξ]
      fun η ↦ (c1 + 2 * c2 * U η + 3 * c3 * U η ^ 2) * deriv U η :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds hξ, h5⟩
  have du := hasDerivAt_of_contDiffAt_two (hU.1 ξ hξ)
  have ddu := hasDerivAt_deriv_of_contDiffAt_two (hU.1 ξ hξ)
  have hf : HasDerivAt (fun η ↦ c1 + 2 * c2 * U η + 3 * c3 * U η ^ 2)
      ((2 * c2 + 6 * c3 * U ξ) * deriv U ξ) ξ := by
    have h := ((hasDerivAt_const ξ c1).add (du.const_mul (2 * c2))).add
      ((du.pow 2).const_mul (3 * c3))
    refine h.congr_deriv ?_
    ring
  have hd6 : HasDerivAt (fun η ↦ (c1 + 2 * c2 * U η + 3 * c3 * U η ^ 2) * deriv U η)
      ((2 * c2 + 6 * c3 * U ξ) * deriv U ξ ^ 2 +
        (c1 + 2 * c2 * U ξ + 3 * c3 * U ξ ^ 2) * iteratedDeriv 2 U ξ) ξ := by
    have h := hf.mul ddu
    refine h.congr_deriv ?_
    ring
  rw [iteratedDeriv_succ, hev5.deriv_eq, hd6.deriv, hU.2.2 ξ hξ, hU.2.1 ξ hξ]
  dsimp only [c1, c2, c3]
  ring

/-- Polynomial expansion of `sCDGKPOde6 α ω σ U ξ` along any solution of
`IsQuadTrialODESolOn p0 p1 p2 d0 I U` on an open set `I`. -/
theorem sCDGKPOde6_eq_trialPoly {p0 p1 p2 d0 α ω σ : ℝ} {I : Set ℝ} {U : ℝ → ℝ}
    (hI : IsOpen I) (hU : IsQuadTrialODESolOn p0 p1 p2 d0 I U) {ξ : ℝ} (hξ : ξ ∈ I) :
    sCDGKPOde6 α ω σ U ξ =
      trialPolyEq0 p0 p1 p2 d0 +
        trialPolyEq1 p0 p1 p2 d0 α ω σ * U ξ +
        trialPolyEq2 p0 p1 p2 * U ξ ^ 2 +
        trialPolyEq3 p1 p2 * U ξ ^ 3 +
        trialPolyEq4 p2 * U ξ ^ 4 := by
  rw [sCDGKPOde6_def, iteratedDeriv_six_of_isQuadTrialODESolOn hI hU hξ,
    iteratedDeriv_four_of_isQuadTrialODESolOn hI hU hξ, hU.2.1 ξ hξ,
    trialPolyEq0_def, trialPolyEq1_def, trialPolyEq2_def, trialPolyEq3_def, trialPolyEq4_def]
  ring

/-- Every solution `U` of `IsQuadTrialODESolOn p0 p1 p2 d0 I U` on an open set `I`, with parameters
satisfying `SatisfiesTrialAlgebraicSystem p0 p1 p2 d0 α ω σ`, lifts via `travelingWaveMap ω σ U`
to a solution of the `(2 + 1)`-dimensional sCDG-KP PDE on `{p | travelingWavePhase ω σ p ∈ I}`. -/
theorem isSCDGKPSolutionOn_of_isQuadTrialODESolOn {p0 p1 p2 d0 α ω σ : ℝ} {I : Set ℝ}
    {U : ℝ → ℝ} (hsys : SatisfiesTrialAlgebraicSystem p0 p1 p2 d0 α ω σ)
    (hI : IsOpen I) (hU : IsQuadTrialODESolOn p0 p1 p2 d0 I U) :
    IsSCDGKPSolutionOn α {p | travelingWavePhase ω σ p ∈ I} (travelingWaveMap ω σ U) := by
  refine isSCDGKPSolutionOn_travelingWaveMap_of_isSCDGKPOde6SolOn hI
    (fun ξ hξ ↦ contDiffAt_of_isQuadTrialODESolOn hI hU 8 hξ) ⟨?_, fun ξ hξ ↦ ?_⟩
  · exact fun ξ hξ ↦ contDiffAt_of_isQuadTrialODESolOn hI hU 6 hξ
  · rw [sCDGKPOde6_eq_trialPoly hI hU hξ, hsys.1, hsys.2.1, hsys.2.2.1, hsys.2.2.2.1,
      hsys.2.2.2.2]
    ring

/-! ### Exact Real Cube-Root Solution and Branch Classification -/

/-- Odd real cube root `x ↦ x^{1/3}` on `ℝ`, defined via `Real.rpow` on `0 ≤ x` and odd
reflection `-((-x)^{1/3})` on `x < 0`. -/
def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))

/-- Definitional unfolding of `realCbrt` for `x : ℝ`. -/
theorem realCbrt_def (x : ℝ) :
    realCbrt x = if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ)) := rfl

/-- On nonnegative reals `0 ≤ x`, `realCbrt x` agrees with `x ^ (1 / 3 : ℝ)`. -/
theorem realCbrt_eq_rpow_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    realCbrt x = x ^ (1 / 3 : ℝ) := by
  rw [realCbrt_def]
  split_ifs
  rfl

/-- Odd symmetry of the real cube root: `realCbrt (-x) = -realCbrt x`. -/
theorem realCbrt_neg (x : ℝ) : realCbrt (-x) = -realCbrt x := by
  rw [realCbrt_def, realCbrt_def]
  split_ifs with h1 h2
  · have hx0 : x = 0 := by linarith
    subst hx0
    simp
  · simp
  · simp
  · exfalso
    linarith

private lemma rpow_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  have h : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x ^ ((1 / 3 : ℝ) * (3 : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  rw [h]
  norm_num

/-- Fundamental cube identity `realCbrt x ^ 3 = x` for all `x : ℝ`. -/
theorem realCbrt_pow_three (x : ℝ) : realCbrt x ^ 3 = x := by
  rw [realCbrt_def]
  split_ifs with hx
  · exact rpow_one_third_pow_three hx
  · have hnx : 0 ≤ -x := by linarith
    calc
      (-((-x) ^ (1 / 3 : ℝ))) ^ 3 = -(((-x) ^ (1 / 3 : ℝ)) ^ 3) := by ring
      _ = -(-x) := by rw [rpow_one_third_pow_three hnx]
      _ = x := neg_neg x

/-- Real cube-root rate `R = ((-σ + α * ω ^ 2) / 89) ^ (1 / 3)` for parameters `α`, `ω`, `σ`. -/
def trialRateR (α ω σ : ℝ) : ℝ :=
  realCbrt ((-σ + α * ω ^ 2) / 89)

/-- Definitional unfolding of `trialRateR` for `α`, `ω`, `σ`. -/
theorem trialRateR_def (α ω σ : ℝ) :
    trialRateR α ω σ = realCbrt ((-σ + α * ω ^ 2) / 89) := rfl

/-- Exact parameter `p0 = (3 / 2) * trialRateR α ω σ ^ 2` for `α`, `ω`, `σ`. -/
def trialParamP0 (α ω σ : ℝ) : ℝ :=
  (3 / 2 : ℝ) * trialRateR α ω σ ^ 2

/-- Definitional unfolding of `trialParamP0` for `α`, `ω`, `σ`. -/
theorem trialParamP0_def (α ω σ : ℝ) :
    trialParamP0 α ω σ = (3 / 2 : ℝ) * trialRateR α ω σ ^ 2 := rfl

/-- Exact parameter `p1 = trialRateR α ω σ` for `α`, `ω`, `σ`. -/
def trialParamP1 (α ω σ : ℝ) : ℝ :=
  trialRateR α ω σ

/-- Definitional unfolding of `trialParamP1` for `α`, `ω`, `σ`. -/
theorem trialParamP1_def (α ω σ : ℝ) :
    trialParamP1 α ω σ = trialRateR α ω σ := rfl

/-- Exact quadratic coefficient `p2 = -3 / 2` in the polynomial trial solution. -/
def trialParamP2 : ℝ :=
  -(3 / 2 : ℝ)

/-- Definitional unfolding of `trialParamP2`. -/
theorem trialParamP2_def : trialParamP2 = -(3 / 2 : ℝ) := rfl

/-- Exact integration constant `d0 = -(4 / 89) * (σ - α * ω ^ 2)` for `α`, `ω`, `σ`. -/
def trialParamD0 (α ω σ : ℝ) : ℝ :=
  -(4 / 89 : ℝ) * (σ - α * ω ^ 2)

/-- Definitional unfolding of `trialParamD0` for `α`, `ω`, `σ`. -/
theorem trialParamD0_def (α ω σ : ℝ) :
    trialParamD0 α ω σ = -(4 / 89 : ℝ) * (σ - α * ω ^ 2) := rfl

/-- Parametric cube solution: any `R : ℝ` satisfying `89 * R ^ 3 = -σ + α * ω ^ 2` yields a
solution `((3 / 2) * R ^ 2, R, -(3 / 2), 4 * R ^ 3)` of `SatisfiesTrialAlgebraicSystem`. -/
theorem satisfiesTrialAlgebraicSystem_of_cube {α ω σ R : ℝ}
    (hR : 89 * R ^ 3 = -σ + α * ω ^ 2) :
    SatisfiesTrialAlgebraicSystem
      ((3 / 2 : ℝ) * R ^ 2) R (-(3 / 2 : ℝ)) (4 * R ^ 3) α ω σ := by
  rw [satisfiesTrialAlgebraicSystem_iff, trialPolyEq0_def, trialPolyEq1_def, trialPolyEq2_def,
    trialPolyEq3_def, trialPolyEq4_def]
  refine ⟨by ring, ?_, by ring, by ring, by ring⟩
  linear_combination -hR

/-- Unconditional verification of the exact algebraic solution for all `α, ω, σ : ℝ`. -/
theorem satisfiesTrialAlgebraicSystem_eq36 (α ω σ : ℝ) :
    SatisfiesTrialAlgebraicSystem
      (trialParamP0 α ω σ) (trialParamP1 α ω σ) trialParamP2 (trialParamD0 α ω σ) α ω σ := by
  have hR : 89 * trialRateR α ω σ ^ 3 = -σ + α * ω ^ 2 := by
    rw [trialRateR_def, realCbrt_pow_three]
    ring
  have hd0 : trialParamD0 α ω σ = 4 * trialRateR α ω σ ^ 3 := by
    rw [trialParamD0_def, trialRateR_def, realCbrt_pow_three]
    ring
  rw [trialParamP0_def, trialParamP1_def, trialParamP2_def, hd0]
  exact satisfiesTrialAlgebraicSystem_of_cube hR

/-- Complete root classification `trialPolyEq4 p2 = 0 ↔ p2 = -3/2 ∨ p2 = -1 ∨ p2 = -3`. -/
theorem trialPolyEq4_eq_zero_iff (p2 : ℝ) :
    trialPolyEq4 p2 = 0 ↔ p2 = -(3 / 2 : ℝ) ∨ p2 = -1 ∨ p2 = -3 := by
  rw [trialPolyEq4_def]
  have hfac : (35 / 3 : ℝ) * (9 + 18 * p2 + 11 * p2 ^ 2 + 2 * p2 ^ 3) =
      (35 / 3 : ℝ) * (2 * p2 + 3) * (p2 + 1) * (p2 + 3) := by ring
  rw [hfac]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have h0 : 2 * p2 + 3 = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
        left
        linarith
      · right
        left
        linarith
    · right
      right
      linarith
  · rintro (rfl | rfl | rfl) <;> ring

/-- Uniqueness on the `p2 = -3 / 2` branch when `p1 ≠ 0`: any solution of
`SatisfiesTrialAlgebraicSystem` with `p2 = -(3 / 2 : ℝ)` and `p1 ≠ 0` satisfies
`89 * p1 ^ 3 = -σ + α * ω ^ 2`, `p0 = (3 / 2 : ℝ) * p1 ^ 2`, and `d0 = 4 * p1 ^ 3`. -/
theorem satisfiesTrialAlgebraicSystem_unique_of_p2_eq {p0 p1 p2 d0 α ω σ : ℝ}
    (hp2 : p2 = -(3 / 2 : ℝ)) (hp1 : p1 ≠ 0)
    (hsys : SatisfiesTrialAlgebraicSystem p0 p1 p2 d0 α ω σ) :
    89 * p1 ^ 3 = -σ + α * ω ^ 2 ∧ p0 = (3 / 2 : ℝ) * p1 ^ 2 ∧ d0 = 4 * p1 ^ 3 := by
  subst hp2
  rw [satisfiesTrialAlgebraicSystem_iff, trialPolyEq0_def, trialPolyEq1_def,
    trialPolyEq2_def] at hsys
  rcases hsys with ⟨heq0, heq1, heq2, _, _⟩
  have hp0 : p0 = (3 / 2 : ℝ) * p1 ^ 2 := by linarith
  subst hp0
  have hd0_mul : 15 * p1 * (4 * p1 ^ 3 - d0) = 0 := by
    linear_combination heq0
  have hd0_sub : 4 * p1 ^ 3 - d0 = 0 :=
    (mul_eq_zero.mp hd0_mul).resolve_left (mul_ne_zero (by norm_num) hp1)
  have hd0 : d0 = 4 * p1 ^ 3 := by linarith
  subst hd0
  have hcube : 89 * p1 ^ 3 = -σ + α * ω ^ 2 := by linarith
  exact ⟨hcube, rfl, rfl⟩

/-- Complete dichotomy on the `p2 = -3 / 2` branch without assuming `p1 ≠ 0`: either
`(p0, p1, d0)` belongs to the cubic branch `(3/2 * p1^2, p1, 4 * p1^3)` with
`89 * p1^3 = -σ + α * ω^2`, or `p1 = 0`, `p0 = 0`, and `d0 = (-σ + α * ω^2) / 39`. -/
theorem satisfiesTrialAlgebraicSystem_dichotomy_of_p2_eq {p0 p1 p2 d0 α ω σ : ℝ}
    (hp2 : p2 = -(3 / 2 : ℝ)) (hsys : SatisfiesTrialAlgebraicSystem p0 p1 p2 d0 α ω σ) :
    p0 = (3 / 2 : ℝ) * p1 ^ 2 ∧
      ((89 * p1 ^ 3 = -σ + α * ω ^ 2 ∧ d0 = 4 * p1 ^ 3) ∨
        (p1 = 0 ∧ d0 = (-σ + α * ω ^ 2) / 39)) := by
  by_cases hp1 : p1 = 0
  · subst hp1 hp2
    rw [satisfiesTrialAlgebraicSystem_iff, trialPolyEq1_def, trialPolyEq2_def] at hsys
    rcases hsys with ⟨_, heq1, heq2, _, _⟩
    have hp0 : p0 = 0 := by linarith
    subst hp0
    have hd0 : d0 = (-σ + α * ω ^ 2) / 39 := by linarith
    refine ⟨by ring, Or.inr ⟨rfl, hd0⟩⟩
  · rcases satisfiesTrialAlgebraicSystem_unique_of_p2_eq hp2 hp1 hsys with ⟨hc, hp0, hd0⟩
    exact ⟨hp0, Or.inl ⟨hc, hd0⟩⟩

/-- Equianharmonic Weierstrass elliptic branch `(p0, p1, p2, d0) = (0, 0, -3/2, (-σ + α ω^2) / 39)`
of `SatisfiesTrialAlgebraicSystem`. -/
theorem satisfiesTrialAlgebraicSystem_weierstrass_branch (α ω σ : ℝ) :
    SatisfiesTrialAlgebraicSystem 0 0 (-(3 / 2 : ℝ)) ((-σ + α * ω ^ 2) / 39) α ω σ := by
  rw [satisfiesTrialAlgebraicSystem_iff, trialPolyEq0_def, trialPolyEq1_def, trialPolyEq2_def,
    trialPolyEq3_def, trialPolyEq4_def]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-! ### Planar 2D Dynamical System and Hamiltonian Formulation -/

/-- Planar 2D vector field `(A, p2 * u^2 + p1 * u + p0)` associated with the quadratic trial
equation `u'' = p0 + p1 * u + p2 * u^2`. -/
def planarWaveField (p0 p1 p2 : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, p2 * z.1 ^ 2 + p1 * z.1 + p0)

/-- Definitional unfolding of `planarWaveField` for `p0`, `p1`, `p2`, and `z`. -/
theorem planarWaveField_def (p0 p1 p2 : ℝ) (z : ℝ × ℝ) :
    planarWaveField p0 p1 p2 z = (z.2, p2 * z.1 ^ 2 + p1 * z.1 + p0) := rfl

/-- Evaluation of `planarWaveField` for `p0`, `p1`, `p2` at `z`. -/
@[simp, grind =]
theorem planarWaveField_apply (p0 p1 p2 : ℝ) (z : ℝ × ℝ) :
    planarWaveField p0 p1 p2 z = (z.2, p2 * z.1 ^ 2 + p1 * z.1 + p0) := rfl

/-- Hamiltonian function `A^2 / 2 - (p2 * u^3 / 3 + p1 * u^2 / 2 + p0 * u)` on `ℝ × ℝ` for
parameters `p0`, `p1`, `p2`. -/
def waveHamiltonian (p0 p1 p2 : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 - (p2 * z.1 ^ 3 / 3 + p1 * z.1 ^ 2 / 2 + p0 * z.1)

/-- Definitional unfolding of `waveHamiltonian` for `p0`, `p1`, `p2`, and `z`. -/
theorem waveHamiltonian_def (p0 p1 p2 : ℝ) (z : ℝ × ℝ) :
    waveHamiltonian p0 p1 p2 z =
      z.2 ^ 2 / 2 - (p2 * z.1 ^ 3 / 3 + p1 * z.1 ^ 2 / 2 + p0 * z.1) := rfl

/-- Evaluation of `waveHamiltonian` for `p0`, `p1`, `p2` at `z`. -/
@[simp, grind =]
theorem waveHamiltonian_apply (p0 p1 p2 : ℝ) (z : ℝ × ℝ) :
    waveHamiltonian p0 p1 p2 z =
      z.2 ^ 2 / 2 - (p2 * z.1 ^ 3 / 3 + p1 * z.1 ^ 2 / 2 + p0 * z.1) := rfl

/-- Predicate that `γ : ℝ → ℝ × ℝ` is an integral curve of `planarWaveField p0 p1 p2` on `I`. -/
def IsPlanarWaveSolOn (p0 p1 p2 : ℝ) (I : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ ξ ∈ I, HasDerivAt γ (planarWaveField p0 p1 p2 (γ ξ)) ξ

/-- Definitional unfolding of `IsPlanarWaveSolOn`. -/
theorem isPlanarWaveSolOn_def (p0 p1 p2 : ℝ) (I : Set ℝ) (γ : ℝ → ℝ × ℝ) :
    IsPlanarWaveSolOn p0 p1 p2 I γ =
      ∀ ξ ∈ I, HasDerivAt γ (planarWaveField p0 p1 p2 (γ ξ)) ξ := rfl

/-- Characterization of `IsPlanarWaveSolOn`. -/
@[simp, grind =]
theorem isPlanarWaveSolOn_iff (p0 p1 p2 : ℝ) (I : Set ℝ) (γ : ℝ → ℝ × ℝ) :
    IsPlanarWaveSolOn p0 p1 p2 I γ ↔
      ∀ ξ ∈ I, HasDerivAt γ (planarWaveField p0 p1 p2 (γ ξ)) ξ := Iff.rfl

/-- Monotonicity of `IsPlanarWaveSolOn` under subset inclusion `I ⊆ J`. -/
theorem isPlanarWaveSolOn_mono {p0 p1 p2 : ℝ} {I J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hIJ : I ⊆ J) (hγ : IsPlanarWaveSolOn p0 p1 p2 J γ) :
    IsPlanarWaveSolOn p0 p1 p2 I γ :=
  fun ξ hξ ↦ hγ ξ (hIJ hξ)

private lemma hasFDerivAt_waveHamiltonian (p0 p1 p2 : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (waveHamiltonian p0 p1 p2)
      ((innerSL ℝ (-(p2 * z.1 ^ 2 + p1 * z.1 + p0))).coprod (innerSL ℝ z.2)) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hraw := ((h2.pow 2).const_mul (1 / 2 : ℝ)).sub
    ((((h1.pow 3).const_mul p2).const_mul (1 / 3 : ℝ)).add
      (((h1.pow 2).const_mul p1).const_mul (1 / 2 : ℝ)) |>.add (h1.const_mul p0))
  have hfun : (fun w : ℝ × ℝ ↦
      (1 / 2 : ℝ) * w.2 ^ 2 -
        ((1 / 3 : ℝ) * (p2 * w.1 ^ 3) + (1 / 2 : ℝ) * (p1 * w.1 ^ 2) + p0 * w.1)) =
      waveHamiltonian p0 p1 p2 := by
    ext w
    rw [waveHamiltonian_apply]
    ring
  rw [← hfun]
  convert hraw using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [smul_eq_mul]
  ring

private lemma differentiableAt_waveHamiltonian (p0 p1 p2 : ℝ) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (waveHamiltonian p0 p1 p2) z :=
  (hasFDerivAt_waveHamiltonian p0 p1 p2 z).differentiableAt

private lemma continuous_waveHamiltonian (p0 p1 p2 : ℝ) :
    Continuous (waveHamiltonian p0 p1 p2) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (differentiableAt_waveHamiltonian p0 p1 p2 z).continuousAt

/-- Identification of `planarWaveField p0 p1 p2` as the Hamiltonian vector field of
`waveHamiltonian p0 p1 p2` with respect to `TauCeti.stdSymplecticForm`. -/
theorem planarWaveField_eq_hamiltonianVectorField (p0 p1 p2 : ℝ) :
    planarWaveField p0 p1 p2 =
      (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (waveHamiltonian p0 p1 p2) := by
  funext z
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_waveHamiltonian p0 p1 p2 z)]
  simp [planarWaveField_apply]

/-- Conservation of `waveHamiltonian` along any integral curve `γ` of `planarWaveField p0 p1 p2`
on a preconnected set `I`. -/
theorem waveHamiltonian_const_along_orbit {p0 p1 p2 : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsPreconnected I) (hγ : IsPlanarWaveSolOn p0 p1 p2 I γ) {ξ₀ ξ : ℝ}
    (hξ₀ : ξ₀ ∈ I) (hξ : ξ ∈ I) :
    waveHamiltonian p0 p1 p2 (γ ξ) = waveHamiltonian p0 p1 p2 (γ ξ₀) := by
  refine (TauCeti.stdSymplecticForm (V := ℝ)).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    hI (fun t ht ↦ ?_) (fun t _ ↦ differentiableAt_waveHamiltonian p0 p1 p2 (γ t)) hξ₀ hξ
  rw [← planarWaveField_eq_hamiltonianVectorField]
  exact (hγ t ht).hasDerivWithinAt

/-- Lifting an integral curve `γ` of `planarWaveField p0 p1 p2` on an open set `I` with constant
energy `waveHamiltonian p0 p1 p2 (γ ξ) = d0 / 2` to a solution of `IsQuadTrialODESolOn`. -/
theorem isQuadTrialODESolOn_of_isPlanarWaveSolOn {p0 p1 p2 : ℝ} (d0 : ℝ) {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) (hγ : IsPlanarWaveSolOn p0 p1 p2 I γ)
    (hH : ∀ ξ ∈ I, waveHamiltonian p0 p1 p2 (γ ξ) = d0 / 2) :
    IsQuadTrialODESolOn p0 p1 p2 d0 I (fun ξ ↦ (γ ξ).1) := by
  let u : ℝ → ℝ := fun ξ ↦ (γ ξ).1
  let A : ℝ → ℝ := fun ξ ↦ (γ ξ).2
  have hu : ∀ ξ ∈ I, HasDerivAt u (A ξ) ξ :=
    fun ξ hξ ↦ (hγ ξ hξ).fst
  have hA : ∀ ξ ∈ I, HasDerivAt A (p2 * u ξ ^ 2 + p1 * u ξ + p0) ξ :=
    fun ξ hξ ↦ (hγ ξ hξ).snd
  have hcont_u : ContinuousOn u I :=
    fun ξ hξ ↦ (hu ξ hξ).continuousAt.continuousWithinAt
  have hcont_dA : ContinuousOn (deriv A) I := by
    have hpoly : ContinuousOn (fun η ↦ p2 * u η ^ 2 + p1 * u η + p0) I :=
      ((continuousOn_const.mul (hcont_u.pow 2)).add
        (continuousOn_const.mul hcont_u)).add continuousOn_const
    exact hpoly.congr fun η hη ↦ (hA η hη).deriv
  have hA1 : ContDiffOn ℝ 1 A I :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
      ⟨fun η hη ↦ (hA η hη).differentiableAt.differentiableWithinAt,
        by simp, contDiffOn_zero.mpr hcont_dA⟩
  have hdu1 : ContDiffOn ℝ 1 (deriv u) I :=
    hA1.congr fun η hη ↦ (hu η hη).deriv
  have hu2 : ContDiffOn ℝ 2 u I := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num]
    exact (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
      ⟨fun η hη ↦ (hu η hη).differentiableAt.differentiableWithinAt, by simp, hdu1⟩
  refine ⟨fun ξ hξ ↦ (hu2 ξ hξ).contDiffAt (hI.mem_nhds hξ), fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have hev_du : deriv u =ᶠ[nhds ξ] A :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds hξ, fun η hη ↦ (hu η hη).deriv⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_du.deriv_eq, (hA ξ hξ).deriv]
    ring
  · have hE := hH ξ hξ
    rw [waveHamiltonian_apply] at hE
    rw [(hu ξ hξ).deriv]
    change A ξ ^ 2 = 2 * p0 * u ξ + p1 * u ξ ^ 2 + (2 / 3 : ℝ) * p2 * u ξ ^ 3 + d0
    linear_combination 2 * hE

/-- Lifting an integral curve `γ` of `planarWaveField ((3 / 2) * R ^ 2) R (-(3 / 2))` on an open
set `I` (with `89 * R ^ 3 = -σ + α * ω ^ 2` and energy `waveHamiltonian ... (γ ξ) = 2 * R ^ 3`)
to a sixth-order ODE solution `IsSCDGKPOde6SolOn α ω σ I (fun ξ ↦ (γ ξ).1)`. -/
theorem isSCDGKPOde6SolOn_of_isPlanarWaveSolOn {α ω σ R : ℝ}
    (hR : 89 * R ^ 3 = -σ + α * ω ^ 2) {I : Set ℝ} {γ : ℝ → ℝ × ℝ} (hI : IsOpen I)
    (hγ : IsPlanarWaveSolOn ((3 / 2 : ℝ) * R ^ 2) R (-(3 / 2 : ℝ)) I γ)
    (hH : ∀ ξ ∈ I, waveHamiltonian ((3 / 2 : ℝ) * R ^ 2) R (-(3 / 2 : ℝ)) (γ ξ) = 2 * R ^ 3) :
    IsSCDGKPOde6SolOn α ω σ I (fun ξ ↦ (γ ξ).1) := by
  have hd0 : ∀ ξ ∈ I,
      waveHamiltonian ((3 / 2 : ℝ) * R ^ 2) R (-(3 / 2 : ℝ)) (γ ξ) = (4 * R ^ 3) / 2 :=
    fun ξ hξ ↦ by rw [hH ξ hξ]; ring
  have hquad := isQuadTrialODESolOn_of_isPlanarWaveSolOn (4 * R ^ 3) hI hγ hd0
  have hsys := satisfiesTrialAlgebraicSystem_of_cube hR
  refine ⟨fun ξ hξ ↦ contDiffAt_of_isQuadTrialODESolOn hI hquad 6 hξ, fun ξ hξ ↦ ?_⟩
  rw [sCDGKPOde6_eq_trialPoly hI hquad hξ, hsys.1, hsys.2.1, hsys.2.2.1, hsys.2.2.2.1,
    hsys.2.2.2.2]
  ring

/-- Lifting an integral curve `γ` of `planarWaveField ((3 / 2) * R ^ 2) R (-(3 / 2))` on an open
set `I` (with `89 * R ^ 3 = -σ + α * ω ^ 2` and energy `waveHamiltonian ... (γ ξ) = 2 * R ^ 3`)
to a `(2 + 1)`-dimensional sCDG-KP PDE solution. -/
theorem isSCDGKPSolutionOn_of_isPlanarWaveSolOn {α ω σ R : ℝ}
    (hR : 89 * R ^ 3 = -σ + α * ω ^ 2) {I : Set ℝ} {γ : ℝ → ℝ × ℝ} (hI : IsOpen I)
    (hγ : IsPlanarWaveSolOn ((3 / 2 : ℝ) * R ^ 2) R (-(3 / 2 : ℝ)) I γ)
    (hH : ∀ ξ ∈ I, waveHamiltonian ((3 / 2 : ℝ) * R ^ 2) R (-(3 / 2 : ℝ)) (γ ξ) = 2 * R ^ 3) :
    IsSCDGKPSolutionOn α {p | travelingWavePhase ω σ p ∈ I}
      (travelingWaveMap ω σ (fun ξ ↦ (γ ξ).1)) :=
  isSCDGKPSolutionOn_travelingWaveMap_of_isSCDGKPOde6SolOn hI
    (fun _ hξ ↦ contDiffAt_of_isQuadTrialODESolOn hI
      (isQuadTrialODESolOn_of_isPlanarWaveSolOn (4 * R ^ 3) hI hγ
        (fun η hη ↦ by rw [hH η hη]; ring)) 8 hξ)
    (isSCDGKPOde6SolOn_of_isPlanarWaveSolOn hR hI hγ hH)

/-- Preconnected-interval version of `isSCDGKPSolutionOn_of_isPlanarWaveSolOn`: assuming `I` is
open and preconnected and `waveHamiltonian ... (γ ξ₀) = 2 * R ^ 3` at a single point `ξ₀ ∈ I`,
`travelingWaveMap ω σ (fun ξ ↦ (γ ξ).1)` solves the sCDG-KP PDE. -/
theorem isSCDGKPSolutionOn_of_isPlanarWaveSolOn_of_preconnected {α ω σ R : ℝ}
    (hR : 89 * R ^ 3 = -σ + α * ω ^ 2) {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hIp : IsPreconnected I)
    (hγ : IsPlanarWaveSolOn ((3 / 2 : ℝ) * R ^ 2) R (-(3 / 2 : ℝ)) I γ)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I)
    (hH₀ : waveHamiltonian ((3 / 2 : ℝ) * R ^ 2) R (-(3 / 2 : ℝ)) (γ ξ₀) = 2 * R ^ 3) :
    IsSCDGKPSolutionOn α {p | travelingWavePhase ω σ p ∈ I}
      (travelingWaveMap ω σ (fun ξ ↦ (γ ξ).1)) :=
  isSCDGKPSolutionOn_of_isPlanarWaveSolOn hR hI hγ
    (fun _ hξ ↦ (waveHamiltonian_const_along_orbit hIp hγ hξ₀ hξ).trans hH₀)

/-! ### Equilibrium Points, Jacobian Classification, and Nonlinear Lyapunov Stability -/

/-- `2 × 2` Jacobian matrix of `planarWaveField p0 p1 p2` at `(u, A)`. -/
def planarWaveJacobian (p1 p2 u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then p1 + 2 * p2 * u else 0)

/-- Definitional unfolding of `planarWaveJacobian` for `p1`, `p2`, `u`. -/
theorem planarWaveJacobian_def (p1 p2 u : ℝ) :
    planarWaveJacobian p1 p2 u =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then p1 + 2 * p2 * u else 0) :=
  rfl

/-- Entry evaluation of `planarWaveJacobian` for `p1`, `p2`, `u` at `(i, j)`. -/
@[simp, grind =]
theorem planarWaveJacobian_apply (p1 p2 u : ℝ) (i j : Fin 2) :
    planarWaveJacobian p1 p2 u i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then p1 + 2 * p2 * u else 0) :=
  rfl

/-- Zero-trace property of the Hamiltonian Jacobian `planarWaveJacobian p1 p2 u`. -/
theorem planarWaveJacobian_trace (p1 p2 u : ℝ) :
    Matrix.trace (planarWaveJacobian p1 p2 u) = 0 := by
  simp [Matrix.trace_fin_two]

/-- Determinant formula `Matrix.det (planarWaveJacobian p1 p2 u) = -p1 - 2 * p2 * u`. -/
theorem planarWaveJacobian_det (p1 p2 u : ℝ) :
    Matrix.det (planarWaveJacobian p1 p2 u) = -p1 - 2 * p2 * u := by
  simp [Matrix.det_fin_two]
  ring

/-- Quadratic equilibrium discriminant `p1 ^ 2 - 4 * p2 * p0` for `p0`, `p1`, `p2`. -/
def eqDiscriminant (p0 p1 p2 : ℝ) : ℝ :=
  p1 ^ 2 - 4 * p2 * p0

/-- Definitional unfolding of `eqDiscriminant` for `p0`, `p1`, `p2`. -/
theorem eqDiscriminant_def (p0 p1 p2 : ℝ) :
    eqDiscriminant p0 p1 p2 = p1 ^ 2 - 4 * p2 * p0 := rfl

/-- First equilibrium point `((-p1 + Real.sqrt (eqDiscriminant p0 p1 p2)) / (2 * p2), 0)`. -/
def eqPoint1 (p0 p1 p2 : ℝ) : ℝ × ℝ :=
  ((-p1 + Real.sqrt (eqDiscriminant p0 p1 p2)) / (2 * p2), 0)

/-- Definitional unfolding of `eqPoint1` for `p0`, `p1`, `p2`. -/
theorem eqPoint1_def (p0 p1 p2 : ℝ) :
    eqPoint1 p0 p1 p2 = ((-p1 + Real.sqrt (eqDiscriminant p0 p1 p2)) / (2 * p2), 0) := rfl

/-- First coordinate of `eqPoint1`. -/
@[simp, grind =]
theorem eqPoint1_fst (p0 p1 p2 : ℝ) :
    (eqPoint1 p0 p1 p2).1 = (-p1 + Real.sqrt (eqDiscriminant p0 p1 p2)) / (2 * p2) := rfl

/-- Second coordinate of `eqPoint1`. -/
@[simp, grind =]
theorem eqPoint1_snd (p0 p1 p2 : ℝ) : (eqPoint1 p0 p1 p2).2 = 0 := rfl

/-- Second equilibrium point `((-p1 - Real.sqrt (eqDiscriminant p0 p1 p2)) / (2 * p2), 0)`. -/
def eqPoint2 (p0 p1 p2 : ℝ) : ℝ × ℝ :=
  ((-p1 - Real.sqrt (eqDiscriminant p0 p1 p2)) / (2 * p2), 0)

/-- Definitional unfolding of `eqPoint2` for `p0`, `p1`, `p2`. -/
theorem eqPoint2_def (p0 p1 p2 : ℝ) :
    eqPoint2 p0 p1 p2 = ((-p1 - Real.sqrt (eqDiscriminant p0 p1 p2)) / (2 * p2), 0) := rfl

/-- First coordinate of `eqPoint2`. -/
@[simp, grind =]
theorem eqPoint2_fst (p0 p1 p2 : ℝ) :
    (eqPoint2 p0 p1 p2).1 = (-p1 - Real.sqrt (eqDiscriminant p0 p1 p2)) / (2 * p2) := rfl

/-- Second coordinate of `eqPoint2`. -/
@[simp, grind =]
theorem eqPoint2_snd (p0 p1 p2 : ℝ) : (eqPoint2 p0 p1 p2).2 = 0 := rfl

/-- Characterization of equilibrium points of `planarWaveField p0 p1 p2`. -/
theorem planarWaveField_eq_zero_iff (p0 p1 p2 : ℝ) (z : ℝ × ℝ) :
    planarWaveField p0 p1 p2 z = 0 ↔ z.2 = 0 ∧ p2 * z.1 ^ 2 + p1 * z.1 + p0 = 0 := by
  simp [planarWaveField_apply, Prod.ext_iff]

private lemma quad_eval_eq {p0 p1 p2 u : ℝ} (hp2 : p2 ≠ 0) :
    p2 * u ^ 2 + p1 * u + p0 =
      ((2 * p2 * u + p1) ^ 2 - eqDiscriminant p0 p1 p2) / (4 * p2) := by
  rw [eqDiscriminant_def]
  field_simp
  ring

private lemma lin_root_pos {p1 p2 s : ℝ} (hp2 : p2 ≠ 0) :
    2 * p2 * ((-p1 + s) / (2 * p2)) + p1 = s := by
  field_simp
  ring

private lemma lin_root_neg {p1 p2 s : ℝ} (hp2 : p2 ≠ 0) :
    2 * p2 * ((-p1 - s) / (2 * p2)) + p1 = -s := by
  field_simp
  ring

/-- `eqPoint1 p0 p1 p2` is an equilibrium of `planarWaveField p0 p1 p2` whenever `p2 ≠ 0` and
`0 ≤ eqDiscriminant p0 p1 p2`. -/
theorem planarWaveField_eqPoint1 {p0 p1 p2 : ℝ} (hp2 : p2 ≠ 0)
    (hdisc : 0 ≤ eqDiscriminant p0 p1 p2) :
    planarWaveField p0 p1 p2 (eqPoint1 p0 p1 p2) = 0 := by
  rw [planarWaveField_eq_zero_iff]
  refine ⟨rfl, ?_⟩
  rw [quad_eval_eq hp2, eqPoint1_fst, lin_root_pos hp2, Real.sq_sqrt hdisc, sub_self, zero_div]

/-- `eqPoint2 p0 p1 p2` is an equilibrium of `planarWaveField p0 p1 p2` whenever `p2 ≠ 0` and
`0 ≤ eqDiscriminant p0 p1 p2`. -/
theorem planarWaveField_eqPoint2 {p0 p1 p2 : ℝ} (hp2 : p2 ≠ 0)
    (hdisc : 0 ≤ eqDiscriminant p0 p1 p2) :
    planarWaveField p0 p1 p2 (eqPoint2 p0 p1 p2) = 0 := by
  rw [planarWaveField_eq_zero_iff]
  refine ⟨rfl, ?_⟩
  rw [quad_eval_eq hp2, eqPoint2_fst, lin_root_neg hp2, neg_sq, Real.sq_sqrt hdisc, sub_self,
    zero_div]

/-- Strict local minimum of `waveHamiltonian p0 p1 p2` at the center equilibrium `eqPoint2 p0 p1 p2`
when `p2 < 0` and `0 < eqDiscriminant p0 p1 p2`. -/
theorem strictLocalMin_waveHamiltonian_eqPoint2 {p0 p1 p2 : ℝ} (hp2 : p2 < 0)
    (hdisc : 0 < eqDiscriminant p0 p1 p2) :
    ∀ᶠ y in 𝓝[≠] (eqPoint2 p0 p1 p2),
      waveHamiltonian p0 p1 p2 (eqPoint2 p0 p1 p2) < waveHamiltonian p0 p1 p2 y := by
  let x := eqPoint2 p0 p1 p2
  let s := Real.sqrt (eqDiscriminant p0 p1 p2)
  have hs : 0 < s := Real.sqrt_pos.mpr hdisc
  have hnp2 : 0 < -p2 := neg_pos.mpr hp2
  have hr : 0 < s / (-p2) := div_pos hs hnp2
  have hx_eq : p2 * x.1 ^ 2 + p1 * x.1 + p0 = 0 :=
    ((planarWaveField_eq_zero_iff p0 p1 p2 x).mp (planarWaveField_eqPoint2 hp2.ne hdisc.le)).2
  have hx_lin : 2 * p2 * x.1 + p1 = -s := lin_root_neg hp2.ne
  have hmem : Metric.ball x (s / (-p2)) \ {x} ∈ 𝓝[≠] x := by
    rw [Set.sdiff_eq_compl_inter]
    exact inter_mem_nhdsWithin {x}ᶜ (Metric.ball_mem_nhds x hr)
  refine Filter.eventually_of_mem hmem ?_
  rintro y ⟨hy_ball, hy_ne⟩
  have hdist : |y.1 - x.1| < s / (-p2) := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (le_max_left (dist y.1 x.1) (dist y.2 x.2)) (Metric.mem_ball.mp hy_ball)
  have h_lb : -s < (-p2) * (y.1 - x.1) := by
    have hneg : -(s / (-p2)) < y.1 - x.1 := (abs_lt.mp hdist).1
    calc
      -s = (-p2) * (-(s / (-p2))) := by field_simp [hp2.ne]
      _ < (-p2) * (y.1 - x.1) := mul_lt_mul_of_pos_left hneg hnp2
  have hquad_pos : 0 < s / 2 - p2 / 3 * (y.1 - x.1) := by linarith
  have hexpand : waveHamiltonian p0 p1 p2 y - waveHamiltonian p0 p1 p2 x =
      y.2 ^ 2 / 2 + (y.1 - x.1) ^ 2 * (s / 2 - p2 / 3 * (y.1 - x.1)) := by
    rw [waveHamiltonian_apply, waveHamiltonian_apply]
    change y.2 ^ 2 / 2 - (p2 * y.1 ^ 3 / 3 + p1 * y.1 ^ 2 / 2 + p0 * y.1) -
        (0 ^ 2 / 2 - (p2 * x.1 ^ 3 / 3 + p1 * x.1 ^ 2 / 2 + p0 * x.1)) =
      y.2 ^ 2 / 2 + (y.1 - x.1) ^ 2 * (s / 2 - p2 / 3 * (y.1 - x.1))
    linear_combination -(y.1 - x.1) * hx_eq - ((y.1 - x.1) ^ 2 / 2) * hx_lin
  have hdiff_pos : 0 < waveHamiltonian p0 p1 p2 y - waveHamiltonian p0 p1 p2 x := by
    rw [hexpand]
    by_cases hy1 : y.1 = x.1
    · have hy2 : y.2 ≠ 0 := by
        intro hy2
        apply hy_ne
        ext <;> simp [x, hy1, hy2]
      have hA : 0 < y.2 ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hy2) (by norm_num)
      linarith [mul_nonneg (sq_nonneg (y.1 - x.1)) hquad_pos.le]
    · have h1 : 0 < (y.1 - x.1) ^ 2 * (s / 2 - p2 / 3 * (y.1 - x.1)) :=
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy1)) hquad_pos
      linarith [div_nonneg (sq_nonneg y.2) (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

private lemma div_lt_div_of_neg_right' {a b c : ℝ} (hba : b < a) (hc : c < 0) :
    a / c < b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right hba (inv_lt_zero.mpr hc)

/-- Nonlinear Lagrange–Dirichlet Lyapunov stability of the center equilibrium `eqPoint2 p0 p1 p2`
for `p2 < 0` and `0 < eqDiscriminant p0 p1 p2`. -/
theorem lyapunovStable_eqPoint2 {p0 p1 p2 : ℝ} (hp2 : p2 < 0)
    (hdisc : 0 < eqDiscriminant p0 p1 p2) {U : Set (ℝ × ℝ)}
    (hU : U ∈ 𝓝 (eqPoint2 p0 p1 p2)) :
    ∀ᶠ y in 𝓝 (eqPoint2 p0 p1 p2), ∀ (γ : ℝ → ℝ × ℝ) (T : Set ℝ), IsOpen T →
      IsPreconnected T → IsPlanarWaveSolOn p0 p1 p2 T γ →
      ∀ t₀ ∈ T, γ t₀ = y → ∀ t ∈ T, γ t ∈ U := by
  have hstab := (TauCeti.stdSymplecticForm (V := ℝ)).eventually_forall_mem_of_strictLocalMin
    (s := Set.univ) Filter.univ_mem (continuous_waveHamiltonian p0 p1 p2).continuousOn
    (strictLocalMin_waveHamiltonian_eqPoint2 hp2 hdisc) hU
  filter_upwards [hstab] with y hy γ T hT hTp hγ t₀ ht₀ hγt₀ t ht
  refine hy γ T hT hTp (fun s hs ↦ ?_)
    (fun s _ ↦ differentiableAt_waveHamiltonian p0 p1 p2 (γ s)) t₀ ht₀ hγt₀ t ht
  rw [← planarWaveField_eq_hamiltonianVectorField]
  exact hγ s hs

/-- Complete equilibrium classification for `p2 < 0` and `0 < eqDiscriminant p0 p1 p2`:
`eqPoint1` and `eqPoint2` are equilibria with `(eqPoint1 p0 p1 p2).1 < (eqPoint2 p0 p1 p2).1`,
`eqPoint1` is a saddle (`det = -√Δ < 0`), `eqPoint2` is a center (`det = √Δ > 0`), and
`eqPoint2` is nonlinearly Lyapunov stable. -/
theorem equilibria_classification_of_neg_p2 {p0 p1 p2 : ℝ} (hp2 : p2 < 0)
    (hdisc : 0 < eqDiscriminant p0 p1 p2) :
    planarWaveField p0 p1 p2 (eqPoint1 p0 p1 p2) = 0 ∧
      planarWaveField p0 p1 p2 (eqPoint2 p0 p1 p2) = 0 ∧
      (eqPoint1 p0 p1 p2).1 < (eqPoint2 p0 p1 p2).1 ∧
      Matrix.det (planarWaveJacobian p1 p2 (eqPoint1 p0 p1 p2).1) =
        -Real.sqrt (eqDiscriminant p0 p1 p2) ∧
      Matrix.det (planarWaveJacobian p1 p2 (eqPoint1 p0 p1 p2).1) < 0 ∧
      Matrix.det (planarWaveJacobian p1 p2 (eqPoint2 p0 p1 p2).1) =
        Real.sqrt (eqDiscriminant p0 p1 p2) ∧
      0 < Matrix.det (planarWaveJacobian p1 p2 (eqPoint2 p0 p1 p2).1) ∧
      (∀ U ∈ 𝓝 (eqPoint2 p0 p1 p2), ∀ᶠ y in 𝓝 (eqPoint2 p0 p1 p2),
        ∀ (γ : ℝ → ℝ × ℝ) (T : Set ℝ), IsOpen T → IsPreconnected T →
          IsPlanarWaveSolOn p0 p1 p2 T γ → ∀ t₀ ∈ T, γ t₀ = y → ∀ t ∈ T, γ t ∈ U) := by
  have hs : 0 < Real.sqrt (eqDiscriminant p0 p1 p2) := Real.sqrt_pos.mpr hdisc
  have h1 := planarWaveField_eqPoint1 hp2.ne hdisc.le
  have h2 := planarWaveField_eqPoint2 hp2.ne hdisc.le
  have hlt : (eqPoint1 p0 p1 p2).1 < (eqPoint2 p0 p1 p2).1 := by
    rw [eqPoint1_fst, eqPoint2_fst]
    exact div_lt_div_of_neg_right' (by linarith) (by linarith)
  have hdet1 : Matrix.det (planarWaveJacobian p1 p2 (eqPoint1 p0 p1 p2).1) =
      -Real.sqrt (eqDiscriminant p0 p1 p2) := by
    rw [planarWaveJacobian_det, eqPoint1_fst]
    linarith [lin_root_pos (p1 := p1) (s := Real.sqrt (eqDiscriminant p0 p1 p2)) hp2.ne]
  have hdet2 : Matrix.det (planarWaveJacobian p1 p2 (eqPoint2 p0 p1 p2).1) =
      Real.sqrt (eqDiscriminant p0 p1 p2) := by
    rw [planarWaveJacobian_det, eqPoint2_fst]
    linarith [lin_root_neg (p1 := p1) (s := Real.sqrt (eqDiscriminant p0 p1 p2)) hp2.ne]
  refine ⟨h1, h2, hlt, hdet1, by linarith, hdet2, by linarith,
    fun U hU ↦ lyapunovStable_eqPoint2 hp2 hdisc hU⟩

private lemma root_signs_of_pos_p0 {p0 p1 p2 q : ℝ} (hp0 : 0 < p0) (hp2 : p2 < 0)
    (hq : 0 ≤ q) (hq2 : q ^ 2 = p1 ^ 2) :
    0 < eqDiscriminant p0 p1 p2 ∧
      (eqPoint1 p0 p1 p2).1 < 0 ∧
      0 < (eqPoint2 p0 p1 p2).1 := by
  have hdisc : 0 < eqDiscriminant p0 p1 p2 := by
    rw [eqDiscriminant_def]
    nlinarith
  have hlt : q < Real.sqrt (eqDiscriminant p0 p1 p2) := by
    rw [← Real.sqrt_sq hq]
    refine Real.sqrt_lt_sqrt (sq_nonneg q) ?_
    rw [eqDiscriminant_def, hq2]
    nlinarith
  have hle1 : p1 ≤ q := by nlinarith
  have hle2 : -p1 ≤ q := by nlinarith
  have h2p2 : 2 * p2 < 0 := by linarith
  refine ⟨hdisc, ?_, ?_⟩
  · rw [eqPoint1_fst]
    exact div_neg_of_pos_of_neg (by linarith) h2p2
  · rw [eqPoint2_fst]
    exact div_pos_of_neg_of_neg (by linarith) h2p2

private lemma sqrt_disc_lt_of_neg_p0 {p0 p1 p2 q : ℝ} (hp0 : p0 < 0) (hp2 : p2 < 0)
    (hdisc : 0 < eqDiscriminant p0 p1 p2) (hq : 0 ≤ q) (hq2 : q ^ 2 = p1 ^ 2) :
    Real.sqrt (eqDiscriminant p0 p1 p2) < q := by
  have hlt_sq : eqDiscriminant p0 p1 p2 < q ^ 2 := by
    rw [eqDiscriminant_def, hq2]
    nlinarith
  rw [← Real.sqrt_sq hq]
  exact Real.sqrt_lt_sqrt hdisc.le hlt_sq

/-- Sign-quadrant 1 (`0 < p0`, `0 < p1`, `p2 < 0`): the discriminant is automatically positive,
`eqPoint1` lies strictly in the left half-plane, and `eqPoint2` lies strictly in the right
half-plane. -/
theorem quadrant1_root_signs {p0 p1 p2 : ℝ} (hp0 : 0 < p0) (hp1 : 0 < p1) (hp2 : p2 < 0) :
    0 < eqDiscriminant p0 p1 p2 ∧
      (eqPoint1 p0 p1 p2).1 < 0 ∧
      0 < (eqPoint2 p0 p1 p2).1 :=
  root_signs_of_pos_p0 hp0 hp2 hp1.le rfl

/-- Sign-quadrant 2 (`p0 < 0`, `p1 < 0`, `p2 < 0`, `0 < eqDiscriminant p0 p1 p2`): both
equilibria `eqPoint1` and `eqPoint2` lie strictly in the left half-plane. -/
theorem quadrant2_root_signs {p0 p1 p2 : ℝ} (hp0 : p0 < 0) (hp1 : p1 < 0) (hp2 : p2 < 0)
    (hdisc : 0 < eqDiscriminant p0 p1 p2) :
    (eqPoint1 p0 p1 p2).1 < (eqPoint2 p0 p1 p2).1 ∧
      (eqPoint2 p0 p1 p2).1 < 0 := by
  have hlt := sqrt_disc_lt_of_neg_p0 hp0 hp2 hdisc (by linarith : 0 ≤ -p1) (by ring)
  have h2p2 : 2 * p2 < 0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [eqPoint1_fst, eqPoint2_fst]
    exact div_lt_div_of_neg_right' (by linarith [Real.sqrt_pos.mpr hdisc]) h2p2
  · rw [eqPoint2_fst]
    exact div_neg_of_pos_of_neg (by linarith) h2p2

/-- Sign-quadrant 3 (`0 < p0`, `p1 < 0`, `p2 < 0`): the discriminant is automatically positive,
`eqPoint1` lies strictly in the left half-plane, and `eqPoint2` lies strictly in the right
half-plane. -/
theorem quadrant3_root_signs {p0 p1 p2 : ℝ} (hp0 : 0 < p0) (hp1 : p1 < 0) (hp2 : p2 < 0) :
    0 < eqDiscriminant p0 p1 p2 ∧
      (eqPoint1 p0 p1 p2).1 < 0 ∧
      0 < (eqPoint2 p0 p1 p2).1 :=
  root_signs_of_pos_p0 hp0 hp2 (by linarith : 0 ≤ -p1) (by ring)

/-- Sign-quadrant 4 (`p0 < 0`, `0 < p1`, `p2 < 0`, `0 < eqDiscriminant p0 p1 p2`): both
equilibria `eqPoint1` and `eqPoint2` lie strictly in the right half-plane. -/
theorem quadrant4_root_signs {p0 p1 p2 : ℝ} (hp0 : p0 < 0) (hp1 : 0 < p1) (hp2 : p2 < 0)
    (hdisc : 0 < eqDiscriminant p0 p1 p2) :
    0 < (eqPoint1 p0 p1 p2).1 ∧
      (eqPoint1 p0 p1 p2).1 < (eqPoint2 p0 p1 p2).1 := by
  have hlt := sqrt_disc_lt_of_neg_p0 hp0 hp2 hdisc hp1.le rfl
  have h2p2 : 2 * p2 < 0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [eqPoint1_fst]
    exact div_pos_of_neg_of_neg (by linarith) h2p2
  · rw [eqPoint1_fst, eqPoint2_fst]
    exact div_lt_div_of_neg_right' (by linarith [Real.sqrt_pos.mpr hdisc]) h2p2

/-- Saddle-node coalescence when `eqDiscriminant p0 p1 p2 = 0`: `eqPoint1` and `eqPoint2`
coalesce to `(-p1 / (2 * p2), 0)` with zero Jacobian determinant. -/
theorem eqPoint1_eq_eqPoint2_of_disc_eq_zero {p0 p1 p2 : ℝ} (hp2 : p2 ≠ 0)
    (hdisc : eqDiscriminant p0 p1 p2 = 0) :
    eqPoint1 p0 p1 p2 = eqPoint2 p0 p1 p2 ∧
      planarWaveField p0 p1 p2 (eqPoint1 p0 p1 p2) = 0 ∧
      Matrix.det (planarWaveJacobian p1 p2 (eqPoint1 p0 p1 p2).1) = 0 := by
  have heq : eqPoint1 p0 p1 p2 = eqPoint2 p0 p1 p2 := by
    simp [eqPoint1_def, eqPoint2_def, hdisc]
  have hzero := planarWaveField_eqPoint1 hp2 hdisc.ge
  have hdet : Matrix.det (planarWaveJacobian p1 p2 (eqPoint1 p0 p1 p2).1) = 0 := by
    rw [planarWaveJacobian_det, eqPoint1_fst, hdisc, Real.sqrt_zero]
    field_simp
    ring
  exact ⟨heq, hzero, hdet⟩

/-- Absence of real equilibrium points when `p2 ≠ 0` and `eqDiscriminant p0 p1 p2 < 0`. -/
theorem not_exists_equilibrium_of_disc_neg {p0 p1 p2 : ℝ} (hp2 : p2 ≠ 0)
    (hdisc : eqDiscriminant p0 p1 p2 < 0) :
    ¬ ∃ z : ℝ × ℝ, planarWaveField p0 p1 p2 z = 0 := by
  rintro ⟨z, hz⟩
  rw [planarWaveField_eq_zero_iff, quad_eval_eq hp2] at hz
  have hnum : (2 * p2 * z.1 + p1) ^ 2 - eqDiscriminant p0 p1 p2 = 0 :=
    (div_eq_zero_iff.mp hz.2).resolve_right (mul_ne_zero (by norm_num) hp2)
  linarith [sq_nonneg (2 * p2 * z.1 + p1)]

/-- Discriminant identity `eqDiscriminant (trialParamP0 α ω σ) (trialParamP1 α ω σ) trialParamP2 =
10 * trialRateR α ω σ ^ 2` along the exact cubic solution branch. -/
theorem eqDiscriminant_eq36 (α ω σ : ℝ) :
    eqDiscriminant (trialParamP0 α ω σ) (trialParamP1 α ω σ) trialParamP2 =
      10 * trialRateR α ω σ ^ 2 := by
  rw [eqDiscriminant_def, trialParamP0_def, trialParamP1_def, trialParamP2_def]
  ring

end Papers.arxiv_2608_04846
