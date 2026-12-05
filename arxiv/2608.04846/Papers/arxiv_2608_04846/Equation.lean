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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Seventh-Order Caudrey-Dodd-Gibbon-KP Equation and Traveling-Wave Reduction

This module defines the `(2 + 1)`-dimensional seventh-order Caudrey-Dodd-Gibbon-KP (sCDG-KP)
partial differential equation on `TauCeti.CoordinateSpace 3` (with coordinates `(x, y, t)`
indexed by `0, 1, 2`), its traveling-wave coordinate reduction to an eighth-order ordinary
differential equation and its twice-integrated sixth-order ordinary differential equation, and
the homogeneous-balance degree equation `N + 6 = 4 * N`.

## Main declarations

* `sCDGFlux`, `sCDGKPPDE`, `IsSCDGKPSolutionOn`, `IsSCDGKPSolution`: the seventh-order
  Caudrey-Dodd-Gibbon flux, the `(2 + 1)`-dimensional sCDG-KP differential operator, and
  solution predicates on subsets and on the whole coordinate space.
* `travelingWavePhase`, `travelingWaveMap`: the traveling-wave coordinate
  `\xi = x + \omega y - \sigma t` and wave profile composition.
* `sCDGKPOde8`, `sCDGKPOde6`, `IsSCDGKPOde8SolOn`, `IsSCDGKPOde8Sol`,
  `IsSCDGKPOde6SolOn`, `IsSCDGKPOde6Sol`: the reduced eighth-order ODE, the twice-integrated
  sixth-order ODE, and their solution predicates.
* `printedOde27`, `printedOdeSec3`: the two misprinted sixth-order ODE expressions appearing in
  the source preprint.
* `coordinateDeriv_travelingWaveMap`, `sCDGKPPDE_travelingWaveMap_eq`: chain-rule formulas for
  iterated coordinate derivatives and the sCDG-KP operator on traveling-wave profiles.
* `sCDGKPOde8_eq_iteratedDeriv_two_sCDGKPOde6`, `isSCDGKPOde8SolOn_of_isSCDGKPOde6SolOn`,
  `isSCDGKPSolutionOn_travelingWaveMap_of_isSCDGKPOde6SolOn`,
  `isSCDGKPSolution_travelingWaveMap_of_isSCDGKPOde6Sol`, `homogeneousBalance_eq_two`:
  equivalence of the eighth-order ODE with the second derivative of the sixth-order ODE,
  lifting of sixth-order ODE solutions to traveling-wave PDE solutions, and homogeneous balance.

## Source correspondence

* Formalized from `arXiv:2608.04846v1` (`paper3.3.tex`), covering the `(2 + 1)`-dimensional
  sCDG-KP equation, the traveling-wave ansatz, the eighth-order
  reduced ODE, the twice-integrated sixth-order ODE, and
  homogeneous balance `N = 2`.

## Formalization Notes

* In `arXiv:2608.04846v1`, the twice-integrated ODE misprints `105 u^4` as
  `105 u^{(4)}` and `(\alpha \omega^2 - \sigma) u` as `(\alpha \omega^2 - \sigma) u'`, and the
  unnumbered display in the dynamical-analysis section misprints `105 u^4` as `105 u^{(4)}` and
  drops the factor `35` in `35 (u'')^2`. Both misprinted expressions are recorded as
  `printedOde27` and `printedOdeSec3`, while `sCDGKPOde6` records the exact twice-integrated ODE.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_04846

/-! ### Partial Differential Equation and Solution Predicates -/

/-- Seventh-order Caudrey-Dodd-Gibbon flux on `TauCeti.CoordinateSpace 3` (`x, y, t` at `0, 1, 2`)
for `u` at `p`. -/
def sCDGFlux (u : TauCeti.CoordinateSpace 3 → ℝ) (p : TauCeti.CoordinateSpace 3) : ℝ :=
  TauCeti.coordinateDeriv [2] u p + 420 * u p ^ 3 * TauCeti.coordinateDeriv [0] u p +
    210 * u p ^ 2 * TauCeti.coordinateDeriv [0, 0, 0] u p +
    420 * u p * TauCeti.coordinateDeriv [0] u p * TauCeti.coordinateDeriv [0, 0] u p +
    28 * u p * TauCeti.coordinateDeriv [0, 0, 0, 0, 0] u p +
    28 * TauCeti.coordinateDeriv [0] u p * TauCeti.coordinateDeriv [0, 0, 0, 0] u p +
    70 * TauCeti.coordinateDeriv [0, 0] u p * TauCeti.coordinateDeriv [0, 0, 0] u p +
    TauCeti.coordinateDeriv [0, 0, 0, 0, 0, 0, 0] u p

/-- Definitional unfolding of `sCDGFlux` for `u : TauCeti.CoordinateSpace 3 → ℝ` at `p`. -/
theorem sCDGFlux_def (u : TauCeti.CoordinateSpace 3 → ℝ) (p : TauCeti.CoordinateSpace 3) :
    sCDGFlux u p = TauCeti.coordinateDeriv [2] u p +
      420 * u p ^ 3 * TauCeti.coordinateDeriv [0] u p +
      210 * u p ^ 2 * TauCeti.coordinateDeriv [0, 0, 0] u p +
      420 * u p * TauCeti.coordinateDeriv [0] u p * TauCeti.coordinateDeriv [0, 0] u p +
      28 * u p * TauCeti.coordinateDeriv [0, 0, 0, 0, 0] u p +
      28 * TauCeti.coordinateDeriv [0] u p * TauCeti.coordinateDeriv [0, 0, 0, 0] u p +
      70 * TauCeti.coordinateDeriv [0, 0] u p * TauCeti.coordinateDeriv [0, 0, 0] u p +
      TauCeti.coordinateDeriv [0, 0, 0, 0, 0, 0, 0] u p := rfl

private lemma coordinateDeriv_const_apply (c : ℝ) {β : List (Fin 3)} (hβ : β ≠ [])
    (p : TauCeti.CoordinateSpace 3) :
    TauCeti.coordinateDeriv β (fun _ : TauCeti.CoordinateSpace 3 ↦ c) p = 0 :=
  congrFun (TauCeti.coordinateDeriv_const c hβ) p

/-- Evaluation of `sCDGFlux` on a constant function `fun _ ↦ c` at `p`. -/
@[simp]
theorem sCDGFlux_const (c : ℝ) (p : TauCeti.CoordinateSpace 3) : sCDGFlux (fun _ ↦ c) p = 0 := by
  simp [sCDGFlux, coordinateDeriv_const_apply]

/-- Differential operator of the `(2 + 1)`-dimensional sCDG-KP equation with parameter `α` for
`u : TauCeti.CoordinateSpace 3 → ℝ` at `p`. -/
def sCDGKPPDE (α : ℝ) (u : TauCeti.CoordinateSpace 3 → ℝ) (p : TauCeti.CoordinateSpace 3) : ℝ :=
  TauCeti.coordinateDeriv [0] (sCDGFlux u) p + α * TauCeti.coordinateDeriv [1, 1] u p

/-- Definitional unfolding of `sCDGKPPDE` for parameter `α`, function `u`, and point `p`. -/
theorem sCDGKPPDE_def (α : ℝ) (u : TauCeti.CoordinateSpace 3 → ℝ)
    (p : TauCeti.CoordinateSpace 3) :
    sCDGKPPDE α u p =
      TauCeti.coordinateDeriv [0] (sCDGFlux u) p + α * TauCeti.coordinateDeriv [1, 1] u p := rfl

/-- Evaluation of `sCDGKPPDE` with parameter `α` on a constant function `fun _ ↦ c` at `p`. -/
@[simp]
theorem sCDGKPPDE_const (α c : ℝ) (p : TauCeti.CoordinateSpace 3) :
    sCDGKPPDE α (fun _ ↦ c) p = 0 := by
  have hflux : sCDGFlux (fun _ ↦ c) = fun _ ↦ (0 : ℝ) := funext (sCDGFlux_const c)
  rw [sCDGKPPDE, hflux, coordinateDeriv_const_apply 0 (by simp),
    coordinateDeriv_const_apply c (by simp)]
  ring

/-- Predicate that `u` is `C^8` and solves the sCDG-KP equation with parameter `α` on `S`. -/
def IsSCDGKPSolutionOn (α : ℝ) (S : Set (TauCeti.CoordinateSpace 3))
    (u : TauCeti.CoordinateSpace 3 → ℝ) : Prop :=
  (∀ p ∈ S, ContDiffAt ℝ 8 u p) ∧ ∀ p ∈ S, sCDGKPPDE α u p = 0

/-- Definitional unfolding of `IsSCDGKPSolutionOn` for parameter `α`, set `S`, and `u`. -/
theorem isSCDGKPSolutionOn_def (α : ℝ) (S : Set (TauCeti.CoordinateSpace 3))
    (u : TauCeti.CoordinateSpace 3 → ℝ) :
    IsSCDGKPSolutionOn α S u =
      ((∀ p ∈ S, ContDiffAt ℝ 8 u p) ∧ ∀ p ∈ S, sCDGKPPDE α u p = 0) := rfl

/-- Characterization of `IsSCDGKPSolutionOn` for parameter `α`, set `S`, and function `u`. -/
@[simp, grind =]
theorem isSCDGKPSolutionOn_iff (α : ℝ) (S : Set (TauCeti.CoordinateSpace 3))
    (u : TauCeti.CoordinateSpace 3 → ℝ) :
    IsSCDGKPSolutionOn α S u ↔
      (∀ p ∈ S, ContDiffAt ℝ 8 u p) ∧ ∀ p ∈ S, sCDGKPPDE α u p = 0 := Iff.rfl

/-- Monotonicity of `IsSCDGKPSolutionOn` under subset inclusion `S ⊆ T` for `α` and `u`. -/
theorem isSCDGKPSolutionOn_mono {α : ℝ} {S T : Set (TauCeti.CoordinateSpace 3)}
    {u : TauCeti.CoordinateSpace 3 → ℝ} (hST : S ⊆ T) (hu : IsSCDGKPSolutionOn α T u) :
    IsSCDGKPSolutionOn α S u :=
  ⟨fun p hp ↦ hu.1 p (hST hp), fun p hp ↦ hu.2 p (hST hp)⟩

/-- Every constant function `fun _ ↦ c` satisfies `IsSCDGKPSolutionOn` on `S` for `α`. -/
theorem isSCDGKPSolutionOn_const (α : ℝ) (S : Set (TauCeti.CoordinateSpace 3)) (c : ℝ) :
    IsSCDGKPSolutionOn α S (fun _ ↦ c) :=
  ⟨fun _ _ ↦ contDiffAt_const, fun p _ ↦ sCDGKPPDE_const α c p⟩

/-- Global solution predicate for the sCDG-KP equation with parameter `α` and function `u`. -/
def IsSCDGKPSolution (α : ℝ) (u : TauCeti.CoordinateSpace 3 → ℝ) : Prop :=
  IsSCDGKPSolutionOn α Set.univ u

/-- Definitional unfolding of `IsSCDGKPSolution` for parameter `α` and function `u`. -/
theorem isSCDGKPSolution_def (α : ℝ) (u : TauCeti.CoordinateSpace 3 → ℝ) :
    IsSCDGKPSolution α u = IsSCDGKPSolutionOn α Set.univ u := rfl

/-- Characterization of global sCDG-KP solutions for parameter `α` and function `u`. -/
@[simp, grind =]
theorem isSCDGKPSolution_iff (α : ℝ) (u : TauCeti.CoordinateSpace 3 → ℝ) :
    IsSCDGKPSolution α u ↔ (∀ p, ContDiffAt ℝ 8 u p) ∧ ∀ p, sCDGKPPDE α u p = 0 := by
  simp [IsSCDGKPSolution, IsSCDGKPSolutionOn]

/-- Every constant function `fun _ ↦ c` is a global sCDG-KP solution for any parameter `α`. -/
theorem isSCDGKPSolution_const (α c : ℝ) : IsSCDGKPSolution α (fun _ ↦ c) :=
  isSCDGKPSolutionOn_const α Set.univ c

/-! ### Traveling-Wave Transformation and Reduced ODEs -/

/-- Traveling-wave phase variable `p 0 + ω * p 1 - σ * p 2` for `ω`, `σ` at `p`. -/
def travelingWavePhase (ω σ : ℝ) (p : TauCeti.CoordinateSpace 3) : ℝ :=
  p 0 + ω * p 1 - σ * p 2

/-- Definitional unfolding of `travelingWavePhase` for parameters `ω`, `σ` and point `p`. -/
theorem travelingWavePhase_def (ω σ : ℝ) (p : TauCeti.CoordinateSpace 3) :
    travelingWavePhase ω σ p = p 0 + ω * p 1 - σ * p 2 := rfl

/-- Evaluation of `travelingWavePhase` for parameters `ω`, `σ` at point `p`. -/
@[simp, grind =]
theorem travelingWavePhase_apply (ω σ : ℝ) (p : TauCeti.CoordinateSpace 3) :
    travelingWavePhase ω σ p = p 0 + ω * p 1 - σ * p 2 := rfl

/-- Traveling-wave lift of a one-dimensional profile `U : ℝ → ℝ` with `ω`, `σ` at `p`. -/
def travelingWaveMap (ω σ : ℝ) (U : ℝ → ℝ) (p : TauCeti.CoordinateSpace 3) : ℝ :=
  U (travelingWavePhase ω σ p)

/-- Definitional unfolding of `travelingWaveMap` for `ω`, `σ`, `U`, and `p`. -/
theorem travelingWaveMap_def (ω σ : ℝ) (U : ℝ → ℝ) (p : TauCeti.CoordinateSpace 3) :
    travelingWaveMap ω σ U p = U (travelingWavePhase ω σ p) := rfl

/-- Evaluation of `travelingWaveMap` for `ω`, `σ`, `U` at point `p`. -/
@[simp, grind =]
theorem travelingWaveMap_apply (ω σ : ℝ) (U : ℝ → ℝ) (p : TauCeti.CoordinateSpace 3) :
    travelingWaveMap ω σ U p = U (travelingWavePhase ω σ p) := rfl

/-- Evaluation of `travelingWaveMap` on a constant profile `fun _ ↦ c` for `ω` and `σ`. -/
@[simp]
theorem travelingWaveMap_const (ω σ c : ℝ) : travelingWaveMap ω σ (fun _ ↦ c) = fun _ ↦ c := rfl

/-- Eighth-order reduced ODE operator for `U : ℝ → ℝ` with parameters `α`, `ω`, `σ` at `ξ`. -/
def sCDGKPOde8 (α ω σ : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  1260 * U ξ ^ 2 * deriv U ξ ^ 2 + 420 * U ξ ^ 3 * iteratedDeriv 2 U ξ +
    420 * deriv U ξ ^ 2 * iteratedDeriv 2 U ξ + 420 * U ξ * iteratedDeriv 2 U ξ ^ 2 +
    840 * U ξ * deriv U ξ * iteratedDeriv 3 U ξ + 70 * iteratedDeriv 3 U ξ ^ 2 +
    210 * U ξ ^ 2 * iteratedDeriv 4 U ξ + 98 * iteratedDeriv 2 U ξ * iteratedDeriv 4 U ξ +
    56 * deriv U ξ * iteratedDeriv 5 U ξ + 28 * U ξ * iteratedDeriv 6 U ξ +
    iteratedDeriv 8 U ξ + (α * ω ^ 2 - σ) * iteratedDeriv 2 U ξ

/-- Definitional unfolding of `sCDGKPOde8` for `α`, `ω`, `σ`, `U`, and `ξ`. -/
theorem sCDGKPOde8_def (α ω σ : ℝ) (U : ℝ → ℝ) (ξ : ℝ) :
    sCDGKPOde8 α ω σ U ξ = 1260 * U ξ ^ 2 * deriv U ξ ^ 2 +
      420 * U ξ ^ 3 * iteratedDeriv 2 U ξ + 420 * deriv U ξ ^ 2 * iteratedDeriv 2 U ξ +
      420 * U ξ * iteratedDeriv 2 U ξ ^ 2 + 840 * U ξ * deriv U ξ * iteratedDeriv 3 U ξ +
      70 * iteratedDeriv 3 U ξ ^ 2 + 210 * U ξ ^ 2 * iteratedDeriv 4 U ξ +
      98 * iteratedDeriv 2 U ξ * iteratedDeriv 4 U ξ + 56 * deriv U ξ * iteratedDeriv 5 U ξ +
      28 * U ξ * iteratedDeriv 6 U ξ + iteratedDeriv 8 U ξ +
      (α * ω ^ 2 - σ) * iteratedDeriv 2 U ξ := rfl

/-- Evaluation of `sCDGKPOde8` on a constant function `fun _ ↦ c` for `α`, `ω`, `σ` at `ξ`. -/
@[simp]
theorem sCDGKPOde8_const (α ω σ c ξ : ℝ) : sCDGKPOde8 α ω σ (fun _ ↦ c) ξ = 0 := by
  simp [sCDGKPOde8, iteratedDeriv_const]

/-- Twice-integrated sixth-order reduced ODE operator for `U : ℝ → ℝ` with `α`, `ω`, `σ` at `ξ`. -/
def sCDGKPOde6 (α ω σ : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 6 U ξ + 28 * U ξ * iteratedDeriv 4 U ξ + 35 * iteratedDeriv 2 U ξ ^ 2 +
    210 * U ξ ^ 2 * iteratedDeriv 2 U ξ + 105 * U ξ ^ 4 + (α * ω ^ 2 - σ) * U ξ

/-- Definitional unfolding of `sCDGKPOde6` for `α`, `ω`, `σ`, `U`, and `ξ`. -/
theorem sCDGKPOde6_def (α ω σ : ℝ) (U : ℝ → ℝ) (ξ : ℝ) :
    sCDGKPOde6 α ω σ U ξ = iteratedDeriv 6 U ξ + 28 * U ξ * iteratedDeriv 4 U ξ +
      35 * iteratedDeriv 2 U ξ ^ 2 + 210 * U ξ ^ 2 * iteratedDeriv 2 U ξ + 105 * U ξ ^ 4 +
      (α * ω ^ 2 - σ) * U ξ := rfl

/-- Evaluation of `sCDGKPOde6` on a constant function `fun _ ↦ c` for `α`, `ω`, `σ` at `ξ`. -/
@[simp]
theorem sCDGKPOde6_const (α ω σ c ξ : ℝ) :
    sCDGKPOde6 α ω σ (fun _ ↦ c) ξ = 105 * c ^ 4 + (α * ω ^ 2 - σ) * c := by
  simp [sCDGKPOde6, iteratedDeriv_const]

/-- Evaluation of `sCDGKPOde6` on the zero function for `α`, `ω`, `σ` at `ξ`. -/
theorem sCDGKPOde6_zero (α ω σ ξ : ℝ) : sCDGKPOde6 α ω σ (fun _ ↦ 0) ξ = 0 := by
  simp

/-- Predicate that `U : ℝ → ℝ` is `C^8` and solves `sCDGKPOde8` for `α`, `ω`, `σ` on `I`. -/
def IsSCDGKPOde8SolOn (α ω σ : ℝ) (I : Set ℝ) (U : ℝ → ℝ) : Prop :=
  (∀ ξ ∈ I, ContDiffAt ℝ 8 U ξ) ∧ ∀ ξ ∈ I, sCDGKPOde8 α ω σ U ξ = 0

/-- Definitional unfolding of `IsSCDGKPOde8SolOn` for `α`, `ω`, `σ`, `I`, and `U`. -/
theorem isSCDGKPOde8SolOn_def (α ω σ : ℝ) (I : Set ℝ) (U : ℝ → ℝ) :
    IsSCDGKPOde8SolOn α ω σ I U =
      ((∀ ξ ∈ I, ContDiffAt ℝ 8 U ξ) ∧ ∀ ξ ∈ I, sCDGKPOde8 α ω σ U ξ = 0) := rfl

/-- Characterization of `IsSCDGKPOde8SolOn` for `α`, `ω`, `σ`, `I`, and `U`. -/
@[simp, grind =]
theorem isSCDGKPOde8SolOn_iff (α ω σ : ℝ) (I : Set ℝ) (U : ℝ → ℝ) :
    IsSCDGKPOde8SolOn α ω σ I U ↔
      (∀ ξ ∈ I, ContDiffAt ℝ 8 U ξ) ∧ ∀ ξ ∈ I, sCDGKPOde8 α ω σ U ξ = 0 := Iff.rfl

/-- Monotonicity of `IsSCDGKPOde8SolOn` under `I ⊆ J` for `α`, `ω`, `σ`, and `U`. -/
theorem isSCDGKPOde8SolOn_mono {α ω σ : ℝ} {I J : Set ℝ} {U : ℝ → ℝ}
    (hIJ : I ⊆ J) (hU : IsSCDGKPOde8SolOn α ω σ J U) : IsSCDGKPOde8SolOn α ω σ I U :=
  ⟨fun ξ hξ ↦ hU.1 ξ (hIJ hξ), fun ξ hξ ↦ hU.2 ξ (hIJ hξ)⟩

/-- Every constant function `fun _ ↦ c` satisfies `IsSCDGKPOde8SolOn` on `I` for `α`, `ω`, `σ`. -/
theorem isSCDGKPOde8SolOn_const (α ω σ : ℝ) (I : Set ℝ) (c : ℝ) :
    IsSCDGKPOde8SolOn α ω σ I (fun _ ↦ c) :=
  ⟨fun _ _ ↦ contDiffAt_const, fun ξ _ ↦ sCDGKPOde8_const α ω σ c ξ⟩

/-- Global solution predicate for `sCDGKPOde8` with parameters `α`, `ω`, `σ` and profile `U`. -/
def IsSCDGKPOde8Sol (α ω σ : ℝ) (U : ℝ → ℝ) : Prop :=
  IsSCDGKPOde8SolOn α ω σ Set.univ U

/-- Definitional unfolding of `IsSCDGKPOde8Sol` for `α`, `ω`, `σ`, and `U`. -/
theorem isSCDGKPOde8Sol_def (α ω σ : ℝ) (U : ℝ → ℝ) :
    IsSCDGKPOde8Sol α ω σ U = IsSCDGKPOde8SolOn α ω σ Set.univ U := rfl

/-- Characterization of global solutions of `sCDGKPOde8` for `α`, `ω`, `σ`, and `U`. -/
@[simp, grind =]
theorem isSCDGKPOde8Sol_iff (α ω σ : ℝ) (U : ℝ → ℝ) :
    IsSCDGKPOde8Sol α ω σ U ↔ (∀ ξ, ContDiffAt ℝ 8 U ξ) ∧ ∀ ξ, sCDGKPOde8 α ω σ U ξ = 0 := by
  simp [IsSCDGKPOde8Sol, IsSCDGKPOde8SolOn]

/-- Every constant function `fun _ ↦ c` is a global solution of `sCDGKPOde8` for `α`, `ω`, `σ`. -/
theorem isSCDGKPOde8Sol_const (α ω σ c : ℝ) : IsSCDGKPOde8Sol α ω σ (fun _ ↦ c) :=
  isSCDGKPOde8SolOn_const α ω σ Set.univ c

/-- Predicate that `U : ℝ → ℝ` is `C^6` and solves `sCDGKPOde6` for `α`, `ω`, `σ` on `I`. -/
def IsSCDGKPOde6SolOn (α ω σ : ℝ) (I : Set ℝ) (U : ℝ → ℝ) : Prop :=
  (∀ ξ ∈ I, ContDiffAt ℝ 6 U ξ) ∧ ∀ ξ ∈ I, sCDGKPOde6 α ω σ U ξ = 0

/-- Definitional unfolding of `IsSCDGKPOde6SolOn` for `α`, `ω`, `σ`, `I`, and `U`. -/
theorem isSCDGKPOde6SolOn_def (α ω σ : ℝ) (I : Set ℝ) (U : ℝ → ℝ) :
    IsSCDGKPOde6SolOn α ω σ I U =
      ((∀ ξ ∈ I, ContDiffAt ℝ 6 U ξ) ∧ ∀ ξ ∈ I, sCDGKPOde6 α ω σ U ξ = 0) := rfl

/-- Characterization of `IsSCDGKPOde6SolOn` for `α`, `ω`, `σ`, `I`, and `U`. -/
@[simp, grind =]
theorem isSCDGKPOde6SolOn_iff (α ω σ : ℝ) (I : Set ℝ) (U : ℝ → ℝ) :
    IsSCDGKPOde6SolOn α ω σ I U ↔
      (∀ ξ ∈ I, ContDiffAt ℝ 6 U ξ) ∧ ∀ ξ ∈ I, sCDGKPOde6 α ω σ U ξ = 0 := Iff.rfl

/-- Monotonicity of `IsSCDGKPOde6SolOn` under `I ⊆ J` for `α`, `ω`, `σ`, and `U`. -/
theorem isSCDGKPOde6SolOn_mono {α ω σ : ℝ} {I J : Set ℝ} {U : ℝ → ℝ}
    (hIJ : I ⊆ J) (hU : IsSCDGKPOde6SolOn α ω σ J U) : IsSCDGKPOde6SolOn α ω σ I U :=
  ⟨fun ξ hξ ↦ hU.1 ξ (hIJ hξ), fun ξ hξ ↦ hU.2 ξ (hIJ hξ)⟩

/-- A constant function `fun _ ↦ c` satisfies `IsSCDGKPOde6SolOn` on `I` when `c` solves
`105 * c ^ 4 + (α * ω ^ 2 - σ) * c = 0`. -/
theorem isSCDGKPOde6SolOn_const {α ω σ : ℝ} (I : Set ℝ) {c : ℝ}
    (hc : 105 * c ^ 4 + (α * ω ^ 2 - σ) * c = 0) : IsSCDGKPOde6SolOn α ω σ I (fun _ ↦ c) :=
  ⟨fun _ _ ↦ contDiffAt_const, fun ξ _ ↦ by simp [hc]⟩

/-- The zero function satisfies `IsSCDGKPOde6SolOn` on `I` for any `α`, `ω`, `σ`. -/
theorem isSCDGKPOde6SolOn_zero (α ω σ : ℝ) (I : Set ℝ) :
    IsSCDGKPOde6SolOn α ω σ I (fun _ ↦ 0) :=
  isSCDGKPOde6SolOn_const I (by norm_num)

/-- Global solution predicate for `sCDGKPOde6` with parameters `α`, `ω`, `σ` and profile `U`. -/
def IsSCDGKPOde6Sol (α ω σ : ℝ) (U : ℝ → ℝ) : Prop :=
  IsSCDGKPOde6SolOn α ω σ Set.univ U

/-- Definitional unfolding of `IsSCDGKPOde6Sol` for `α`, `ω`, `σ`, and `U`. -/
theorem isSCDGKPOde6Sol_def (α ω σ : ℝ) (U : ℝ → ℝ) :
    IsSCDGKPOde6Sol α ω σ U = IsSCDGKPOde6SolOn α ω σ Set.univ U := rfl

/-- Characterization of global solutions of `sCDGKPOde6` for `α`, `ω`, `σ`, and `U`. -/
@[simp, grind =]
theorem isSCDGKPOde6Sol_iff (α ω σ : ℝ) (U : ℝ → ℝ) :
    IsSCDGKPOde6Sol α ω σ U ↔ (∀ ξ, ContDiffAt ℝ 6 U ξ) ∧ ∀ ξ, sCDGKPOde6 α ω σ U ξ = 0 := by
  simp [IsSCDGKPOde6Sol, IsSCDGKPOde6SolOn]

/-- A constant function `fun _ ↦ c` is a global solution of `sCDGKPOde6` when
`105 * c ^ 4 + (α * ω ^ 2 - σ) * c = 0`. -/
theorem isSCDGKPOde6Sol_const {α ω σ c : ℝ} (hc : 105 * c ^ 4 + (α * ω ^ 2 - σ) * c = 0) :
    IsSCDGKPOde6Sol α ω σ (fun _ ↦ c) :=
  isSCDGKPOde6SolOn_const Set.univ hc

/-- Characterization of constant global solutions of `sCDGKPOde6` for `α`, `ω`, `σ`, and `c`. -/
theorem isSCDGKPOde6Sol_const_iff (α ω σ c : ℝ) :
    IsSCDGKPOde6Sol α ω σ (fun _ ↦ c) ↔ 105 * c ^ 4 + (α * ω ^ 2 - σ) * c = 0 := by
  simp [isSCDGKPOde6Sol_iff, contDiffAt_const]

/-- The zero function is a global solution of `sCDGKPOde6` for any `α`, `ω`, `σ`. -/
theorem isSCDGKPOde6Sol_zero (α ω σ : ℝ) : IsSCDGKPOde6Sol α ω σ (fun _ ↦ 0) :=
  isSCDGKPOde6SolOn_zero α ω σ Set.univ

/-- First misprinted sixth-order ODE from the source preprint (with `105 * iteratedDeriv 4 U ξ`
and `(α * ω ^ 2 - σ) * deriv U ξ`), for `α`, `ω`, `σ`, `U`, `ξ`. -/
def printedOde27 (α ω σ : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 6 U ξ + 105 * iteratedDeriv 4 U ξ + 210 * U ξ ^ 2 * iteratedDeriv 2 U ξ +
    28 * U ξ * iteratedDeriv 4 U ξ + 35 * iteratedDeriv 2 U ξ ^ 2 +
    (α * ω ^ 2 - σ) * deriv U ξ

/-- Definitional unfolding of `printedOde27` for `α`, `ω`, `σ`, `U`, and `ξ`. -/
theorem printedOde27_def (α ω σ : ℝ) (U : ℝ → ℝ) (ξ : ℝ) :
    printedOde27 α ω σ U ξ = iteratedDeriv 6 U ξ + 105 * iteratedDeriv 4 U ξ +
      210 * U ξ ^ 2 * iteratedDeriv 2 U ξ + 28 * U ξ * iteratedDeriv 4 U ξ +
      35 * iteratedDeriv 2 U ξ ^ 2 + (α * ω ^ 2 - σ) * deriv U ξ := rfl

/-- Second misprinted sixth-order ODE from the source preprint (with `105 * iteratedDeriv 4 U ξ`
and omitting `35` on `iteratedDeriv 2 U ξ ^ 2`), for `α`, `ω`, `σ`, `U`, `ξ`. -/
def printedOdeSec3 (α ω σ : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 6 U ξ + 105 * iteratedDeriv 4 U ξ + 210 * U ξ ^ 2 * iteratedDeriv 2 U ξ +
    28 * U ξ * iteratedDeriv 4 U ξ + iteratedDeriv 2 U ξ ^ 2 + (α * ω ^ 2 - σ) * U ξ

/-- Definitional unfolding of `printedOdeSec3` for `α`, `ω`, `σ`, `U`, and `ξ`. -/
theorem printedOdeSec3_def (α ω σ : ℝ) (U : ℝ → ℝ) (ξ : ℝ) :
    printedOdeSec3 α ω σ U ξ = iteratedDeriv 6 U ξ + 105 * iteratedDeriv 4 U ξ +
      210 * U ξ ^ 2 * iteratedDeriv 2 U ξ + 28 * U ξ * iteratedDeriv 4 U ξ +
      iteratedDeriv 2 U ξ ^ 2 + (α * ω ^ 2 - σ) * U ξ := rfl

/-! ### Traveling-Wave Chain Rule and PDE-to-ODE Reduction -/

private lemma contDiffAt_iteratedDeriv {U : ℝ → ℝ} {ξ : ℝ} {m k n : ℕ}
    (hU : ContDiffAt ℝ n U ξ) (hmk : m + k ≤ n) :
    ContDiffAt ℝ m (iteratedDeriv k U) ξ := by
  induction k generalizing m with
  | zero => simpa using hU.of_le (by exact_mod_cast hmk)
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (ih (m := m + 1) (by omega)).derivWithin (by exact_mod_cast le_rfl)

private lemma hasDerivAt_iteratedDeriv {U : ℝ → ℝ} {ξ : ℝ} {k n : ℕ}
    (hU : ContDiffAt ℝ n U ξ) (hkn : k < n) :
    HasDerivAt (iteratedDeriv k U) (iteratedDeriv (k + 1) U ξ) ξ := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv (m := 1) hU (by omega)).differentiableAt
    one_ne_zero).hasDerivAt

private lemma hasDerivAt_of_contDiffAt {U : ℝ → ℝ} {ξ : ℝ} {n : ℕ}
    (hU : ContDiffAt ℝ n U ξ) (hn : 0 < n) : HasDerivAt U (deriv U ξ) ξ := by
  simpa using hasDerivAt_iteratedDeriv hU hn

private def travelingWavePhaseCLM (ω σ : ℝ) : TauCeti.CoordinateSpace 3 →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 3) + ω • EuclideanSpace.proj (1 : Fin 3) -
    σ • EuclideanSpace.proj (2 : Fin 3)

private lemma travelingWavePhaseCLM_apply (ω σ : ℝ) (p : TauCeti.CoordinateSpace 3) :
    travelingWavePhaseCLM ω σ p = travelingWavePhase ω σ p := by
  simp [travelingWavePhaseCLM, travelingWavePhase, smul_eq_mul]

private lemma travelingWavePhaseCLM_single (ω σ : ℝ) (j : Fin 3) :
    travelingWavePhaseCLM ω σ (EuclideanSpace.single j (1 : ℝ)) =
      if j = 0 then (1 : ℝ) else if j = 1 then ω else -σ := by
  fin_cases j <;> simp [travelingWavePhaseCLM]

private lemma contDiff_travelingWavePhase (ω σ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (travelingWavePhase ω σ) := by
  simpa [funext (travelingWavePhaseCLM_apply ω σ)] using
    (travelingWavePhaseCLM ω σ).contDiff (n := n)

private lemma hasFDerivAt_travelingWavePhase (ω σ : ℝ) (p : TauCeti.CoordinateSpace 3) :
    HasFDerivAt (travelingWavePhase ω σ) (travelingWavePhaseCLM ω σ) p := by
  simpa [funext (travelingWavePhaseCLM_apply ω σ)] using
    (travelingWavePhaseCLM ω σ).hasFDerivAt (x := p)

/-- Iterated coordinate derivative of `travelingWaveMap ω σ U` along `α : List (Fin 3)` at `p`
when `U` is `C^α.length` at `travelingWavePhase ω σ p`. -/
theorem coordinateDeriv_travelingWaveMap (ω σ : ℝ) (U : ℝ → ℝ) (α : List (Fin 3))
    (p : TauCeti.CoordinateSpace 3)
    (hU : ContDiffAt ℝ α.length U (travelingWavePhase ω σ p)) :
    TauCeti.coordinateDeriv α (travelingWaveMap ω σ U) p =
      (α.map fun j ↦ if j = 0 then (1 : ℝ) else if j = 1 then ω else -σ).prod *
        iteratedDeriv α.length U (travelingWavePhase ω σ p) := by
  induction α generalizing p with
  | nil => simp
  | cons j js ih =>
    have hUjs : ContDiffAt ℝ js.length U (travelingWavePhase ω σ p) :=
      hU.of_le (by exact_mod_cast Nat.le_succ _)
    have hev : TauCeti.coordinateDeriv js (travelingWaveMap ω σ U) =ᶠ[nhds p]
        fun q ↦ (js.map fun i ↦ if i = 0 then (1 : ℝ) else if i = 1 then ω else -σ).prod *
          iteratedDeriv js.length U (travelingWavePhase ω σ q) := by
      have hcont : ContinuousAt (travelingWavePhase ω σ) p :=
        (contDiff_travelingWavePhase ω σ (n := 1)).continuous.continuousAt
      filter_upwards [hcont.eventually (hUjs.eventually (by simp))] with q hq
      exact ih q hq
    have hderiv : HasDerivAt
        (fun ξ ↦ (js.map fun i ↦ if i = 0 then (1 : ℝ) else if i = 1 then ω else -σ).prod *
          iteratedDeriv js.length U ξ)
        ((js.map fun i ↦ if i = 0 then (1 : ℝ) else if i = 1 then ω else -σ).prod *
          iteratedDeriv (js.length + 1) U (travelingWavePhase ω σ p))
        (travelingWavePhase ω σ p) :=
      (hasDerivAt_iteratedDeriv hU (Nat.lt_succ_self _)).const_mul _
    have hfderiv := (hderiv.comp_hasFDerivAt p (hasFDerivAt_travelingWavePhase ω σ p)).fderiv
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq]
    change fderiv ℝ ((fun ξ ↦ _ * iteratedDeriv js.length U ξ) ∘ travelingWavePhase ω σ) p
      (EuclideanSpace.single j 1) = _
    rw [hfderiv, smul_apply, smul_eq_mul, travelingWavePhaseCLM_single]
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    ring

private def sCDGKPOde7 (α ω σ : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 7 U ξ + 28 * U ξ * iteratedDeriv 5 U ξ +
    28 * deriv U ξ * iteratedDeriv 4 U ξ + 70 * iteratedDeriv 2 U ξ * iteratedDeriv 3 U ξ +
    210 * U ξ ^ 2 * iteratedDeriv 3 U ξ + 420 * U ξ * deriv U ξ * iteratedDeriv 2 U ξ +
    420 * U ξ ^ 3 * deriv U ξ + (α * ω ^ 2 - σ) * deriv U ξ

private lemma hasDerivAt_sCDGKPOde6 (α ω σ : ℝ) {U : ℝ → ℝ} {ξ : ℝ}
    (hU : ContDiffAt ℝ 7 U ξ) :
    HasDerivAt (sCDGKPOde6 α ω σ U) (sCDGKPOde7 α ω σ U ξ) ξ := by
  have d0 := hasDerivAt_of_contDiffAt (n := 7) hU (by omega)
  have d2 := hasDerivAt_iteratedDeriv (k := 2) (n := 7) hU (by omega)
  have d4 := hasDerivAt_iteratedDeriv (k := 4) (n := 7) hU (by omega)
  have d6 := hasDerivAt_iteratedDeriv (k := 6) (n := 7) hU (by omega)
  have h := d6.add ((d0.const_mul 28).mul d4) |>.add ((d2.pow 2).const_mul 35)
    |>.add (((d0.pow 2).const_mul 210).mul d2) |>.add ((d0.pow 4).const_mul 105)
    |>.add (d0.const_mul (α * ω ^ 2 - σ))
  refine h.congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.pow_apply, sCDGKPOde7]
  norm_num
  ring

private lemma hasDerivAt_sCDGKPOde7 (α ω σ : ℝ) {U : ℝ → ℝ} {ξ : ℝ}
    (hU : ContDiffAt ℝ 8 U ξ) :
    HasDerivAt (sCDGKPOde7 α ω σ U) (sCDGKPOde8 α ω σ U ξ) ξ := by
  have d0 := hasDerivAt_of_contDiffAt (n := 8) hU (by omega)
  have d1 : HasDerivAt (deriv U) (iteratedDeriv 2 U ξ) ξ := by
    simpa using hasDerivAt_iteratedDeriv (k := 1) (n := 8) hU (by omega)
  have d2 := hasDerivAt_iteratedDeriv (k := 2) (n := 8) hU (by omega)
  have d3 := hasDerivAt_iteratedDeriv (k := 3) (n := 8) hU (by omega)
  have d4 := hasDerivAt_iteratedDeriv (k := 4) (n := 8) hU (by omega)
  have d5 := hasDerivAt_iteratedDeriv (k := 5) (n := 8) hU (by omega)
  have d7 := hasDerivAt_iteratedDeriv (k := 7) (n := 8) hU (by omega)
  have h := d7.add ((d0.const_mul 28).mul d5) |>.add ((d1.const_mul 28).mul d4)
    |>.add ((d2.const_mul 70).mul d3) |>.add (((d0.pow 2).const_mul 210).mul d3)
    |>.add (((d0.const_mul 420).mul d1).mul d2) |>.add (((d0.pow 3).const_mul 420).mul d1)
    |>.add (d1.const_mul (α * ω ^ 2 - σ))
  refine h.congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.pow_apply, sCDGKPOde8]
  norm_num
  ring

private lemma sCDGFlux_travelingWaveMap_eq (ω σ : ℝ) {U : ℝ → ℝ}
    {q : TauCeti.CoordinateSpace 3} (hq : ContDiffAt ℝ 8 U (travelingWavePhase ω σ q)) :
    sCDGFlux (travelingWaveMap ω σ U) q =
      sCDGKPOde7 0 0 σ U (travelingWavePhase ω σ q) := by
  have hc (β : List (Fin 3)) (hβ : β.length ≤ 8) :=
    coordinateDeriv_travelingWaveMap ω σ U β q (hq.of_le (by exact_mod_cast hβ))
  rw [sCDGFlux, hc [2] (by simp), hc [0] (by simp), hc [0, 0] (by simp),
    hc [0, 0, 0] (by simp), hc [0, 0, 0, 0] (by simp), hc [0, 0, 0, 0, 0] (by simp),
    hc [0, 0, 0, 0, 0, 0, 0] (by simp)]
  simp only [travelingWaveMap_apply, sCDGKPOde7, List.length_cons, List.length_nil,
    Nat.zero_add, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, iteratedDeriv_one]
  ring

/-- Reduction of `sCDGKPPDE` with parameter `α` on `travelingWaveMap ω σ U` at `p` to
`sCDGKPOde8` when `U` is `C^8` at `travelingWavePhase ω σ p`. -/
theorem sCDGKPPDE_travelingWaveMap_eq (α ω σ : ℝ) (U : ℝ → ℝ)
    (p : TauCeti.CoordinateSpace 3) (hU : ContDiffAt ℝ 8 U (travelingWavePhase ω σ p)) :
    sCDGKPPDE α (travelingWaveMap ω σ U) p =
      sCDGKPOde8 α ω σ U (travelingWavePhase ω σ p) := by
  have hev : sCDGFlux (travelingWaveMap ω σ U) =ᶠ[nhds p]
      fun q ↦ sCDGKPOde7 0 0 σ U (travelingWavePhase ω σ q) := by
    have hcont : ContinuousAt (travelingWavePhase ω σ) p :=
      (contDiff_travelingWavePhase ω σ (n := 1)).continuous.continuousAt
    filter_upwards [hcont.eventually (hU.eventually (by simp))] with q hq
    exact sCDGFlux_travelingWaveMap_eq ω σ hq
  have hfderiv := ((hasDerivAt_sCDGKPOde7 0 0 σ hU).comp_hasFDerivAt p
    (hasFDerivAt_travelingWavePhase ω σ p)).fderiv
  have hx : TauCeti.coordinateDeriv [0] (sCDGFlux (travelingWaveMap ω σ U)) p =
      sCDGKPOde8 0 0 σ U (travelingWavePhase ω σ p) := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hev.fderiv_eq]
    change fderiv ℝ (sCDGKPOde7 0 0 σ U ∘ travelingWavePhase ω σ) p
      (EuclideanSpace.single 0 1) = _
    rw [hfderiv, smul_apply, smul_eq_mul, travelingWavePhaseCLM_single]
    simp
  have hyy := coordinateDeriv_travelingWaveMap ω σ U [1, 1] p (hU.of_le (by norm_num))
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Fin.isValue, Fin.reduceEq, ite_true, ite_false] at hyy
  rw [sCDGKPPDE, hx, hyy, sCDGKPOde8, sCDGKPOde8]
  ring

/-- Equivalence between `sCDGKPOde8` and the second derivative of `sCDGKPOde6` for `α`, `ω`, `σ`
when `U : ℝ → ℝ` is `C^8` at `ξ`. -/
theorem sCDGKPOde8_eq_iteratedDeriv_two_sCDGKPOde6 (α ω σ : ℝ) {U : ℝ → ℝ} {ξ : ℝ}
    (hU : ContDiffAt ℝ 8 U ξ) :
    sCDGKPOde8 α ω σ U ξ = iteratedDeriv 2 (sCDGKPOde6 α ω σ U) ξ := by
  have hU7 : ContDiffAt ℝ (7 : ℕ) U ξ := hU.of_le (by norm_num)
  have hev : deriv (sCDGKPOde6 α ω σ U) =ᶠ[nhds ξ] sCDGKPOde7 α ω σ U := by
    filter_upwards [hU7.eventually (by simp)] with η hη
    exact (hasDerivAt_sCDGKPOde6 α ω σ hη).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, (hasDerivAt_sCDGKPOde7 α ω σ hU).deriv]

/-- Lifting a `C^8` solution `U` of `sCDGKPOde6` on an open set `I` to a solution of
`sCDGKPOde8` on `I` for parameters `α`, `ω`, `σ`. -/
theorem isSCDGKPOde8SolOn_of_isSCDGKPOde6SolOn {α ω σ : ℝ} {I : Set ℝ} {U : ℝ → ℝ}
    (hI : IsOpen I) (hU : ∀ ξ ∈ I, ContDiffAt ℝ 8 U ξ) (hsol : IsSCDGKPOde6SolOn α ω σ I U) :
    IsSCDGKPOde8SolOn α ω σ I U := by
  refine ⟨hU, fun ξ hξ ↦ ?_⟩
  rw [sCDGKPOde8_eq_iteratedDeriv_two_sCDGKPOde6 α ω σ (hU ξ hξ)]
  have hzero : sCDGKPOde6 α ω σ U =ᶠ[nhds ξ] (0 : ℝ → ℝ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds hξ, fun η hη ↦ hsol.2 η hη⟩
  have hderiv : deriv (sCDGKPOde6 α ω σ U) =ᶠ[nhds ξ] (0 : ℝ → ℝ) := by
    filter_upwards [hzero.eventuallyEq_nhds] with η hη
    simpa using hη.deriv_eq
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv.deriv_eq]
  simp

/-- Lifting a global `C^8` solution `U` of `sCDGKPOde6` to a global solution of `sCDGKPOde8` for
parameters `α`, `ω`, `σ`. -/
theorem isSCDGKPOde8Sol_of_isSCDGKPOde6Sol {α ω σ : ℝ} {U : ℝ → ℝ}
    (hU : ContDiff ℝ 8 U) (hsol : IsSCDGKPOde6Sol α ω σ U) :
    IsSCDGKPOde8Sol α ω σ U :=
  isSCDGKPOde8SolOn_of_isSCDGKPOde6SolOn isOpen_univ (fun _ _ ↦ hU.contDiffAt) hsol

/-- Lifting a `C^8` solution `U` of `sCDGKPOde6` on an open set `I` to a traveling-wave solution
of the sCDG-KP equation on `{p | travelingWavePhase ω σ p ∈ I}` for `α`, `ω`, `σ`. -/
theorem isSCDGKPSolutionOn_travelingWaveMap_of_isSCDGKPOde6SolOn
    {α ω σ : ℝ} {I : Set ℝ} {U : ℝ → ℝ} (hI : IsOpen I)
    (hU : ∀ ξ ∈ I, ContDiffAt ℝ 8 U ξ) (hsol : IsSCDGKPOde6SolOn α ω σ I U) :
    IsSCDGKPSolutionOn α {p | travelingWavePhase ω σ p ∈ I} (travelingWaveMap ω σ U) := by
  have h8 := isSCDGKPOde8SolOn_of_isSCDGKPOde6SolOn hI hU hsol
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · exact (hU _ hp).comp p (contDiff_travelingWavePhase ω σ).contDiffAt
  · rw [sCDGKPPDE_travelingWaveMap_eq α ω σ U p (hU _ hp)]
    exact h8.2 _ hp

/-- Global traveling-wave reduction: a global `C^8` solution `U` of `sCDGKPOde6` for `α`, `ω`,
`σ` yields a global solution `travelingWaveMap ω σ U` of the sCDG-KP equation. -/
theorem isSCDGKPSolution_travelingWaveMap_of_isSCDGKPOde6Sol
    {α ω σ : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 8 U) (hsol : IsSCDGKPOde6Sol α ω σ U) :
    IsSCDGKPSolution α (travelingWaveMap ω σ U) := by
  have h := isSCDGKPSolutionOn_travelingWaveMap_of_isSCDGKPOde6SolOn
    isOpen_univ (fun ξ _ ↦ hU.contDiffAt) hsol
  simpa [IsSCDGKPSolution] using h

/-- Homogeneous balance degree identity `N + 6 = 4 * N ↔ N = 2` for `N : ℕ`. -/
theorem homogeneousBalance_eq_two (N : ℕ) : N + 6 = 4 * N ↔ N = 2 := by
  omega

end Papers.arxiv_2608_04846
