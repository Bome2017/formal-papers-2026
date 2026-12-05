module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abu Safyan Ali, Elisa Calzola, Giacomo
   Dimarco, Lorenzo Pareschi, Thomas Rey, "How opinions shape epidemics: a graphon-based kinetic
   approach", arXiv:2605.14139 (v1), https://arxiv.org/abs/2605.14139. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14139.BetaOpinionEquilibrium
public import Papers.arxiv_2605_14139.ContactDynamics
public import Papers.arxiv_2605_14139.MacroscopicClosure
public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Closed Macroscopic SEIR--Opinion Ordinary Differential System

This module formalizes the closed eight-equation macroscopic SEIR--opinion ordinary differential
system obtained from the Beta-type local opinion equilibrium moment closure in Abu Safyan Ali,
Elisa Calzola, Giacomo Dimarco, Lorenzo Pareschi, and Thomas Rey, *How opinions shape epidemics:
a graphon-based kinetic approach* (`arXiv:2605.14139v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14139.compartmentToFin`, `finToCompartment`, `compartmentEquivFin4`:
  explicit equivalence `Compartment ≃ Fin 4` indexing `S, E, I, R`.
* `Papers.arxiv_2605_14139.closedMacroMasses`, `closedMacroOpinions`, `stateOfMassOpinion`,
  `closedMacroOpinionExchange`, `closedMacroField`, `closedMacroFieldExact`: direct-parameter
  projections, packing map, compromise drift, and regularized/exact macroscopic vector fields.
* `Papers.arxiv_2605_14139.hasDerivAt_stateOfMassOpinion_closedMacroFieldExact`,
  `hasDerivAt_coords_of_closedMacroFieldExact`,
  `hasDerivAt_closedMacro_of_kinetic_betaClosure`: moment-closure bridge equivalence between the
  eight scalar compartmental mass and Beta-closed mean-opinion ODEs, the coupled kinetic SEIR
  phase-space evolution, and `closedMacroFieldExact`.
* `Papers.arxiv_2605_14139.closedMacroField_mass_sum_eq_zero`,
  `closedMacroFieldExact_mass_sum_eq_zero`, `closedMacroSol_mass_sum_eq_const`,
  `closedMacroField_mass_inward`, `closedMacroField_opinion_inward_upper`,
  `closedMacroField_opinion_inward_lower`: mass conservation and boundary inwardness.
* `Papers.arxiv_2605_14139.closedMacroBox`, `lipschitzOnWith_closedMacroField`,
  `lipschitzOnWith_closedMacroField_flooredBox`, `existsUnique_closedMacroSol_on_Icc`: compact
  invariant box, local Lipschitz continuity, and global well-posedness and invariance on `[0, T]`.
* `Papers.arxiv_2605_14139.section43InitState`, `section43MacroWitness`,
  `section43MacroWitness_setting1b`, `section43MacroWitness_setting2b`: benchmark witnesses.

## Source correspondence

* Compartmental mean-opinion moment equations and Beta second-moment closure bridge: Appendix
  (`arXiv:2605.14139v1`, lines 1861--1964).
* Closed eight-equation macroscopic SEIR--opinion system: Appendix (`arXiv:2605.14139v1`,
  lines 1967--2040).
* Benchmark parameters and Settings `1b` and `2b`: Section 4.3 (`arXiv:2605.14139v1`,
  lines 1416--1476).

## Formalization Notes

None.
-/

public section

open Filter Set Real
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2605_14139

/-! ### 1. Compartment Indexing Equivalence -/

/-- Canonical index in `Fin 4` of an SEIR compartment (`S ↦ 0`, `E ↦ 1`, `I ↦ 2`, `R ↦ 3`). -/
@[expose] def compartmentToFin : Compartment → Fin 4
  | .S => 0 | .E => 1 | .I => 2 | .R => 3

/-- Inverse map from `Fin 4` to SEIR compartments (`0 ↦ S`, `1 ↦ E`, `2 ↦ I`, `3 ↦ R`). -/
@[expose] def finToCompartment : Fin 4 → Compartment
  | 0 => .S | 1 => .E | 2 => .I | 3 => .R

/-- `finToCompartment` is a left inverse to `compartmentToFin`. -/
@[simp] theorem finToCompartment_compartmentToFin (J : Compartment) :
    finToCompartment (compartmentToFin J) = J := by cases J <;> rfl

/-- `compartmentToFin` is a left inverse to `finToCompartment`. -/
@[simp] theorem compartmentToFin_finToCompartment (j : Fin 4) :
    compartmentToFin (finToCompartment j) = j := by fin_cases j <;> rfl

/-- Canonical bijection between the four SEIR compartments and `Fin 4`. -/
def compartmentEquivFin4 : Compartment ≃ Fin 4 where
  toFun := compartmentToFin
  invFun := finToCompartment
  left_inv := finToCompartment_compartmentToFin
  right_inv := compartmentToFin_finToCompartment

/-- Forward application of `compartmentEquivFin4` agrees with `compartmentToFin`. -/
@[simp] theorem compartmentEquivFin4_apply (J : Compartment) :
    compartmentEquivFin4 J = compartmentToFin J := by rfl

/-- Inverse application of `compartmentEquivFin4` agrees with `finToCompartment`. -/
@[simp] theorem compartmentEquivFin4_symm_apply (j : Fin 4) :
    compartmentEquivFin4.symm j = finToCompartment j := by rfl

/-! ### 2. Direct-Parameter Closed Macroscopic Vector Fields -/

/-- Extracts the four-compartment mass vector `(\rho_S, \rho_E, \rho_I, \rho_R)` from a state in
`EuclideanSpace ℝ (Fin 8)`. -/
def closedMacroMasses (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ Compartment :=
  WithLp.toLp 2 (fun J ↦ x (Fin.castAdd 4 (compartmentToFin J)))
/-- Unfolded definition of `closedMacroMasses`. -/
theorem closedMacroMasses_def (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroMasses x = WithLp.toLp 2 (fun J ↦ x (Fin.castAdd 4 (compartmentToFin J))) := by rfl
/-- Coordinate evaluation of `closedMacroMasses` at compartment `J`. -/
@[simp, grind =] theorem closedMacroMasses_apply (x : EuclideanSpace ℝ (Fin 8)) (J : Compartment) :
    closedMacroMasses x J = x (Fin.castAdd 4 (compartmentToFin J)) := by rfl

/-- Extracts the four-compartment mean-opinion vector `(m_S, m_E, m_I, m_R)` from a state in
`EuclideanSpace ℝ (Fin 8)`. -/
def closedMacroOpinions (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ Compartment :=
  WithLp.toLp 2 (fun J ↦ x (Fin.natAdd 4 (compartmentToFin J)))
/-- Unfolded definition of `closedMacroOpinions`. -/
theorem closedMacroOpinions_def (x : EuclideanSpace ℝ (Fin 8)) : closedMacroOpinions x =
    WithLp.toLp 2 (fun J ↦ x (Fin.natAdd 4 (compartmentToFin J))) := by rfl
/-- Coordinate evaluation of `closedMacroOpinions` at compartment `J`. -/
@[simp, grind =] theorem closedMacroOpinions_apply (x : EuclideanSpace ℝ (Fin 8))
    (J : Compartment) : closedMacroOpinions x J = x (Fin.natAdd 4 (compartmentToFin J)) := by rfl

/-- Packs compartmental mass and mean-opinion profiles `ρ, m : Compartment → ℝ` into the
eight-component state `(\rho_S, \rho_E, \rho_I, \rho_R, m_S, m_E, m_I, m_R)`. -/
noncomputable def stateOfMassOpinion (ρ m : Compartment → ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![ρ .S, ρ .E, ρ .I, ρ .R, m .S, m .E, m .I, m .R]
/-- Unfolded definition of `stateOfMassOpinion`. -/
theorem stateOfMassOpinion_def (ρ m : Compartment → ℝ) : stateOfMassOpinion ρ m =
    WithLp.toLp 2 ![ρ .S, ρ .E, ρ .I, ρ .R, m .S, m .E, m .I, m .R] := by rfl
/-- Mass-coordinate projection of `stateOfMassOpinion ρ m` at compartment `J`. -/
@[simp, grind =] theorem stateOfMassOpinion_castAdd_compartmentToFin (ρ m : Compartment → ℝ)
    (J : Compartment) : stateOfMassOpinion ρ m (Fin.castAdd 4 (compartmentToFin J)) = ρ J := by
  cases J <;> rfl
/-- Opinion-coordinate projection of `stateOfMassOpinion ρ m` at compartment `J`. -/
@[simp, grind =] theorem stateOfMassOpinion_natAdd_compartmentToFin (ρ m : Compartment → ℝ)
    (J : Compartment) : stateOfMassOpinion ρ m (Fin.natAdd 4 (compartmentToFin J)) = m J := by
  cases J <;> rfl
/-- Extracting compartmental masses from `stateOfMassOpinion ρ m` recovers `WithLp.toLp 2 ρ`. -/
@[simp] theorem closedMacroMasses_stateOfMassOpinion (ρ m : Compartment → ℝ) :
    closedMacroMasses (stateOfMassOpinion ρ m) = WithLp.toLp 2 ρ := by ext J; cases J <;> rfl
/-- Extracting compartmental mean opinions from `stateOfMassOpinion ρ m` recovers
`WithLp.toLp 2 m`. -/
@[simp] theorem closedMacroOpinions_stateOfMassOpinion (ρ m : Compartment → ℝ) :
    closedMacroOpinions (stateOfMassOpinion ρ m) = WithLp.toLp 2 m := by ext J; cases J <;> rfl

/-- Macroscopic inter-compartmental opinion compromise drift
`(\overline{B} / \tau) \sum_{H \in \mathcal{C}} \alpha_{JH} \rho_H (m_H - m_J)`. -/
noncomputable def closedMacroOpinionExchange (Bbar τ : ℝ) (α : Compartment → Compartment → ℝ)
    (J : Compartment) (x : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  (Bbar / τ) * ∑ H : Compartment, α J H * x (Fin.castAdd 4 (compartmentToFin H)) *
    (x (Fin.natAdd 4 (compartmentToFin H)) - x (Fin.natAdd 4 (compartmentToFin J)))
/-- Unfolded formula for `closedMacroOpinionExchange`. -/
theorem closedMacroOpinionExchange_def (Bbar τ : ℝ) (α : Compartment → Compartment → ℝ)
    (J : Compartment) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroOpinionExchange Bbar τ α J x = (Bbar / τ) * ∑ H : Compartment,
      α J H * x (Fin.castAdd 4 (compartmentToFin H)) *
        (x (Fin.natAdd 4 (compartmentToFin H)) - x (Fin.natAdd 4 (compartmentToFin J))) := by rfl
/-- Evaluation of `closedMacroOpinionExchange` on a packed state `stateOfMassOpinion ρ m`. -/
@[simp] theorem closedMacroOpinionExchange_stateOfMassOpinion (Bbar τ : ℝ)
    (α : Compartment → Compartment → ℝ) (J : Compartment) (ρ m : Compartment → ℝ) :
    closedMacroOpinionExchange Bbar τ α J (stateOfMassOpinion ρ m) =
      (Bbar / τ) * ∑ H : Compartment, α J H * ρ H * (m H - m J) := by
  simp [closedMacroOpinionExchange_def]

section VectorFields

variable (Lambda σE γ Bbar τ lamS : ℝ) (α : Compartment → Compartment → ℝ)

/-- Regularized right-hand side of the closed eight-equation macroscopic SEIR--opinion ODE system
on `EuclideanSpace ℝ (Fin 8)` with denominator floors `max (x 1) ε₀`, `max (x 2) ε₀`, and
`max (x 3) ε₀`. -/
noncomputable def closedMacroField (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![
  -Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6),
  Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6) - σE * x 1, σE * x 1 - γ * x 2, γ * x 2,
  -Lambda * x 2 * (1 - x 6) * (x 4 ^ 2 - closedBetaSecondMoment lamS (x 4)) +
    closedMacroOpinionExchange Bbar τ α .S x,
  Lambda * (x 0 * x 2 / max (x 1) ε₀) * (1 - x 6) *
    (x 4 - closedBetaSecondMoment lamS (x 4) - x 5 * (1 - x 4)) +
    closedMacroOpinionExchange Bbar τ α .E x,
  σE * (x 1 / max (x 2) ε₀) * (x 5 - x 6) + closedMacroOpinionExchange Bbar τ α .I x,
  γ * (x 2 / max (x 3) ε₀) * (x 6 - x 7) + closedMacroOpinionExchange Bbar τ α .R x]

/-- Unfolded definition of `closedMacroField`. -/
theorem closedMacroField_def (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x = WithLp.toLp 2 ![
      -Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6),
      Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6) - σE * x 1, σE * x 1 - γ * x 2, γ * x 2,
      -Lambda * x 2 * (1 - x 6) * (x 4 ^ 2 - closedBetaSecondMoment lamS (x 4)) +
        closedMacroOpinionExchange Bbar τ α .S x,
      Lambda * (x 0 * x 2 / max (x 1) ε₀) * (1 - x 6) *
        (x 4 - closedBetaSecondMoment lamS (x 4) - x 5 * (1 - x 4)) +
        closedMacroOpinionExchange Bbar τ α .E x,
      σE * (x 1 / max (x 2) ε₀) * (x 5 - x 6) + closedMacroOpinionExchange Bbar τ α .I x,
      γ * (x 2 / max (x 3) ε₀) * (x 6 - x 7) + closedMacroOpinionExchange Bbar τ α .R x] := by rfl

/-- Coordinate `0` (`\rho_S'`) of `closedMacroField`. -/
@[simp, grind =] theorem closedMacroField_apply_0 (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 0 =
      -Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6) := by rfl
/-- Coordinate `1` (`\rho_E'`) of `closedMacroField`. -/
@[simp, grind =] theorem closedMacroField_apply_1 (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 1 =
      Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6) - σE * x 1 := by rfl
/-- Coordinate `2` (`\rho_I'`) of `closedMacroField`. -/
@[simp, grind =] theorem closedMacroField_apply_2 (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 2 = σE * x 1 - γ * x 2 := by rfl
/-- Coordinate `3` (`\rho_R'`) of `closedMacroField`. -/
@[simp, grind =] theorem closedMacroField_apply_3 (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 3 = γ * x 2 := by rfl
/-- Coordinate `4` (`m_S'`) of `closedMacroField`. -/
@[simp, grind =] theorem closedMacroField_apply_4 (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 4 =
      -Lambda * x 2 * (1 - x 6) * (x 4 ^ 2 - closedBetaSecondMoment lamS (x 4)) +
        closedMacroOpinionExchange Bbar τ α .S x := by rfl
/-- Coordinate `5` (`m_E'`) of `closedMacroField`. -/
@[simp, grind =] theorem closedMacroField_apply_5 (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 5 =
      Lambda * (x 0 * x 2 / max (x 1) ε₀) * (1 - x 6) *
        (x 4 - closedBetaSecondMoment lamS (x 4) - x 5 * (1 - x 4)) +
        closedMacroOpinionExchange Bbar τ α .E x := by rfl
/-- Coordinate `6` (`m_I'`) of `closedMacroField`. -/
@[simp, grind =] theorem closedMacroField_apply_6 (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 6 =
      σE * (x 1 / max (x 2) ε₀) * (x 5 - x 6) + closedMacroOpinionExchange Bbar τ α .I x := by rfl
/-- Coordinate `7` (`m_R'`) of `closedMacroField`. -/
@[simp, grind =] theorem closedMacroField_apply_7 (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 7 =
      γ * (x 2 / max (x 3) ε₀) * (x 6 - x 7) + closedMacroOpinionExchange Bbar τ α .R x := by rfl

/-- Exact un-regularized right-hand side of the closed eight-equation macroscopic SEIR--opinion
ODE system on `EuclideanSpace ℝ (Fin 8)`. -/
noncomputable def closedMacroFieldExact (x : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![
  -Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6),
  Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6) - σE * x 1, σE * x 1 - γ * x 2, γ * x 2,
  -Lambda * x 2 * (1 - x 6) * (x 4 ^ 2 - closedBetaSecondMoment lamS (x 4)) +
    closedMacroOpinionExchange Bbar τ α .S x,
  Lambda * (x 0 * x 2 / x 1) * (1 - x 6) *
    (x 4 - closedBetaSecondMoment lamS (x 4) - x 5 * (1 - x 4)) +
    closedMacroOpinionExchange Bbar τ α .E x,
  σE * (x 1 / x 2) * (x 5 - x 6) + closedMacroOpinionExchange Bbar τ α .I x,
  γ * (x 2 / x 3) * (x 6 - x 7) + closedMacroOpinionExchange Bbar τ α .R x]

/-- Unfolded definition of `closedMacroFieldExact`. -/
theorem closedMacroFieldExact_def (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroFieldExact Lambda σE γ Bbar τ lamS α x = WithLp.toLp 2 ![
      -Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6),
      Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6) - σE * x 1, σE * x 1 - γ * x 2, γ * x 2,
      -Lambda * x 2 * (1 - x 6) * (x 4 ^ 2 - closedBetaSecondMoment lamS (x 4)) +
        closedMacroOpinionExchange Bbar τ α .S x,
      Lambda * (x 0 * x 2 / x 1) * (1 - x 6) *
        (x 4 - closedBetaSecondMoment lamS (x 4) - x 5 * (1 - x 4)) +
        closedMacroOpinionExchange Bbar τ α .E x,
      σE * (x 1 / x 2) * (x 5 - x 6) + closedMacroOpinionExchange Bbar τ α .I x,
      γ * (x 2 / x 3) * (x 6 - x 7) + closedMacroOpinionExchange Bbar τ α .R x] := by rfl

/-- Coordinate `0` (`\rho_S'`) of `closedMacroFieldExact`. -/
@[simp, grind =] theorem closedMacroFieldExact_apply_0 (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 0 =
      -Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6) := by rfl
/-- Coordinate `1` (`\rho_E'`) of `closedMacroFieldExact`. -/
@[simp, grind =] theorem closedMacroFieldExact_apply_1 (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 1 =
      Lambda * x 0 * x 2 * (1 - x 4) * (1 - x 6) - σE * x 1 := by rfl
/-- Coordinate `2` (`\rho_I'`) of `closedMacroFieldExact`. -/
@[simp, grind =] theorem closedMacroFieldExact_apply_2 (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 2 = σE * x 1 - γ * x 2 := by rfl
/-- Coordinate `3` (`\rho_R'`) of `closedMacroFieldExact`. -/
@[simp, grind =] theorem closedMacroFieldExact_apply_3 (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 3 = γ * x 2 := by rfl
/-- Coordinate `4` (`m_S'`) of `closedMacroFieldExact`. -/
@[simp, grind =] theorem closedMacroFieldExact_apply_4 (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 4 =
      -Lambda * x 2 * (1 - x 6) * (x 4 ^ 2 - closedBetaSecondMoment lamS (x 4)) +
        closedMacroOpinionExchange Bbar τ α .S x := by rfl
/-- Coordinate `5` (`m_E'`) of `closedMacroFieldExact`. -/
@[simp, grind =] theorem closedMacroFieldExact_apply_5 (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 5 =
      Lambda * (x 0 * x 2 / x 1) * (1 - x 6) *
        (x 4 - closedBetaSecondMoment lamS (x 4) - x 5 * (1 - x 4)) +
        closedMacroOpinionExchange Bbar τ α .E x := by rfl
/-- Coordinate `6` (`m_I'`) of `closedMacroFieldExact`. -/
@[simp, grind =] theorem closedMacroFieldExact_apply_6 (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 6 =
      σE * (x 1 / x 2) * (x 5 - x 6) + closedMacroOpinionExchange Bbar τ α .I x := by rfl
/-- Coordinate `7` (`m_R'`) of `closedMacroFieldExact`. -/
@[simp, grind =] theorem closedMacroFieldExact_apply_7 (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 7 =
      γ * (x 2 / x 3) * (x 6 - x 7) + closedMacroOpinionExchange Bbar τ α .R x := by rfl

/-- Whenever `ε₀ ≤ x 1`, `ε₀ ≤ x 2`, and `ε₀ ≤ x 3`, `closedMacroField` agrees with
`closedMacroFieldExact`. -/
theorem closedMacroField_eq_of_ge {ε₀ : ℝ} {x : EuclideanSpace ℝ (Fin 8)}
    (h1 : ε₀ ≤ x 1) (h2 : ε₀ ≤ x 2) (h3 : ε₀ ≤ x 3) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x =
      closedMacroFieldExact Lambda σE γ Bbar τ lamS α x := by
  ext k; fin_cases k <;> simp [h1, h2, h3]

end VectorFields

/-! ### 3. Moment-Closure Bridge Between Scalar Equations and `closedMacroFieldExact` -/

section MomentClosureBridge

private noncomputable def proj8 (k : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ :=
  EuclideanSpace.proj k

private noncomputable def coordIncl8 (k : Fin 8) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 8) where
  toLinearMap := { toFun := fun r ↦ WithLp.toLp 2 (fun i ↦ if i = k then r else 0)
                   map_add' := fun _ _ ↦ by ext i; dsimp; split_ifs <;> ring
                   map_smul' := fun _ _ ↦ by ext i; dsimp; split_ifs <;> simp }
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 8 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by by_cases h : i = k <;> simp [h, continuous_id', continuous_const])

private lemma hasDerivAt_euclidean8_of_coords {f : ℝ → EuclideanSpace ℝ (Fin 8)}
    {v : EuclideanSpace ℝ (Fin 8)} {t : ℝ}
    (h : ∀ k : Fin 8, HasDerivAt (fun s ↦ f s k) (v k) t) : HasDerivAt f v t := by
  have hid (w : EuclideanSpace ℝ (Fin 8)) : (∑ k : Fin 8, coordIncl8 k (w k)) = w := by
    ext i; simp [coordIncl8]
  simpa only [Function.comp_apply, hid] using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    (coordIncl8 k).hasFDerivAt.comp_hasDerivAt t (h k)

variable (Lambda σE γ Bbar τ lamS : ℝ) (α : Compartment → Compartment → ℝ)

/-- Moment-closure bridge theorem: if compartmental mass curves `ρ` and mean-opinion curves `m`
satisfy the four SEIR mass balance equations and the four Beta-closed compartmental mean-opinion
equations with `q_S = closedBetaSecondMoment lamS (m .S t)` at time `t`, then the packed trajectory
`s ↦ stateOfMassOpinion (fun J ↦ ρ J s) (fun J ↦ m J s)` satisfies `closedMacroFieldExact`. -/
theorem hasDerivAt_stateOfMassOpinion_closedMacroFieldExact {ρ m : Compartment → ℝ → ℝ} {t : ℝ}
    (hρS : HasDerivAt (ρ .S) (-Lambda * ρ .S t * ρ .I t * (1 - m .S t) * (1 - m .I t)) t)
    (hρE : HasDerivAt (ρ .E)
      (Lambda * ρ .S t * ρ .I t * (1 - m .S t) * (1 - m .I t) - σE * ρ .E t) t)
    (hρI : HasDerivAt (ρ .I) (σE * ρ .E t - γ * ρ .I t) t)
    (hρR : HasDerivAt (ρ .R) (γ * ρ .I t) t)
    (hmS : HasDerivAt (m .S)
      (-Lambda * ρ .I t * (1 - m .I t) * (m .S t ^ 2 - closedBetaSecondMoment lamS (m .S t)) +
        (Bbar / τ) * ∑ H : Compartment, α .S H * ρ H t * (m H t - m .S t)) t)
    (hmE : HasDerivAt (m .E)
      (Lambda * (ρ .S t * ρ .I t / ρ .E t) * (1 - m .I t) *
        (m .S t - closedBetaSecondMoment lamS (m .S t) - m .E t * (1 - m .S t)) +
        (Bbar / τ) * ∑ H : Compartment, α .E H * ρ H t * (m H t - m .E t)) t)
    (hmI : HasDerivAt (m .I) (σE * (ρ .E t / ρ .I t) * (m .E t - m .I t) +
      (Bbar / τ) * ∑ H : Compartment, α .I H * ρ H t * (m H t - m .I t)) t)
    (hmR : HasDerivAt (m .R) (γ * (ρ .I t / ρ .R t) * (m .I t - m .R t) +
      (Bbar / τ) * ∑ H : Compartment, α .R H * ρ H t * (m H t - m .R t)) t) :
    HasDerivAt (fun s ↦ stateOfMassOpinion (fun J ↦ ρ J s) (fun J ↦ m J s))
      (closedMacroFieldExact Lambda σE γ Bbar τ lamS α
        (stateOfMassOpinion (fun J ↦ ρ J t) (fun J ↦ m J t))) t := by
  refine hasDerivAt_euclidean8_of_coords fun k ↦ ?_
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    closedMacroFieldExact_apply_0, closedMacroFieldExact_apply_1, closedMacroFieldExact_apply_2,
    closedMacroFieldExact_apply_3, closedMacroFieldExact_apply_4, closedMacroFieldExact_apply_5,
    closedMacroFieldExact_apply_6, closedMacroFieldExact_apply_7,
    closedMacroOpinionExchange_stateOfMassOpinion] <;>
    simp only [stateOfMassOpinion_def, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  exacts [hρS, hρE, hρI, hρR, hmS, hmE, hmI, hmR]

/-- Converse coordinate projection of `closedMacroFieldExact`: any curve `x` solving
`x' = closedMacroFieldExact ... (x t)` at time `t` satisfies all eight compartmental mass and
Beta-closed mean-opinion scalar differential equations. -/
theorem hasDerivAt_coords_of_closedMacroFieldExact {x : ℝ → EuclideanSpace ℝ (Fin 8)} {t : ℝ}
    (hx : HasDerivAt x (closedMacroFieldExact Lambda σE γ Bbar τ lamS α (x t)) t) :
    HasDerivAt (fun s ↦ closedMacroMasses (x s) .S)
      (-Lambda * closedMacroMasses (x t) .S * closedMacroMasses (x t) .I *
        (1 - closedMacroOpinions (x t) .S) * (1 - closedMacroOpinions (x t) .I)) t ∧
    HasDerivAt (fun s ↦ closedMacroMasses (x s) .E)
      (Lambda * closedMacroMasses (x t) .S * closedMacroMasses (x t) .I *
        (1 - closedMacroOpinions (x t) .S) * (1 - closedMacroOpinions (x t) .I) -
        σE * closedMacroMasses (x t) .E) t ∧
    HasDerivAt (fun s ↦ closedMacroMasses (x s) .I)
      (σE * closedMacroMasses (x t) .E - γ * closedMacroMasses (x t) .I) t ∧
    HasDerivAt (fun s ↦ closedMacroMasses (x s) .R) (γ * closedMacroMasses (x t) .I) t ∧
    HasDerivAt (fun s ↦ closedMacroOpinions (x s) .S)
      (-Lambda * closedMacroMasses (x t) .I * (1 - closedMacroOpinions (x t) .I) *
        (closedMacroOpinions (x t) .S ^ 2 -
          closedBetaSecondMoment lamS (closedMacroOpinions (x t) .S)) +
        (Bbar / τ) * ∑ H : Compartment, α .S H * closedMacroMasses (x t) H *
          (closedMacroOpinions (x t) H - closedMacroOpinions (x t) .S)) t ∧
    HasDerivAt (fun s ↦ closedMacroOpinions (x s) .E)
      (Lambda * (closedMacroMasses (x t) .S * closedMacroMasses (x t) .I /
          closedMacroMasses (x t) .E) * (1 - closedMacroOpinions (x t) .I) *
        (closedMacroOpinions (x t) .S -
          closedBetaSecondMoment lamS (closedMacroOpinions (x t) .S) -
          closedMacroOpinions (x t) .E * (1 - closedMacroOpinions (x t) .S)) +
        (Bbar / τ) * ∑ H : Compartment, α .E H * closedMacroMasses (x t) H *
          (closedMacroOpinions (x t) H - closedMacroOpinions (x t) .E)) t ∧
    HasDerivAt (fun s ↦ closedMacroOpinions (x s) .I)
      (σE * (closedMacroMasses (x t) .E / closedMacroMasses (x t) .I) *
        (closedMacroOpinions (x t) .E - closedMacroOpinions (x t) .I) +
        (Bbar / τ) * ∑ H : Compartment, α .I H * closedMacroMasses (x t) H *
          (closedMacroOpinions (x t) H - closedMacroOpinions (x t) .I)) t ∧
    HasDerivAt (fun s ↦ closedMacroOpinions (x s) .R)
      (γ * (closedMacroMasses (x t) .I / closedMacroMasses (x t) .R) *
        (closedMacroOpinions (x t) .I - closedMacroOpinions (x t) .R) +
        (Bbar / τ) * ∑ H : Compartment, α .R H * closedMacroMasses (x t) H *
          (closedMacroOpinions (x t) H - closedMacroOpinions (x t) .R)) t := by
  have hc (k : Fin 8) :
      HasDerivAt (fun s ↦ x s k) (closedMacroFieldExact Lambda σE γ Bbar τ lamS α (x t) k) t :=
    (proj8 k).hasFDerivAt.comp_hasDerivAt t hx
  simp only [closedMacroMasses_apply, closedMacroOpinions_apply, ← closedMacroOpinionExchange_def]
  exact ⟨hc 0, hc 1, hc 2, hc 3, hc 4, hc 5, hc 6, hc 7⟩

/-- End-to-end kinetic-to-closed-ODE derivation: for a coupled kinetic SEIR trajectory `f` at
contact equilibrium `f t J z x w = fz z * g J x w` with nonzero compartment masses, zero-flux
opinion boundary conditions, and susceptible second opinion moment closed via the Beta local
equilibrium `macroSecondOpinionMoment (f t .S) = closedBetaSecondMoment lamS (macroMeanOpinion
(f t .S))`, the packed macroscopic curve `s ↦ stateOfMassOpinion (fun J ↦ macroMass (f s J))
(fun J ↦ macroMeanOpinion (f s J))` satisfies `closedMacroFieldExact` at time `t`. -/
theorem hasDerivAt_closedMacro_of_kinetic_betaClosure
    (f : ℝ → Compartment → ℝ → ℝ → ℝ → ℝ)
    (σOp : Compartment → Compartment → ℝ) (β zBar t : ℝ)
    (D_op fz : ℝ → ℝ) (g : Compartment → ℝ → ℝ → ℝ)
    (hf : ∀ J z x w, f t J z x w = fz z * g J x w)
    (hfz_mass : ∫ z in Ioi (0 : ℝ), fz z = 1)
    (hfz_mean : ∫ z in Ioi (0 : ℝ), z * fz z = zBar)
    (hzBar : zBar ≠ 0)
    (hg_int : ∀ J : Compartment,
      MeasureTheory.IntegrableOn (fun q : ℝ × ℝ ↦ g J q.1 q.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hΛ : Lambda = (β / 4) * zBar ^ 2)
    (hmass : ∀ J : Compartment, macroMass (f t J) ≠ 0)
    (hOpInt : ∀ J H : Compartment, MeasureTheory.IntegrableOn (fun q : ℝ × ℝ ↦
      opinionFPOp (α J H) (σOp J H) (meanFieldFPDrift Bbar (f t H))
        (fun _ ↦ meanFieldFPDiff Bbar (f t H)) D_op (g J q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hFluxCont : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (opinionFPFlux (α J H) (σOp J H) (meanFieldFPDrift Bbar (f t H))
        (fun _ ↦ meanFieldFPDiff Bbar (f t H)) D_op (g J x)) (Icc (-1 : ℝ) 1))
    (hFluxDiff : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (opinionFPFlux (α J H) (σOp J H) (meanFieldFPDrift Bbar (f t H))
        (fun _ ↦ meanFieldFPDiff Bbar (f t H)) D_op (g J x)) (Ioo (-1 : ℝ) 1))
    (hDiffCont : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      ContinuousOn (fun w ↦ meanFieldFPDiff Bbar (f t H) * D_op w ^ 2 * g J x w)
        (Icc (-1 : ℝ) 1))
    (hDiffDiff : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℝ (fun w ↦ meanFieldFPDiff Bbar (f t H) * D_op w ^ 2 * g J x w)
        (Ioo (-1 : ℝ) 1))
    (hDiffDerivInt : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (deriv (fun w ↦ meanFieldFPDiff Bbar (f t H) * D_op w ^ 2 * g J x w))
        MeasureTheory.volume (-1 : ℝ) 1)
    (hFluxNeg : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux (α J H) (σOp J H) (meanFieldFPDrift Bbar (f t H))
        (fun _ ↦ meanFieldFPDiff Bbar (f t H)) D_op (g J x) (-1) = 0)
    (hFluxPos : ∀ J H : Compartment, ∀ x ∈ Icc (0 : ℝ) 1,
      opinionFPFlux (α J H) (σOp J H) (meanFieldFPDrift Bbar (f t H))
        (fun _ ↦ meanFieldFPDiff Bbar (f t H)) D_op (g J x) 1 = 0)
    (hDNeg : D_op (-1) = 0) (hDPos : D_op 1 = 0)
    (hqS : macroSecondOpinionMoment (f t .S) =
      closedBetaSecondMoment lamS (macroMeanOpinion (f t .S)))
    (hdt_mass : ∀ J : Compartment,
      HasDerivAt (fun s ↦ macroMass (f s J))
        (∫ p in D, kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ
          (meanFieldOpinionCollision α σOp Bbar D_op (f t)) (f t) J p.1 p.2.1 p.2.2) t)
    (hdt_mom : ∀ J : Compartment,
      HasDerivAt (fun s ↦ macroOpinionMoment (f s J))
        (∫ p in D, p.2.2 * kineticSEIRField (transmissionKernel β 1 1 1) σE γ τ
          (meanFieldOpinionCollision α σOp Bbar D_op (f t)) (f t) J p.1 p.2.1 p.2.2) t) :
    HasDerivAt
      (fun s ↦ stateOfMassOpinion (fun J ↦ macroMass (f s J))
        (fun J ↦ macroMeanOpinion (f s J)))
      (closedMacroFieldExact Lambda σE γ Bbar τ lamS α
        (stateOfMassOpinion (fun J ↦ macroMass (f t J))
          (fun J ↦ macroMeanOpinion (f t J)))) t := by
  obtain ⟨hρS, hρE, hρI, hρR⟩ := hasDerivAt_macroMass_of_kinetic f α σOp β zBar Lambda σE γ Bbar
    τ t D_op fz g hf hfz_mass hfz_mean hzBar hg_int hΛ (hmass .S) (hmass .I)
    hOpInt hFluxCont hFluxDiff hFluxNeg hFluxPos hdt_mass
  obtain ⟨hWS_eq, hWE_eq, hWI_eq, hWR_eq⟩ := integral_D_mul_kineticSEIRField_eq α σOp β zBar
    Lambda σE γ Bbar τ D_op fz g (f t) hf hfz_mass hfz_mean hzBar hg_int hΛ hmass
    hOpInt hFluxCont hFluxDiff hDiffCont hDiffDiff hDiffDerivInt hFluxNeg hFluxPos hDNeg hDPos
  rw [hqS] at hWS_eq hWE_eq
  obtain ⟨hmS, hmE, hmI, hmR⟩ := hasDerivAt_macroMeanOpinion
    (fun J s ↦ macroMass (f s J)) (fun J s ↦ macroOpinionMoment (f s J)) α Lambda σE γ
    (closedBetaSecondMoment lamS (macroMeanOpinion (f t .S))) Bbar τ t hmass
    hρS hρE hρI hρR
    ((hdt_mom .S).congr_deriv hWS_eq) ((hdt_mom .E).congr_deriv hWE_eq)
    ((hdt_mom .I).congr_deriv hWI_eq) ((hdt_mom .R).congr_deriv hWR_eq)
  exact hasDerivAt_stateOfMassOpinion_closedMacroFieldExact Lambda σE γ Bbar τ lamS α
    hρS hρE hρI hρR hmS hmE hmI hmR

end MomentClosureBridge

/-! ### 4. Mass Conservation and Boundary Inwardness -/

section ConservationAndInwardness

private noncomputable def massProj4 : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearMap := { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin 4 ↦ v (Fin.castAdd 4 j))
                   map_add' := fun _ _ ↦ by ext j; rfl, map_smul' := fun _ _ ↦ by ext j; rfl }
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp
    (continuous_pi fun j ↦ (proj8 (Fin.castAdd 4 j)).continuous)

private lemma exch_nonpos_of_one {Bbar τ : ℝ} {α : Compartment → Compartment → ℝ}
    (hB : 0 ≤ Bbar) (hτ : 0 < τ) (hα : ∀ J H, 0 ≤ α J H) (J : Compartment)
    {x : EuclideanSpace ℝ (Fin 8)} (hρ : ∀ j : Fin 4, 0 ≤ x (Fin.castAdd 4 j))
    (hm : ∀ j : Fin 4, x (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1)
    (hJ : x (Fin.natAdd 4 (compartmentToFin J)) = 1) :
    closedMacroOpinionExchange Bbar τ α J x ≤ 0 :=
  closedMacroOpinionExchange_def Bbar τ α J x ▸ mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg hB hτ.le) (Finset.sum_nonpos fun H _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hα J H) (hρ _)) (by rw [hJ]; exact sub_nonpos.mpr (hm _).2))

private lemma exch_nonneg_of_neg_one {Bbar τ : ℝ} {α : Compartment → Compartment → ℝ}
    (hB : 0 ≤ Bbar) (hτ : 0 < τ) (hα : ∀ J H, 0 ≤ α J H) (J : Compartment)
    {x : EuclideanSpace ℝ (Fin 8)} (hρ : ∀ j : Fin 4, 0 ≤ x (Fin.castAdd 4 j))
    (hm : ∀ j : Fin 4, x (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1)
    (hJ : x (Fin.natAdd 4 (compartmentToFin J)) = -1) :
    0 ≤ closedMacroOpinionExchange Bbar τ α J x :=
  closedMacroOpinionExchange_def Bbar τ α J x ▸ mul_nonneg (div_nonneg hB hτ.le)
    (Finset.sum_nonneg fun H _ ↦ mul_nonneg (mul_nonneg (hα J H) (hρ _))
      (by rw [hJ]; linarith [(hm (compartmentToFin H)).1]))

/-- Total compartment mass rate vanishes identically for `closedMacroField`. -/
theorem closedMacroField_mass_sum_eq_zero (Lambda σE γ Bbar τ lamS : ℝ)
    (α : Compartment → Compartment → ℝ) (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 0 +
      closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 1 +
      closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 2 +
      closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 3 = 0 := by
  simp only [closedMacroField_apply_0, closedMacroField_apply_1,
    closedMacroField_apply_2, closedMacroField_apply_3]; ring

/-- Total compartment mass rate vanishes identically for `closedMacroFieldExact`. -/
theorem closedMacroFieldExact_mass_sum_eq_zero (Lambda σE γ Bbar τ lamS : ℝ)
    (α : Compartment → Compartment → ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 0 +
      closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 1 +
      closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 2 +
      closedMacroFieldExact Lambda σE γ Bbar τ lamS α x 3 = 0 := by
  simp only [closedMacroFieldExact_apply_0, closedMacroFieldExact_apply_1,
    closedMacroFieldExact_apply_2, closedMacroFieldExact_apply_3]; ring

/-- Total compartment mass is conserved along any continuous curve solving `closedMacroField`. -/
theorem closedMacroSol_mass_sum_eq_const (Lambda σE γ Bbar τ lamS : ℝ)
    (α : Compartment → Compartment → ℝ) (ε₀ : ℝ) {a b : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt x (closedMacroField Lambda σE γ Bbar τ lamS α ε₀ (x t)) t) :
    ∀ t ∈ Icc a b, ∑ j : Fin 4, x t (Fin.castAdd 4 j) = ∑ j : Fin 4, x a (Fin.castAdd 4 j) := by
  have hconst := ODE.sum_eq_const_of_sum_deriv_eq_zero (massProj4.continuous.comp_continuousOn
    hx_cont) (fun t ht ↦ massProj4.hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)) fun t _ ↦ by
      simp only [massProj4, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_four]
      exact closedMacroField_mass_sum_eq_zero Lambda σE γ Bbar τ lamS α ε₀ (x t)
  intro t ht; simpa [massProj4] using hconst t ht

/-- Boundary inwardness of compartment masses: vanishing of `\rho_J` implies `0 ≤ \rho_J'`. -/
theorem closedMacroField_mass_inward {Lambda σE γ : ℝ} (Bbar τ lamS : ℝ)
    (α : Compartment → Compartment → ℝ) (ε₀ : ℝ) (hLambda : 0 ≤ Lambda) (hσE : 0 ≤ σE) (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin 8)} (hρ : ∀ j : Fin 4, 0 ≤ x (Fin.castAdd 4 j))
    (hm : ∀ j : Fin 4, x (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1) :
    ∀ j : Fin 4, x (Fin.castAdd 4 j) = 0 →
      0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x (Fin.castAdd 4 j) := by
  have h0 := hρ 0; have h1 := hρ 1; have h2 := hρ 2
  intro j hj; fin_cases j
  · change x 0 = 0 at hj; change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 0
    rw [closedMacroField_apply_0, hj]; norm_num
  · change x 1 = 0 at hj; change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 1
    rw [closedMacroField_apply_1, hj, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLambda h0) h2)
      (sub_nonneg.mpr (hm 0).2)) (sub_nonneg.mpr (hm 2).2)
  · change x 2 = 0 at hj; change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 2
    rw [closedMacroField_apply_2, hj, mul_zero, sub_zero]; exact mul_nonneg hσE h1
  · change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 3
    rw [closedMacroField_apply_3]; exact mul_nonneg hγ h2

/-- Upper boundary inwardness of compartment mean opinions: `m_J = 1` implies `m_J' ≤ 0`. -/
theorem closedMacroField_opinion_inward_upper {Lambda σE γ Bbar τ lamS : ℝ}
    {α : Compartment → Compartment → ℝ} {ε₀ : ℝ} (hLambda : 0 ≤ Lambda) (hσE : 0 ≤ σE)
    (hγ : 0 ≤ γ) (hBbar : 0 ≤ Bbar) (hτ : 0 < τ) (hlamS : 0 < lamS) (hα : ∀ J H, 0 ≤ α J H)
    (hε : 0 ≤ ε₀) {x : EuclideanSpace ℝ (Fin 8)} (hρ : ∀ j : Fin 4, 0 ≤ x (Fin.castAdd 4 j))
    (hm : ∀ j : Fin 4, x (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1) :
    ∀ j : Fin 4, x (Fin.natAdd 4 j) = 1 →
      closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x (Fin.natAdd 4 j) ≤ 0 := by
  have h0 := hρ 0; have h1 := hρ 1; have h2 := hρ 2; have hmI := sub_nonneg.mpr (hm 2).2
  intro j hj; fin_cases j
  · change x 4 = 1 at hj; change closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 4 ≤ 0
    rw [closedMacroField_apply_4, show x 4 ^ 2 - closedBetaSecondMoment lamS (x 4) = 0 by
      rw [closedBetaSecondMoment_def, mean_sq_sub_betaSecondMoment (by linarith), hj]; ring,
      mul_zero, zero_add]; exact exch_nonpos_of_one hBbar hτ hα .S hρ hm hj
  · change x 5 = 1 at hj; change closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 5 ≤ 0
    rw [closedMacroField_apply_5]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hLambda
      (div_nonneg (mul_nonneg h0 h2) (hε.trans (le_max_right _ _)))) hmI)
      (by rw [hj, one_mul]; exact betaClosure_upper_nonpos hlamS (hm 0).2))
      (exch_nonpos_of_one hBbar hτ hα .E hρ hm hj)
  · change x 6 = 1 at hj; change closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 6 ≤ 0
    rw [closedMacroField_apply_6, hj]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hσE (div_nonneg h1 (hε.trans (le_max_right _ _)))) (sub_nonpos.mpr (hm 1).2))
      (exch_nonpos_of_one hBbar hτ hα .I hρ hm hj)
  · change x 7 = 1 at hj; change closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 7 ≤ 0
    rw [closedMacroField_apply_7, hj]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hγ (div_nonneg h2 (hε.trans (le_max_right _ _)))) (sub_nonpos.mpr (hm 2).2))
      (exch_nonpos_of_one hBbar hτ hα .R hρ hm hj)

/-- Lower boundary inwardness of compartment mean opinions: `m_J = -1` implies `0 ≤ m_J'`. -/
theorem closedMacroField_opinion_inward_lower {Lambda σE γ Bbar τ lamS : ℝ}
    {α : Compartment → Compartment → ℝ} {ε₀ : ℝ} (hLambda : 0 ≤ Lambda) (hσE : 0 ≤ σE)
    (hγ : 0 ≤ γ) (hBbar : 0 ≤ Bbar) (hτ : 0 < τ) (hlamS : 0 < lamS) (hα : ∀ J H, 0 ≤ α J H)
    (hε : 0 ≤ ε₀) {x : EuclideanSpace ℝ (Fin 8)} (hρ : ∀ j : Fin 4, 0 ≤ x (Fin.castAdd 4 j))
    (hm : ∀ j : Fin 4, x (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1) :
    ∀ j : Fin 4, x (Fin.natAdd 4 j) = -1 →
      0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x (Fin.natAdd 4 j) := by
  have h0 := hρ 0; have h1 := hρ 1; have h2 := hρ 2; have hmI := sub_nonneg.mpr (hm 2).2
  intro j hj; fin_cases j
  · change x 4 = -1 at hj; change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 4
    rw [closedMacroField_apply_4, show x 4 ^ 2 - closedBetaSecondMoment lamS (x 4) = 0 by
      rw [closedBetaSecondMoment_def, mean_sq_sub_betaSecondMoment (by linarith), hj]; ring,
      mul_zero, zero_add]; exact exch_nonneg_of_neg_one hBbar hτ hα .S hρ hm hj
  · change x 5 = -1 at hj; change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 5
    rw [closedMacroField_apply_5]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLambda
      (div_nonneg (mul_nonneg h0 h2) (hε.trans (le_max_right _ _)))) hmI)
      (by rw [hj, neg_one_mul, sub_neg_eq_add]; exact betaClosure_lower_nonneg hlamS (hm 0)))
      (exch_nonneg_of_neg_one hBbar hτ hα .E hρ hm hj)
  · change x 6 = -1 at hj; change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 6
    rw [closedMacroField_apply_6, hj]; exact add_nonneg (mul_nonneg
      (mul_nonneg hσE (div_nonneg h1 (hε.trans (le_max_right _ _)))) (sub_nonneg.mpr (hm 1).1))
      (exch_nonneg_of_neg_one hBbar hτ hα .I hρ hm hj)
  · change x 7 = -1 at hj; change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x 7
    rw [closedMacroField_apply_7, hj]; exact add_nonneg (mul_nonneg
      (mul_nonneg hγ (div_nonneg h2 (hε.trans (le_max_right _ _)))) (sub_nonneg.mpr (hm 2).1))
      (exch_nonneg_of_neg_one hBbar hτ hα .R hρ hm hj)

end ConservationAndInwardness

/-! ### 5. Invariant State Box and Local Lipschitz Continuity -/

section BoxAndLipschitz

/-- Compact convex invariant state box `[0, 1]^4 × [-1, 1]^4` in `EuclideanSpace ℝ (Fin 8)`. -/
def closedMacroBox : Set (EuclideanSpace ℝ (Fin 8)) :=
  {x | (∀ j : Fin 4, 0 ≤ x (Fin.castAdd 4 j) ∧ x (Fin.castAdd 4 j) ≤ 1) ∧
    (∀ j : Fin 4, x (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1)}

/-- Unfolded set-builder definition of `closedMacroBox`. -/
theorem closedMacroBox_def : closedMacroBox = {x : EuclideanSpace ℝ (Fin 8) |
    (∀ j : Fin 4, 0 ≤ x (Fin.castAdd 4 j) ∧ x (Fin.castAdd 4 j) ≤ 1) ∧
    (∀ j : Fin 4, x (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1)} := by rfl

private lemma coord_abs_le_of_norm_le {x : EuclideanSpace ℝ (Fin 8)} {M : ℝ}
    (hx : ‖x‖ ≤ M) (k : Fin 8) : |x k| ≤ M :=
  (abs_le_of_sq_le_sq' (by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ k))
    (norm_nonneg x)).2.trans hx

private lemma abs_max_sub_max_le (a b ε₀ : ℝ) : |max a ε₀ - max b ε₀| ≤ |a - b| := by
  rcases le_total a ε₀ with ha | ha <;> rcases le_total b ε₀ with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb]
    cases abs_cases (ε₀ - b) <;> cases abs_cases (a - b) <;> linarith
  · rw [max_eq_left ha, max_eq_right hb]
    cases abs_cases (a - ε₀) <;> cases abs_cases (a - b) <;> linarith
  · rw [max_eq_left ha, max_eq_left hb]

private def LipBounded (S : Set (EuclideanSpace ℝ (Fin 8)))
    (f : EuclideanSpace ℝ (Fin 8) → ℝ) : Prop :=
  (∃ A : ℝ, ∀ x ∈ S, |f x| ≤ A) ∧ ∃ K : ℝ≥0, LipschitzOnWith K f S

private lemma lb_congr {S : Set (EuclideanSpace ℝ (Fin 8))} {f g : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hfg : ∀ x ∈ S, f x = g x) (hg : LipBounded S g) : LipBounded S f := by
  obtain ⟨⟨A, hA⟩, ⟨K, hK⟩⟩ := hg
  exact ⟨⟨A, fun x hx ↦ (hfg x hx).symm ▸ hA x hx⟩,
    ⟨K, fun x hx y hy ↦ by rw [hfg x hx, hfg y hy]; exact hK hx hy⟩⟩
private lemma lb_const {S : Set (EuclideanSpace ℝ (Fin 8))} (c : ℝ) :
    LipBounded S (fun _ ↦ c) :=
  ⟨⟨|c|, fun _ _ ↦ le_rfl⟩, ⟨0, (LipschitzWith.const c).lipschitzOnWith⟩⟩
private lemma lb_coord {M : ℝ} (k : Fin 8) :
    LipBounded {x : EuclideanSpace ℝ (Fin 8) | ‖x‖ ≤ M} (fun x ↦ x k) :=
  ⟨⟨M, fun _ hx ↦ coord_abs_le_of_norm_le hx k⟩, ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← PiLp.sub_apply]
    exact coord_abs_le_of_norm_le le_rfl k⟩⟩
private lemma lb_add {S : Set (EuclideanSpace ℝ (Fin 8))} {f g : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hf : LipBounded S f) (hg : LipBounded S g) : LipBounded S (fun x ↦ f x + g x) := by
  obtain ⟨⟨A, hA⟩, ⟨Kf, hKf⟩⟩ := hf; obtain ⟨⟨B, hB⟩, ⟨Kg, hKg⟩⟩ := hg
  exact ⟨⟨A + B, fun x hx ↦ (abs_add_le _ _).trans (add_le_add (hA x hx) (hB x hx))⟩,
    ⟨Kf + Kg, hKf.add hKg⟩⟩
private lemma lb_sub {S : Set (EuclideanSpace ℝ (Fin 8))} {f g : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hf : LipBounded S f) (hg : LipBounded S g) : LipBounded S (fun x ↦ f x - g x) := by
  obtain ⟨⟨A, hA⟩, ⟨Kf, hKf⟩⟩ := hf; obtain ⟨⟨B, hB⟩, ⟨Kg, hKg⟩⟩ := hg
  exact ⟨⟨A + B, fun x hx ↦ (abs_sub _ _).trans (add_le_add (hA x hx) (hB x hx))⟩,
    ⟨Kf + Kg, hKf.sub hKg⟩⟩

private lemma lb_mul {S : Set (EuclideanSpace ℝ (Fin 8))} {f g : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hf : LipBounded S f) (hg : LipBounded S g) : LipBounded S (fun x ↦ f x * g x) := by
  obtain ⟨⟨A, hA⟩, ⟨Kf, hKf⟩⟩ := hf; obtain ⟨⟨B, hB⟩, ⟨Kg, hKg⟩⟩ := hg
  refine ⟨⟨max A 0 * max B 0, fun x hx ↦ ?_⟩, ⟨Real.toNNReal B * Kf + Real.toNNReal A * Kg,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩⟩
  · rw [abs_mul]; exact mul_le_mul ((hA x hx).trans (le_max_left A 0))
      ((hB x hx).trans (le_max_left B 0)) (abs_nonneg _) (le_max_right A 0)
  · rw [Real.dist_eq]
    have h1 := mul_le_mul (by simpa [Real.dist_eq] using hKf.dist_le_mul x hx y hy)
      ((hB x hx).trans (le_max_left B 0)) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul ((hA y hy).trans (le_max_left A 0))
      (by simpa [Real.dist_eq] using hKg.dist_le_mul x hx y hy) (abs_nonneg _) (le_max_right A 0)
    calc |f x * g x - f y * g y| = |(f x - f y) * g x + f y * (g x - g y)| := by ring_nf
      _ ≤ |f x - f y| * |g x| + |f y| * |g x - g y| := by
        simpa only [abs_mul] using abs_add_le ((f x - f y) * g x) (f y * (g x - g y))
      _ ≤ ((Kf : ℝ) * dist x y) * max B 0 + max A 0 * ((Kg : ℝ) * dist x y) := add_le_add h1 h2
      _ = ((Real.toNNReal B * Kf + Real.toNNReal A * Kg : ℝ≥0) : ℝ) * dist x y := by
        simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal']; ring

private lemma lb_sum {ι : Type*} [Fintype ι] {S : Set (EuclideanSpace ℝ (Fin 8))}
    {f : ι → EuclideanSpace ℝ (Fin 8) → ℝ} (hf : ∀ i, LipBounded S (f i)) :
    LipBounded S (fun x ↦ ∑ i, f i x) := by
  choose A hA using fun i ↦ (hf i).1; choose K hK using fun i ↦ (hf i).2
  refine ⟨⟨∑ i, A i, fun x hx ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ hA i x hx)⟩, ⟨∑ i, K i, LipschitzOnWith.of_dist_le_mul
    fun x hx y hy ↦ ?_⟩⟩
  rw [Real.dist_eq, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    by simpa [Real.dist_eq] using (hK i).dist_le_mul x hx y hy)

private lemma lb_div_max {M ε₀ : ℝ} (k : Fin 8) (hε : 0 < ε₀) {f : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hf : LipBounded {x : EuclideanSpace ℝ (Fin 8) | ‖x‖ ≤ M} f) :
    LipBounded {x : EuclideanSpace ℝ (Fin 8) | ‖x‖ ≤ M} (fun x ↦ f x / max (x k) ε₀) := by
  let K_inv : ℝ≥0 := Real.toNNReal ((ε₀ ^ 2)⁻¹)
  refine lb_congr (fun x _ ↦ div_eq_mul_inv (f x) (max (x k) ε₀))
    (lb_mul hf ⟨⟨1 / ε₀, fun x _ ↦ ?_⟩,
      ⟨K_inv, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩⟩)
  · rw [abs_of_pos (inv_pos.mpr (hε.trans_le (le_max_right _ _))), one_div]
    exact inv_anti₀ hε (le_max_right _ _)
  · have hx := le_max_right (x k) ε₀; have hy := le_max_right (y k) ε₀
    have hsub : (max (x k) ε₀)⁻¹ - (max (y k) ε₀)⁻¹ =
        (max (y k) ε₀ - max (x k) ε₀) / (max (x k) ε₀ * max (y k) ε₀) := by
      field_simp [(hε.trans_le hx).ne', (hε.trans_le hy).ne']
    have hmax : |max (y k) ε₀ - max (x k) ε₀| ≤ dist x y := by
      rw [abs_sub_comm, dist_eq_norm]
      exact (abs_max_sub_max_le (x k) (y k) ε₀).trans
        (by rw [← PiLp.sub_apply]; exact coord_abs_le_of_norm_le le_rfl k)
    rw [Real.dist_eq, hsub, abs_div, abs_of_pos (mul_pos (hε.trans_le hx) (hε.trans_le hy)),
      div_eq_inv_mul]
    have hK_coe : (K_inv : ℝ) = (ε₀ ^ 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
    exact (mul_le_mul (inv_anti₀ (sq_pos_of_pos hε) (by nlinarith))
      hmax (abs_nonneg _) (by positivity)).trans_eq (by rw [hK_coe])

private lemma lipOn_euclidean {S : Set (EuclideanSpace ℝ (Fin 8))}
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)} {K : Fin 8 → ℝ≥0}
    (hK : ∀ k : Fin 8, LipschitzOnWith (K k) (fun x ↦ F x k) S) :
    LipschitzOnWith (∑ k : Fin 8, K k) F S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc ∑ k : Fin 8, (F x k - F y k) ^ 2 ≤ ∑ k : Fin 8, ((K k : ℝ) * dist x y) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ by
        have hk := (hK k).dist_le_mul x hx y hy; rw [Real.dist_eq] at hk; rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (F x k - F y k)]) hk
    _ ≤ (∑ k : Fin 8, (K k : ℝ) * dist x y) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ mul_nonneg (K k).2 dist_nonneg
    _ = (((∑ k : Fin 8, K k : ℝ≥0) : ℝ) * dist x y) ^ 2 := by rw [← Finset.sum_mul, NNReal.coe_sum]

private lemma closedMacroField_lipschitzOnWith_ball (Lambda σE γ Bbar τ : ℝ) {lamS : ℝ}
    (α : Compartment → Compartment → ℝ) {ε₀ : ℝ} (hlamS : 0 < lamS) (hε : 0 < ε₀) (M : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (closedMacroField Lambda σE γ Bbar τ lamS α ε₀)
      {x : EuclideanSpace ℝ (Fin 8) | ‖x‖ ≤ M} := by
  set S : Set (EuclideanSpace ℝ (Fin 8)) := {x | ‖x‖ ≤ M}
  have hc (k : Fin 8) : LipBounded S (fun x ↦ x k) := lb_coord k
  have h1m (k : Fin 8) : LipBounded S (fun x ↦ 1 - x k) := lb_sub (lb_const 1) (hc k)
  have hinv2 : LipBounded S (fun _ ↦ (2 + lamS)⁻¹) := ⟨⟨1 / 2, fun _ _ ↦ by
    rw [abs_of_pos (inv_pos.mpr (by linarith [hlamS])), one_div]
    exact inv_anti₀ zero_lt_two (by linarith [hlamS])⟩,
    ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩⟩
  have hq : LipBounded S (fun x ↦ closedBetaSecondMoment lamS (x 4)) :=
    lb_congr (fun x _ ↦ by rw [closedBetaSecondMoment_def, div_eq_mul_inv, sq])
      (lb_mul (lb_add (lb_const lamS) (lb_mul (lb_const 2) (lb_mul (hc 4) (hc 4)))) hinv2)
  have hex (J : Compartment) : LipBounded S (closedMacroOpinionExchange Bbar τ α J) :=
    lb_congr (fun x _ ↦ (closedMacroOpinionExchange_def Bbar τ α J x).symm)
      (lb_mul (lb_const (Bbar / τ)) (lb_sum fun H ↦
        lb_mul (lb_mul (lb_const (α J H)) (hc _)) (lb_sub (hc _) (hc _))))
  have hinc := lb_mul (lb_mul (lb_mul (hc 0) (hc 2)) (h1m 4)) (h1m 6)
  have hF (k : Fin 8) :
      LipBounded S (fun x ↦ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ x k) := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact lb_congr (fun x _ ↦ by rw [closedMacroField_apply_0]; ring)
        (lb_mul (lb_const (-Lambda)) hinc)
    · exact lb_congr (fun x _ ↦ by rw [closedMacroField_apply_1]; ring)
        (lb_sub (lb_mul (lb_const Lambda) hinc) (lb_mul (lb_const σE) (hc 1)))
    · exact lb_sub (lb_mul (lb_const σE) (hc 1)) (lb_mul (lb_const γ) (hc 2))
    · exact lb_mul (lb_const γ) (hc 2)
    · exact lb_congr (fun x _ ↦ by rw [closedMacroField_apply_4]; ring)
        (lb_add (lb_mul (lb_mul (lb_const (-Lambda)) (hc 2))
          (lb_mul (h1m 6) (lb_sub (lb_congr (fun x _ ↦ sq (x 4)) (lb_mul (hc 4) (hc 4))) hq)))
          (hex .S))
    · exact lb_congr (fun x _ ↦ by rw [closedMacroField_apply_5]; ring)
        (lb_add (lb_mul (lb_mul (lb_const Lambda) (lb_div_max 1 hε (lb_mul (hc 0) (hc 2))))
          (lb_mul (h1m 6) (lb_sub (lb_sub (hc 4) hq) (lb_mul (hc 5) (h1m 4))))) (hex .E))
    · exact lb_congr (fun x _ ↦ by rw [closedMacroField_apply_6]; ring)
        (lb_add (lb_mul (lb_const σE) (lb_mul (lb_div_max 2 hε (hc 1)) (lb_sub (hc 5) (hc 6))))
          (hex .I))
    · exact lb_congr (fun x _ ↦ by rw [closedMacroField_apply_7]; ring)
        (lb_add (lb_mul (lb_const γ) (lb_mul (lb_div_max 3 hε (hc 2)) (lb_sub (hc 6) (hc 7))))
          (hex .R))
  choose K hK using fun k ↦ (hF k).2
  exact ⟨∑ k : Fin 8, K k, lipOn_euclidean hK⟩

private lemma sum_fin8_eq (f : Fin 8 → ℝ) : (∑ k : Fin 8, f k) =
    (∑ j : Fin 4, f (Fin.castAdd 4 j)) + (∑ j : Fin 4, f (Fin.natAdd 4 j)) := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 =
    (f 0 + f 1 + f 2 + f 3) + (f 4 + f 5 + f 6 + f 7); ring

private lemma norm_le_three_of_mem_closedMacroBox {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ closedMacroBox) : ‖x‖ ≤ 3 := by
  rw [closedMacroBox_def] at hx
  rw [← sq_le_sq₀ (norm_nonneg x) (by norm_num), EuclideanSpace.real_norm_sq_eq, sum_fin8_eq]
  have h1 : ∑ j : Fin 4, x (Fin.castAdd 4 j) ^ 2 ≤ ∑ _j : Fin 4, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ by nlinarith [(hx.1 j).1, (hx.1 j).2]
  have h2 : ∑ j : Fin 4, x (Fin.natAdd 4 j) ^ 2 ≤ ∑ _j : Fin 4, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ by nlinarith [(hx.2 j).1, (hx.2 j).2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h1 h2; linarith

/-- Local Lipschitz continuity of `closedMacroField` on `closedMacroBox` for `lamS > 0` and
`ε₀ > 0`. -/
theorem lipschitzOnWith_closedMacroField (Lambda σE γ Bbar τ : ℝ) {lamS : ℝ}
    (α : Compartment → Compartment → ℝ) {ε₀ : ℝ} (hlamS : 0 < lamS) (hε : 0 < ε₀) :
    ∃ L : ℝ≥0,
      LipschitzOnWith L (closedMacroField Lambda σE γ Bbar τ lamS α ε₀) closedMacroBox := by
  obtain ⟨L, hL⟩ := closedMacroField_lipschitzOnWith_ball Lambda σE γ Bbar τ α hlamS hε 3
  exact ⟨L, hL.mono fun _ hx ↦ norm_le_three_of_mem_closedMacroBox hx⟩

/-- Local Lipschitz continuity of `closedMacroField` on the `ε₀`-floored compact state box for
`lamS > 0` and `ε₀ > 0`. -/
theorem lipschitzOnWith_closedMacroField_flooredBox (Lambda σE γ Bbar τ : ℝ) {lamS : ℝ}
    (α : Compartment → Compartment → ℝ) {ε₀ : ℝ} (hlamS : 0 < lamS) (hε : 0 < ε₀) :
    ∃ L : ℝ≥0, LipschitzOnWith L (closedMacroField Lambda σE γ Bbar τ lamS α ε₀)
      {x : EuclideanSpace ℝ (Fin 8) |
        (∀ j : Fin 4, ε₀ ≤ x (Fin.castAdd 4 j) ∧ x (Fin.castAdd 4 j) ≤ 1) ∧
        (∀ j : Fin 4, x (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1)} := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_closedMacroField Lambda σE γ Bbar τ α hlamS hε
  exact ⟨L, hL.mono fun _ hx ↦ ⟨fun j ↦ ⟨hε.le.trans (hx.1 j).1, (hx.1 j).2⟩, hx.2⟩⟩

end BoxAndLipschitz

/-! ### 6. Global Existence, Uniqueness, Invariance, and Benchmark Witnesses -/

section WellPosedness

private lemma fin8_cases_split (P : Fin 8 → Prop) (h1 : ∀ j : Fin 4, P (Fin.castAdd 4 j))
    (h2 : ∀ j : Fin 4, P (Fin.natAdd 4 j)) (k : Fin 8) : P k := by
  fin_cases k
  exacts [h1 0, h1 1, h1 2, h1 3, h2 0, h2 1, h2 2, h2 3]

private noncomputable def opProj4 : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearMap := { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin 4 ↦ v (Fin.natAdd 4 j))
                   map_add' := fun _ _ ↦ by ext j; rfl, map_smul' := fun _ _ ↦ by ext j; rfl }
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp
    (continuous_pi fun j ↦ (proj8 (Fin.natAdd 4 j)).continuous)

private noncomputable def pack44 (u w : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun k : Fin 8 ↦
    if h : k.val < 4 then u ⟨k.val, h⟩ else w ⟨k.val - 4, by omega⟩
private lemma pack44_castAdd (u w : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    pack44 u w (Fin.castAdd 4 j) = u j := by fin_cases j <;> rfl
private lemma pack44_natAdd (u w : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    pack44 u w (Fin.natAdd 4 j) = w j := by fin_cases j <;> rfl
private lemma pack44_massProj4_opProj4 (x : EuclideanSpace ℝ (Fin 8)) :
    pack44 (massProj4 x) (opProj4 x) = x := by
  ext k; exact fin8_cases_split (fun i ↦ pack44 (massProj4 x) (opProj4 x) i = x i)
    (pack44_castAdd _ _) (pack44_natAdd _ _) k

private lemma norm_massProj4_le (y : EuclideanSpace ℝ (Fin 8)) : ‖massProj4 y‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, sum_fin8_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
private lemma norm_opProj4_le (y : EuclideanSpace ℝ (Fin 8)) : ‖opProj4 y‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, sum_fin8_eq]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_pack44_sub_left (u₁ u₂ w : EuclideanSpace ℝ (Fin 4)) :
    ‖pack44 u₁ w - pack44 u₂ w‖ ≤ ‖u₁ - u₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply]; rw [sum_fin8_eq]
  simp only [pack44_castAdd, pack44_natAdd, sub_self, sq, mul_zero, Finset.sum_const_zero,
    add_zero, le_rfl]
private lemma norm_pack44_sub_right (u w₁ w₂ : EuclideanSpace ℝ (Fin 4)) :
    ‖pack44 u w₁ - pack44 u w₂‖ ≤ ‖w₁ - w₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply]; rw [sum_fin8_eq]
  simp only [pack44_castAdd, pack44_natAdd, sub_self, sq, mul_zero, Finset.sum_const_zero,
    zero_add, le_rfl]

private def clampIcc (l u r : ℝ) : ℝ := max (min r u) l
private lemma clampIcc_mem {l u : ℝ} (hlu : l ≤ u) (r : ℝ) : clampIcc l u r ∈ Icc l u :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) hlu⟩
private lemma clampIcc_of_mem {l u r : ℝ} (hr : r ∈ Icc l u) : clampIcc l u r = r := by
  rw [clampIcc, min_eq_left hr.2, max_eq_left hr.1]
private lemma abs_clampIcc_sub_le (l u a b : ℝ) :
    |clampIcc l u a - clampIcc l u b| ≤ |a - b| := by
  refine (abs_max_sub_max_le (min a u) (min b u) l).trans ?_
  rcases le_total a u with ha | ha <;> rcases le_total b u with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb]
    cases abs_cases (a - u) <;> cases abs_cases (a - b) <;> linarith
  · rw [min_eq_right ha, min_eq_left hb]
    cases abs_cases (u - b) <;> cases abs_cases (a - b) <;> linarith
  · simp [min_eq_right ha, min_eq_right hb]

private noncomputable def closedMacroRetract (x : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun k : Fin 8 ↦ if k.val < 4 then clampIcc 0 1 (x k) else clampIcc (-1) 1 (x k)
private lemma closedMacroRetract_castAdd (x : EuclideanSpace ℝ (Fin 8)) (j : Fin 4) :
    closedMacroRetract x (Fin.castAdd 4 j) = clampIcc 0 1 (x (Fin.castAdd 4 j)) :=
  ite_eq_left_iff.mpr fun h ↦ (h (Fin.isLt j)).elim
private lemma closedMacroRetract_natAdd (x : EuclideanSpace ℝ (Fin 8)) (j : Fin 4) :
    closedMacroRetract x (Fin.natAdd 4 j) = clampIcc (-1) 1 (x (Fin.natAdd 4 j)) :=
  ite_eq_right_iff.mpr fun h ↦ (by simp at h)
private lemma closedMacroRetract_mem_closedMacroBox (x : EuclideanSpace ℝ (Fin 8)) :
    closedMacroRetract x ∈ closedMacroBox := by
  rw [closedMacroBox_def]
  exact ⟨fun j ↦ closedMacroRetract_castAdd x j ▸ clampIcc_mem zero_le_one _,
    fun j ↦ closedMacroRetract_natAdd x j ▸ clampIcc_mem (by norm_num) _⟩
private lemma closedMacroRetract_eq_self {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ closedMacroBox) :
    closedMacroRetract x = x := by
  rw [closedMacroBox_def] at hx; ext k
  exact fin8_cases_split (fun i ↦ closedMacroRetract x i = x i)
    (fun j ↦ (closedMacroRetract_castAdd x j).trans (clampIcc_of_mem (hx.1 j)))
    (fun j ↦ (closedMacroRetract_natAdd x j).trans (clampIcc_of_mem (hx.2 j))) k

private lemma lipschitzWith_closedMacroRetract : LipschitzWith 1 closedMacroRetract := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ ?_; simp only [PiLp.sub_apply, closedMacroRetract]
  have hle : |(if k.val < 4 then clampIcc 0 1 (x k) else clampIcc (-1) 1 (x k)) -
      (if k.val < 4 then clampIcc 0 1 (y k) else clampIcc (-1) 1 (y k))| ≤ |x k - y k| := by
    split_ifs <;> exact abs_clampIcc_sub_le _ _ _ _
  rw [← sq_abs, ← sq_abs (x k - y k)]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2

private lemma mem_closedMacroBox_of_retractSol
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)} {Lf : ℝ≥0}
    (hLf : LipschitzOnWith Lf F closedMacroBox) (hF_sum : ∀ y, F y 0 + F y 1 + F y 2 + F y 3 = 0)
    (hF_mass : ∀ y ∈ closedMacroBox, ∀ j : Fin 4,
      y (Fin.castAdd 4 j) = 0 → 0 ≤ F y (Fin.castAdd 4 j))
    (hF_op_up : ∀ y ∈ closedMacroBox, ∀ j : Fin 4,
      y (Fin.natAdd 4 j) = 1 → F y (Fin.natAdd 4 j) ≤ 0)
    (hF_op_lo : ∀ y ∈ closedMacroBox, ∀ j : Fin 4,
      y (Fin.natAdd 4 j) = -1 → 0 ≤ F y (Fin.natAdd 4 j))
    {a b : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (F (closedMacroRetract (x t))) t)
    (hxa : x a ∈ closedMacroBox) (hsum_a : x a 0 + x a 1 + x a 2 + x a 3 = 1) :
    ∀ t ∈ Icc a b, x t ∈ closedMacroBox := by
  let v : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8) := fun y ↦ F (closedMacroRetract y)
  have hv_lip (y z) : ‖v y - v z‖ ≤ (Lf : ℝ) * ‖y - z‖ :=
    (hLf.norm_sub_le (closedMacroRetract_mem_closedMacroBox y)
      (closedMacroRetract_mem_closedMacroBox z)).trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using lipschitzWith_closedMacroRetract.dist_le_mul y z) Lf.2)
  rw [closedMacroBox_def] at hxa
  let vMass : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun t u ↦ massProj4 (v (pack44 u (opProj4 (x t))))
  have hmass : ∀ t ∈ Icc a b, (massProj4 ∘ x) t ∈ ODE.massSimplex (Fin 4) 1 :=
    ODE.mem_massSimplex_of_inward_conservative (v := vMass) (L := Lf)
      (massProj4.continuous.comp_continuousOn hx_cont)
      (fun t ht ↦ by
        simpa only [vMass, Function.comp_apply, pack44_massProj4_opProj4] using
          massProj4.hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht))
      ⟨fun j ↦ (hxa.1 j).1, by simp [massProj4, Fin.sum_univ_four, hsum_a]⟩
      (fun t _ u₁ u₂ ↦ by
        rw [← map_sub]; exact (norm_massProj4_le _).trans ((hv_lip _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pack44_sub_left u₁ u₂ _) Lf.2)))
      (fun t _ u ↦ by
        simp only [vMass, massProj4, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.sum_univ_four]; exact hF_sum _)
      (fun t _ u _ j huj ↦ hF_mass _ (closedMacroRetract_mem_closedMacroBox _) j (by
        rw [closedMacroRetract_castAdd, pack44_castAdd, huj]
        exact clampIcc_of_mem ⟨le_rfl, zero_le_one⟩))
  let ones4 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let vUp : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun t u ↦ -opProj4 (v (pack44 (massProj4 (x t)) (ones4 - u)))
  have hop_up : ∀ t ∈ Icc a b, ones4 - (opProj4 ∘ x) t ∈ ODE.nonnegOrthant (Fin 4) :=
    ODE.mem_nonnegOrthant_of_inward (v := vUp) (L := Lf) (x := fun t ↦ ones4 - (opProj4 ∘ x) t)
      (continuousOn_const.sub (opProj4.continuous.comp_continuousOn hx_cont))
      (fun t ht ↦ by
        simpa only [vUp, Function.comp_apply, sub_sub_cancel, pack44_massProj4_opProj4] using
          (opProj4.hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)).const_sub ones4)
      (fun j ↦ sub_nonneg.mpr (hxa.2 j).2)
      (fun t _ u₁ u₂ ↦ by
        rw [neg_sub_neg, ← map_sub]; refine (norm_opProj4_le _).trans ((hv_lip _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_pack44_sub_right _ _ _).trans ?_) Lf.2))
        rw [sub_sub_sub_cancel_left, norm_sub_rev])
      (fun t _ u _ j huj ↦ neg_nonneg.mpr (hF_op_up _ (closedMacroRetract_mem_closedMacroBox _) j
        (by rw [closedMacroRetract_natAdd, pack44_natAdd, PiLp.sub_apply, huj, sub_zero]
            exact clampIcc_of_mem ⟨by norm_num, le_rfl⟩)))
  let vLo : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun t u ↦ opProj4 (v (pack44 (massProj4 (x t)) (u - ones4)))
  have hop_lo : ∀ t ∈ Icc a b, ones4 + (opProj4 ∘ x) t ∈ ODE.nonnegOrthant (Fin 4) :=
    ODE.mem_nonnegOrthant_of_inward (v := vLo) (L := Lf) (x := fun t ↦ ones4 + (opProj4 ∘ x) t)
      (continuousOn_const.add (opProj4.continuous.comp_continuousOn hx_cont))
      (fun t ht ↦ by
        simpa only [vLo, Function.comp_apply, add_sub_cancel_left, pack44_massProj4_opProj4] using
          (opProj4.hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)).const_add ones4)
      (fun j ↦ by change 0 ≤ 1 + x a (Fin.natAdd 4 j); linarith [(hxa.2 j).1])
      (fun t _ u₁ u₂ ↦ by
        rw [← map_sub]; refine (norm_opProj4_le _).trans ((hv_lip _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_pack44_sub_right _ _ _).trans ?_) Lf.2))
        rw [sub_sub_sub_cancel_right])
      (fun t _ u _ j huj ↦ hF_op_lo _ (closedMacroRetract_mem_closedMacroBox _) j (by
        rw [closedMacroRetract_natAdd, pack44_natAdd, PiLp.sub_apply, huj, zero_sub]
        exact clampIcc_of_mem ⟨le_rfl, by norm_num⟩))
  intro t ht; rw [closedMacroBox_def]
  refine ⟨fun j ↦ ⟨(hmass t ht).1 j, ODE.coord_le_of_mem_massSimplex (hmass t ht) j⟩, fun j ↦ ?_⟩
  have h1 : 0 ≤ 1 - x t (Fin.natAdd 4 j) := hop_up t ht j
  have h2 : 0 ≤ 1 + x t (Fin.natAdd 4 j) := hop_lo t ht j
  exact ⟨by linarith, by linarith⟩

private lemma coord_ge_mul_exp_neg_of_deriv_add_mul_nonneg {T K : ℝ} (hK : 0 ≤ K) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf0 : 0 ≤ f 0) (hf' : ∀ s ∈ Ioo 0 T, HasDerivAt f (f' s) s)
    (hineq : ∀ s ∈ Ioo 0 T, 0 ≤ f' s + K * f s) : ∀ t ∈ Icc 0 T, f 0 * Real.exp (-K * T) ≤ f t := by
  intro t ht
  have hgr := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
    (hf.mono (Icc_subset_Icc le_rfl ht.2)) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ hf' s (Ioo_subset_Ioo le_rfl ht.2 hs))
    (fun s hs ↦ hineq s (Ioo_subset_Ioo le_rfl ht.2 hs))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hgr
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hf0).trans hgr

private lemma closedMacroSol_mass_lower_bounds {Lambda σE γ : ℝ} (Bbar τ lamS : ℝ)
    (α : Compartment → Compartment → ℝ) (ε₀ : ℝ) (hLambda : 0 ≤ Lambda) (hσE : 0 ≤ σE) (hγ : 0 ≤ γ)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_box : ∀ t ∈ Icc 0 T, x t ∈ closedMacroBox) (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (closedMacroField Lambda σE γ Bbar τ lamS α ε₀ (x t)) t) :
    ∀ t ∈ Icc 0 T, x 0 1 * Real.exp (-σE * T) ≤ x t 1 ∧
      x 0 2 * Real.exp (-γ * T) ≤ x t 2 ∧ x 0 3 ≤ x t 3 := by
  intro t ht; have hx0 := hx_box 0 ⟨le_rfl, ht.1.trans ht.2⟩; rw [closedMacroBox_def] at hx0
  have hp (k : Fin 8) := (proj8 k).continuous.comp_continuousOn hx_cont
  have hd (k : Fin 8) (s) (hs : s ∈ Ioo 0 T) :=
    (proj8 k).hasFDerivAt.comp_hasDerivAt s (hx_deriv s hs)
  have h1 := coord_ge_mul_exp_neg_of_deriv_add_mul_nonneg hσE (hp 1) (hx0.1 1).1 (hd 1)
    fun s hs ↦ by
      have hb := hx_box s (Ioo_subset_Icc_self hs); rw [closedMacroBox_def] at hb
      change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ (x s) 1 + σE * x s 1
      rw [closedMacroField_apply_1, sub_add_cancel]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLambda (hb.1 0).1) (hb.1 2).1)
        (sub_nonneg.mpr (hb.2 0).2)) (sub_nonneg.mpr (hb.2 2).2)
  have h2 := coord_ge_mul_exp_neg_of_deriv_add_mul_nonneg hγ (hp 2) (hx0.1 2).1 (hd 2) fun s hs ↦ by
    have hb := hx_box s (Ioo_subset_Icc_self hs); rw [closedMacroBox_def] at hb
    change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ (x s) 2 + γ * x s 2
    rw [closedMacroField_apply_2, sub_add_cancel]; exact mul_nonneg hσE (hb.1 1).1
  have h3 := coord_ge_mul_exp_neg_of_deriv_add_mul_nonneg le_rfl (hp 3) (hx0.1 3).1 (hd 3)
    fun s hs ↦ by
      have hb := hx_box s (Ioo_subset_Icc_self hs); rw [closedMacroBox_def] at hb
      change 0 ≤ closedMacroField Lambda σE γ Bbar τ lamS α ε₀ (x s) 3 + 0 * x s 3
      rw [closedMacroField_apply_3, zero_mul, add_zero]; exact mul_nonneg hγ (hb.1 2).1
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at h3; exact ⟨h1 t ht, h2 t ht, h3 t ht⟩

private lemma closedMacroSol_unique_on_Icc (Lambda σE γ Bbar τ : ℝ) {lamS : ℝ}
    (α : Compartment → Compartment → ℝ) (hlamS : 0 < lamS) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 8)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {x y : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx_0 : x 0 = x₀)
    (hx_box : ∀ t ∈ Icc 0 T, x t ∈ closedMacroBox)
    (hx_low : ∀ t ∈ Icc 0 T, ε₀ ≤ x t 1 ∧ ε₀ ≤ x t 2 ∧ ε₀ ≤ x t 3)
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (closedMacroFieldExact Lambda σE γ Bbar τ lamS α (x t)) t)
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy_0 : y 0 = x₀)
    (hy_pos : ∀ t ∈ Icc 0 T, 0 < y t 1 ∧ 0 < y t 2 ∧ 0 < y t 3)
    (hy_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt y (closedMacroFieldExact Lambda σE γ Bbar τ lamS α (y t)) t) :
    EqOn y x (Icc 0 T) := by
  intro t ht; have hcomp : IsCompact (Icc 0 T) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hy_cont
  let M₀ : ℝ := max M 3; let minMass : ℝ → ℝ := fun s ↦ min (min (y s 1) (y s 2)) (y s 3)
  have hmin_cont : ContinuousOn minMass (Icc 0 T) :=
    (((proj8 1).continuous.comp_continuousOn hy_cont).inf
      ((proj8 2).continuous.comp_continuousOn hy_cont)).inf
      ((proj8 3).continuous.comp_continuousOn hy_cont)
  obtain ⟨t₁, ht₁, ht₁_min⟩ := hcomp.exists_isMinOn ⟨0, ⟨le_rfl, hT⟩⟩ hmin_cont
  let ε : ℝ := min ε₀ (minMass t₁)
  have hε : 0 < ε :=
    lt_min hε₀ (lt_min (lt_min (hy_pos t₁ ht₁).1 (hy_pos t₁ ht₁).2.1) (hy_pos t₁ ht₁).2.2)
  obtain ⟨L, hL⟩ := closedMacroField_lipschitzOnWith_ball Lambda σE γ Bbar τ α hlamS hε M₀
  have hmin_ε : ε ≤ minMass t₁ := min_le_right ε₀ (minMass t₁)
  have hmin_ε₀ : ε ≤ ε₀ := min_le_left ε₀ (minMass t₁)
  have hy_eq (s) (hs : s ∈ Ioo 0 T) : closedMacroField Lambda σE γ Bbar τ lamS α ε (y s) =
      closedMacroFieldExact Lambda σE γ Bbar τ lamS α (y s) :=
    closedMacroField_eq_of_ge Lambda σE γ Bbar τ lamS α
      (hmin_ε.trans ((ht₁_min (Ioo_subset_Icc_self hs)).trans
        ((min_le_left _ _).trans (min_le_left _ _))))
      (hmin_ε.trans ((ht₁_min (Ioo_subset_Icc_self hs)).trans
        ((min_le_left _ _).trans (min_le_right _ _))))
      (hmin_ε.trans ((ht₁_min (Ioo_subset_Icc_self hs)).trans (min_le_right _ _)))
  have hx_eq (s) (hs : s ∈ Ioo 0 T) : closedMacroField Lambda σE γ Bbar τ lamS α ε (x s) =
      closedMacroFieldExact Lambda σE γ Bbar τ lamS α (x s) :=
    closedMacroField_eq_of_ge Lambda σE γ Bbar τ lamS α
      (hmin_ε₀.trans (hx_low s (Ioo_subset_Icc_self hs)).1)
      (hmin_ε₀.trans (hx_low s (Ioo_subset_Icc_self hs)).2.1)
      (hmin_ε₀.trans (hx_low s (Ioo_subset_Icc_self hs)).2.2)
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := fun _ ↦ closedMacroField Lambda σE γ Bbar τ lamS α ε)
    (v₂ := fun _ ↦ closedMacroField Lambda σE γ Bbar τ lamS α ε)
    (s := fun _ ↦ {u : EuclideanSpace ℝ (Fin 8) | ‖u‖ ≤ M₀}) (L := L) (δ := 0)
    hy_cont (fun s hs ↦ (hy_deriv s hs).congr_deriv (hy_eq s hs).symm)
    (fun s hs ↦ (hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 3))
    hx_cont (fun s hs ↦ (hx_deriv s hs).congr_deriv (hx_eq s hs).symm)
    (fun s hs ↦ (norm_le_three_of_mem_closedMacroBox (hx_box s
      (Ioo_subset_Icc_self hs))).trans (le_max_right M 3))
    (fun _ _ u hu w hw ↦ hL.norm_sub_le hu hw) (fun _ _ ↦ by simp) t ht
  rw [hy_0, hx_0, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

private lemma sum_compartment_eq (f : Compartment → ℝ) :
    (∑ J : Compartment, f J) = f .S + f .E + f .I + f .R := by
  have huniv : (Finset.univ : Finset Compartment) = {.S, .E, .I, .R} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private theorem exists_retractSol_on_Icc_of_inward
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} {F : E → E} {Lf : ℝ≥0} (R : E → E) {Lr : ℝ≥0}
    (hR_lip : LipschitzWith Lr R) (hR_mem : ∀ y, R y ∈ K) (hLf : LipschitzOnWith Lf F K)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : E) (h_inv : ∀ x : ℝ → E, ContinuousOn x (Icc 0 T) → x 0 = x₀ →
      (∀ t ∈ Ioo 0 T, HasDerivAt x (F (R (x t))) t) → ∀ t ∈ Icc 0 T, R (x t) = x t) :
    ∃ x : ℝ → E, ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, R (x t) = x t) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x (F (x t)) t) := by
  let v : ℝ → E → E := fun _ y ↦ F (R y)
  have hv_lip : ∀ t ∈ Icc 0 T, LipschitzWith (Lf * Lr) (v t) := fun _ _ ↦
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      simp only [v, NNReal.coe_mul]; rw [mul_assoc]
      exact (hLf.dist_le_mul (R y) (hR_mem y) (R z) (hR_mem z)).trans
        (mul_le_mul_of_nonneg_left (hR_lip.dist_le_mul y z) Lf.2)
  obtain ⟨x, hx_cont, hx_0, hx_dIcc, hx_dIoo, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (v := v) hT (fun _ ↦ continuousOn_const) hv_lip x₀
  have hx_ret := h_inv x hx_cont hx_0 hx_dIoo
  exact ⟨x, hx_cont, hx_0, hx_ret, fun t ht ↦ congrArg F (hx_ret t ht) ▸ hx_dIcc t ht,
    fun t ht ↦ congrArg F (hx_ret t (Ioo_subset_Icc_self ht)) ▸ hx_dIoo t ht⟩

/-- Global existence, uniqueness, simplex invariance, strict interior positivity of `E, I, R`
masses, and opinion hypercube invariance on `[0, T]` for the closed eight-equation macroscopic
SEIR--opinion ODE system. -/
theorem existsUnique_closedMacroSol_on_Icc {Lambda σE γ Bbar τ lamS : ℝ}
    {α : Compartment → Compartment → ℝ} (hLambda : 0 ≤ Lambda) (hσE : 0 ≤ σE) (hγ : 0 ≤ γ)
    (hBbar : 0 ≤ Bbar) (hτ : 0 < τ) (hlamS : 0 < lamS) (hα : ∀ J H, 0 ≤ α J H) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀_S : 0 ≤ x₀ 0) (hx₀_E : 0 < x₀ 1) (hx₀_I : 0 < x₀ 2)
    (hx₀_R : 0 < x₀ 3) (hx₀_sum : x₀ 0 + x₀ 1 + x₀ 2 + x₀ 3 = 1)
    (hx₀_op : ∀ j : Fin 4, x₀ (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
      ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, closedMacroMasses (x t) ∈ ODE.massSimplex Compartment 1) ∧
      (∀ t ∈ Icc 0 T, 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3) ∧
      (∀ t ∈ Icc 0 T, ∀ j : Fin 4, x t (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt x (closedMacroFieldExact Lambda σE γ Bbar τ lamS α (x t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T,
        HasDerivAt x (closedMacroFieldExact Lambda σE γ Bbar τ lamS α (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 8), ContinuousOn y (Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Icc 0 T, 0 < y t 1 ∧ 0 < y t 2 ∧ 0 < y t 3) →
        (∀ t ∈ Ioo 0 T,
          HasDerivAt y (closedMacroFieldExact Lambda σE γ Bbar τ lamS α (y t)) t) →
        EqOn y x (Icc 0 T) := by
  let ε₀ : ℝ := min (min (x₀ 1 * Real.exp (-σE * T)) (x₀ 2 * Real.exp (-γ * T))) (x₀ 3)
  have hε₀ : 0 < ε₀ :=
    lt_min (lt_min (mul_pos hx₀_E (Real.exp_pos _)) (mul_pos hx₀_I (Real.exp_pos _))) hx₀_R
  have hx₀_box : x₀ ∈ closedMacroBox := by
    rw [closedMacroBox_def]; refine ⟨fun j ↦ ⟨?_, ?_⟩, hx₀_op⟩
    · fin_cases j <;> first | exact hx₀_S | exact hx₀_E.le | exact hx₀_I.le | exact hx₀_R.le
    · fin_cases j <;> (dsimp; linarith)
  obtain ⟨Lf, hLf⟩ := lipschitzOnWith_closedMacroField Lambda σE γ Bbar τ α hlamS hε₀
  obtain ⟨x, hx_cont, hx_0, hx_ret, hx_dIcc, hx_dIoo⟩ :=
    exists_retractSol_on_Icc_of_inward closedMacroRetract lipschitzWith_closedMacroRetract
      closedMacroRetract_mem_closedMacroBox hLf hT x₀ fun x hx_c hx_a hx_d t ht ↦
        closedMacroRetract_eq_self (mem_closedMacroBox_of_retractSol hLf
          (closedMacroField_mass_sum_eq_zero Lambda σE γ Bbar τ lamS α ε₀)
          (fun y hy ↦ closedMacroField_mass_inward Bbar τ lamS α ε₀ hLambda hσE hγ
            (fun j ↦ (hy.1 j).1) hy.2)
          (fun y hy ↦ closedMacroField_opinion_inward_upper hLambda hσE hγ hBbar hτ hlamS hα
            hε₀.le (fun j ↦ (hy.1 j).1) hy.2)
          (fun y hy ↦ closedMacroField_opinion_inward_lower hLambda hσE hγ hBbar hτ hlamS hα
            hε₀.le (fun j ↦ (hy.1 j).1) hy.2)
          hx_c hx_d (hx_a ▸ hx₀_box) (hx_a ▸ hx₀_sum) t ht)
  have hx_box (t) (ht : t ∈ Icc 0 T) : x t ∈ closedMacroBox :=
    hx_ret t ht ▸ closedMacroRetract_mem_closedMacroBox (x t)
  have hx_low (t) (ht : t ∈ Icc 0 T) : ε₀ ≤ x t 1 ∧ ε₀ ≤ x t 2 ∧ ε₀ ≤ x t 3 := by
    obtain ⟨h1, h2, h3⟩ := closedMacroSol_mass_lower_bounds Bbar τ lamS α ε₀
      hLambda hσE hγ hx_cont hx_box hx_dIoo t ht
    rw [hx_0] at h1 h2 h3
    exact ⟨((min_le_left _ _).trans (min_le_left _ _)).trans h1,
      ((min_le_left _ _).trans (min_le_right _ _)).trans h2, (min_le_right _ _).trans h3⟩
  have hx_eq (t) (ht : t ∈ Icc 0 T) := closedMacroField_eq_of_ge Lambda σE γ Bbar τ lamS α
    (hx_low t ht).1 (hx_low t ht).2.1 (hx_low t ht).2.2
  have hx_dIoo' (t) (ht : t ∈ Ioo 0 T) :=
    (hx_dIoo t ht).congr_deriv (hx_eq t (Ioo_subset_Icc_self ht))
  have hx_sum (t) (ht : t ∈ Icc 0 T) : x t 0 + x t 1 + x t 2 + x t 3 = 1 := by
    have hst := closedMacroSol_mass_sum_eq_const Lambda σE γ Bbar τ lamS α ε₀ hx_cont hx_dIoo t ht
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hst
    change x t 0 + x t 1 + x t 2 + x t 3 = x 0 0 + x 0 1 + x 0 2 + x 0 3 at hst
    rw [hst, hx_0]; exact hx₀_sum
  refine ⟨x, hx_cont, hx_0, fun t ht ↦ ?_, fun t ht ↦
    ⟨hε₀.trans_le (hx_low t ht).1, hε₀.trans_le (hx_low t ht).2.1, hε₀.trans_le (hx_low t ht).2.2⟩,
    fun t ht ↦ (hx_box t ht).2, fun t ht ↦ (hx_dIcc t ht).congr_deriv (hx_eq t ht), hx_dIoo',
    fun y hy_cont hy_0 hy_pos hy_deriv ↦
      closedMacroSol_unique_on_Icc Lambda σE γ Bbar τ α hlamS hT x₀ hε₀
        hx_cont hx_0 hx_box hx_low hx_dIoo' hy_cont hy_0 hy_pos hy_deriv⟩
  rw [ODE.mem_massSimplex_iff]
  exact ⟨fun J ↦ ((hx_box t ht).1 (compartmentToFin J)).1,
    (sum_compartment_eq _).trans (hx_sum t ht)⟩

/-- Benchmark initial state vector in `EuclideanSpace ℝ (Fin 8)` with compartmental masses
`(7/10, 1/10, 1/10, 1/10)` and initial mean opinions `m₀ : Fin 4 → ℝ`. -/
noncomputable def section43InitState (m₀ : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![7 / 10, 1 / 10, 1 / 10, 1 / 10, m₀ 0, m₀ 1, m₀ 2, m₀ 3]
/-- Unfolded definition of `section43InitState`. -/
theorem section43InitState_def (m₀ : Fin 4 → ℝ) : section43InitState m₀ =
    WithLp.toLp 2 ![7 / 10, 1 / 10, 1 / 10, 1 / 10, m₀ 0, m₀ 1, m₀ 2, m₀ 3] := by rfl

/-- Non-vacuity witness for the closed eight-equation macroscopic ODE system on `[0, T]` for
arbitrary `Bbar ≥ 0`, `τ > 0`, and initial mean opinions `m₀ : Fin 4 → ℝ` in `[-1, 1]`, at the
benchmark epidemic and opinion parameters `Lambda = (4 / 10 / 4) * (1025 / 100) ^ 2`,
`σE = 1 / 2`, `γ = 1 / 12`, `lamS = (1 / 10) ^ 2 / 1`, and `α = fun _ _ ↦ 1`. -/
theorem section43MacroWitness {Bbar τ T : ℝ} (hBbar : 0 ≤ Bbar) (hτ : 0 < τ) (hT : 0 ≤ T)
    (m₀ : Fin 4 → ℝ) (hm₀ : ∀ j : Fin 4, m₀ j ∈ Icc (-1 : ℝ) 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
      ContinuousOn x (Icc 0 T) ∧ x 0 = section43InitState m₀ ∧
      (∀ t ∈ Icc 0 T, closedMacroMasses (x t) ∈ ODE.massSimplex Compartment 1) ∧
      (∀ t ∈ Icc 0 T, 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3) ∧
      (∀ t ∈ Icc 0 T, ∀ j : Fin 4, x t (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x
        (closedMacroFieldExact ((4 / 10 / 4) * (1025 / 100) ^ 2) (1 / 2) (1 / 12) Bbar τ
          ((1 / 10) ^ 2 / 1) (fun _ _ ↦ 1) (x t)) t) := by
  obtain ⟨x, hx_cont, hx_0, hx_sim, hx_pos, hx_op, -, hx_deriv, -⟩ :=
    existsUnique_closedMacroSol_on_Icc (Lambda := (4 / 10 / 4) * (1025 / 100) ^ 2)
      (σE := 1 / 2) (γ := 1 / 12) (lamS := (1 / 10) ^ 2 / 1) (α := fun _ _ ↦ 1)
      (by norm_num) (by norm_num) (by norm_num) hBbar hτ (by norm_num) (fun _ _ ↦ zero_le_one)
      hT (section43InitState m₀) (by simp only [section43InitState_def]; norm_num)
      (by simp only [section43InitState_def]; norm_num)
      (by simp only [section43InitState_def]; norm_num)
      (by simp only [section43InitState_def]; norm_num)
      (by simp only [section43InitState_def]; norm_num)
      (fun j ↦ by fin_cases j <;> simpa [section43InitState_def] using hm₀ _)
  exact ⟨x, hx_cont, hx_0, hx_sim, hx_pos, hx_op, hx_deriv⟩

/-- Concrete benchmark non-vacuity witness on `[0, 40]` with initial masses
`(7/10, 1/10, 1/10, 1/10)` and initial mean opinions `(-1/2, -1/2, 1/2, 1/2)`. -/
theorem section43MacroWitness_setting1b :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
      ContinuousOn x (Icc 0 40) ∧ x 0 = section43InitState ![-1 / 2, -1 / 2, 1 / 2, 1 / 2] ∧
      (∀ t ∈ Icc 0 40, closedMacroMasses (x t) ∈ ODE.massSimplex Compartment 1) ∧
      (∀ t ∈ Icc 0 40, 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3) ∧
      (∀ t ∈ Icc 0 40, ∀ j : Fin 4, x t (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Ioo 0 40, HasDerivAt x
        (closedMacroFieldExact ((4 / 10 / 4) * (1025 / 100) ^ 2) (1 / 2) (1 / 12) 1 1
          ((1 / 10) ^ 2 / 1) (fun _ _ ↦ 1) (x t)) t) :=
  section43MacroWitness zero_le_one zero_lt_one (by norm_num)
    ![-1 / 2, -1 / 2, 1 / 2, 1 / 2] fun j ↦ by fin_cases j <;> simp <;> norm_num

/-- Concrete benchmark non-vacuity witness on `[0, 40]` with initial masses
`(7/10, 1/10, 1/10, 1/10)` and positive initial mean opinions `(1/2, 1/2, 1/2, 1/2)`. -/
theorem section43MacroWitness_setting2b :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
      ContinuousOn x (Icc 0 40) ∧ x 0 = section43InitState ![1 / 2, 1 / 2, 1 / 2, 1 / 2] ∧
      (∀ t ∈ Icc 0 40, closedMacroMasses (x t) ∈ ODE.massSimplex Compartment 1) ∧
      (∀ t ∈ Icc 0 40, 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3) ∧
      (∀ t ∈ Icc 0 40, ∀ j : Fin 4, x t (Fin.natAdd 4 j) ∈ Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Ioo 0 40, HasDerivAt x
        (closedMacroFieldExact ((4 / 10 / 4) * (1025 / 100) ^ 2) (1 / 2) (1 / 12) 1 1
          ((1 / 10) ^ 2 / 1) (fun _ _ ↦ 1) (x t)) t) :=
  section43MacroWitness zero_le_one zero_lt_one (by norm_num)
    ![1 / 2, 1 / 2, 1 / 2, 1 / 2] fun j ↦ by fin_cases j <;> simp <;> norm_num

end WellPosedness

end Papers.arxiv_2605_14139
