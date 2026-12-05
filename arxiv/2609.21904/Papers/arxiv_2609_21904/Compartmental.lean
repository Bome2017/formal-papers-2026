module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ligia Liani Barz, José Rafael Santos Furlanetto, and Fernando Deeke Sasse, "Compartmental
Epidemiological Models: Discussing Fundamental Elements via the SIR Model", arXiv:2609.21904,
https://arxiv.org/abs/2609.21904 (Letters in Biomathematics 13(3), 224-242 (2026)).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Compartmental Mass Balance and Basic SIR Dynamics

This module formalizes the foundational compartmental mass-balance framework and basic
continuous- and discrete-time SIR formulations, together with the exponential waiting-time
justification for linear recovery flows.

1. **General compartmental mass balance**: for any finite compartment index set `ι` and pairwise
   transition flow matrix `Φ : ι → ι → ℝ`, the input-minus-output drift
   `massBalanceDrift Φ i = ∑ j, Φ j i - ∑ j, Φ i j` has vanishing coordinate sum
   (`sum_massBalanceDrift_eq_zero`), yielding exact total-population conservation
   both for continuous-time trajectories (`massBalance_continuous_conservation`)
   and for Euler-type discrete recurrences (`massBalance_discrete_conservation`).
2. **Canonical 3-compartment SIR phase space**: `SIRState` represents `(S, I, R)`
   states in `ℝ³` with total population `SIRState.totalPop`, nonnegativity `SIRState.IsNonneg`,
   simplex membership `SIRState.InSimplex`, and a bundled equivalence
   `Papers.arxiv_2609_21904.sirStateEquivEuclid : SIRState ≃ EuclideanSpace ℝ (Fin 3)` identifying
   `SIRState.InSimplex N` with `ODE.massSimplex (Fin 3) N`.
3. **Continuous and discrete flow-balance SIR systems**: `IsContinuousFlowSIR`,
   `Papers.arxiv_2609_21904.sirFlowMatrix`, `Papers.arxiv_2609_21904.discreteFlowSIRStep`, and
   `Papers.arxiv_2609_21904.unitFlowSIRStep` formulate the general flow-balance SIR ODEs and Euler
   difference schemes, proving direct reduction to general compartmental mass balance and exact
   conservation of total population.
4. **Linear infection/recovery flows and exponential waiting-time recovery**:
   `Papers.arxiv_2609_21904.linearInfectionFlow`, `Papers.arxiv_2609_21904.linearRecoveryFlow`,
   `IsLinearContinuousSIR`, and `linearDiscreteSIRStep` capture
   the linear force-of-infection and constant-rate recovery specialization, while
   `Papers.arxiv_2609_21904.recoveryDensity_eq`, `Papers.arxiv_2609_21904.recoverySurvivalProb_eq`,
   `Papers.arxiv_2609_21904.recoveryMeanTime_eq`, `Papers.arxiv_2609_21904.recoveryStepProb_eq`,
   `Papers.arxiv_2609_21904.recoveryStepProb_sub_linear_bounds`,
   `recoveryStepProb_hasDerivAt_zero`, `recoveryStepProb_isBigO`,
   `Papers.arxiv_2609_21904.expectedRecoveries_hasDerivAt_zero`, and
   `expectedRecoveries_approx_bound` formalize the exponential recovery waiting
   time and its small-step first-order linear approximation.

## Main declarations

- `massBalanceDrift`, `sum_massBalanceDrift_eq_zero`,
  `massBalanceField`, `massBalance_continuous_conservation`,
  `massBalance_discrete_conservation`: finite-compartment mass-balance drift,
  zero-sum conservation, and continuous/discrete total-mass conservation.
- `Papers.arxiv_2609_21904.SIRState`, `Papers.arxiv_2609_21904.SIRState.totalPop`,
  `Papers.arxiv_2609_21904.SIRState.IsNonneg`, `Papers.arxiv_2609_21904.SIRState.InSimplex`,
  `Papers.arxiv_2609_21904.toEuclid`, `Papers.arxiv_2609_21904.ofEuclid`,
  `sirStateEquivEuclid`, `inSimplex_iff_mem_massSimplex`:
  3-compartment SIR state space and identification with `EuclideanSpace ℝ (Fin 3)` and
  `ODE.massSimplex (Fin 3) N`.
- `Papers.arxiv_2609_21904.sirFlowMatrix`, `Papers.arxiv_2609_21904.IsContinuousFlowSIR`,
  `Papers.arxiv_2609_21904.IsContinuousFlowSIR.totalPop_eq_const`,
  `IsContinuousFlowSIR.totalPop_eq_of_mem`: continuous flow-balance SIR ODEs,
  mass-balance flow-matrix embedding, and total-population conservation.
- `Papers.arxiv_2609_21904.discreteFlowSIRStep`, `Papers.arxiv_2609_21904.unitFlowSIRStep`,
  `totalPop_discreteFlowSIRStep`, `totalPop_unitFlowSIRStep`,
  `totalPop_discreteFlowSIR_rec`: Euler-step and unit-step discrete SIR maps and
  recurrence conservation.
- `Papers.arxiv_2609_21904.linearInfectionFlow`, `Papers.arxiv_2609_21904.linearRecoveryFlow`,
  `Papers.arxiv_2609_21904.IsLinearContinuousSIR`, `Papers.arxiv_2609_21904.linearDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.linearDiscreteSIRStep_S_eq_one_sub`,
  `inSimplex_linearDiscreteSIRStep`: linear force-of-infection and recovery flows
  in continuous and discrete time.
- `Papers.arxiv_2609_21904.recoveryDensity_eq`, `Papers.arxiv_2609_21904.recoverySurvivalProb_eq`,
  `Papers.arxiv_2609_21904.recoveryMeanTime_eq`, `Papers.arxiv_2609_21904.recoveryStepProb_eq`,
  `Papers.arxiv_2609_21904.recoveryStepProb_sub_linear_bounds`,
  `recoveryStepProb_hasDerivAt_zero`, `recoveryStepProb_isBigO`,
  `Papers.arxiv_2609_21904.expectedRecoveries_hasDerivAt_zero`,
  `expectedRecoveries_approx_bound`: exponential recovery waiting-time density,
  survival probability, mean duration, step recovery probability, and small-step linear
  approximation bounds.

## Source correspondence

- Source preprint: `arXiv:2609.21904` (Barz, Furlanetto, Sasse, 2026), Sections 3–4.
- `\label{sec_compartmental}`: `Papers.arxiv_2609_21904.massBalanceDrift`,
  `sum_massBalanceDrift_eq_zero`, `massBalanceField`,
  `Papers.arxiv_2609_21904.massBalance_continuous_conservation`,
  `Papers.arxiv_2609_21904.massBalance_discrete_conservation`.
- `\label{sec_SIR_basic}`: `SIRState`, `SIRState.totalPop`,
  `Papers.arxiv_2609_21904.SIRState.IsNonneg`, `Papers.arxiv_2609_21904.SIRState.InSimplex`,
  `sirStateEquivEuclid`, `inSimplex_iff_mem_massSimplex`.
- `\label{eq-continua1}`, `\label{continua2}`, `\label{eq-continua3}`, `\label{eq-ed4}`:
  `Papers.arxiv_2609_21904.IsContinuousFlowSIR`, `Papers.arxiv_2609_21904.sirFlowMatrix`,
  `Papers.arxiv_2609_21904.IsContinuousFlowSIR.totalPop_eq_const`,
  `Papers.arxiv_2609_21904.IsContinuousFlowSIR.totalPop_eq_of_mem`.
- `\label{eq_discreta1}`: `Papers.arxiv_2609_21904.discreteFlowSIRStep`,
  `Papers.arxiv_2609_21904.totalPop_discreteFlowSIRStep`,
  `Papers.arxiv_2609_21904.totalPop_discreteFlowSIR_rec`.
- `\label{eq_discreta2a}`, `\label{eq_discreta2b}`, `\label{eq_discreta2c}`:
  `Papers.arxiv_2609_21904.unitFlowSIRStep`, `Papers.arxiv_2609_21904.unitFlowSIRStep_S`,
  `Papers.arxiv_2609_21904.unitFlowSIRStep_I`, `Papers.arxiv_2609_21904.unitFlowSIRStep_R`,
  `Papers.arxiv_2609_21904.totalPop_unitFlowSIRStep`.
- `\label{eq-mbe1}`, `\label{eq-mbe7}`: `Papers.arxiv_2609_21904.linearInfectionFlow`,
  `Papers.arxiv_2609_21904.linearRecoveryFlow`.
- `\label{eq-exp1}`: `Papers.arxiv_2609_21904.recoveryDensity_eq`.
- `\label{eq-exp2}`: `Papers.arxiv_2609_21904.recoverySurvivalProb_eq`,
  `Papers.arxiv_2609_21904.recoveryMeanTime_eq`.
- `\label{eq-exp3b}`: `Papers.arxiv_2609_21904.recoveryStepProb_eq`,
  `Papers.arxiv_2609_21904.recoveryStepProb_sub_linear_bounds`,
  `Papers.arxiv_2609_21904.recoveryStepProb_hasDerivAt_zero`,
  `Papers.arxiv_2609_21904.recoveryStepProb_isBigO`.
- `\label{eq-exp3c}`: `Papers.arxiv_2609_21904.expectedRecoveries_hasDerivAt_zero`,
  `Papers.arxiv_2609_21904.expectedRecoveries_approx_bound`.
- `\label{eq-continua1b}`, `\label{eq-continua2b}`, `\label{eq-continua3b}`:
  `Papers.arxiv_2609_21904.IsLinearContinuousSIR`,
  `Papers.arxiv_2609_21904.IsLinearContinuousSIR.totalPop_eq_const`,
  `Papers.arxiv_2609_21904.IsLinearContinuousSIR.totalPop_eq_of_mem`.
- `\label{eq_discreta3a}`, `\label{eq_discreta3b}`, `\label{eq_discreta3c}`:
  `linearDiscreteSIRStep`, `linearDiscreteSIRStep_S`,
  `linearDiscreteSIRStep_I`, `linearDiscreteSIRStep_R`,
  `Papers.arxiv_2609_21904.linearDiscreteSIRStep_S_eq_one_sub`,
  `Papers.arxiv_2609_21904.totalPop_linearDiscreteSIRStep`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2609_21904

/-! ## General Compartmental Mass Balance -/

section MassBalance

variable {ι : Type*} [Fintype ι]

/-- Net compartmental mass-balance drift in compartment `i` for pairwise transition flows
`Φ : ι → ι → ℝ`, defined as total inflow `∑ j, Φ j i` minus total outflow `∑ j, Φ i j`. -/
def massBalanceDrift (Φ : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j, Φ j i - ∑ j, Φ i j

/-- Defining equality for `Epidemiology.SIR.massBalanceDrift`. -/
theorem massBalanceDrift_def (Φ : ι → ι → ℝ) :
    massBalanceDrift Φ = fun i ↦ ∑ j, Φ j i - ∑ j, Φ i j := rfl

/-- Coordinate evaluation of `Epidemiology.SIR.massBalanceDrift` as inflow minus outflow. -/
@[simp, grind =]
theorem massBalanceDrift_apply (Φ : ι → ι → ℝ) (i : ι) :
    massBalanceDrift Φ i = ∑ j, Φ j i - ∑ j, Φ i j := rfl

/-- The sum of compartmental mass-balance drifts over all compartments vanishes identically for
every pairwise flow matrix `Φ`. -/
theorem sum_massBalanceDrift_eq_zero (Φ : ι → ι → ℝ) :
    ∑ i : ι, massBalanceDrift Φ i = 0 := by
  simp only [massBalanceDrift_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

/-- The compartmental mass-balance vector field in `EuclideanSpace ℝ ι` associated with a
pairwise flow matrix `Φ : ι → ι → ℝ`. -/
def massBalanceField (Φ : ι → ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (massBalanceDrift Φ)

/-- Defining equality for `Epidemiology.SIR.massBalanceField`. -/
theorem massBalanceField_def (Φ : ι → ι → ℝ) :
    massBalanceField Φ = WithLp.toLp 2 (massBalanceDrift Φ) := rfl

/-- Coordinate evaluation of `Epidemiology.SIR.massBalanceField`. -/
@[simp, grind =]
theorem massBalanceField_apply (Φ : ι → ι → ℝ) (i : ι) :
    massBalanceField Φ i = massBalanceDrift Φ i := rfl

/-- The coordinate sum of `Epidemiology.SIR.massBalanceField Φ` vanishes identically. -/
theorem sum_massBalanceField_eq_zero (Φ : ι → ι → ℝ) :
    ∑ i : ι, massBalanceField Φ i = 0 :=
  sum_massBalanceDrift_eq_zero Φ

/-- **Continuous-time compartmental mass conservation**: any continuous trajectory
`x : ℝ → EuclideanSpace ℝ ι` on `[a, b]` whose derivative on `(a, b)` equals
`massBalanceField (Φ t)` conserves total population `∑ i, x t i = ∑ i, x a i` on `[a, b]`. -/
theorem massBalance_continuous_conservation {Φ : ℝ → ι → ι → ℝ} {a b : ℝ}
    {x : ℝ → EuclideanSpace ℝ ι}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (massBalanceField (Φ t)) t) :
    ∀ t ∈ Icc a b, ∑ i, x t i = ∑ i, x a i :=
  ODE.sum_eq_const_of_sum_deriv_eq_zero hx_cont hx_deriv fun t _ ↦
    sum_massBalanceField_eq_zero (Φ t)

/-- **Discrete-time compartmental mass conservation**: any sequence `x : ℕ → ι → ℝ` updated by
`x (n + 1) i = x n i + Δt * massBalanceDrift (Φ n) i` conserves total population
`∑ i, x n i = ∑ i, x 0 i` for all `n : ℕ`. -/
theorem massBalance_discrete_conservation {Φ : ℕ → ι → ι → ℝ} {Δt : ℝ} {x : ℕ → ι → ℝ}
    (hstep : ∀ n i, x (n + 1) i = x n i + Δt * massBalanceDrift (Φ n) i) :
    ∀ n, ∑ i, x n i = ∑ i, x 0 i := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    calc ∑ i, x (n + 1) i
      _ = ∑ i, (x n i + Δt * massBalanceDrift (Φ n) i) :=
        Finset.sum_congr rfl fun i _ ↦ hstep n i
      _ = ∑ i, x n i + Δt * ∑ i, massBalanceDrift (Φ n) i := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i, x 0 i := by rw [ih, sum_massBalanceDrift_eq_zero, mul_zero, add_zero]

end MassBalance

/-! ## Canonical 3-Compartment SIR Phase Space -/

section PhaseSpace

/-- A state `(S, I, R) ∈ ℝ³` of the three-compartment SIR model recording the susceptible,
infectious, and recovered compartment populations. -/
@[ext]
structure SIRState where
  /-- Number (or proportion) of susceptible individuals. -/
  S : ℝ
  /-- Number (or proportion) of infectious individuals. -/
  I : ℝ
  /-- Number (or proportion) of recovered individuals. -/
  R : ℝ

namespace SIRState

/-- Total population `x.S + x.I + x.R` of an SIR state. -/
def totalPop (x : SIRState) : ℝ :=
  x.S + x.I + x.R

/-- Defining equality for `Epidemiology.SIR.SIRState.totalPop`. -/
theorem totalPop_def (x : SIRState) : x.totalPop = x.S + x.I + x.R := rfl

/-- Total population of an explicitly constructed SIR state `⟨S, I, R⟩`. -/
@[simp, grind =]
theorem totalPop_mk (S I R : ℝ) : (⟨S, I, R⟩ : SIRState).totalPop = S + I + R := rfl

/-- Componentwise nonnegativity predicate `0 ≤ x.S ∧ 0 ≤ x.I ∧ 0 ≤ x.R` on `SIRState`. -/
def IsNonneg (x : SIRState) : Prop :=
  0 ≤ x.S ∧ 0 ≤ x.I ∧ 0 ≤ x.R

/-- Characterization of `Epidemiology.SIR.SIRState.IsNonneg`. -/
@[simp, grind =]
theorem isNonneg_iff (x : SIRState) : x.IsNonneg ↔ 0 ≤ x.S ∧ 0 ≤ x.I ∧ 0 ≤ x.R := Iff.rfl

/-- A nonnegative SIR state has nonnegative total population. -/
theorem IsNonneg.totalPop_nonneg {x : SIRState} (hx : x.IsNonneg) : 0 ≤ x.totalPop := by
  rw [totalPop_def]
  linarith [hx.1, hx.2.1, hx.2.2]

/-- Membership of an SIR state `x` in the closed population simplex of total population `N`:
all three compartments are nonnegative and sum to `N`. -/
def InSimplex (N : ℝ) (x : SIRState) : Prop :=
  x.IsNonneg ∧ x.totalPop = N

/-- Characterization of `Epidemiology.SIR.SIRState.InSimplex`. -/
@[simp, grind =]
theorem inSimplex_iff (N : ℝ) (x : SIRState) : x.InSimplex N ↔ x.IsNonneg ∧ x.totalPop = N :=
  Iff.rfl

/-- Nonnegativity of the susceptible compartment for states in `SIRState.InSimplex N`. -/
theorem InSimplex.S_nonneg {N : ℝ} {x : SIRState} (hx : x.InSimplex N) : 0 ≤ x.S := hx.1.1

/-- Nonnegativity of the infectious compartment for states in `SIRState.InSimplex N`. -/
theorem InSimplex.I_nonneg {N : ℝ} {x : SIRState} (hx : x.InSimplex N) : 0 ≤ x.I := hx.1.2.1

/-- Nonnegativity of the recovered compartment for states in `SIRState.InSimplex N`. -/
theorem InSimplex.R_nonneg {N : ℝ} {x : SIRState} (hx : x.InSimplex N) : 0 ≤ x.R := hx.1.2.2

/-- Total population equality for states in `SIRState.InSimplex N`. -/
theorem InSimplex.totalPop_eq {N : ℝ} {x : SIRState} (hx : x.InSimplex N) : x.totalPop = N := hx.2

/-- If `x` lies in `SIRState.InSimplex N`, then `0 ≤ N`. -/
theorem InSimplex.nonneg_total {N : ℝ} {x : SIRState} (hx : x.InSimplex N) : 0 ≤ N :=
  hx.2 ▸ hx.1.totalPop_nonneg

/-- Upper bound `x.S ≤ N` for states in `SIRState.InSimplex N`. -/
theorem InSimplex.S_le {N : ℝ} {x : SIRState} (hx : x.InSimplex N) : x.S ≤ N := by
  have htot := hx.2
  rw [totalPop_def] at htot
  linarith [hx.1.2.1, hx.1.2.2]

/-- Upper bound `x.I ≤ N` for states in `SIRState.InSimplex N`. -/
theorem InSimplex.I_le {N : ℝ} {x : SIRState} (hx : x.InSimplex N) : x.I ≤ N := by
  have htot := hx.2
  rw [totalPop_def] at htot
  linarith [hx.1.1, hx.1.2.2]

/-- Upper bound `x.R ≤ N` for states in `SIRState.InSimplex N`. -/
theorem InSimplex.R_le {N : ℝ} {x : SIRState} (hx : x.InSimplex N) : x.R ≤ N := by
  have htot := hx.2
  rw [totalPop_def] at htot
  linarith [hx.1.1, hx.1.2.1]

end SIRState

/-- Embed an `SIRState` into `EuclideanSpace ℝ (Fin 3)` as `(S, I, R)`. -/
def toEuclid (x : SIRState) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    match i with
    | ⟨0, _⟩ => x.S
    | ⟨1, _⟩ => x.I
    | ⟨2, _⟩ => x.R

/-- Defining equality for `Epidemiology.SIR.toEuclid`. -/
theorem toEuclid_def (x : SIRState) :
    toEuclid x = WithLp.toLp 2 (fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => x.S
      | ⟨1, _⟩ => x.I
      | ⟨2, _⟩ => x.R) := rfl

/-- Coordinate `0` of `toEuclid x` is `x.S`. -/
@[simp, grind =]
theorem toEuclid_apply_zero (x : SIRState) : toEuclid x 0 = x.S := rfl

/-- Coordinate `1` of `toEuclid x` is `x.I`. -/
@[simp, grind =]
theorem toEuclid_apply_one (x : SIRState) : toEuclid x 1 = x.I := rfl

/-- Coordinate `2` of `toEuclid x` is `x.R`. -/
@[simp, grind =]
theorem toEuclid_apply_two (x : SIRState) : toEuclid x 2 = x.R := rfl

/-- Recover an `SIRState` from a vector `v : EuclideanSpace ℝ (Fin 3)`. -/
def ofEuclid (v : EuclideanSpace ℝ (Fin 3)) : SIRState :=
  ⟨v 0, v 1, v 2⟩

/-- Defining equality for `Epidemiology.SIR.ofEuclid`. -/
theorem ofEuclid_def (v : EuclideanSpace ℝ (Fin 3)) : ofEuclid v = ⟨v 0, v 1, v 2⟩ := rfl

/-- The `S`-component of `ofEuclid v` is `v 0`. -/
@[simp, grind =]
theorem ofEuclid_S (v : EuclideanSpace ℝ (Fin 3)) : (ofEuclid v).S = v 0 := rfl

/-- The `I`-component of `ofEuclid v` is `v 1`. -/
@[simp, grind =]
theorem ofEuclid_I (v : EuclideanSpace ℝ (Fin 3)) : (ofEuclid v).I = v 1 := rfl

/-- The `R`-component of `ofEuclid v` is `v 2`. -/
@[simp, grind =]
theorem ofEuclid_R (v : EuclideanSpace ℝ (Fin 3)) : (ofEuclid v).R = v 2 := rfl

/-- The coordinate sum of `toEuclid x` equals `x.totalPop`. -/
theorem sum_toEuclid (x : SIRState) : ∑ i : Fin 3, toEuclid x i = x.totalPop := by
  simp [Fin.sum_univ_three, SIRState.totalPop_def]

/-- Bundled equivalence between `SIRState` and `EuclideanSpace ℝ (Fin 3)`. -/
def sirStateEquivEuclid : SIRState ≃ EuclideanSpace ℝ (Fin 3) where
  toFun := toEuclid
  invFun := ofEuclid
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

/-- Evaluation of `Epidemiology.SIR.sirStateEquivEuclid`. -/
@[simp, grind =]
theorem sirStateEquivEuclid_apply (x : SIRState) : sirStateEquivEuclid x = toEuclid x := rfl

/-- Evaluation of the inverse of `Epidemiology.SIR.sirStateEquivEuclid`. -/
@[simp, grind =]
theorem sirStateEquivEuclid_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    sirStateEquivEuclid.symm v = ofEuclid v := rfl

/-- Nonnegativity of `x : SIRState` corresponds to membership of `sirStateEquivEuclid x` in
`ODE.nonnegOrthant (Fin 3)`. -/
theorem isNonneg_iff_mem_nonnegOrthant (x : SIRState) :
    x.IsNonneg ↔ sirStateEquivEuclid x ∈ ODE.nonnegOrthant (Fin 3) := by
  rw [SIRState.isNonneg_iff, ODE.mem_nonnegOrthant_iff, sirStateEquivEuclid_apply]
  constructor
  · rintro ⟨hS, hI, hR⟩ i
    fin_cases i
    · exact hS
    · exact hI
    · exact hR
  · intro h
    exact ⟨h 0, h 1, h 2⟩

/-- Simplex membership `x.InSimplex N` corresponds to membership of `sirStateEquivEuclid x` in
`ODE.massSimplex (Fin 3) N`. -/
theorem inSimplex_iff_mem_massSimplex (N : ℝ) (x : SIRState) :
    x.InSimplex N ↔ sirStateEquivEuclid x ∈ ODE.massSimplex (Fin 3) N := by
  rw [SIRState.inSimplex_iff, ODE.mem_massSimplex_iff, ← ODE.mem_nonnegOrthant_iff,
    ← isNonneg_iff_mem_nonnegOrthant, sirStateEquivEuclid_apply, sum_toEuclid]

end PhaseSpace

/-! ## Continuous Flow-Balance SIR System -/

section ContinuousFlowSIR

/-- Pairwise transition flow matrix on `Fin 3` encoding the SIR flows `0 → 1` of magnitude `ΦSI`
and `1 → 2` of magnitude `ΦIR`, with all other pairwise transitions equal to `0`. -/
def sirFlowMatrix (ΦSI ΦIR : ℝ) : Fin 3 → Fin 3 → ℝ
  | ⟨0, _⟩, ⟨1, _⟩ => ΦSI
  | ⟨1, _⟩, ⟨2, _⟩ => ΦIR
  | _, _ => 0

/-- Defining characterization of `Epidemiology.SIR.sirFlowMatrix`. -/
theorem sirFlowMatrix_def (ΦSI ΦIR : ℝ) (i j : Fin 3) :
    sirFlowMatrix ΦSI ΦIR i j =
      match i, j with
      | ⟨0, _⟩, ⟨1, _⟩ => ΦSI
      | ⟨1, _⟩, ⟨2, _⟩ => ΦIR
      | _, _ => 0 := rfl

/-- The `(0, 1)` entry of `sirFlowMatrix ΦSI ΦIR` is `ΦSI`. -/
@[simp, grind =]
theorem sirFlowMatrix_zero_one (ΦSI ΦIR : ℝ) : sirFlowMatrix ΦSI ΦIR 0 1 = ΦSI := rfl

/-- The `(1, 2)` entry of `sirFlowMatrix ΦSI ΦIR` is `ΦIR`. -/
@[simp, grind =]
theorem sirFlowMatrix_one_two (ΦSI ΦIR : ℝ) : sirFlowMatrix ΦSI ΦIR 1 2 = ΦIR := rfl

/-- The susceptible compartment drift induced by `sirFlowMatrix ΦSI ΦIR` is `-ΦSI`. -/
theorem massBalanceDrift_sirFlowMatrix_zero (ΦSI ΦIR : ℝ) :
    massBalanceDrift (sirFlowMatrix ΦSI ΦIR) 0 = -ΦSI := by
  simp only [massBalanceDrift_apply, Fin.sum_univ_three]
  change (0 + 0 + 0) - (0 + ΦSI + 0) = -ΦSI
  ring

/-- The infectious compartment drift induced by `sirFlowMatrix ΦSI ΦIR` is `ΦSI - ΦIR`. -/
theorem massBalanceDrift_sirFlowMatrix_one (ΦSI ΦIR : ℝ) :
    massBalanceDrift (sirFlowMatrix ΦSI ΦIR) 1 = ΦSI - ΦIR := by
  simp only [massBalanceDrift_apply, Fin.sum_univ_three]
  change (ΦSI + 0 + 0) - (0 + 0 + ΦIR) = ΦSI - ΦIR
  ring

/-- The recovered compartment drift induced by `sirFlowMatrix ΦSI ΦIR` is `ΦIR`. -/
theorem massBalanceDrift_sirFlowMatrix_two (ΦSI ΦIR : ℝ) :
    massBalanceDrift (sirFlowMatrix ΦSI ΦIR) 2 = ΦIR := by
  simp only [massBalanceDrift_apply, Fin.sum_univ_three]
  change (0 + ΦIR + 0) - (0 + 0 + 0) = ΦIR
  ring

/-- Coordinate `0` of `massBalanceField (sirFlowMatrix ΦSI ΦIR)` equals `-ΦSI`. -/
theorem massBalanceField_sirFlowMatrix_zero (ΦSI ΦIR : ℝ) :
    massBalanceField (sirFlowMatrix ΦSI ΦIR) 0 = -ΦSI :=
  massBalanceDrift_sirFlowMatrix_zero ΦSI ΦIR

/-- Coordinate `1` of `massBalanceField (sirFlowMatrix ΦSI ΦIR)` equals `ΦSI - ΦIR`. -/
theorem massBalanceField_sirFlowMatrix_one (ΦSI ΦIR : ℝ) :
    massBalanceField (sirFlowMatrix ΦSI ΦIR) 1 = ΦSI - ΦIR :=
  massBalanceDrift_sirFlowMatrix_one ΦSI ΦIR

/-- Coordinate `2` of `massBalanceField (sirFlowMatrix ΦSI ΦIR)` equals `ΦIR`. -/
theorem massBalanceField_sirFlowMatrix_two (ΦSI ΦIR : ℝ) :
    massBalanceField (sirFlowMatrix ΦSI ΦIR) 2 = ΦIR :=
  massBalanceDrift_sirFlowMatrix_two ΦSI ΦIR

/-- The SIR mass-balance field `massBalanceField (sirFlowMatrix ΦSI ΦIR)` coincides with
`toEuclid ⟨-ΦSI, ΦSI - ΦIR, ΦIR⟩`. -/
theorem massBalanceField_sirFlowMatrix_eq_toEuclid (ΦSI ΦIR : ℝ) :
    massBalanceField (sirFlowMatrix ΦSI ΦIR) = toEuclid ⟨-ΦSI, ΦSI - ΦIR, ΦIR⟩ := by
  ext i
  fin_cases i
  · exact massBalanceField_sirFlowMatrix_zero ΦSI ΦIR
  · exact massBalanceField_sirFlowMatrix_one ΦSI ΦIR
  · exact massBalanceField_sirFlowMatrix_two ΦSI ΦIR

/-- A triple of trajectories `(S, I, R)` solves the continuous-time flow-balance SIR system on
`[a, b]` with flows `ΦSI` and `ΦIR` if each compartment is continuous on `Icc a b` and satisfies
`S' = -ΦSI`, `I' = ΦSI - ΦIR`, and `R' = ΦIR` at every interior point `t ∈ Ioo a b`. -/
def IsContinuousFlowSIR (ΦSI ΦIR : ℝ → ℝ) (a b : ℝ) (S I R : ℝ → ℝ) : Prop :=
  ContinuousOn S (Icc a b) ∧ ContinuousOn I (Icc a b) ∧ ContinuousOn R (Icc a b) ∧
    ∀ t ∈ Ioo a b,
      HasDerivAt S (-ΦSI t) t ∧ HasDerivAt I (ΦSI t - ΦIR t) t ∧ HasDerivAt R (ΦIR t) t

/-- Defining characterization of `Epidemiology.SIR.IsContinuousFlowSIR`. -/
theorem isContinuousFlowSIR_def (ΦSI ΦIR : ℝ → ℝ) (a b : ℝ) (S I R : ℝ → ℝ) :
    IsContinuousFlowSIR ΦSI ΦIR a b S I R ↔
      ContinuousOn S (Icc a b) ∧ ContinuousOn I (Icc a b) ∧ ContinuousOn R (Icc a b) ∧
        ∀ t ∈ Ioo a b,
          HasDerivAt S (-ΦSI t) t ∧ HasDerivAt I (ΦSI t - ΦIR t) t ∧ HasDerivAt R (ΦIR t) t :=
  Iff.rfl

/-- The Euclidean-space embedding `t ↦ toEuclid ⟨S t, I t, R t⟩` of a continuous flow-balance
SIR solution is continuous on `Icc a b`. -/
theorem IsContinuousFlowSIR.continuousOn_toEuclid {ΦSI ΦIR : ℝ → ℝ} {a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsContinuousFlowSIR ΦSI ΦIR a b S I R) :
    ContinuousOn (fun s ↦ toEuclid ⟨S s, I s, R s⟩) (Icc a b) := by
  have hpi : ContinuousOn
      (fun s (i : Fin 3) ↦
        match i with
        | ⟨0, _⟩ => S s
        | ⟨1, _⟩ => I s
        | ⟨2, _⟩ => R s) (Icc a b) := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn hpi

/-- On `Ioo a b`, the Euclidean-space embedding `t ↦ toEuclid ⟨S t, I t, R t⟩` of a continuous
flow-balance SIR solution satisfies the general compartmental mass-balance ODE with flow matrix
`sirFlowMatrix (ΦSI t) (ΦIR t)`. -/
theorem IsContinuousFlowSIR.hasDerivAt_toEuclid {ΦSI ΦIR : ℝ → ℝ} {a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsContinuousFlowSIR ΦSI ΦIR a b S I R) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s ↦ toEuclid ⟨S s, I s, R s⟩)
      (massBalanceField (sirFlowMatrix (ΦSI t) (ΦIR t))) t := by
  have hpi : HasDerivAt
      (fun s (i : Fin 3) ↦
        match i with
        | ⟨0, _⟩ => S s
        | ⟨1, _⟩ => I s
        | ⟨2, _⟩ => R s)
      (massBalanceDrift (sirFlowMatrix (ΦSI t) (ΦIR t))) t := by
    rw [hasDerivAt_pi]
    intro i
    have hdt := h.2.2.2 t ht
    fin_cases i
    · change HasDerivAt S (massBalanceDrift (sirFlowMatrix (ΦSI t) (ΦIR t)) 0) t
      rw [massBalanceDrift_sirFlowMatrix_zero]
      exact hdt.1
    · change HasDerivAt I (massBalanceDrift (sirFlowMatrix (ΦSI t) (ΦIR t)) 1) t
      rw [massBalanceDrift_sirFlowMatrix_one]
      exact hdt.2.1
    · change HasDerivAt R (massBalanceDrift (sirFlowMatrix (ΦSI t) (ΦIR t)) 2) t
      rw [massBalanceDrift_sirFlowMatrix_two]
      exact hdt.2.2
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt t hpi

/-- **Total-population conservation for continuous flow-balance SIR solutions** anchored at the
left endpoint `a`: `S t + I t + R t = S a + I a + R a` for every `t ∈ Icc a b`. -/
theorem IsContinuousFlowSIR.totalPop_eq_const {ΦSI ΦIR : ℝ → ℝ} {a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsContinuousFlowSIR ΦSI ΦIR a b S I R) :
    ∀ t ∈ Icc a b, S t + I t + R t = S a + I a + R a := by
  intro t ht
  have hcons := massBalance_continuous_conservation h.continuousOn_toEuclid
    (fun s hs ↦ h.hasDerivAt_toEuclid hs) t ht
  simpa [Fin.sum_univ_three] using hcons

/-- **Total-population conservation for continuous flow-balance SIR solutions** anchored at an
arbitrary reference time `t₀ ∈ Icc a b`: `S t + I t + R t = S t₀ + I t₀ + R t₀` for every
`t ∈ Icc a b`. -/
theorem IsContinuousFlowSIR.totalPop_eq_of_mem {ΦSI ΦIR : ℝ → ℝ} {a b t₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsContinuousFlowSIR ΦSI ΦIR a b S I R) (ht₀ : t₀ ∈ Icc a b) :
    ∀ t ∈ Icc a b, S t + I t + R t = S t₀ + I t₀ + R t₀ := fun t ht ↦
  (h.totalPop_eq_const t ht).trans (h.totalPop_eq_const t₀ ht₀).symm

end ContinuousFlowSIR

/-! ## Discrete Euler-Step and Unit-Step Flow-Balance SIR -/

section DiscreteFlowSIR

/-- One forward Euler step of size `Δt` for the flow-balance SIR model with transition flows
`ΦSI` and `ΦIR`. -/
def discreteFlowSIRStep (Δt ΦSI ΦIR : ℝ) (x : SIRState) : SIRState :=
  ⟨x.S - ΦSI * Δt, x.I + ΦSI * Δt - ΦIR * Δt, x.R + ΦIR * Δt⟩

/-- Defining equality for `Epidemiology.SIR.discreteFlowSIRStep`. -/
theorem discreteFlowSIRStep_def (Δt ΦSI ΦIR : ℝ) (x : SIRState) :
    discreteFlowSIRStep Δt ΦSI ΦIR x =
      ⟨x.S - ΦSI * Δt, x.I + ΦSI * Δt - ΦIR * Δt, x.R + ΦIR * Δt⟩ := rfl

/-- Susceptible component after one Euler flow-balance SIR step. -/
@[simp, grind =]
theorem discreteFlowSIRStep_S (Δt ΦSI ΦIR : ℝ) (x : SIRState) :
    (discreteFlowSIRStep Δt ΦSI ΦIR x).S = x.S - ΦSI * Δt := rfl

/-- Infectious component after one Euler flow-balance SIR step. -/
@[simp, grind =]
theorem discreteFlowSIRStep_I (Δt ΦSI ΦIR : ℝ) (x : SIRState) :
    (discreteFlowSIRStep Δt ΦSI ΦIR x).I = x.I + ΦSI * Δt - ΦIR * Δt := rfl

/-- Recovered component after one Euler flow-balance SIR step. -/
@[simp, grind =]
theorem discreteFlowSIRStep_R (Δt ΦSI ΦIR : ℝ) (x : SIRState) :
    (discreteFlowSIRStep Δt ΦSI ΦIR x).R = x.R + ΦIR * Δt := rfl

/-- The Euler flow-balance SIR step agrees coordinatewise with the general discrete compartmental
mass-balance update for `sirFlowMatrix ΦSI ΦIR`. -/
theorem toEuclid_discreteFlowSIRStep (Δt ΦSI ΦIR : ℝ) (x : SIRState) (i : Fin 3) :
    toEuclid (discreteFlowSIRStep Δt ΦSI ΦIR x) i =
      toEuclid x i + Δt * massBalanceDrift (sirFlowMatrix ΦSI ΦIR) i := by
  fin_cases i
  · change (discreteFlowSIRStep Δt ΦSI ΦIR x).S =
      x.S + Δt * massBalanceDrift (sirFlowMatrix ΦSI ΦIR) 0
    rw [discreteFlowSIRStep_S, massBalanceDrift_sirFlowMatrix_zero]
    ring
  · change (discreteFlowSIRStep Δt ΦSI ΦIR x).I =
      x.I + Δt * massBalanceDrift (sirFlowMatrix ΦSI ΦIR) 1
    rw [discreteFlowSIRStep_I, massBalanceDrift_sirFlowMatrix_one]
    ring
  · change (discreteFlowSIRStep Δt ΦSI ΦIR x).R =
      x.R + Δt * massBalanceDrift (sirFlowMatrix ΦSI ΦIR) 2
    rw [discreteFlowSIRStep_R, massBalanceDrift_sirFlowMatrix_two]
    ring

/-- One Euler flow-balance SIR step conserves total population. -/
@[simp, grind =]
theorem totalPop_discreteFlowSIRStep (Δt ΦSI ΦIR : ℝ) (x : SIRState) :
    (discreteFlowSIRStep Δt ΦSI ΦIR x).totalPop = x.totalPop := by
  simp only [SIRState.totalPop_def, discreteFlowSIRStep_S, discreteFlowSIRStep_I,
    discreteFlowSIRStep_R]
  ring

/-- Unit-time-step (`Δt = 1`) discrete flow-balance SIR update map. -/
def unitFlowSIRStep (ΦSI ΦIR : ℝ) (x : SIRState) : SIRState :=
  discreteFlowSIRStep 1 ΦSI ΦIR x

/-- Defining equality for `Epidemiology.SIR.unitFlowSIRStep`. -/
theorem unitFlowSIRStep_def (ΦSI ΦIR : ℝ) (x : SIRState) :
    unitFlowSIRStep ΦSI ΦIR x = discreteFlowSIRStep 1 ΦSI ΦIR x := rfl

/-- Susceptible component of `unitFlowSIRStep ΦSI ΦIR x`. -/
@[simp, grind =]
theorem unitFlowSIRStep_S (ΦSI ΦIR : ℝ) (x : SIRState) :
    (unitFlowSIRStep ΦSI ΦIR x).S = x.S - ΦSI := by
  simp [unitFlowSIRStep_def]

/-- Infectious component of `unitFlowSIRStep ΦSI ΦIR x`. -/
@[simp, grind =]
theorem unitFlowSIRStep_I (ΦSI ΦIR : ℝ) (x : SIRState) :
    (unitFlowSIRStep ΦSI ΦIR x).I = x.I + ΦSI - ΦIR := by
  simp [unitFlowSIRStep_def]

/-- Recovered component of `unitFlowSIRStep ΦSI ΦIR x`. -/
@[simp, grind =]
theorem unitFlowSIRStep_R (ΦSI ΦIR : ℝ) (x : SIRState) :
    (unitFlowSIRStep ΦSI ΦIR x).R = x.R + ΦIR := by
  simp [unitFlowSIRStep_def]

/-- One unit-step flow-balance SIR update conserves total population. -/
@[simp, grind =]
theorem totalPop_unitFlowSIRStep (ΦSI ΦIR : ℝ) (x : SIRState) :
    (unitFlowSIRStep ΦSI ΦIR x).totalPop = x.totalPop :=
  totalPop_discreteFlowSIRStep 1 ΦSI ΦIR x

/-- **Total-population conservation for discrete flow-balance SIR recurrences**: if
`x : ℕ → SIRState` satisfies `x (n + 1) = discreteFlowSIRStep Δt (ΦSI n) (ΦIR n) (x n)` for all
`n`, then `(x n).totalPop = (x 0).totalPop` for all `n`. -/
theorem totalPop_discreteFlowSIR_rec {Δt : ℝ} {ΦSI ΦIR : ℕ → ℝ} {x : ℕ → SIRState}
    (hstep : ∀ n, x (n + 1) = discreteFlowSIRStep Δt (ΦSI n) (ΦIR n) (x n)) :
    ∀ n, (x n).totalPop = (x 0).totalPop := by
  intro n
  have hcons := massBalance_discrete_conservation
    (Φ := fun k ↦ sirFlowMatrix (ΦSI k) (ΦIR k)) (Δt := Δt) (x := fun k i ↦ toEuclid (x k) i)
    (fun k i ↦ by rw [hstep k, toEuclid_discreteFlowSIRStep]) n
  simpa only [sum_toEuclid] using hcons

/-- **Total-population conservation for unit-step discrete flow-balance SIR recurrences**. -/
theorem totalPop_unitFlowSIR_rec {ΦSI ΦIR : ℕ → ℝ} {x : ℕ → SIRState}
    (hstep : ∀ n, x (n + 1) = unitFlowSIRStep (ΦSI n) (ΦIR n) (x n)) :
    ∀ n, (x n).totalPop = (x 0).totalPop :=
  totalPop_discreteFlowSIR_rec (Δt := 1) hstep

end DiscreteFlowSIR

/-! ## Linear Infection and Recovery Flows -/

section LinearFlows

/-- Linear infection flow `Φ_{S → I} = λ S` determined by force of infection `lam` and susceptible
population `S`. -/
def linearInfectionFlow (lam S : ℝ) : ℝ :=
  lam * S

/-- Defining equality for `Epidemiology.SIR.linearInfectionFlow`. -/
theorem linearInfectionFlow_def : linearInfectionFlow = fun lam S ↦ lam * S := rfl

/-- Evaluation of `Epidemiology.SIR.linearInfectionFlow`. -/
@[simp, grind =]
theorem linearInfectionFlow_apply (lam S : ℝ) : linearInfectionFlow lam S = lam * S := rfl

/-- Linear recovery flow `Φ_{I → R} = γ I` determined by recovery rate `γ` and infectious
population `I`. -/
def linearRecoveryFlow (γ I : ℝ) : ℝ :=
  γ * I

/-- Defining equality for `Epidemiology.SIR.linearRecoveryFlow`. -/
theorem linearRecoveryFlow_def : linearRecoveryFlow = fun γ I ↦ γ * I := rfl

/-- Evaluation of `Epidemiology.SIR.linearRecoveryFlow`. -/
@[simp, grind =]
theorem linearRecoveryFlow_apply (γ I : ℝ) : linearRecoveryFlow γ I = γ * I := rfl

/-- Continuous-time SIR system with linear infection flow `λ(t) S(t)` and constant-rate linear
recovery flow `γ I(t)` on `[a, b]`. -/
def IsLinearContinuousSIR (lam : ℝ → ℝ) (γ a b : ℝ) (S I R : ℝ → ℝ) : Prop :=
  IsContinuousFlowSIR (fun t ↦ linearInfectionFlow (lam t) (S t))
    (fun t ↦ linearRecoveryFlow γ (I t)) a b S I R

/-- Defining characterization of `Epidemiology.SIR.IsLinearContinuousSIR`. -/
theorem isLinearContinuousSIR_def (lam : ℝ → ℝ) (γ a b : ℝ) (S I R : ℝ → ℝ) :
    IsLinearContinuousSIR lam γ a b S I R ↔
      IsContinuousFlowSIR (fun t ↦ linearInfectionFlow (lam t) (S t))
        (fun t ↦ linearRecoveryFlow γ (I t)) a b S I R := Iff.rfl

/-- Expanded differential-equation characterization of `Epidemiology.SIR.IsLinearContinuousSIR`. -/
theorem isLinearContinuousSIR_iff (lam : ℝ → ℝ) (γ a b : ℝ) (S I R : ℝ → ℝ) :
    IsLinearContinuousSIR lam γ a b S I R ↔
      ContinuousOn S (Icc a b) ∧ ContinuousOn I (Icc a b) ∧ ContinuousOn R (Icc a b) ∧
        ∀ t ∈ Ioo a b,
          HasDerivAt S (-(lam t * S t)) t ∧
          HasDerivAt I (lam t * S t - γ * I t) t ∧
          HasDerivAt R (γ * I t) t := Iff.rfl

/-- Total-population conservation for continuous linear-flow SIR trajectories anchored at `a`. -/
theorem IsLinearContinuousSIR.totalPop_eq_const {lam : ℝ → ℝ} {γ a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsLinearContinuousSIR lam γ a b S I R) :
    ∀ t ∈ Icc a b, S t + I t + R t = S a + I a + R a :=
  IsContinuousFlowSIR.totalPop_eq_const h

/-- Total-population conservation for continuous linear-flow SIR trajectories anchored at any
reference time `t₀ ∈ Icc a b`. -/
theorem IsLinearContinuousSIR.totalPop_eq_of_mem {lam : ℝ → ℝ} {γ a b t₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsLinearContinuousSIR lam γ a b S I R) (ht₀ : t₀ ∈ Icc a b) :
    ∀ t ∈ Icc a b, S t + I t + R t = S t₀ + I t₀ + R t₀ :=
  IsContinuousFlowSIR.totalPop_eq_of_mem h ht₀

/-- Unit-step discrete SIR update with linear infection flow `lam * x.S` and linear recovery flow
`γ * x.I`. -/
def linearDiscreteSIRStep (lam γ : ℝ) (x : SIRState) : SIRState :=
  unitFlowSIRStep (linearInfectionFlow lam x.S) (linearRecoveryFlow γ x.I) x

/-- Defining equality for `Epidemiology.SIR.linearDiscreteSIRStep`. -/
theorem linearDiscreteSIRStep_def (lam γ : ℝ) (x : SIRState) :
    linearDiscreteSIRStep lam γ x =
      unitFlowSIRStep (linearInfectionFlow lam x.S) (linearRecoveryFlow γ x.I) x := rfl

/-- Susceptible component of `linearDiscreteSIRStep lam γ x`. -/
@[simp, grind =]
theorem linearDiscreteSIRStep_S (lam γ : ℝ) (x : SIRState) :
    (linearDiscreteSIRStep lam γ x).S = x.S - lam * x.S := by
  simp [linearDiscreteSIRStep_def]

/-- Infectious component of `linearDiscreteSIRStep lam γ x`. -/
@[simp, grind =]
theorem linearDiscreteSIRStep_I (lam γ : ℝ) (x : SIRState) :
    (linearDiscreteSIRStep lam γ x).I = x.I + lam * x.S - γ * x.I := by
  simp [linearDiscreteSIRStep_def]

/-- Recovered component of `linearDiscreteSIRStep lam γ x`. -/
@[simp, grind =]
theorem linearDiscreteSIRStep_R (lam γ : ℝ) (x : SIRState) :
    (linearDiscreteSIRStep lam γ x).R = x.R + γ * x.I := by
  simp [linearDiscreteSIRStep_def]

/-- One step of `linearDiscreteSIRStep` conserves total population. -/
@[simp, grind =]
theorem totalPop_linearDiscreteSIRStep (lam γ : ℝ) (x : SIRState) :
    (linearDiscreteSIRStep lam γ x).totalPop = x.totalPop :=
  totalPop_unitFlowSIRStep (linearInfectionFlow lam x.S) (linearRecoveryFlow γ x.I) x

/-- Factored susceptible update `(linearDiscreteSIRStep lam γ x).S = (1 - lam) * x.S`. -/
theorem linearDiscreteSIRStep_S_eq_one_sub (lam γ : ℝ) (x : SIRState) :
    (linearDiscreteSIRStep lam γ x).S = (1 - lam) * x.S := by
  rw [linearDiscreteSIRStep_S]
  ring

/-- Total-population conservation along a recurrence generated by `linearDiscreteSIRStep` with a
possibly time-varying force of infection `lam : ℕ → ℝ`. -/
theorem totalPop_linearDiscreteSIR_rec {lam : ℕ → ℝ} {γ : ℝ} {x : ℕ → SIRState}
    (hstep : ∀ n, x (n + 1) = linearDiscreteSIRStep (lam n) γ (x n)) :
    ∀ n, (x n).totalPop = (x 0).totalPop :=
  totalPop_unitFlowSIR_rec (ΦSI := fun n ↦ linearInfectionFlow (lam n) (x n).S)
    (ΦIR := fun n ↦ linearRecoveryFlow γ (x n).I) hstep

/-- Forward invariance of the population simplex under `linearDiscreteSIRStep` when `lam ∈ [0, 1]`
and `γ ∈ [0, 1]`. -/
theorem inSimplex_linearDiscreteSIRStep {N lam γ : ℝ} {x : SIRState} (hx : x.InSimplex N)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (linearDiscreteSIRStep lam γ x).InSimplex N := by
  refine ⟨⟨?_, ?_, ?_⟩, (totalPop_linearDiscreteSIRStep lam γ x).trans hx.2⟩
  · rw [linearDiscreteSIRStep_S_eq_one_sub]
    exact mul_nonneg (sub_nonneg.mpr hlam1) hx.S_nonneg
  · rw [linearDiscreteSIRStep_I]
    have hI : 0 ≤ (1 - γ) * x.I := mul_nonneg (sub_nonneg.mpr hγ1) hx.I_nonneg
    have hS : 0 ≤ lam * x.S := mul_nonneg hlam0 hx.S_nonneg
    linarith
  · rw [linearDiscreteSIRStep_R]
    exact add_nonneg hx.R_nonneg (mul_nonneg hγ0 hx.I_nonneg)

end LinearFlows

/-! ## Exponential Recovery Waiting Time -/

section ExponentialRecovery

/-- For `0 ≤ t`, the real probability density of an exponential waiting time with rate `γ` equals
`γ * exp (-(γ * t))`. -/
theorem recoveryDensity_eq (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    exponentialPDFReal γ t = γ * Real.exp (-(γ * t)) := by
  simp [exponentialPDFReal, gammaPDFReal, ht]

/-- For positive recovery rate `γ > 0` and `0 ≤ t`, the survival probability of remaining
infectious beyond time `t` under `expMeasure γ` equals `exp (-(γ * t))`. -/
theorem recoverySurvivalProb_eq {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    (expMeasure γ).real (Ioi t) = Real.exp (-(γ * t)) := by
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure hγ t, ite_eq_left ht]

/-- For positive recovery rate `γ > 0`, the expected infectious duration under `expMeasure γ`
equals `1 / γ`. -/
theorem recoveryMeanTime_eq {γ : ℝ} (hγ : 0 < γ) :
    ∫ t, t ∂(expMeasure γ) = 1 / γ := by
  rw [TauCeti.Probability.integral_id_expMeasure hγ, one_div]

/-- For positive recovery rate `γ > 0` and `0 ≤ Δt`, the probability of recovering within a time
interval of length `Δt` under `expMeasure γ` equals `1 - exp (-(γ * Δt))`. -/
theorem recoveryStepProb_eq {γ Δt : ℝ} (hγ : 0 < γ) (hΔt : 0 ≤ Δt) :
    cdf (expMeasure γ) Δt = 1 - Real.exp (-(γ * Δt)) := by
  rw [cdf_expMeasure_eq hγ Δt, ite_eq_left hΔt]

/-- Quantitative first-order approximation bounds for the exponential recovery probability:
for `0 ≤ γ` and `0 ≤ Δt`,
`0 ≤ γ * Δt - (1 - exp (-(γ * Δt))) ≤ (γ * Δt) ^ 2 / 2`. -/
theorem recoveryStepProb_sub_linear_bounds {γ Δt : ℝ} (hγ : 0 ≤ γ) (hΔt : 0 ≤ Δt) :
    0 ≤ γ * Δt - (1 - Real.exp (-(γ * Δt))) ∧
      γ * Δt - (1 - Real.exp (-(γ * Δt))) ≤ (γ * Δt) ^ 2 / 2 := by
  set u : ℝ := γ * Δt
  have hu : 0 ≤ u := mul_nonneg hγ hΔt
  have hlo : 0 ≤ u - (1 - Real.exp (-u)) := by
    linarith [Real.add_one_le_exp (-u)]
  refine ⟨hlo, ?_⟩
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - x + 1 - Real.exp (-x)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (x - 1 + Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_id' x).fun_neg.exp
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y + 1 - Real.exp (-y))
        (x - 1 + 0 - -Real.exp (-x)) x :=
      ((h1.fun_sub (hasDerivAt_id' x)).fun_add (hasDerivAt_const x (1 : ℝ))).fun_sub h2
    convert h3 using 1
    ring
  have hf_mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt)
      fun x _ ↦ by
        rw [(hf_deriv x).deriv]
        linarith [Real.add_one_le_exp (-x)]
  have hfu : f 0 ≤ f u := hf_mono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
  simp only [f, zero_pow two_ne_zero, zero_div, zero_add, neg_zero, Real.exp_zero, sub_self] at hfu
  linarith

/-- Derivative at `Δt = 0` of the interval recovery probability `Δt ↦ 1 - exp (-(γ * Δt))`
equals `γ`. -/
theorem recoveryStepProb_hasDerivAt_zero (γ : ℝ) :
    HasDerivAt (fun Δt ↦ 1 - Real.exp (-(γ * Δt))) γ 0 := by
  have hlin : HasDerivAt (fun Δt : ℝ ↦ -(γ * Δt)) (-γ) 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul γ).fun_neg
  have hexp : HasDerivAt (fun Δt : ℝ ↦ Real.exp (-(γ * Δt))) (-γ) 0 := by
    simpa only [mul_zero, neg_zero, Real.exp_zero, one_mul] using hlin.exp
  simpa only [zero_sub, neg_neg] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hexp

/-- Small-step quadratic remainder asymptotic for the interval recovery probability:
`(1 - exp (-(γ * Δt))) - γ * Δt = O(Δt ^ 2)` as `Δt → 0`. -/
theorem recoveryStepProb_isBigO (γ : ℝ) :
    (fun Δt ↦ (1 - Real.exp (-(γ * Δt))) - γ * Δt) =O[𝓝 0] (fun Δt ↦ Δt ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (γ ^ 2) ?_
  have hcont : ContinuousAt (fun Δt : ℝ ↦ |-(γ * Δt)|) 0 := by fun_prop
  have hlt : ∀ᶠ Δt in 𝓝 (0 : ℝ), |-(γ * Δt)| < 1 :=
    hcont.eventually (gt_mem_nhds (by simp))
  filter_upwards [hlt] with Δt hΔt
  have hbound := Real.abs_exp_sub_one_sub_id_le hΔt.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg Δt)]
  have heq : (1 - Real.exp (-(γ * Δt))) - γ * Δt = -(Real.exp (-(γ * Δt)) - 1 - -(γ * Δt)) := by
    ring
  rw [heq, abs_neg]
  calc |Real.exp (-(γ * Δt)) - 1 - -(γ * Δt)|
    _ ≤ (-(γ * Δt)) ^ 2 := hbound
    _ = γ ^ 2 * Δt ^ 2 := by ring

/-- Derivative at `Δt = 0` of the expected number of recoveries `I * (1 - exp (-(γ * Δt)))`
equals the linear recovery flow `γ * I`. -/
theorem expectedRecoveries_hasDerivAt_zero (γ I : ℝ) :
    HasDerivAt (fun Δt ↦ I * (1 - Real.exp (-(γ * Δt)))) (γ * I) 0 := by
  simpa only [mul_comm] using (recoveryStepProb_hasDerivAt_zero γ).const_mul I

/-- Quantitative quadratic error bound between the exact expected number of recoveries
`I * (1 - exp (-(γ * Δt)))` and its linear approximation `I * (γ * Δt)` for `0 ≤ γ` and `0 ≤ Δt`. -/
theorem expectedRecoveries_approx_bound (I : ℝ) {γ Δt : ℝ} (hγ : 0 ≤ γ) (hΔt : 0 ≤ Δt) :
    |I * (1 - Real.exp (-(γ * Δt))) - I * (γ * Δt)| ≤ |I| * (γ * Δt) ^ 2 / 2 := by
  obtain ⟨hlo, hhi⟩ := recoveryStepProb_sub_linear_bounds hγ hΔt
  have habs : |(1 - Real.exp (-(γ * Δt))) - γ * Δt| ≤ (γ * Δt) ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg hlo]
    exact hhi
  calc |I * (1 - Real.exp (-(γ * Δt))) - I * (γ * Δt)|
    _ = |I| * |(1 - Real.exp (-(γ * Δt))) - γ * Δt| := by rw [← mul_sub, abs_mul]
    _ ≤ |I| * ((γ * Δt) ^ 2 / 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg I)
    _ = |I| * (γ * Δt) ^ 2 / 2 := by ring

end ExponentialRecovery

end Papers.arxiv_2609_21904
