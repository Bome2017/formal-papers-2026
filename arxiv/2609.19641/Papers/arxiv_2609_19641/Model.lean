module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Probability.MarkovProcess.RateEvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Epidemic Stackelberg Mean-Field Game Model, CTMC Dynamics, and Principal Hamiltonian

Model primitives, controlled continuous-time Markov chain (CTMC) dynamics, action-state laws,
minor-agent mean-field Nash equilibrium (MFNE), principal budget trajectory, Stackelberg mean-field
equilibrium (SMFE), and the principal's Pontryagin Hamiltonian with all ten exact partial
derivatives for *Epidemic Control using Stackelberg Mean Field Game with Budget Constraint*
(`arXiv:2609.19641`).

## Main declarations

- `HealthState`, `healthStateEquivFin3`, `StateDist`, `simplexSet`, `stateDistMk`: three-state
  SIR health space `{S, I, R}`, Euclidean density space, unit mass simplex, and explicit simplex
  constructors.
- `ModelParams`, `IsRecommendedInterior`, `IsBudgetSurplusHorizon`,
  `shortHorizonTableOneParams`, `tableOneParams`: standing positive model primitives, interior
  recommendation and budget-surplus predicates, and concrete Table 1 parameter instantiations.
- `PrincipalPolicy`, `PolicyVec`, `ContPolicy`, `contPolicyBox`, `IsAdmissiblePolicy`,
  `noRegPolicy`, `lightPolicy`, `IsAdmissibleMinorControl`, `clamp01`, `clampBox`: open-loop
  principal policy spaces, benchmark fixed policies, and Markovian minor-agent controls.
- `minorRateMatrix`, `clampedMinorGenerator`, `minorStateFlow`, `minorKfpRhs`, `actionStateLaw`,
  `infectedMeanSoc`: controlled SIR CTMC generator, `Matrix.markovFlow` state density evolution,
  almost-everywhere KFP equations, and empirical action-state law.
- `minorRunningCost`, `minorCostFrom`, `minorCost`, `minorValue`, `IsMFNE`, `budgetDrift`,
  `budgetTraj`, `principalRunningCost`, `principalTerminalCost`, `principalCost`, `IsSMFE`,
  `IsStackelbergEquilibrium`: minor and principal cost functionals, differentiability of the soft
  deficit penalty, and bi-level equilibrium predicates.
- `minorAlphaHatS`, `kfpDriftVec`, `hjbDriftVec`, `principalHamiltonian`, `hamiltonianQ`,
  `hamiltonianN`, `hamiltonianRHS`, `phiAdjointDrift`, `psiAdjointDrift`,
  `principalHamiltonian_quadratic_controls`: principal Hamiltonian, exact quadratic control
  decomposition, and all ten exact partial derivatives (`hasDerivAt_principalHamiltonian_*`).

## Source correspondence

- `main.tex`:
  - Section `Model Formulation` (`Minor Agent's Game`): `HealthState`, `minorRateMatrix`,
    `minorRunningCost`, `minorCostFrom`, `minorCost`, `minorValue`, `actionStateLaw`,
    `infectedMeanSoc`, `IsMFNE`, `minorKfpRhs`, `minorStateFlow`.
  - Section `Model Formulation` (`Stackelberg Mean-Field Game with State Processes`):
    `ModelParams`, `PrincipalPolicy`, `IsAdmissiblePolicy`, `budgetDrift`, `budgetTraj`,
    `principalCost`, `IsSMFE`, `IsStackelbergEquilibrium`.
  - Section `Main Theoretical Results`: `principalRunningCost`, `principalTerminalCost`,
    `minorAlphaHatS`, `kfpDriftVec`, `hjbDriftVec`, `principalHamiltonian`, `hamiltonianQ`,
    `hamiltonianN`, `hamiltonianRHS`, `phiAdjointDrift`, `psiAdjointDrift`, and all ten
    `hasDerivAt_principalHamiltonian_*` derivative formulas.
  - Section `Simulation Study` (`Experiment Results`): `noRegPolicy`, `lightPolicy`,
    `shortHorizonTableOneParams`, `tableOneParams`.

## Formalization Notes

None in the model specification formulas themselves; see `README.md#formalization-notes` for
well-posedness and optimality boundary conditions in downstream modules.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2609_19641

/-! ## 1. Health States and Probability Simplex -/

section HealthStateAndSimplex

/-- The three epidemic health states of a minor agent: susceptible (`S`), infected (`I`), and
recovered (`R`). -/
inductive HealthState | S | I | R deriving DecidableEq, Repr

/-- Explicit equivalence between `HealthState` and `Fin 3`, ordering `S, I, R` as `0, 1, 2`. -/
def healthStateEquivFin3 : HealthState ≃ Fin 3 where
  toFun | .S => 0 | .I => 1 | .R => 2
  invFun | 0 => .S | 1 => .I | 2 => .R
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype HealthState := Fintype.ofEquiv (Fin 3) healthStateEquivFin3.symm
instance : Nonempty HealthState := ⟨.S⟩
instance : Countable HealthState := Equiv.countable_iff healthStateEquivFin3 |>.mpr inferInstance
instance : MeasurableSpace HealthState := ⊤
instance : DiscreteMeasurableSpace HealthState := ⟨fun _ => trivial⟩

/-- Cardinality of `HealthState` equals `3`. -/
theorem Fintype.card_healthState : Fintype.card HealthState = 3 := by
  rw [Fintype.card_congr healthStateEquivFin3, Fintype.card_fin]

/-- Explicit three-term expansion of a sum over `HealthState`. -/
theorem sum_healthState {M : Type*} [AddCommMonoid M] (f : HealthState → M) :
    ∑ e : HealthState, f e = f .S + f .I + f .R := by
  rw [← Equiv.sum_comp healthStateEquivFin3.symm f, Fin.sum_univ_three]; rfl

/-- Explicit conjunction expansion of universal quantification over `HealthState`. -/
theorem forall_healthState (P : HealthState → Prop) :
    (∀ e : HealthState, P e) ↔ P .S ∧ P .I ∧ P .R :=
  ⟨fun h => ⟨h .S, h .I, h .R⟩, fun ⟨hS, hI, hR⟩ e => by cases e <;> assumption⟩

/-- Euclidean space of real vectors indexed by `HealthState`. -/
abbrev StateDist := EuclideanSpace ℝ HealthState

/-- The unit probability simplex `{p : StateDist | (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}`. -/
def simplexSet : Set StateDist := ODE.massSimplex HealthState 1

/-- Definitional expansion of `simplexSet`. -/
theorem simplexSet_def : simplexSet = ODE.massSimplex HealthState 1 := rfl

/-- Coordinatewise characterization of membership in `simplexSet`. -/
@[simp, grind =]
theorem mem_simplexSet_iff {p : StateDist} :
    p ∈ simplexSet ↔ (∀ e : HealthState, 0 ≤ p e) ∧ ∑ e : HealthState, p e = 1 :=
  ODE.mem_massSimplex_iff

/-- Constructor for `StateDist` from explicit `(S, I, R)` real coordinates. -/
def stateDistMk (xS xI xR : ℝ) : StateDist :=
  WithLp.toLp 2 (fun e => match e with | .S => xS | .I => xI | .R => xR)

/-- Definitional expansion of `stateDistMk`. -/
theorem stateDistMk_def (xS xI xR : ℝ) : stateDistMk xS xI xR =
    WithLp.toLp 2 (fun e => match e with | .S => xS | .I => xI | .R => xR) := rfl

/-- Susceptible coordinate evaluation of `stateDistMk`. -/
@[simp, grind =] theorem stateDistMk_apply_S (xS xI xR : ℝ) : stateDistMk xS xI xR .S = xS := rfl

/-- Infected coordinate evaluation of `stateDistMk`. -/
@[simp, grind =] theorem stateDistMk_apply_I (xS xI xR : ℝ) : stateDistMk xS xI xR .I = xI := rfl

/-- Recovered coordinate evaluation of `stateDistMk`. -/
@[simp, grind =] theorem stateDistMk_apply_R (xS xI xR : ℝ) : stateDistMk xS xI xR .R = xR := rfl

/-- Characterization of `stateDistMk xS xI xR ∈ simplexSet`. -/
@[grind =]
theorem stateDistMk_mem_simplexSet_iff (xS xI xR : ℝ) :
    stateDistMk xS xI xR ∈ simplexSet ↔ 0 ≤ xS ∧ 0 ≤ xI ∧ 0 ≤ xR ∧ xS + xI + xR = 1 := by
  rw [mem_simplexSet_iff, forall_healthState, sum_healthState]; simp [and_assoc]

end HealthStateAndSimplex

/-! ## 2. Model Parameters and Benchmark Instantiations -/

section ModelParameters

/-- Complete parameter bundle for the epidemic Stackelberg mean-field game with budget
dynamics, incorporating all standing positivity/nonnegativity and simplex assumptions. -/
@[ext]
structure ModelParams where
  /-- Finite time horizon `T > 0`. -/
  T : ℝ
  /-- Positivity of `T`. -/
  hT : 0 < T
  /-- Base disease transmission rate `β > 0`. -/
  beta : ℝ
  /-- Positivity of `β`. -/
  hbeta : 0 < beta
  /-- Recovery rate `γ > 0`. -/
  gamma : ℝ
  /-- Positivity of `γ`. -/
  hgamma : 0 < gamma
  /-- Waning-of-immunity rate `η ≥ 0`. -/
  eta : ℝ
  /-- Nonnegativity of `η`. -/
  heta : 0 ≤ eta
  /-- Minor agent infection running cost `c_I > 0`. -/
  cI : ℝ
  /-- Positivity of `c_I`. -/
  hcI : 0 < cI
  /-- Principal cost weight `K^p > 0` on squared infected density. -/
  Kp : ℝ
  /-- Positivity of `K^p`. -/
  hKp : 0 < Kp
  /-- Principal cost weight `K^S > 0` on susceptible distancing deviation. -/
  KS : ℝ
  /-- Positivity of `K^S`. -/
  hKS : 0 < KS
  /-- Principal cost weight `K^I > 0` on infected distancing deviation. -/
  KI : ℝ
  /-- Positivity of `K^I`. -/
  hKI : 0 < KI
  /-- Principal cost weight `K^R > 0` on recovered distancing deviation. -/
  KR : ℝ
  /-- Positivity of `K^R`. -/
  hKR : 0 < KR
  /-- Principal cost weight `K^v > 0` on vaccination deviation. -/
  Kv : ℝ
  /-- Positivity of `K^v`. -/
  hKv : 0 < Kv
  /-- Principal terminal budget deficit penalty weight `K^b > 0`. -/
  Kb : ℝ
  /-- Positivity of `K^b`. -/
  hKb : 0 < Kb
  /-- Budget spending rate `m^S > 0` for susceptible social distancing. -/
  mS : ℝ
  /-- Positivity of `m^S`. -/
  hmS : 0 < mS
  /-- Budget spending rate `m^I > 0` for infected social distancing. -/
  mI : ℝ
  /-- Positivity of `m^I`. -/
  hmI : 0 < mI
  /-- Budget spending rate `m^R > 0` for recovered social distancing. -/
  mR : ℝ
  /-- Positivity of `m^R`. -/
  hmR : 0 < mR
  /-- Budget spending rate `m^v > 0` for vaccination. -/
  mv : ℝ
  /-- Positivity of `m^v`. -/
  hmv : 0 < mv
  /-- Public health authority recommended susceptible socialization `bar_λ^S > 0`. -/
  barLS : ℝ
  /-- Positivity of `bar_λ^S`. -/
  hbarLS : 0 < barLS
  /-- Public health authority recommended infected socialization `bar_λ^I > 0`. -/
  barLI : ℝ
  /-- Positivity of `bar_λ^I`. -/
  hbarLI : 0 < barLI
  /-- Public health authority recommended recovered socialization `bar_λ^R > 0`. -/
  barLR : ℝ
  /-- Positivity of `bar_λ^R`. -/
  hbarLR : 0 < barLR
  /-- Public health authority recommended vaccination rate `bar_v > 0`. -/
  barV : ℝ
  /-- Positivity of `bar_v`. -/
  hbarV : 0 < barV
  /-- Known initial population state distribution `π_0 ∈ Δ_p`. -/
  pi0 : StateDist
  /-- Simplex membership of `π_0`. -/
  hpi0 : pi0 ∈ ODE.massSimplex HealthState 1
  /-- Initial principal budget `b_0 > 0`. -/
  b0 : ℝ
  /-- Positivity of `b_0`. -/
  hb0 : 0 < b0
  /-- Uniform upper bound `V > 0` on admissible vaccination rates. -/
  V : ℝ
  /-- Positivity of `V`. -/
  hV : 0 < V

/-- Interior recommendation condition ensuring the authority's target levels lie strictly below
the upper policy bounds `(1, 1, 1, V)`. -/
def IsRecommendedInterior (prm : ModelParams) : Prop :=
  prm.barLS < 1 ∧ prm.barLI < 1 ∧ prm.barLR < 1 ∧ prm.barV < prm.V

/-- Definitional expansion of `IsRecommendedInterior`. -/
theorem isRecommendedInterior_def (prm : ModelParams) : IsRecommendedInterior prm =
    (prm.barLS < 1 ∧ prm.barLI < 1 ∧ prm.barLR < 1 ∧ prm.barV < prm.V) := rfl

/-- Budget-surplus horizon condition `(m^S + m^I + m^R + m^v V) T < b_0`, guaranteeing strictly
positive terminal budget under every admissible policy. -/
def IsBudgetSurplusHorizon (prm : ModelParams) : Prop :=
  (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * prm.T < prm.b0

/-- Definitional expansion of `IsBudgetSurplusHorizon`. -/
theorem isBudgetSurplusHorizon_def (prm : ModelParams) : IsBudgetSurplusHorizon prm =
    ((prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * prm.T < prm.b0) := rfl

/-- Table 1 numerical experiment parameters parameterized by positive horizon `T > 0` (`V = 1`). -/
noncomputable def shortHorizonTableOneParams (T : ℝ) (hT : 0 < T) : ModelParams :=
  { T, hT, beta := 1 / 2, hbeta := by norm_num, gamma := 2 / 25, hgamma := by norm_num,
    eta := 0, heta := le_rfl, cI := 1, hcI := by norm_num, Kp := 1 / 1000, hKp := by norm_num,
    KS := 1 / 10, hKS := by norm_num, KI := 1 / 10, hKI := by norm_num,
    KR := 1 / 10, hKR := by norm_num, Kv := 3 / 10, hKv := by norm_num,
    Kb := 1, hKb := by norm_num, mS := 1 / 10, hmS := by norm_num, mI := 1 / 5, hmI := by norm_num,
    mR := 1 / 10, hmR := by norm_num, mv := 1 / 2, hmv := by norm_num,
    barLS := 4 / 5, hbarLS := by norm_num, barLI := 3 / 5, hbarLI := by norm_num,
    barLR := 19 / 20, hbarLR := by norm_num, barV := 1 / 50, hbarV := by norm_num,
    pi0 := stateDistMk (19 / 20) (1 / 20) 0,
    hpi0 := by rw [← simplexSet_def, stateDistMk_mem_simplexSet_iff]; norm_num,
    b0 := 1, hb0 := by norm_num, V := 1, hV := by norm_num }

/-- Full Table 1 numerical experiment parameters with `T = 70`. -/
noncomputable def tableOneParams : ModelParams := shortHorizonTableOneParams 70 (by norm_num)

/-- Definitional expansion of `tableOneParams`. -/
theorem tableOneParams_def : tableOneParams = shortHorizonTableOneParams 70 (by norm_num) := rfl

/-- `shortHorizonTableOneParams` satisfies `IsRecommendedInterior`. -/
theorem isRecommendedInterior_shortHorizonTableOneParams (T : ℝ) (hT : 0 < T) :
    IsRecommendedInterior (shortHorizonTableOneParams T hT) := by
  dsimp [IsRecommendedInterior, shortHorizonTableOneParams]; norm_num

/-- `tableOneParams` satisfies `IsRecommendedInterior`. -/
theorem isRecommendedInterior_tableOneParams : IsRecommendedInterior tableOneParams :=
  isRecommendedInterior_shortHorizonTableOneParams 70 (by norm_num)

/-- `shortHorizonTableOneParams` satisfies `IsBudgetSurplusHorizon` whenever `T < 10 / 9`. -/
theorem isBudgetSurplusHorizon_shortHorizonTableOneParams {T : ℝ} (hT : 0 < T)
    (hT_lt : T < 10 / 9) : IsBudgetSurplusHorizon (shortHorizonTableOneParams T hT) := by
  dsimp [IsBudgetSurplusHorizon, shortHorizonTableOneParams]; linarith

end ModelParameters

/-! ## 3. Admissible Policies, Clamping, and Minor Agent Controls -/

section ControlsAndPolicies

/-- Clamping retraction of `ℝ` onto `[0, u]` (`0 ≤ u`). -/
noncomputable def clampBox (u : ℝ) (hu : 0 ≤ u) (x : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) u hu x : ℝ)
theorem clampBox_def (u : ℝ) (hu : 0 ≤ u) (x : ℝ) :
    clampBox u hu x = (Set.projIcc (0 : ℝ) u hu x : ℝ) := rfl
theorem clampBox_mem_Icc (u : ℝ) (hu : 0 ≤ u) (x : ℝ) : clampBox u hu x ∈ Icc 0 u :=
  (Set.projIcc 0 u hu x).2
theorem clampBox_eq_self {u : ℝ} (hu : 0 ≤ u) {x : ℝ} (hx : x ∈ Icc 0 u) :
    clampBox u hu x = x := congrArg Subtype.val (Set.projIcc_of_mem hu hx)
theorem continuous_clampBox (u : ℝ) (hu : 0 ≤ u) : Continuous (clampBox u hu) :=
  continuous_subtype_val.comp continuous_projIcc
theorem measurable_clampBox (u : ℝ) (hu : 0 ≤ u) : Measurable (clampBox u hu) :=
  (continuous_clampBox u hu).measurable

/-- Clamping retraction of `ℝ` onto `[0, 1]`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := clampBox 1 zero_le_one x
theorem clamp01_def (x : ℝ) : clamp01 x = clampBox 1 zero_le_one x := rfl
theorem clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Icc 0 1 := clampBox_mem_Icc 1 zero_le_one x
theorem clamp01_eq_self {x : ℝ} (hx : x ∈ Icc 0 1) : clamp01 x = x :=
  clampBox_eq_self zero_le_one hx
theorem continuous_clamp01 : Continuous clamp01 := continuous_clampBox 1 zero_le_one
theorem measurable_clamp01 : Measurable clamp01 := continuous_clamp01.measurable

/-- Open-loop principal policy `(λ^S, λ^I, λ^R, v)` over time. -/
@[ext]
structure PrincipalPolicy where
  /-- Social distancing guideline for susceptible individuals. -/
  lS : ℝ → ℝ
  /-- Social distancing guideline for infected individuals. -/
  lI : ℝ → ℝ
  /-- Social distancing guideline for recovered individuals. -/
  lR : ℝ → ℝ
  /-- Vaccination rate control. -/
  v : ℝ → ℝ

/-- Evaluate a `PrincipalPolicy` at time `t` as `(λ^S_t, λ^I_t, λ^R_t, v_t)`. -/
def PrincipalPolicy.toVec (θ : PrincipalPolicy) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (θ.lS t, θ.lI t, θ.lR t, θ.v t)
theorem PrincipalPolicy.toVec_def (θ : PrincipalPolicy) (t : ℝ) :
    θ.toVec t = (θ.lS t, θ.lI t, θ.lR t, θ.v t) := rfl

/-- Euclidean `ℝ^4` carrier for instantaneous principal controls `(λ^S, λ^I, λ^R, v)`. -/
abbrev PolicyVec := EuclideanSpace ℝ (Fin 4)

/-- Banach space `C([0, T], ℝ^4)` of continuous open-loop principal policies on `[0, T]`. -/
abbrev ContPolicy (T : ℝ) := C(Set.Icc (0 : ℝ) T, PolicyVec)

/-- Closed box subset `C([0, T], [0, 1]^3 × [0, V])` inside `ContPolicy prm.T`. -/
def contPolicyBox (prm : ModelParams) : Set (ContPolicy prm.T) :=
  {θ | ∀ t : Set.Icc (0 : ℝ) prm.T,
    θ t 0 ∈ Icc 0 1 ∧ θ t 1 ∈ Icc 0 1 ∧ θ t 2 ∈ Icc 0 1 ∧ θ t 3 ∈ Icc 0 prm.V}
theorem contPolicyBox_def (prm : ModelParams) :
    contPolicyBox prm = {θ : ContPolicy prm.T | ∀ t : Set.Icc (0 : ℝ) prm.T,
      θ t 0 ∈ Icc 0 1 ∧ θ t 1 ∈ Icc 0 1 ∧ θ t 2 ∈ Icc 0 1 ∧ θ t 3 ∈ Icc 0 prm.V} := rfl

/-- Embed a continuous policy `θ : ContPolicy T` (`0 ≤ T`) into `PrincipalPolicy` via `IccExtend`.
-/
noncomputable def ContPolicy.toPrincipalPolicy {T : ℝ} (hT : 0 ≤ T) (θ : ContPolicy T) :
    PrincipalPolicy where
  lS t := IccExtend hT (fun s => θ s 0) t
  lI t := IccExtend hT (fun s => θ s 1) t
  lR t := IccExtend hT (fun s => θ s 2) t
  v t := IccExtend hT (fun s => θ s 3) t

@[simp, grind =] theorem ContPolicy.toPrincipalPolicy_lS {T : ℝ} (hT : 0 ≤ T) (θ : ContPolicy T)
    (t : ℝ) : (θ.toPrincipalPolicy hT).lS t = IccExtend hT (fun s => θ s 0) t := rfl
@[simp, grind =] theorem ContPolicy.toPrincipalPolicy_lI {T : ℝ} (hT : 0 ≤ T) (θ : ContPolicy T)
    (t : ℝ) : (θ.toPrincipalPolicy hT).lI t = IccExtend hT (fun s => θ s 1) t := rfl
@[simp, grind =] theorem ContPolicy.toPrincipalPolicy_lR {T : ℝ} (hT : 0 ≤ T) (θ : ContPolicy T)
    (t : ℝ) : (θ.toPrincipalPolicy hT).lR t = IccExtend hT (fun s => θ s 2) t := rfl
@[simp, grind =] theorem ContPolicy.toPrincipalPolicy_v {T : ℝ} (hT : 0 ≤ T) (θ : ContPolicy T)
    (t : ℝ) : (θ.toPrincipalPolicy hT).v t = IccExtend hT (fun s => θ s 3) t := rfl

/-- Principal policy admissibility: measurable on `ℝ` and `[0, 1]^3 × [0, V]`-valued on `[0, T]`.
-/
def IsAdmissiblePolicy (prm : ModelParams) (θ : PrincipalPolicy) : Prop :=
  Measurable θ.lS ∧ Measurable θ.lI ∧ Measurable θ.lR ∧ Measurable θ.v ∧
    ∀ t ∈ Set.Icc 0 prm.T,
      θ.lS t ∈ Icc 0 1 ∧ θ.lI t ∈ Icc 0 1 ∧ θ.lR t ∈ Icc 0 1 ∧ θ.v t ∈ Icc 0 prm.V
theorem isAdmissiblePolicy_def (prm : ModelParams) (θ : PrincipalPolicy) :
    IsAdmissiblePolicy prm θ =
      (Measurable θ.lS ∧ Measurable θ.lI ∧ Measurable θ.lR ∧ Measurable θ.v ∧
        ∀ t ∈ Set.Icc 0 prm.T,
          θ.lS t ∈ Icc 0 1 ∧ θ.lI t ∈ Icc 0 1 ∧ θ.lR t ∈ Icc 0 1 ∧ θ.v t ∈ Icc 0 prm.V) := rfl

/-- Every continuous policy in `contPolicyBox prm` induces an admissible `PrincipalPolicy`. -/
theorem ContPolicy.isAdmissiblePolicy {prm : ModelParams} {θ : ContPolicy prm.T}
    (hθ : θ ∈ contPolicyBox prm) : IsAdmissiblePolicy prm (θ.toPrincipalPolicy prm.hT.le) := by
  have hcont (i : Fin 4) : Continuous (IccExtend prm.hT.le (fun s : Icc 0 prm.T => θ s i)) :=
    ((EuclideanSpace.proj i).continuous.comp θ.continuous).Icc_extend'
  refine ⟨(hcont 0).measurable, (hcont 1).measurable, (hcont 2).measurable, (hcont 3).measurable,
    fun t ht => ?_⟩
  simp only [ContPolicy.toPrincipalPolicy, IccExtend_of_mem prm.hT.le _ ht]; exact hθ ⟨t, ht⟩

/-- Constant `NoReg` benchmark policy `(λ^S, λ^I, λ^R, v) ≡ (0.95, 0.95, 0.95, 0)`. -/
noncomputable def noRegPolicy : PrincipalPolicy :=
  ⟨fun _ => 19 / 20, fun _ => 19 / 20, fun _ => 19 / 20, fun _ => 0⟩
theorem noRegPolicy_def : noRegPolicy =
    ⟨fun _ => 19 / 20, fun _ => 19 / 20, fun _ => 19 / 20, fun _ => 0⟩ := rfl

/-- Constant `Light` benchmark policy matching `(bar_λ^S, bar_λ^I, bar_λ^R, bar_v)`. -/
def lightPolicy (prm : ModelParams) : PrincipalPolicy :=
  ⟨fun _ => prm.barLS, fun _ => prm.barLI, fun _ => prm.barLR, fun _ => prm.barV⟩
theorem lightPolicy_def (prm : ModelParams) : lightPolicy prm =
    ⟨fun _ => prm.barLS, fun _ => prm.barLI, fun _ => prm.barLR, fun _ => prm.barV⟩ := rfl

/-- `noRegPolicy` is admissible for every `ModelParams`. -/
theorem noRegPolicy_isAdmissible (prm : ModelParams) : IsAdmissiblePolicy prm noRegPolicy :=
  ⟨measurable_const, measurable_const, measurable_const, measurable_const, fun _ _ =>
    ⟨⟨by norm_num [noRegPolicy], by norm_num [noRegPolicy]⟩,
      ⟨by norm_num [noRegPolicy], by norm_num [noRegPolicy]⟩,
      ⟨by norm_num [noRegPolicy], by norm_num [noRegPolicy]⟩, ⟨le_rfl, prm.hV.le⟩⟩⟩

/-- `lightPolicy prm` is admissible whenever `bar_λ^e ≤ 1` and `bar_v ≤ V`. -/
theorem lightPolicy_isAdmissible (prm : ModelParams)
    (hS : prm.barLS ≤ 1) (hI : prm.barLI ≤ 1) (hR : prm.barLR ≤ 1) (hv : prm.barV ≤ prm.V) :
    IsAdmissiblePolicy prm (lightPolicy prm) :=
  ⟨measurable_const, measurable_const, measurable_const, measurable_const, fun _ _ =>
    ⟨⟨prm.hbarLS.le, hS⟩, ⟨prm.hbarLI.le, hI⟩, ⟨prm.hbarLR.le, hR⟩, ⟨prm.hbarV.le, hv⟩⟩⟩

/-- `lightPolicy prm` is admissible under `IsRecommendedInterior prm`. -/
theorem lightPolicy_isAdmissible_of_interior (prm : ModelParams)
    (hInt : IsRecommendedInterior prm) : IsAdmissiblePolicy prm (lightPolicy prm) :=
  lightPolicy_isAdmissible prm hInt.1.le hInt.2.1.le hInt.2.2.1.le hInt.2.2.2.le

/-- Admissibility of a Markovian minor-agent control `α : ℝ → HealthState → ℝ`: measurable and
`[0, 1]`-valued on `[0, T] × HealthState`. -/
def IsAdmissibleMinorControl (T : ℝ) (α : ℝ → HealthState → ℝ) : Prop :=
  Measurable α ∧ ∀ t ∈ Set.Icc 0 T, ∀ e : HealthState, α t e ∈ Icc 0 1
theorem isAdmissibleMinorControl_def (T : ℝ) (α : ℝ → HealthState → ℝ) :
    IsAdmissibleMinorControl T α =
      (Measurable α ∧ ∀ t ∈ Set.Icc 0 T, ∀ e : HealthState, α t e ∈ Icc 0 1) := rfl

/-- Measurability of `α : ℝ → HealthState → ℝ` is equivalent to measurability of each state
coordinate `t ↦ α t e`. -/
theorem measurable_minorControl_iff (α : ℝ → HealthState → ℝ) :
    Measurable α ↔ ∀ e : HealthState, Measurable (fun t => α t e) := measurable_pi_iff

/-- Measurability of `Function.uncurry α` is equivalent to measurability of each coordinate. -/
theorem measurable_uncurry_minorControl_iff (α : ℝ → HealthState → ℝ) :
    Measurable (Function.uncurry α) ↔ ∀ e : HealthState, Measurable (fun t => α t e) := by
  refine ⟨fun h e => h.comp (measurable_id.prodMk measurable_const), fun h => ?_⟩
  have heq : Function.uncurry α = fun p : ℝ × HealthState =>
      if p.2 = .S then α p.1 .S else if p.2 = .I then α p.1 .I else α p.1 .R := by
    ext ⟨t, e⟩; cases e <;> rfl
  rw [heq]
  have hs (e : HealthState) : MeasurableSet {p : ℝ × HealthState | p.2 = e} :=
    measurableSet_eq_fun measurable_snd measurable_const
  exact Measurable.ite (hs .S) ((h .S).comp measurable_fst)
    (Measurable.ite (hs .I) ((h .I).comp measurable_fst) ((h .R).comp measurable_fst))

end ControlsAndPolicies

/-! ## 4. Controlled CTMC Generator, Kolmogorov Flow, and Action-State Law -/

section CTMCDynamics

/-- Time-dependent SIR transition rate matrix `Q(t, α, Z)` of a representative minor agent. -/
def minorRateMatrix (beta gamma eta : ℝ) (v Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ) (t : ℝ) :
    Matrix HealthState HealthState ℝ :=
  Matrix.of fun i j => match i, j with
    | .S, .I => beta * α t .S * Z t
    | .S, .R => v t
    | .S, .S => -(beta * α t .S * Z t + v t)
    | .I, .R => gamma
    | .I, .I => -gamma
    | .R, .S => eta
    | .R, .R => -eta
    | _, _ => 0

/-- Definitional entry evaluation of `minorRateMatrix`. -/
@[simp, grind =]
theorem minorRateMatrix_apply (beta gamma eta : ℝ) (v Z : ℝ → ℝ)
    (α : ℝ → HealthState → ℝ) (t : ℝ) (i j : HealthState) :
    minorRateMatrix beta gamma eta v Z α t i j = match i, j with
      | .S, .I => beta * α t .S * Z t | .S, .R => v t
      | .S, .S => -(beta * α t .S * Z t + v t)
      | .I, .R => gamma | .I, .I => -gamma | .R, .S => eta | .R, .R => -eta | _, _ => 0 := rfl

/-- Every row of `minorRateMatrix` sums to `0`. -/
theorem minorRateMatrix_row_sum (beta gamma eta : ℝ) (v Z : ℝ → ℝ)
    (α : ℝ → HealthState → ℝ) (t : ℝ) (i : HealthState) :
    ∑ j : HealthState, minorRateMatrix beta gamma eta v Z α t i j = 0 := by
  rw [sum_healthState]; cases i <;> simp

/-- `minorRateMatrix` is a `Matrix.IsMarkovGenerator` when transition rates are nonnegative. -/
theorem isMarkovGenerator_minorRateMatrix {beta gamma eta : ℝ} {v Z : ℝ → ℝ}
    {α : ℝ → HealthState → ℝ} {t : ℝ} (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (heta : 0 ≤ eta)
    (hv : 0 ≤ v t) (hZ : 0 ≤ Z t) (hα : 0 ≤ α t .S) :
    (minorRateMatrix beta gamma eta v Z α t).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij => ?_, minorRateMatrix_row_sum beta gamma eta v Z α t⟩
  cases i <;> cases j <;> simp_all only [minorRateMatrix_apply, ne_eq, not_true_eq_false,
    le_refl]; positivity

/-- Clamped and `[0, T]`-localized SIR generator for `minorRateMatrix`, guaranteeing boundedness
and `IsMarkovGenerator` on `[0, ∞)` while agreeing with `minorRateMatrix` on `[0, T]`. -/
noncomputable def clampedMinorGenerator (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ) (t : ℝ) : Matrix HealthState HealthState ℝ :=
  if t ∈ Set.Icc 0 prm.T then
    minorRateMatrix prm.beta prm.gamma prm.eta
      (fun s => clampBox prm.V prm.hV.le (θ.v s))
      (fun s => clamp01 (Z s)) (fun s e => clamp01 (α s e)) t
  else 0

/-- Definitional expansion of `clampedMinorGenerator`. -/
theorem clampedMinorGenerator_def (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ) (t : ℝ) : clampedMinorGenerator prm θ Z α t =
      if t ∈ Set.Icc 0 prm.T then minorRateMatrix prm.beta prm.gamma prm.eta
        (fun s => clampBox prm.V prm.hV.le (θ.v s))
        (fun s => clamp01 (Z s)) (fun s e => clamp01 (α s e)) t
      else 0 := rfl

/-- For every `t : ℝ`, `clampedMinorGenerator prm θ Z α t` is a `Matrix.IsMarkovGenerator`. -/
theorem isMarkovGenerator_clampedMinorGenerator (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ) (t : ℝ) :
    (clampedMinorGenerator prm θ Z α t).IsMarkovGenerator := by
  dsimp [clampedMinorGenerator]; split_ifs
  · exact isMarkovGenerator_minorRateMatrix prm.hbeta.le prm.hgamma.le prm.heta
      (clampBox_mem_Icc prm.V prm.hV.le (θ.v t)).1 (clamp01_mem_Icc (Z t)).1
      (clamp01_mem_Icc (α t .S)).1
  · exact Matrix.isMarkovGenerator_zero

/-- On `[0, T]` and under admissible `(θ, Z, α)`, `clampedMinorGenerator` agrees with
`minorRateMatrix`. -/
theorem clampedMinorGenerator_eq_minorRateMatrix {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 prm.T)
    (hv : θ.v t ∈ Icc 0 prm.V) (hZ : Z t ∈ Icc 0 1) (hα : α t .S ∈ Icc 0 1) :
    clampedMinorGenerator prm θ Z α t = minorRateMatrix prm.beta prm.gamma prm.eta θ.v Z α t := by
  rw [clampedMinorGenerator, ite_eq_left ht]; ext i j; cases i <;> cases j <;>
    simp [clampBox_eq_self prm.hV.le hv, clamp01_eq_self hZ, clamp01_eq_self hα]

/-- Uniform bound on `Matrix.totalOffDiagRate` for `clampedMinorGenerator`. -/
theorem totalOffDiagRate_clampedMinorGenerator_le (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ) (t : ℝ) :
    Matrix.totalOffDiagRate (clampedMinorGenerator prm θ Z α t) ≤
      prm.beta + prm.V + prm.gamma + prm.eta := by
  dsimp [clampedMinorGenerator]; split_ifs with ht
  · rw [Matrix.totalOffDiagRate_def, sum_healthState]
    let Q := minorRateMatrix prm.beta prm.gamma prm.eta
      (fun s => clampBox prm.V prm.hV.le (θ.v s)) (fun s => clamp01 (Z s))
      (fun s e => clamp01 (α s e)) t
    have hexp (i : HealthState) : ∑ j ∈ Finset.univ.erase i, Q i j = 0 - Q i i :=
      eq_sub_of_add_eq ((Finset.sum_erase_add Finset.univ (fun j => Q i j)
        (Finset.mem_univ i)).trans (minorRateMatrix_row_sum _ _ _ _ _ _ t i))
    change (∑ j ∈ Finset.univ.erase .S, Q .S j) + (∑ j ∈ Finset.univ.erase .I, Q .I j) +
      ∑ j ∈ Finset.univ.erase .R, Q .R j ≤ _
    rw [hexp .S, hexp .I, hexp .R]
    simp only [Q, zero_sub, minorRateMatrix_apply, neg_neg]
    have hprod : prm.beta * clamp01 (α t .S) * clamp01 (Z t) ≤ prm.beta :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (clamp01_mem_Icc _).2 prm.hbeta.le)
        (clamp01_mem_Icc _).2 (clamp01_mem_Icc _).1 (mul_nonneg prm.hbeta.le zero_le_one)).trans_eq
        (by ring)
    linarith [(clampBox_mem_Icc prm.V prm.hV.le (θ.v t)).2]
  · rw [Matrix.totalOffDiagRate_zero]; linarith [prm.hbeta, prm.hV, prm.hgamma, prm.heta]

/-- `clampedMinorGenerator` is a `Matrix.IsLocallyIntegrableGenerator` whenever the restrictions
of `θ.v`, `Z`, and `t ↦ α t .S` to `Icc 0 prm.T` are measurable. -/
theorem isLocallyIntegrableGenerator_clampedMinorGenerator (prm : ModelParams)
    (θ : PrincipalPolicy) (Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ)
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    (hZ : Measurable ((Icc 0 prm.T).indicator Z))
    (hα : Measurable ((Icc 0 prm.T).indicator (fun t => α t .S))) :
    Matrix.IsLocallyIntegrableGenerator (clampedMinorGenerator prm θ Z α) := by
  refine Matrix.isLocallyIntegrableGenerator_of_bounded ?_
    (fun t _ => isMarkovGenerator_clampedMinorGenerator prm θ Z α t)
    (fun t _ => totalOffDiagRate_clampedMinorGenerator_le prm θ Z α t)
  rw [Matrix.measurable_iff]; intro i j
  have hv_c := (measurable_clampBox prm.V prm.hV.le).comp hv
  have hZ_c := measurable_clamp01.comp hZ
  have hα_c := measurable_clamp01.comp hα
  have heq : (fun t => if t ∈ Icc 0 prm.T then minorRateMatrix prm.beta prm.gamma prm.eta
      (fun s => clampBox prm.V prm.hV.le ((Icc 0 prm.T).indicator θ.v s))
      (fun s => clamp01 ((Icc 0 prm.T).indicator Z s))
      (fun s _ => clamp01 ((Icc 0 prm.T).indicator (fun r => α r .S) s)) t i j else 0) =
      fun t => clampedMinorGenerator prm θ Z α t i j := by
    ext t; dsimp only [clampedMinorGenerator]; split_ifs with ht
    · simp [Set.indicator_of_mem ht]
    · rfl
  rw [← heq]; refine Measurable.ite measurableSet_Icc ?_ measurable_const
  cases i <;> cases j <;> simp only [minorRateMatrix_apply]
  · exact ((measurable_const.mul hα_c).mul hZ_c).add hv_c |>.neg
  · exact (measurable_const.mul hα_c).mul hZ_c
  · exact hv_c
  all_goals exact measurable_const

/-- Controlled minor-agent probability flow `p_t = π_0 ᵥ* P(0, t)` starting at `prm.pi0`. -/
noncomputable def minorStateFlow (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ) : ℝ → StateDist :=
  Matrix.markovFlow (clampedMinorGenerator prm θ Z α) prm.pi0

/-- Definitional expansion of `minorStateFlow`. -/
theorem minorStateFlow_def (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ) :
    minorStateFlow prm θ Z α = Matrix.markovFlow (clampedMinorGenerator prm θ Z α) prm.pi0 := rfl

/-- At `t = 0`, `minorStateFlow` equals `prm.pi0`. -/
@[simp, grind =]
theorem minorStateFlow_zero (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ) : minorStateFlow prm θ Z α 0 = prm.pi0 :=
  Matrix.markovFlow_zero _ _

/-- `minorStateFlow` stays inside `simplexSet` for `t ≥ 0` when the generator is locally
integrable. -/
theorem minorStateFlow_mem_simplex {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator (clampedMinorGenerator prm θ Z α))
    {t : ℝ} (ht : 0 ≤ t) : minorStateFlow prm θ Z α t ∈ simplexSet :=
  Matrix.markovFlow_mem_simplex ha prm.hpi0 ht

/-- Continuity of `minorStateFlow` on `[0, T]` when `clampedMinorGenerator` is locally
integrable. -/
theorem continuousOn_minorStateFlow {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator (clampedMinorGenerator prm θ Z α)) :
    ContinuousOn (minorStateFlow prm θ Z α) (Icc 0 prm.T) :=
  Matrix.continuousOn_markovFlow ha prm.pi0 prm.hT.le

/-- Coordinatewise KFP right-hand side vector for minor dynamics given `(v, Z, αS)` and `p`. -/
def minorKfpRhs (beta gamma eta v Z αS : ℝ) (p : StateDist) : StateDist :=
  stateDistMk (-beta * αS * Z * p .S - v * p .S + eta * p .R)
    (beta * αS * Z * p .S - gamma * p .I) (gamma * p .I + v * p .S - eta * p .R)
theorem minorKfpRhs_def (beta gamma eta v Z αS : ℝ) (p : StateDist) :
    minorKfpRhs beta gamma eta v Z αS p =
      stateDistMk (-beta * αS * Z * p .S - v * p .S + eta * p .R)
        (beta * αS * Z * p .S - gamma * p .I) (gamma * p .I + v * p .S - eta * p .R) := rfl

@[simp, grind =] theorem minorKfpRhs_apply_S (beta gamma eta v Z αS : ℝ) (p : StateDist) :
    minorKfpRhs beta gamma eta v Z αS p .S = -beta * αS * Z * p .S - v * p .S + eta * p .R := rfl
@[simp, grind =] theorem minorKfpRhs_apply_I (beta gamma eta v Z αS : ℝ) (p : StateDist) :
    minorKfpRhs beta gamma eta v Z αS p .I = beta * αS * Z * p .S - gamma * p .I := rfl
@[simp, grind =] theorem minorKfpRhs_apply_R (beta gamma eta v Z αS : ℝ) (p : StateDist) :
    minorKfpRhs beta gamma eta v Z αS p .R = gamma * p .I + v * p .S - eta * p .R := rfl

private lemma kfp_generator_rhs_eq (beta gamma eta v Z : ℝ) (α : HealthState → ℝ) (p : StateDist) :
    WithLp.toLp 2 (fun i : HealthState =>
      (∑ j ∈ Finset.univ.erase i, p j *
        minorRateMatrix beta gamma eta (fun _ => v) (fun _ => Z) (fun _ => α) 0 j i) -
      p i * ∑ j ∈ Finset.univ.erase i,
        minorRateMatrix beta gamma eta (fun _ => v) (fun _ => Z) (fun _ => α) 0 i j) =
      minorKfpRhs beta gamma eta v Z (α .S) p := by
  ext i
  let Q := minorRateMatrix beta gamma eta (fun _ => v) (fun _ => Z) (fun _ => α) 0
  have hin (k : HealthState) : (∑ j ∈ Finset.univ.erase k, p j * Q j k) =
      (∑ j : HealthState, p j * Q j k) - p k * Q k k :=
    eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k))
  have hout (k : HealthState) : (∑ j ∈ Finset.univ.erase k, Q k j) = 0 - Q k k := by
    rw [← minorRateMatrix_row_sum beta gamma eta (fun _ => v) (fun _ => Z) (fun _ => α) 0 k]
    exact eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k))
  change (∑ j ∈ Finset.univ.erase i, p j * Q j i) - p i * ∑ j ∈ Finset.univ.erase i, Q i j = _
  rw [hin, hout, sum_healthState]; cases i <;> simp [Q, minorKfpRhs] <;> ring

/-- Almost-everywhere Kolmogorov forward ODE satisfied by `minorStateFlow` on `[0, T]` with
clamped rates. -/
theorem ae_hasDerivAt_minorStateFlow_clamped {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator (clampedMinorGenerator prm θ Z α)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt (minorStateFlow prm θ Z α)
      (minorKfpRhs prm.beta prm.gamma prm.eta (clampBox prm.V prm.hV.le (θ.v t))
        (clamp01 (Z t)) (clamp01 (α t .S)) (minorStateFlow prm θ Z α t)) t := by
  filter_upwards [Matrix.ae_hasDerivAt_markovFlow ha prm.pi0 prm.hT.le,
    ae_restrict_mem measurableSet_Icc] with t hdt ht
  refine hdt.congr_deriv ?_
  have hQ : clampedMinorGenerator prm θ Z α t = minorRateMatrix prm.beta prm.gamma prm.eta
      (fun _ => clampBox prm.V prm.hV.le (θ.v t)) (fun _ => clamp01 (Z t))
      (fun _ e => clamp01 (α t e)) 0 := by
    rw [clampedMinorGenerator, ite_eq_left ht]; ext i j; cases i <;> cases j <;> rfl
  simp only [minorStateFlow, hQ]; exact kfp_generator_rhs_eq prm.beta prm.gamma prm.eta _ _ _ _

/-- Almost-everywhere Kolmogorov forward ODE satisfied by `minorStateFlow` on `[0, T]` for
admissible controls `(θ, Z, α)`. -/
theorem ae_hasDerivAt_minorStateFlow {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ}
    (hθ : IsAdmissiblePolicy prm θ) (hZm : Measurable ((Icc 0 prm.T).indicator Z))
    (hZb : ∀ t ∈ Icc 0 prm.T, Z t ∈ Icc 0 1) (hα : IsAdmissibleMinorControl prm.T α) :
    ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt (minorStateFlow prm θ Z α)
      (minorKfpRhs prm.beta prm.gamma prm.eta (θ.v t) (Z t) (α t .S)
        (minorStateFlow prm θ Z α t)) t := by
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α
    (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    (((measurable_minorControl_iff α).mp hα.1 .S).indicator measurableSet_Icc)
  filter_upwards [ae_hasDerivAt_minorStateFlow_clamped ha,
    ae_restrict_mem measurableSet_Icc] with t hdt ht
  rwa [clampBox_eq_self prm.hV.le (hθ.2.2.2.2 t ht).2.2.2, clamp01_eq_self (hZb t ht),
    clamp01_eq_self (hα.2 t ht .S)] at hdt

/-- Joint action-state probability distribution `ρ_t` induced by state distribution `p` and
state-dependent control `α : HealthState → ℝ`. -/
noncomputable def actionStateLaw (p : StateDist) (α : HealthState → ℝ) :
    Measure (ℝ × HealthState) :=
  ∑ e : HealthState, ENNReal.ofReal (max (p e) 0) • Measure.dirac (α e, e)
theorem actionStateLaw_def (p : StateDist) (α : HealthState → ℝ) : actionStateLaw p α =
    ∑ e : HealthState, ENNReal.ofReal (max (p e) 0) • Measure.dirac (α e, e) := rfl

/-- When `p ∈ simplexSet`, `actionStateLaw p α` is a probability measure. -/
theorem isProbabilityMeasure_actionStateLaw {p : StateDist} (hp : p ∈ simplexSet)
    (α : HealthState → ℝ) : IsProbabilityMeasure (actionStateLaw p α) := by
  constructor
  have heval : actionStateLaw p α Set.univ = ∑ e : HealthState, ENNReal.ofReal (p e) := by
    rw [actionStateLaw, sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one,
      max_eq_left (hp.1 e)]
  rw [heval, sum_healthState, ← ENNReal.ofReal_add (hp.1 .S) (hp.1 .I),
    ← ENNReal.ofReal_add (add_nonneg (hp.1 .S) (hp.1 .I)) (hp.1 .R)]
  have hsum : p .S + p .I + p .R = 1 := by rw [← sum_healthState]; exact hp.2
  rw [hsum, ENNReal.ofReal_one]

/-- Mean-field infected socialization level `Z_t = ∫_A a ρ_t(da, I)` of an action-state law. -/
noncomputable def infectedMeanSoc (ρ : Measure (ℝ × HealthState)) : ℝ :=
  ∫ x in {q : ℝ × HealthState | q.2 = .I}, x.1 ∂ρ
theorem infectedMeanSoc_def (ρ : Measure (ℝ × HealthState)) :
    infectedMeanSoc ρ = ∫ x in {q : ℝ × HealthState | q.2 = .I}, x.1 ∂ρ := rfl

/-- Explicit formula `infectedMeanSoc (actionStateLaw p α) = α .I * p .I` for nonnegative `p`. -/
theorem infectedMeanSoc_actionStateLaw {p : StateDist} (hp : ∀ e, 0 ≤ p e) (α : HealthState → ℝ) :
    infectedMeanSoc (actionStateLaw p α) = α .I * p .I := by
  let S : Set (ℝ × HealthState) := {q : ℝ × HealthState | q.2 = .I}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_snd measurable_const
  have hmeas_dirac : StronglyMeasurable (S.indicator fun x : ℝ × HealthState => x.1) :=
    (measurable_fst.indicator hS).stronglyMeasurable
  have hfin (e : HealthState) : Integrable (S.indicator fun x : ℝ × HealthState => x.1)
      (ENNReal.ofReal (max (p e) 0) • Measure.dirac (α e, e)) :=
    (integrable_dirac' hmeas_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [infectedMeanSoc, ← MeasureTheory.integral_indicator hS, actionStateLaw,
    integral_finsetSum_measure (fun e _ => hfin e), sum_healthState]
  have hdir (e : HealthState) :
      (∫ x : ℝ × HealthState, S.indicator (fun y => y.1) x ∂
        (ENNReal.ofReal (max (p e) 0) • Measure.dirac (α e, e))) =
          max (p e) 0 * S.indicator (fun y => y.1) (α e, e) := by
    rw [MeasureTheory.integral_smul_measure, integral_dirac' _ _ hmeas_dirac,
      ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
  rw [hdir .S, hdir .I, hdir .R]
  simp only [S, mem_ofPred_eq, reduceCtorEq, not_false_eq_true, indicator_of_notMem,
    indicator_of_mem, max_eq_left (hp .I)]
  ring

end CTMCDynamics

/-! ## 5. Minor Agent Objective, Value Function, MFNE, Principal Objective, and SMFE -/

section ObjectivesAndEquilibria

/-- Instantaneous running cost of a minor agent at `(t, e, a)` under guideline `θ`. -/
def minorRunningCost (θ : PrincipalPolicy) (cI t : ℝ) (e : HealthState) (a : ℝ) : ℝ :=
  match e with | .S => (θ.lS t - a) ^ 2 | .I => (θ.lI t - a) ^ 2 + cI | .R => (θ.lR t - a) ^ 2
@[simp, grind =] theorem minorRunningCost_apply (θ : PrincipalPolicy) (cI t : ℝ) (e : HealthState)
    (a : ℝ) : minorRunningCost θ cI t e a = match e with
      | .S => (θ.lS t - a) ^ 2 | .I => (θ.lI t - a) ^ 2 + cI | .R => (θ.lR t - a) ^ 2 := rfl

/-- Nonnegativity of `minorRunningCost` when `0 ≤ c_I`. -/
theorem minorRunningCost_nonneg (θ : PrincipalPolicy) {cI : ℝ} (hcI : 0 ≤ cI)
    (t : ℝ) (e : HealthState) (a : ℝ) : 0 ≤ minorRunningCost θ cI t e a := by
  cases e <;> dsimp [minorRunningCost] <;> positivity

/-- Expected remaining minor-agent cost from `(t, e)` under `(θ, Z, α)`. -/
noncomputable def minorCostFrom (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ) (t : ℝ) (e : HealthState) : ℝ :=
  ∫ τ in t..prm.T, ∑ e' : HealthState,
    Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e e' *
      minorRunningCost θ prm.cI τ e' (α τ e')
theorem minorCostFrom_def (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (α : ℝ → HealthState → ℝ) (t : ℝ) (e : HealthState) :
    minorCostFrom prm θ Z α t e = ∫ τ in t..prm.T, ∑ e' : HealthState,
      Matrix.markovEvolution (clampedMinorGenerator prm θ Z α) t τ e e' *
        minorRunningCost θ prm.cI τ e' (α τ e') := rfl

/-- Total expected minor-agent cost `J(α; Z)` integrated against initial distribution `π_0`. -/
noncomputable def minorCost (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (α : ℝ → HealthState → ℝ) : ℝ :=
  ∑ e : HealthState, prm.pi0 e * minorCostFrom prm θ Z α 0 e
theorem minorCost_def (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (α : ℝ → HealthState → ℝ) :
    minorCost prm θ Z α = ∑ e : HealthState, prm.pi0 e * minorCostFrom prm θ Z α 0 e := rfl

/-- Minor-agent value function `u_t(e)` as infimum of `minorCostFrom` over admissible controls. -/
noncomputable def minorValue (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (t : ℝ) (e : HealthState) : ℝ :=
  sInf ((fun α : {α : ℝ → HealthState → ℝ // IsAdmissibleMinorControl prm.T α} =>
    minorCostFrom prm θ Z α.1 t e) '' Set.univ)
theorem minorValue_def (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) (t : ℝ)
    (e : HealthState) : minorValue prm θ Z t e =
      sInf ((fun α : {α : ℝ → HealthState → ℝ // IsAdmissibleMinorControl prm.T α} =>
        minorCostFrom prm θ Z α.1 t e) '' Set.univ) := rfl

/-- Nonnegativity of `minorCostFrom` for `t ∈ [0, T]` under a locally integrable generator. -/
theorem minorCostFrom_nonneg {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator (clampedMinorGenerator prm θ Z α))
    {t : ℝ} (ht : t ∈ Set.Icc 0 prm.T) (e : HealthState) :
    0 ≤ minorCostFrom prm θ Z α t e :=
  intervalIntegral.integral_nonneg ht.2 fun τ hτ => Finset.sum_nonneg fun e' _ =>
    mul_nonneg ((Matrix.isStochasticMatrix_markovEvolution ha ht.1 hτ.1).nonneg e e')
      (minorRunningCost_nonneg θ prm.hcI.le τ e' (α τ e'))

/-- Nonnegativity of `minorCost` under a locally integrable generator. -/
theorem minorCost_nonneg {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {α : ℝ → HealthState → ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator (clampedMinorGenerator prm θ Z α)) :
    0 ≤ minorCost prm θ Z α :=
  Finset.sum_nonneg fun e _ =>
    mul_nonneg (prm.hpi0.1 e) (minorCostFrom_nonneg ha ⟨le_rfl, prm.hT.le⟩ e)

/-- The set of admissible `minorCostFrom` values is bounded below by `0` for `t ∈ [0, T]`. -/
theorem bddBelow_minorCostFrom {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    (hZ : Measurable ((Icc 0 prm.T).indicator Z))
    {t : ℝ} (ht : t ∈ Set.Icc 0 prm.T) (e : HealthState) :
    BddBelow ((fun α : {α : ℝ → HealthState → ℝ // IsAdmissibleMinorControl prm.T α} =>
      minorCostFrom prm θ Z α.1 t e) '' Set.univ) :=
  ⟨0, by
    rintro _ ⟨α, -, rfl⟩
    have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α.1 hv hZ
      (((measurable_minorControl_iff α.1).mp α.2.1 .S).indicator measurableSet_Icc)
    exact minorCostFrom_nonneg ha ht e⟩

/-- Nonnegativity of `minorValue` for `t ∈ [0, T]` when `θ.v` and `Z` are measurable on `[0, T]`.
-/
theorem minorValue_nonneg {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    (hZ : Measurable ((Icc 0 prm.T).indicator Z))
    {t : ℝ} (ht : t ∈ Set.Icc 0 prm.T) (e : HealthState) :
    0 ≤ minorValue prm θ Z t e := by
  have h0 : IsAdmissibleMinorControl prm.T (fun _ _ => (0 : ℝ)) :=
    ⟨measurable_const, fun _ _ _ => ⟨le_rfl, zero_le_one⟩⟩
  refine le_csInf ⟨minorCostFrom prm θ Z (fun _ _ => 0) t e, ⟨⟨_, h0⟩, mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨α, -, rfl⟩
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α.1 hv hZ
    (((measurable_minorControl_iff α.1).mp α.2.1 .S).indicator measurableSet_Icc)
  exact minorCostFrom_nonneg ha ht e

/-- Mean-field game Nash equilibrium (MFNE) predicate for `(α̂, Ẑ)` under principal policy `θ`:
admissibility of `α̂`, mean-field consistency `Ẑ_t = ∫ a ρ_t(da, I)`, and individual optimality
`J(α̂; Ẑ) ≤ J(α; Ẑ)`. -/
def IsMFNE (prm : ModelParams) (θ : PrincipalPolicy)
    (αHat : ℝ → HealthState → ℝ) (ZHat : ℝ → ℝ) : Prop :=
  IsAdmissibleMinorControl prm.T αHat ∧
    Measurable ((Icc 0 prm.T).indicator ZHat) ∧
    (∀ t ∈ Set.Icc 0 prm.T,
      ZHat t = infectedMeanSoc (actionStateLaw (minorStateFlow prm θ ZHat αHat t) (αHat t))) ∧
    (∀ α, IsAdmissibleMinorControl prm.T α → minorCost prm θ ZHat αHat ≤ minorCost prm θ ZHat α)

/-- Definitional expansion of `IsMFNE`. -/
theorem isMFNE_def (prm : ModelParams) (θ : PrincipalPolicy)
    (αHat : ℝ → HealthState → ℝ) (ZHat : ℝ → ℝ) : IsMFNE prm θ αHat ZHat =
      (IsAdmissibleMinorControl prm.T αHat ∧
        Measurable ((Icc 0 prm.T).indicator ZHat) ∧
        (∀ t ∈ Set.Icc 0 prm.T,
          ZHat t =
            infectedMeanSoc (actionStateLaw (minorStateFlow prm θ ZHat αHat t) (αHat t))) ∧
        (∀ α, IsAdmissibleMinorControl prm.T α →
          minorCost prm θ ZHat αHat ≤ minorCost prm θ ZHat α)) := rfl

/-- Any MFNE profile induces a locally integrable Markov generator whenever `θ.v` is measurable on
`[0, T]`. -/
theorem IsMFNE.isLocallyIntegrableGenerator {prm : ModelParams} {θ : PrincipalPolicy}
    {αHat : ℝ → HealthState → ℝ} {ZHat : ℝ → ℝ} (h : IsMFNE prm θ αHat ZHat)
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v)) :
    Matrix.IsLocallyIntegrableGenerator (clampedMinorGenerator prm θ ZHat αHat) :=
  isLocallyIntegrableGenerator_clampedMinorGenerator prm θ ZHat αHat hv h.2.1
    (((measurable_minorControl_iff αHat).mp h.1.1 .S).indicator measurableSet_Icc)

/-- Consistency equation `Ẑ_t = α̂_t(I) p_t(I)` for any MFNE on `[0, T]` when `θ.v` is measurable
on `[0, T]`. -/
theorem IsMFNE.ZHat_apply_eq {prm : ModelParams} {θ : PrincipalPolicy}
    {αHat : ℝ → HealthState → ℝ} {ZHat : ℝ → ℝ} (h : IsMFNE prm θ αHat ZHat)
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    {t : ℝ} (ht : t ∈ Set.Icc 0 prm.T) :
    ZHat t = αHat t .I * minorStateFlow prm θ ZHat αHat t .I := by
  rw [h.2.2.1 t ht]
  exact infectedMeanSoc_actionStateLaw
    (minorStateFlow_mem_simplex (h.isLocallyIntegrableGenerator hv) ht.1).1 (αHat t)

/-- Every MFNE mean-field interaction `Ẑ_t` takes values in `[0, 1]` on `[0, T]`. -/
theorem IsMFNE.ZHat_mem_Icc {prm : ModelParams} {θ : PrincipalPolicy}
    {αHat : ℝ → HealthState → ℝ} {ZHat : ℝ → ℝ} (h : IsMFNE prm θ αHat ZHat)
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    {t : ℝ} (ht : t ∈ Set.Icc 0 prm.T) : ZHat t ∈ Icc 0 1 := by
  rw [h.ZHat_apply_eq hv ht]
  have hα := h.1.2 t ht .I
  have hp := minorStateFlow_mem_simplex (h.isLocallyIntegrableGenerator hv) ht.1
  refine ⟨mul_nonneg hα.1 (hp.1 .I), ?_⟩
  have h1 : αHat t .I * minorStateFlow prm θ ZHat αHat t .I ≤ 1 * 1 :=
    mul_le_mul hα.2 (ODE.coord_le_of_mem_massSimplex hp .I) (hp.1 .I) zero_le_one
  linarith

/-- Instantaneous principal budget drift `b(t, θ_t, p_t)` (`eq:budget_spec`). -/
def budgetDrift (prm : ModelParams) (θ : PrincipalPolicy) (p : StateDist) (t : ℝ) : ℝ :=
  -prm.mS * (1 - θ.lS t) * p .S - prm.mI * (1 - θ.lI t) * p .I -
    prm.mR * (1 - θ.lR t) * p .R - prm.mv * θ.v t * p .S
theorem budgetDrift_def (prm : ModelParams) (θ : PrincipalPolicy) (p : StateDist) (t : ℝ) :
    budgetDrift prm θ p t = -prm.mS * (1 - θ.lS t) * p .S - prm.mI * (1 - θ.lI t) * p .I -
      prm.mR * (1 - θ.lR t) * p .R - prm.mv * θ.v t * p .S := rfl

/-- Principal budget trajectory `B_t = b_0 + ∫_0^t b(s, θ_s, p_s) ds`. -/
noncomputable def budgetTraj (prm : ModelParams) (θ : PrincipalPolicy)
    (p : ℝ → StateDist) (t : ℝ) : ℝ :=
  prm.b0 + ∫ s in (0 : ℝ)..t, budgetDrift prm θ (p s) s
theorem budgetTraj_def (prm : ModelParams) (θ : PrincipalPolicy) (p : ℝ → StateDist) (t : ℝ) :
    budgetTraj prm θ p t = prm.b0 + ∫ s in (0 : ℝ)..t, budgetDrift prm θ (p s) s := rfl

/-- At `t = 0`, `budgetTraj prm θ p 0 = prm.b0`. -/
@[simp, grind =]
theorem budgetTraj_zero (prm : ModelParams) (θ : PrincipalPolicy) (p : ℝ → StateDist) :
    budgetTraj prm θ p 0 = prm.b0 := by simp [budgetTraj]

/-- Nonpositivity of `budgetDrift` for admissible policies and simplex distributions. -/
theorem budgetDrift_nonpos {prm : ModelParams} {θ : PrincipalPolicy} {p : StateDist} {t : ℝ}
    (ht : t ∈ Icc 0 prm.T) (hθ : IsAdmissiblePolicy prm θ) (hp : p ∈ simplexSet) :
    budgetDrift prm θ p t ≤ 0 := by
  have hb := hθ.2.2.2.2 t ht
  have hS := mul_nonneg (mul_nonneg prm.hmS.le (sub_nonneg.mpr hb.1.2)) (hp.1 .S)
  have hI := mul_nonneg (mul_nonneg prm.hmI.le (sub_nonneg.mpr hb.2.1.2)) (hp.1 .I)
  have hR := mul_nonneg (mul_nonneg prm.hmR.le (sub_nonneg.mpr hb.2.2.1.2)) (hp.1 .R)
  have hv := mul_nonneg (mul_nonneg prm.hmv.le hb.2.2.2.1) (hp.1 .S)
  dsimp [budgetDrift]; linarith

/-- Lower bound on `budgetDrift` for admissible policies and simplex distributions. -/
theorem budgetDrift_ge {prm : ModelParams} {θ : PrincipalPolicy} {p : StateDist} {t : ℝ}
    (ht : t ∈ Icc 0 prm.T) (hθ : IsAdmissiblePolicy prm θ) (hp : p ∈ simplexSet) :
    -(prm.mS + prm.mI + prm.mR + prm.mv * prm.V) ≤ budgetDrift prm θ p t := by
  have hb := hθ.2.2.2.2 t ht
  have hterm {m l q : ℝ} (hm : 0 ≤ m) (hl : l ∈ Icc 0 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
      m * (1 - l) * q ≤ m :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hl.1] : 1 - l ≤ 1) hm) hq1 hq
      (mul_nonneg hm zero_le_one)).trans_eq (by ring)
  have h1 := hterm prm.hmS.le hb.1 (hp.1 .S) (ODE.coord_le_of_mem_massSimplex hp .S)
  have h2 := hterm prm.hmI.le hb.2.1 (hp.1 .I) (ODE.coord_le_of_mem_massSimplex hp .I)
  have h3 := hterm prm.hmR.le hb.2.2.1 (hp.1 .R) (ODE.coord_le_of_mem_massSimplex hp .R)
  have h4 : prm.mv * θ.v t * p .S ≤ prm.mv * prm.V :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hb.2.2.2.2 prm.hmv.le)
      (ODE.coord_le_of_mem_massSimplex hp .S) (hp.1 .S) (mul_nonneg prm.hmv.le prm.hV.le)).trans_eq
      (by ring)
  dsimp [budgetDrift]; linarith

/-- Uniform bound on `|budgetTraj prm θ p t|` along any admissible policy and simplex flow. -/
theorem abs_budgetTraj_le {prm : ModelParams} {θ : PrincipalPolicy} {p : ℝ → StateDist}
    (hθ : IsAdmissiblePolicy prm θ) (hp : ∀ s ∈ Icc 0 prm.T, p s ∈ simplexSet)
    (hint : IntervalIntegrable (fun s => budgetDrift prm θ (p s) s) volume 0 prm.T)
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    |budgetTraj prm θ p t| ≤ prm.b0 + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * prm.T := by
  let M := prm.mS + prm.mI + prm.mR + prm.mv * prm.V
  have hM : 0 ≤ M := by
    dsimp [M]; linarith [prm.hmS, prm.hmI, prm.hmR, mul_nonneg prm.hmv.le prm.hV.le]
  have hint_t := hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le prm.hT.le ▸ ht))
  have h_le : ∫ s in (0 : ℝ)..t, budgetDrift prm θ (p s) s ≤ 0 := by
    simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on ht.1 hint_t
      intervalIntegrable_const fun s hs =>
      budgetDrift_nonpos ⟨hs.1, hs.2.trans ht.2⟩ hθ (hp s ⟨hs.1, hs.2.trans ht.2⟩)
  have hlow : -M * t ≤ ∫ s in (0 : ℝ)..t, budgetDrift prm θ (p s) s := by
    rw [← (by simp [smul_eq_mul, mul_comm] : ∫ _ in (0 : ℝ)..t, -M = -M * t)]
    exact intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hint_t fun s hs =>
      budgetDrift_ge ⟨hs.1, hs.2.trans ht.2⟩ hθ (hp s ⟨hs.1, hs.2.trans ht.2⟩)
  have hMt : M * t ≤ M * prm.T := mul_le_mul_of_nonneg_left ht.2 hM
  have hMT : 0 ≤ M * prm.T := mul_nonneg hM prm.hT.le
  rw [abs_le]; dsimp [budgetTraj, M] at *; constructor <;> linarith [prm.hb0]

/-- Under `IsBudgetSurplusHorizon prm`, terminal budget stays strictly positive. -/
theorem budgetTraj_pos_of_isBudgetSurplusHorizon {prm : ModelParams} {θ : PrincipalPolicy}
    {p : ℝ → StateDist} (hSur : IsBudgetSurplusHorizon prm) (hθ : IsAdmissiblePolicy prm θ)
    (hp : ∀ s ∈ Icc 0 prm.T, p s ∈ simplexSet)
    (hint : IntervalIntegrable (fun s => budgetDrift prm θ (p s) s) volume 0 prm.T) :
    0 < budgetTraj prm θ p prm.T := by
  let M := prm.mS + prm.mI + prm.mR + prm.mv * prm.V
  have hlow : -M * prm.T ≤ ∫ s in (0 : ℝ)..prm.T, budgetDrift prm θ (p s) s := by
    rw [← (by simp [smul_eq_mul, mul_comm] : ∫ _ in (0 : ℝ)..prm.T, -M = -M * prm.T)]
    exact intervalIntegral.integral_mono_on prm.hT.le intervalIntegrable_const hint fun s hs =>
      budgetDrift_ge hs hθ (hp s hs)
  rw [isBudgetSurplusHorizon_def] at hSur; dsimp [budgetTraj, M] at *; linarith

/-- Principal running cost `Φ_p(p(I)) + Φ_λ(λ) + Φ_v(v)`. -/
noncomputable def principalRunningCost (prm : ModelParams) (p : StateDist)
    (lS lI lR v : ℝ) : ℝ :=
  prm.Kp * p .I ^ 2 + (1 / 2) * (prm.KS * (lS - prm.barLS) ^ 2 +
    prm.KI * (lI - prm.barLI) ^ 2 + prm.KR * (lR - prm.barLR) ^ 2 +
    prm.Kv * (v - prm.barV) ^ 2)
theorem principalRunningCost_def (prm : ModelParams) (p : StateDist) (lS lI lR v : ℝ) :
    principalRunningCost prm p lS lI lR v =
      prm.Kp * p .I ^ 2 + (1 / 2) * (prm.KS * (lS - prm.barLS) ^ 2 +
        prm.KI * (lI - prm.barLI) ^ 2 + prm.KR * (lR - prm.barLR) ^ 2 +
        prm.Kv * (v - prm.barV) ^ 2) := rfl

/-- Nonnegativity of `principalRunningCost`. -/
theorem principalRunningCost_nonneg (prm : ModelParams) (p : StateDist) (lS lI lR v : ℝ) :
    0 ≤ principalRunningCost prm p lS lI lR v := by
  dsimp [principalRunningCost]
  have hKp := prm.hKp.le; have hKS := prm.hKS.le; have hKI := prm.hKI.le
  have hKR := prm.hKR.le; have hKv := prm.hKv.le; positivity

/-- Principal soft terminal budget deficit penalty `Ψ(B_T) = K^b (min {0, B_T})^2`. -/
def principalTerminalCost (prm : ModelParams) (BT : ℝ) : ℝ := prm.Kb * (min 0 BT) ^ 2
theorem principalTerminalCost_def (prm : ModelParams) (BT : ℝ) :
    principalTerminalCost prm BT = prm.Kb * (min 0 BT) ^ 2 := rfl

/-- Nonnegativity of `principalTerminalCost`. -/
theorem principalTerminalCost_nonneg (prm : ModelParams) (BT : ℝ) :
    0 ≤ principalTerminalCost prm BT := mul_nonneg prm.hKb.le (sq_nonneg _)

/-- Exact differentiability of `Ψ(B) = K^b (min {0, B})^2` everywhere on `ℝ`. -/
theorem hasDerivAt_principalTerminalCost (prm : ModelParams) (BT : ℝ) :
    HasDerivAt (principalTerminalCost prm) (2 * prm.Kb * min 0 BT) BT := by
  have hmin : HasDerivAt (fun s : ℝ => (min 0 s) ^ 2) (2 * min 0 BT) BT := by
    rcases lt_trichotomy BT 0 with hlt | rfl | hgt
    · rw [min_eq_right hlt.le]
      exact (by simpa using hasDerivAt_pow 2 BT : HasDerivAt (fun s => s ^ 2) (2 * BT) BT)
        |>.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hlt) fun s hs => by
          dsimp only; rw [min_eq_right hs.le])
    · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun h : ℝ => |h|) ?_
        ((continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp))
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
        Real.norm_eq_abs]
      have hle : |min 0 h| ≤ |h| := by
        rcases le_total 0 h with h0 | h0 <;> simp [h0]
      calc |h|⁻¹ * (|min 0 h| * |min 0 h|) ≤ |h|⁻¹ * (|h| * |h|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hle hle (abs_nonneg _) (abs_nonneg _))
              (inv_nonneg.mpr (abs_nonneg h))
        _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
    · rw [min_eq_left hgt.le, mul_zero]
      exact (hasDerivAt_const BT (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hgt) fun s hs => by
          dsimp only; rw [min_eq_left hs.le, zero_pow two_ne_zero])
  have hfn : (fun y => prm.Kb * min 0 y ^ 2) = principalTerminalCost prm := rfl
  simpa only [hfn, mul_assoc, mul_left_comm] using hmin.const_mul prm.Kb

/-- Principal objective `J_G(θ)` evaluated along trajectory `p`. -/
noncomputable def principalCost (prm : ModelParams) (θ : PrincipalPolicy)
    (p : ℝ → StateDist) : ℝ :=
  (∫ t in (0 : ℝ)..prm.T, principalRunningCost prm (p t) (θ.lS t) (θ.lI t) (θ.lR t) (θ.v t)) +
    principalTerminalCost prm (budgetTraj prm θ p prm.T)
theorem principalCost_def (prm : ModelParams) (θ : PrincipalPolicy) (p : ℝ → StateDist) :
    principalCost prm θ p =
      (∫ t in (0 : ℝ)..prm.T, principalRunningCost prm (p t) (θ.lS t) (θ.lI t) (θ.lR t) (θ.v t)) +
        principalTerminalCost prm (budgetTraj prm θ p prm.T) := rfl

/-- Nonnegativity of `principalCost`. -/
theorem principalCost_nonneg (prm : ModelParams) (θ : PrincipalPolicy) (p : ℝ → StateDist) :
    0 ≤ principalCost prm θ p :=
  add_nonneg (intervalIntegral.integral_nonneg prm.hT.le fun t _ =>
    principalRunningCost_nonneg prm (p t) (θ.lS t) (θ.lI t) (θ.lR t) (θ.v t))
    (principalTerminalCost_nonneg prm _)

/-- Stackelberg mean-field equilibrium (SMFE) relative to a follower response map `pStar`. -/
def IsSMFE (prm : ModelParams) (θStar : PrincipalPolicy)
    (pStar : PrincipalPolicy → ℝ → StateDist) : Prop :=
  IsAdmissiblePolicy prm θStar ∧ ∀ θ, IsAdmissiblePolicy prm θ →
    principalCost prm θStar (pStar θStar) ≤ principalCost prm θ (pStar θ)
theorem isSMFE_def (prm : ModelParams) (θStar : PrincipalPolicy)
    (pStar : PrincipalPolicy → ℝ → StateDist) : IsSMFE prm θStar pStar =
      (IsAdmissiblePolicy prm θStar ∧ ∀ θ, IsAdmissiblePolicy prm θ →
        principalCost prm θStar (pStar θStar) ≤ principalCost prm θ (pStar θ)) := rfl

/-- Relational Stackelberg mean-field equilibrium predicate directly over `IsMFNE` responses. -/
def IsStackelbergEquilibrium (prm : ModelParams) (θStar : PrincipalPolicy) : Prop :=
  IsAdmissiblePolicy prm θStar ∧ ∃ αStar ZStar, IsMFNE prm θStar αStar ZStar ∧
    ∀ θ, IsAdmissiblePolicy prm θ → ∀ α Z, IsMFNE prm θ α Z →
      principalCost prm θStar (minorStateFlow prm θStar ZStar αStar) ≤
        principalCost prm θ (minorStateFlow prm θ Z α)
theorem isStackelbergEquilibrium_def (prm : ModelParams) (θStar : PrincipalPolicy) :
    IsStackelbergEquilibrium prm θStar =
      (IsAdmissiblePolicy prm θStar ∧ ∃ αStar ZStar, IsMFNE prm θStar αStar ZStar ∧
        ∀ θ, IsAdmissiblePolicy prm θ → ∀ α Z, IsMFNE prm θ α Z →
          principalCost prm θStar (minorStateFlow prm θStar ZStar αStar) ≤
            principalCost prm θ (minorStateFlow prm θ Z α)) := rfl

/-- A relational `IsStackelbergEquilibrium` induces `IsSMFE` when every admissible policy
admits an MFNE whose density flow equals `pStar θ`. -/
theorem IsStackelbergEquilibrium.to_isSMFE {prm : ModelParams} {θStar : PrincipalPolicy}
    {pStar : PrincipalPolicy → ℝ → StateDist}
    (hEq : IsStackelbergEquilibrium prm θStar)
    (hExist : ∀ θ, IsAdmissiblePolicy prm θ → ∃ α Z, IsMFNE prm θ α Z)
    (hFlow : ∀ θ, IsAdmissiblePolicy prm θ → ∀ α Z, IsMFNE prm θ α Z →
      minorStateFlow prm θ Z α = pStar θ) : IsSMFE prm θStar pStar := by
  rcases hEq with ⟨hAdmStar, αStar, ZStar, hMFNEStar, hOpt⟩
  refine ⟨hAdmStar, fun θ hAdm => ?_⟩
  rcases hExist θ hAdm with ⟨α, Z, hMFNE⟩
  rw [← hFlow θStar hAdmStar αStar ZStar hMFNEStar, ← hFlow θ hAdm α Z hMFNE]
  exact hOpt θ hAdm α Z hMFNE

end ObjectivesAndEquilibria

/-! ## 6. Principal Hamiltonian and Exact Partial Derivatives -/

section PrincipalHamiltonian

/-- Closed-form MFNE susceptible socialization rate `α̂^S = λ^S + β (λ^I p^I)(u^S - u^I)/2`. -/
noncomputable def minorAlphaHatS (beta lS lI pI uS uI : ℝ) : ℝ :=
  lS + beta * (lI * pI) * (uS - uI) / 2

/-- Definitional expansion of `minorAlphaHatS`. -/
theorem minorAlphaHatS_def (beta lS lI pI uS uI : ℝ) :
    minorAlphaHatS beta lS lI pI uS uI = lS + beta * (lI * pI) * (uS - uI) / 2 := rfl

/-- Closed-loop minor KFP drift vector `f_p(p, u, λ, v)` on `StateDist`. -/
noncomputable def kfpDriftVec (beta gamma eta : ℝ) (p u : StateDist) (lS lI v : ℝ) :
    StateDist :=
  let aS := minorAlphaHatS beta lS lI (p .I) (u .S) (u .I)
  stateDistMk (-beta * aS * lI * p .I * p .S - v * p .S + eta * p .R)
    (beta * aS * lI * p .I * p .S - gamma * p .I) (gamma * p .I + v * p .S - eta * p .R)
theorem kfpDriftVec_def (beta gamma eta : ℝ) (p u : StateDist) (lS lI v : ℝ) :
    kfpDriftVec beta gamma eta p u lS lI v =
      stateDistMk (-beta * minorAlphaHatS beta lS lI (p .I) (u .S) (u .I) * lI * p .I * p .S -
          v * p .S + eta * p .R)
        (beta * minorAlphaHatS beta lS lI (p .I) (u .S) (u .I) * lI * p .I * p .S - gamma * p .I)
        (gamma * p .I + v * p .S - eta * p .R) := rfl

@[simp, grind =] theorem kfpDriftVec_apply_S (beta gamma eta : ℝ) (p u : StateDist)
    (lS lI v : ℝ) : kfpDriftVec beta gamma eta p u lS lI v .S =
      -beta * minorAlphaHatS beta lS lI (p .I) (u .S) (u .I) * lI * p .I * p .S -
        v * p .S + eta * p .R := rfl
@[simp, grind =] theorem kfpDriftVec_apply_I (beta gamma eta : ℝ) (p u : StateDist)
    (lS lI v : ℝ) : kfpDriftVec beta gamma eta p u lS lI v .I =
      beta * minorAlphaHatS beta lS lI (p .I) (u .S) (u .I) * lI * p .I * p .S -
        gamma * p .I := rfl
@[simp, grind =] theorem kfpDriftVec_apply_R (beta gamma eta : ℝ) (p u : StateDist)
    (lS lI v : ℝ) : kfpDriftVec beta gamma eta p u lS lI v .R =
      gamma * p .I + v * p .S - eta * p .R := rfl

/-- The coordinates of `kfpDriftVec` sum to `0` identically. -/
theorem sum_kfpDriftVec (beta gamma eta : ℝ) (p u : StateDist) (lS lI v : ℝ) :
    ∑ e : HealthState, kfpDriftVec beta gamma eta p u lS lI v e = 0 := by
  rw [sum_healthState]; simp; ring

/-- Closed-loop minor HJB drift vector `f_u(p^I, u, λ, v)` on `StateDist`. -/
noncomputable def hjbDriftVec (beta gamma eta cI : ℝ) (u : StateDist)
    (pI lS lI v : ℝ) : StateDist :=
  let aS := minorAlphaHatS beta lS lI pI (u .S) (u .I)
  stateDistMk (beta * aS * lI * pI * (u .S - u .I) + v * (u .S - u .R) - (lS - aS) ^ 2)
    (gamma * (u .I - u .R) - cI) (eta * (u .R - u .S))
theorem hjbDriftVec_def (beta gamma eta cI : ℝ) (u : StateDist) (pI lS lI v : ℝ) :
    hjbDriftVec beta gamma eta cI u pI lS lI v =
      stateDistMk (beta * minorAlphaHatS beta lS lI pI (u .S) (u .I) * lI * pI * (u .S - u .I) +
          v * (u .S - u .R) - (lS - minorAlphaHatS beta lS lI pI (u .S) (u .I)) ^ 2)
        (gamma * (u .I - u .R) - cI) (eta * (u .R - u .S)) := rfl

@[simp, grind =] theorem hjbDriftVec_apply_S (beta gamma eta cI : ℝ) (u : StateDist)
    (pI lS lI v : ℝ) : hjbDriftVec beta gamma eta cI u pI lS lI v .S =
      beta * minorAlphaHatS beta lS lI pI (u .S) (u .I) * lI * pI * (u .S - u .I) +
        v * (u .S - u .R) - (lS - minorAlphaHatS beta lS lI pI (u .S) (u .I)) ^ 2 := rfl
@[simp, grind =] theorem hjbDriftVec_apply_I (beta gamma eta cI : ℝ) (u : StateDist)
    (pI lS lI v : ℝ) : hjbDriftVec beta gamma eta cI u pI lS lI v .I =
      gamma * (u .I - u .R) - cI := rfl
@[simp, grind =] theorem hjbDriftVec_apply_R (beta gamma eta cI : ℝ) (u : StateDist)
    (pI lS lI v : ℝ) : hjbDriftVec beta gamma eta cI u pI lS lI v .R =
      eta * (u .R - u .S) := rfl

/-- Principal Pontryagin Hamiltonian `H(p, u, φ, ψ, χ; λ, v)`. -/
noncomputable def principalHamiltonian (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) : ℝ :=
  principalRunningCost prm p lS lI lR v +
    ∑ e : HealthState, phi e * kfpDriftVec prm.beta prm.gamma prm.eta p u lS lI v e +
    ∑ e : HealthState, psi e * hjbDriftVec prm.beta prm.gamma prm.eta prm.cI u (p .I) lS lI v e +
    chi * (-prm.mS * (1 - lS) * p .S - prm.mI * (1 - lI) * p .I -
      prm.mR * (1 - lR) * p .R - prm.mv * v * p .S)

/-- Definitional expansion of `principalHamiltonian`. -/
theorem principalHamiltonian_def (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) :
    principalHamiltonian prm p u phi psi chi lS lI lR v =
      principalRunningCost prm p lS lI lR v +
        ∑ e : HealthState, phi e * kfpDriftVec prm.beta prm.gamma prm.eta p u lS lI v e +
        ∑ e : HealthState,
          psi e * hjbDriftVec prm.beta prm.gamma prm.eta prm.cI u (p .I) lS lI v e +
        chi * (-prm.mS * (1 - lS) * p .S - prm.mI * (1 - lI) * p .I -
          prm.mR * (1 - lR) * p .R - prm.mv * v * p .S) := rfl

/-- Off-diagonal `(λ^S, λ^I)` Hessian entry `q_t` of `principalHamiltonian`. -/
def hamiltonianQ (beta : ℝ) (p u phi psi : StateDist) : ℝ :=
  beta * p .I * p .S * (phi .I - phi .S) + beta * p .I * (u .S - u .I) * psi .S

/-- Definitional expansion of `hamiltonianQ`. -/
theorem hamiltonianQ_def (beta : ℝ) (p u phi psi : StateDist) :
    hamiltonianQ beta p u phi psi =
      beta * p .I * p .S * (phi .I - phi .S) + beta * p .I * (u .S - u .I) * psi .S := rfl

/-- Diagonal `λ^I` Hessian entry `n_t` of `principalHamiltonian`. -/
noncomputable def hamiltonianN (prm : ModelParams) (p u phi psi : StateDist) : ℝ :=
  prm.KI + prm.beta ^ 2 * p .I ^ 2 * p .S * (u .S - u .I) * (phi .I - phi .S) +
    (1 / 2) * prm.beta ^ 2 * p .I ^ 2 * (u .S - u .I) ^ 2 * psi .S

/-- Definitional expansion of `hamiltonianN`. -/
theorem hamiltonianN_def (prm : ModelParams) (p u phi psi : StateDist) :
    hamiltonianN prm p u phi psi =
      prm.KI + prm.beta ^ 2 * p .I ^ 2 * p .S * (u .S - u .I) * (phi .I - phi .S) +
        (1 / 2) * prm.beta ^ 2 * p .I ^ 2 * (u .S - u .I) ^ 2 * psi .S := rfl

/-- Right-hand side pair `(r^S, r^I)` of the linear first-order system for `(λ^S, λ^I)`. -/
def hamiltonianRHS (prm : ModelParams) (p : StateDist) (chi : ℝ) : ℝ × ℝ :=
  (prm.KS * prm.barLS - prm.mS * p .S * chi, prm.KI * prm.barLI - prm.mI * p .I * chi)

/-- Definitional expansion of `hamiltonianRHS`. -/
theorem hamiltonianRHS_def (prm : ModelParams) (p : StateDist) (chi : ℝ) :
    hamiltonianRHS prm p chi =
      (prm.KS * prm.barLS - prm.mS * p .S * chi, prm.KI * prm.barLI - prm.mI * p .I * chi) := rfl

/-- Principal backward adjoint vector field `-∂_p H` for `φ`. -/
noncomputable def phiAdjointDrift (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) : StateDist :=
  let aS := minorAlphaHatS prm.beta lS lI (p .I) (u .S) (u .I)
  stateDistMk
    (prm.beta * aS * lI * p .I * (phi .S - phi .I) + v * (phi .S - phi .R) +
      (prm.mS * (1 - lS) + prm.mv * v) * chi)
    (-2 * prm.Kp * p .I +
      (prm.beta * lS * lI + prm.beta ^ 2 * lI ^ 2 * p .I * (u .S - u .I)) * p .S *
        (phi .S - phi .I) + prm.gamma * (phi .I - phi .R) -
      (prm.beta * lS * lI * (u .S - u .I) +
        (prm.beta ^ 2 / 2) * lI ^ 2 * p .I * (u .S - u .I) ^ 2) * psi .S +
      prm.mI * (1 - lI) * chi)
    (-prm.eta * (phi .S - phi .R) + prm.mR * (1 - lR) * chi)
theorem phiAdjointDrift_def (prm : ModelParams) (p u phi psi : StateDist) (chi lS lI lR v : ℝ) :
    phiAdjointDrift prm p u phi psi chi lS lI lR v = stateDistMk
      (prm.beta * minorAlphaHatS prm.beta lS lI (p .I) (u .S) (u .I) * lI * p .I *
          (phi .S - phi .I) + v * (phi .S - phi .R) + (prm.mS * (1 - lS) + prm.mv * v) * chi)
      (-2 * prm.Kp * p .I + (prm.beta * lS * lI + prm.beta ^ 2 * lI ^ 2 * p .I *
            (u .S - u .I)) * p .S * (phi .S - phi .I) + prm.gamma * (phi .I - phi .R) -
        (prm.beta * lS * lI * (u .S - u .I) +
          (prm.beta ^ 2 / 2) * lI ^ 2 * p .I * (u .S - u .I) ^ 2) * psi .S +
        prm.mI * (1 - lI) * chi)
      (-prm.eta * (phi .S - phi .R) + prm.mR * (1 - lR) * chi) := rfl

@[simp, grind =] theorem phiAdjointDrift_apply_S (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) : phiAdjointDrift prm p u phi psi chi lS lI lR v .S =
      prm.beta * minorAlphaHatS prm.beta lS lI (p .I) (u .S) (u .I) * lI * p .I *
        (phi .S - phi .I) + v * (phi .S - phi .R) +
        (prm.mS * (1 - lS) + prm.mv * v) * chi := rfl
@[simp, grind =] theorem phiAdjointDrift_apply_I (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) : phiAdjointDrift prm p u phi psi chi lS lI lR v .I =
      -2 * prm.Kp * p .I +
        (prm.beta * lS * lI + prm.beta ^ 2 * lI ^ 2 * p .I * (u .S - u .I)) * p .S *
          (phi .S - phi .I) + prm.gamma * (phi .I - phi .R) -
        (prm.beta * lS * lI * (u .S - u .I) +
          (prm.beta ^ 2 / 2) * lI ^ 2 * p .I * (u .S - u .I) ^ 2) * psi .S +
        prm.mI * (1 - lI) * chi := rfl
@[simp, grind =] theorem phiAdjointDrift_apply_R (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) : phiAdjointDrift prm p u phi psi chi lS lI lR v .R =
      -prm.eta * (phi .S - phi .R) + prm.mR * (1 - lR) * chi := rfl

/-- Principal forward adjoint vector field `-∂_u H` for `ψ`. -/
noncomputable def psiAdjointDrift (prm : ModelParams) (p u phi psi : StateDist)
    (lS lI v : ℝ) : StateDist :=
  stateDistMk
    ((prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * p .S * (phi .S - phi .I) -
      (prm.beta * lS * lI * p .I + (prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * (u .S - u .I)) *
        psi .S + prm.eta * psi .R - v * psi .S)
    (-(prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * p .S * (phi .S - phi .I) +
      (prm.beta * lS * lI * p .I + (prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * (u .S - u .I)) *
        psi .S - prm.gamma * psi .I)
    (v * psi .S + prm.gamma * psi .I - prm.eta * psi .R)
theorem psiAdjointDrift_def (prm : ModelParams) (p u phi psi : StateDist) (lS lI v : ℝ) :
    psiAdjointDrift prm p u phi psi lS lI v = stateDistMk
      ((prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * p .S * (phi .S - phi .I) -
        (prm.beta * lS * lI * p .I + (prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * (u .S - u .I)) *
          psi .S + prm.eta * psi .R - v * psi .S)
      (-(prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * p .S * (phi .S - phi .I) +
        (prm.beta * lS * lI * p .I + (prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * (u .S - u .I)) *
          psi .S - prm.gamma * psi .I)
      (v * psi .S + prm.gamma * psi .I - prm.eta * psi .R) := rfl

@[simp, grind =] theorem psiAdjointDrift_apply_S (prm : ModelParams) (p u phi psi : StateDist)
    (lS lI v : ℝ) : psiAdjointDrift prm p u phi psi lS lI v .S =
      (prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * p .S * (phi .S - phi .I) -
        (prm.beta * lS * lI * p .I + (prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * (u .S - u .I)) *
          psi .S + prm.eta * psi .R - v * psi .S := rfl
@[simp, grind =] theorem psiAdjointDrift_apply_I (prm : ModelParams) (p u phi psi : StateDist)
    (lS lI v : ℝ) : psiAdjointDrift prm p u phi psi lS lI v .I =
      -(prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * p .S * (phi .S - phi .I) +
        (prm.beta * lS * lI * p .I + (prm.beta ^ 2 / 2) * lI ^ 2 * p .I ^ 2 * (u .S - u .I)) *
          psi .S - prm.gamma * psi .I := rfl
@[simp, grind =] theorem psiAdjointDrift_apply_R (prm : ModelParams) (p u phi psi : StateDist)
    (lS lI v : ℝ) : psiAdjointDrift prm p u phi psi lS lI v .R =
      v * psi .S + prm.gamma * psi .I - prm.eta * psi .R := rfl

private lemma principalHamiltonian_expand (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) :
    principalHamiltonian prm p u phi psi chi lS lI lR v =
      prm.Kp * p .I ^ 2 + (1 / 2) * (prm.KS * (lS - prm.barLS) ^ 2 +
        prm.KI * (lI - prm.barLI) ^ 2 + prm.KR * (lR - prm.barLR) ^ 2 +
        prm.Kv * (v - prm.barV) ^ 2) +
      phi .S * (-prm.beta * minorAlphaHatS prm.beta lS lI (p .I) (u .S) (u .I) * lI * p .I * p .S -
        v * p .S + prm.eta * p .R) +
      phi .I * (prm.beta * minorAlphaHatS prm.beta lS lI (p .I) (u .S) (u .I) * lI * p .I * p .S -
        prm.gamma * p .I) +
      phi .R * (prm.gamma * p .I + v * p .S - prm.eta * p .R) +
      psi .S * (prm.beta * minorAlphaHatS prm.beta lS lI (p .I) (u .S) (u .I) * lI * p .I *
          (u .S - u .I) + v * (u .S - u .R) -
        (lS - minorAlphaHatS prm.beta lS lI (p .I) (u .S) (u .I)) ^ 2) +
      psi .I * (prm.gamma * (u .I - u .R) - prm.cI) + psi .R * (prm.eta * (u .R - u .S)) +
      chi * (-prm.mS * (1 - lS) * p .S - prm.mI * (1 - lI) * p .I -
        prm.mR * (1 - lR) * p .R - prm.mv * v * p .S) := by
  simp only [principalHamiltonian, principalRunningCost, sum_healthState, kfpDriftVec,
    hjbDriftVec, stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]
  ring

/-- Exact quadratic decomposition of `principalHamiltonian` in `(λ^S, λ^I, λ^R, v)`. -/
theorem principalHamiltonian_quadratic_controls (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) :
    principalHamiltonian prm p u phi psi chi lS lI lR v =
      (1 / 2) * (prm.KS * lS ^ 2 + 2 * hamiltonianQ prm.beta p u phi psi * lS * lI +
        hamiltonianN prm p u phi psi * lI ^ 2) -
      ((hamiltonianRHS prm p chi).1 * lS + (hamiltonianRHS prm p chi).2 * lI) +
      ((1 / 2) * prm.KR * lR ^ 2 - (prm.KR * prm.barLR - prm.mR * p .R * chi) * lR) +
      ((1 / 2) * prm.Kv * v ^ 2 - (prm.Kv * prm.barV + p .S * (phi .S - phi .R) -
        (u .S - u .R) * psi .S + prm.mv * p .S * chi) * v) +
      principalHamiltonian prm p u phi psi chi 0 0 0 0 := by
  simp only [principalHamiltonian_expand, minorAlphaHatS, hamiltonianQ, hamiltonianN,
    hamiltonianRHS]
  ring

private lemma hasDerivAt_poly_eq {f : ℝ → ℝ} (a₂ a₁ a₀ x : ℝ) {d : ℝ}
    (hpoly : ∀ t, f t = a₂ * t ^ 2 + a₁ * t + a₀) (hd : 2 * a₂ * x + a₁ = d) :
    HasDerivAt f d x := by
  have hsum := (((hasDerivAt_pow 2 x).const_mul a₂).add
    ((hasDerivAt_id' x).const_mul a₁)).add_const a₀
  have h2 : HasDerivAt (fun t : ℝ => a₂ * t ^ 2 + a₁ * t + a₀) (2 * a₂ * x + a₁) x :=
    hsum.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring)
  rw [← hd]
  exact h2.congr_of_eventuallyEq (Eventually.of_forall hpoly)

/-- Exact partial derivative `∂_{p^S} H`, matching `-φ̇^S`. -/
theorem hasDerivAt_principalHamiltonian_pS (prm : ModelParams) (pS pI pR : ℝ)
    (u phi psi : StateDist) (chi lS lI lR v : ℝ) :
    HasDerivAt
      (fun s => principalHamiltonian prm (stateDistMk s pI pR) u phi psi chi lS lI lR v)
      (-(phiAdjointDrift prm (stateDistMk pS pI pR) u phi psi chi lS lI lR v .S)) pS := by
  refine hasDerivAt_poly_eq 0
    (-(phiAdjointDrift prm (stateDistMk pS pI pR) u phi psi chi lS lI lR v .S))
    (principalHamiltonian prm (stateDistMk 0 pI pR) u phi psi chi lS lI lR v) pS ?_ (by ring)
  intro s
  simp only [principalHamiltonian_expand, phiAdjointDrift, minorAlphaHatS,
    stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]
  ring

/-- Exact partial derivative `∂_{p^I} H`, matching `-φ̇^I`. -/
theorem hasDerivAt_principalHamiltonian_pI (prm : ModelParams) (pS pI pR : ℝ)
    (u phi psi : StateDist) (chi lS lI lR v : ℝ) :
    HasDerivAt
      (fun s => principalHamiltonian prm (stateDistMk pS s pR) u phi psi chi lS lI lR v)
      (-(phiAdjointDrift prm (stateDistMk pS pI pR) u phi psi chi lS lI lR v .I)) pI := by
  let a₂ := prm.Kp + (1 / 2) * prm.beta ^ 2 * lI ^ 2 * pS * (u .S - u .I) * (phi .I - phi .S) +
    (1 / 4) * prm.beta ^ 2 * lI ^ 2 * (u .S - u .I) ^ 2 * psi .S
  let a₁ := prm.beta * lS * lI * pS * (phi .I - phi .S) + prm.gamma * (phi .R - phi .I) +
    prm.beta * lS * lI * (u .S - u .I) * psi .S - prm.mI * (1 - lI) * chi
  refine hasDerivAt_poly_eq a₂ a₁
    (principalHamiltonian prm (stateDistMk pS 0 pR) u phi psi chi lS lI lR v) pI ?_ ?_
  · intro s
    simp only [a₂, a₁, principalHamiltonian_expand, minorAlphaHatS,
      stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]
    ring
  · simp only [a₂, a₁, phiAdjointDrift, stateDistMk_apply_S, stateDistMk_apply_I]; ring

/-- Exact partial derivative `∂_{p^R} H`, matching `-φ̇^R`. -/
theorem hasDerivAt_principalHamiltonian_pR (prm : ModelParams) (pS pI pR : ℝ)
    (u phi psi : StateDist) (chi lS lI lR v : ℝ) :
    HasDerivAt
      (fun s => principalHamiltonian prm (stateDistMk pS pI s) u phi psi chi lS lI lR v)
      (-(phiAdjointDrift prm (stateDistMk pS pI pR) u phi psi chi lS lI lR v .R)) pR := by
  refine hasDerivAt_poly_eq 0
    (-(phiAdjointDrift prm (stateDistMk pS pI pR) u phi psi chi lS lI lR v .R))
    (principalHamiltonian prm (stateDistMk pS pI 0) u phi psi chi lS lI lR v) pR ?_ (by ring)
  intro s
  simp only [principalHamiltonian_expand, phiAdjointDrift, minorAlphaHatS,
    stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]
  ring

/-- Exact partial derivative `∂_{u^S} H`, matching `-ψ̇^S`. -/
theorem hasDerivAt_principalHamiltonian_uS (prm : ModelParams) (p : StateDist)
    (uS uI uR : ℝ) (phi psi : StateDist) (chi lS lI lR v : ℝ) :
    HasDerivAt
      (fun s => principalHamiltonian prm p (stateDistMk s uI uR) phi psi chi lS lI lR v)
      (-(psiAdjointDrift prm p (stateDistMk uS uI uR) phi psi lS lI v .S)) uS := by
  let a₂ := (1 / 4) * prm.beta ^ 2 * lI ^ 2 * p .I ^ 2 * psi .S
  let a₁ := (1 / 2) * prm.beta ^ 2 * lI ^ 2 * p .I ^ 2 * p .S * (phi .I - phi .S) +
    (prm.beta * lS * lI * p .I - (1 / 2) * prm.beta ^ 2 * lI ^ 2 * p .I ^ 2 * uI + v) *
      psi .S - prm.eta * psi .R
  refine hasDerivAt_poly_eq a₂ a₁
    (principalHamiltonian prm p (stateDistMk 0 uI uR) phi psi chi lS lI lR v) uS ?_ ?_
  · intro s
    simp only [a₂, a₁, principalHamiltonian_expand, minorAlphaHatS,
      stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]
    ring
  · simp only [a₂, a₁, psiAdjointDrift, stateDistMk_apply_S, stateDistMk_apply_I]; ring

/-- Exact partial derivative `∂_{u^I} H`, matching `-ψ̇^I`. -/
theorem hasDerivAt_principalHamiltonian_uI (prm : ModelParams) (p : StateDist)
    (uS uI uR : ℝ) (phi psi : StateDist) (chi lS lI lR v : ℝ) :
    HasDerivAt
      (fun s => principalHamiltonian prm p (stateDistMk uS s uR) phi psi chi lS lI lR v)
      (-(psiAdjointDrift prm p (stateDistMk uS uI uR) phi psi lS lI v .I)) uI := by
  let a₂ := (1 / 4) * prm.beta ^ 2 * lI ^ 2 * p .I ^ 2 * psi .S
  let a₁ := -(1 / 2) * prm.beta ^ 2 * lI ^ 2 * p .I ^ 2 * p .S * (phi .I - phi .S) -
    (prm.beta * lS * lI * p .I + (1 / 2) * prm.beta ^ 2 * lI ^ 2 * p .I ^ 2 * uS) * psi .S +
    prm.gamma * psi .I
  refine hasDerivAt_poly_eq a₂ a₁
    (principalHamiltonian prm p (stateDistMk uS 0 uR) phi psi chi lS lI lR v) uI ?_ ?_
  · intro s
    simp only [a₂, a₁, principalHamiltonian_expand, minorAlphaHatS,
      stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]
    ring
  · simp only [a₂, a₁, psiAdjointDrift, stateDistMk_apply_S, stateDistMk_apply_I]; ring

/-- Exact partial derivative `∂_{u^R} H`, matching `-ψ̇^R`. -/
theorem hasDerivAt_principalHamiltonian_uR (prm : ModelParams) (p : StateDist)
    (uS uI uR : ℝ) (phi psi : StateDist) (chi lS lI lR v : ℝ) :
    HasDerivAt
      (fun s => principalHamiltonian prm p (stateDistMk uS uI s) phi psi chi lS lI lR v)
      (-(psiAdjointDrift prm p (stateDistMk uS uI uR) phi psi lS lI v .R)) uR := by
  refine hasDerivAt_poly_eq 0
    (-(psiAdjointDrift prm p (stateDistMk uS uI uR) phi psi lS lI v .R))
    (principalHamiltonian prm p (stateDistMk uS uI 0) phi psi chi lS lI lR v) uR ?_ (by ring)
  intro s
  simp only [principalHamiltonian_expand, psiAdjointDrift, minorAlphaHatS,
    stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]
  ring

/-- Exact partial derivative `∂_{λ^S} H`. -/
theorem hasDerivAt_principalHamiltonian_lS (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) :
    HasDerivAt (fun s => principalHamiltonian prm p u phi psi chi s lI lR v)
      (prm.KS * lS + hamiltonianQ prm.beta p u phi psi * lI - (hamiltonianRHS prm p chi).1) lS :=
  hasDerivAt_poly_eq ((1 / 2) * prm.KS)
    (hamiltonianQ prm.beta p u phi psi * lI - (hamiltonianRHS prm p chi).1)
    (principalHamiltonian prm p u phi psi chi 0 lI lR v) lS (fun s => by
      rw [principalHamiltonian_quadratic_controls prm p u phi psi chi s lI lR v,
        principalHamiltonian_quadratic_controls prm p u phi psi chi 0 lI lR v]; ring) (by ring)

/-- Exact partial derivative `∂_{λ^I} H`. -/
theorem hasDerivAt_principalHamiltonian_lI (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) :
    HasDerivAt (fun s => principalHamiltonian prm p u phi psi chi lS s lR v)
      (hamiltonianQ prm.beta p u phi psi * lS + hamiltonianN prm p u phi psi * lI -
        (hamiltonianRHS prm p chi).2) lI :=
  hasDerivAt_poly_eq ((1 / 2) * hamiltonianN prm p u phi psi)
    (hamiltonianQ prm.beta p u phi psi * lS - (hamiltonianRHS prm p chi).2)
    (principalHamiltonian prm p u phi psi chi lS 0 lR v) lI (fun s => by
      rw [principalHamiltonian_quadratic_controls prm p u phi psi chi lS s lR v,
        principalHamiltonian_quadratic_controls prm p u phi psi chi lS 0 lR v]; ring) (by ring)

/-- Exact partial derivative `∂_{λ^R} H`. -/
theorem hasDerivAt_principalHamiltonian_lR (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) :
    HasDerivAt (fun s => principalHamiltonian prm p u phi psi chi lS lI s v)
      (prm.KR * lR - (prm.KR * prm.barLR - prm.mR * p .R * chi)) lR :=
  hasDerivAt_poly_eq ((1 / 2) * prm.KR) (-(prm.KR * prm.barLR - prm.mR * p .R * chi))
    (principalHamiltonian prm p u phi psi chi lS lI 0 v) lR (fun s => by
      rw [principalHamiltonian_quadratic_controls prm p u phi psi chi lS lI s v,
        principalHamiltonian_quadratic_controls prm p u phi psi chi lS lI 0 v]; ring) (by ring)

/-- Exact partial derivative `∂_v H`. -/
theorem hasDerivAt_principalHamiltonian_v (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) :
    HasDerivAt (fun s => principalHamiltonian prm p u phi psi chi lS lI lR s)
      (prm.Kv * (v - prm.barV) - p .S * (phi .S - phi .R) + (u .S - u .R) * psi .S -
        prm.mv * p .S * chi) v :=
  hasDerivAt_poly_eq ((1 / 2) * prm.Kv)
    (-(prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
      prm.mv * p .S * chi))
    (principalHamiltonian prm p u phi psi chi lS lI lR 0) v (fun s => by
      rw [principalHamiltonian_quadratic_controls prm p u phi psi chi lS lI lR s,
        principalHamiltonian_quadratic_controls prm p u phi psi chi lS lI lR 0]; ring) (by ring)

end PrincipalHamiltonian

end Papers.arxiv_2609_19641
