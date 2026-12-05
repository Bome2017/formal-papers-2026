module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiebao Zhang, Haoyu Yan, Zhichao Sheng,
   Hongwen Yu, Shuang Ye, Haoyu Wang, Ye Shi, "Unsupervised Learning for AC Optimal Power Flow
   with Fast Physics-Aware Layer", arXiv:2604.23548 (v2), https://arxiv.org/abs/2604.23548v2, DOI:
   https://doi.org/10.1145/3744255.3811718. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import PaperLib.Analysis.InnerProductSpace.CosineSimilarity
public import PaperLib.Optimization.Nonconvex.PiPowerFlow

/-!
# Core Definitions for FPL-OPF (`arXiv:2604.23548v2`)

This module defines the mathematical objects of Sections 3 and 4 of Zhang et al.,
*Unsupervised Learning for AC Optimal Power Flow with Fast Physics-Aware Layer*
(`arXiv:2604.23548v2`):

1. The AC-OPF network, branch flows (built directly on `Optimization.PiPowerFlow`),
   nodal power balance residuals, operational inequality limits, generation cost
   objective, and primal-dual Lagrangian (Section 3 and Section 4.1).
2. The bus partition into slack (`R`), generator (`G`), and load (`D`) buses together
   with the variable partition `(x, z, zTilde)` and explicit post-completion map
   (Section 4.2 and Figure 1).
3. The Banach/Hilbert-space fixed-point differentiation setting: local contraction
   data (Lemma 4.1), one-step Jacobian assumptions (Lemma 4.2), gradient alignment
   assumptions (Assumptions 4.1--4.4), cosine similarity via
   `InnerProductSpace.cosineSimilarity`, and error-bound constants `d0`, `C1`, `epsK`,
   `epsInf`, and `deltaEpsK` (Section 4.3 and Appendix A).
-/

namespace Papers.arxiv_2604_23548

public section

noncomputable section

open scoped RealInnerProductSpace
open PaperLib

/-! ## Section 3 & 4.1: AC-OPF Formulation and Primal-Dual Lagrangian -/

/-- Classification of buses in an AC-OPF power network (Section 4.2):
slack (`R`), PV generator (`G`), and PQ load (`D`). -/
inductive BusKind where
  | slack
  | generator
  | load
  deriving DecidableEq, Repr

/-- An AC power network with finite bus type `N` and finite directed-branch index `L`,
encoding admittance parameters `(G, B)`, cost functions, and operational security bounds
from Section 3 (`eq:acopf`, `eq:objective`--`eq:v_theta_ineq`). -/
structure ACOPFNetwork (N L : Type*) [Fintype N] [DecidableEq N] [Fintype L] where
  /-- Bus classification into slack (`R`), generator (`G`), and load (`D`). -/
  busKind : N → BusKind
  /-- Sending bus of each branch `(i, j) ∈ L`. -/
  fromBus : L → N
  /-- Receiving bus of each branch `(i, j) ∈ L`. -/
  toBus : L → N
  /-- Branch series conductance `G_{ij}`. -/
  conductance : L → ℝ
  /-- Branch series susceptance `B_{ij}`. -/
  susceptance : L → ℝ
  /-- Generator active power cost function `c_i(P_i^g)`. -/
  genCost : N → ℝ → ℝ
  /-- Lower bound on active generation `P_i^g`. -/
  pGenMin : N → ℝ
  /-- Upper bound on active generation `P_i^g`. -/
  pGenMax : N → ℝ
  /-- Lower bound on reactive generation `Q_i^g`. -/
  qGenMin : N → ℝ
  /-- Upper bound on reactive generation `Q_i^g`. -/
  qGenMax : N → ℝ
  /-- Squared apparent power thermal limit `S̄_{ij}` on each branch (`eq:line_bound`). -/
  lineThermalMax : L → ℝ
  /-- Lower bound on voltage magnitude `V_i`. -/
  vMin : N → ℝ
  /-- Upper bound on voltage magnitude `V_i`. -/
  vMax : N → ℝ
  /-- Lower bound on phase angle difference `θ_i - θ_j`. -/
  thetaDiffMin : N → N → ℝ
  /-- Upper bound on phase angle difference `θ_i - θ_j`. -/
  thetaDiffMax : N → N → ℝ

/-- A load profile `d = (P^d, Q^d)` specifying active and reactive demand at each bus. -/
structure LoadProfile (N : Type*) where
  /-- Active power demand `P_i^d`. -/
  pLoad : N → ℝ
  /-- Reactive power demand `Q_i^d`. -/
  qLoad : N → ℝ

/-- Complete AC-OPF system decision state `y = (V, θ, P^g, Q^g)` (Section 3). -/
structure ACOPFState (N : Type*) where
  /-- Bus voltage magnitudes `V_i`. -/
  voltage : N → ℝ
  /-- Bus voltage phase angles `θ_i`. -/
  angle : N → ℝ
  /-- Bus active power generations `P_i^g`. -/
  pGen : N → ℝ
  /-- Bus reactive power generations `Q_i^g`. -/
  qGen : N → ℝ

/-- Active power flow `P_{ij}^l` on branch `e` (`eq:pl_p`), expressed via the canonical
`Optimization.PiPowerFlow.piFromActive` carrier. -/
def branchActiveFlow {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (v θ : N → ℝ) (e : L) : ℝ :=
  Optimization.PiPowerFlow.piFromActive (net.conductance e) (net.susceptance e)
    (v (net.fromBus e)) (v (net.toBus e)) (θ (net.fromBus e)) (θ (net.toBus e))

theorem branchActiveFlow_def {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (v θ : N → ℝ) (e : L) :
    branchActiveFlow net v θ e =
      Optimization.PiPowerFlow.piFromActive (net.conductance e) (net.susceptance e)
        (v (net.fromBus e)) (v (net.toBus e)) (θ (net.fromBus e)) (θ (net.toBus e)) := by
  rfl

/-- Reactive power flow `Q_{ij}^l` on branch `e` (`eq:pl_q`), expressed via the canonical
`Optimization.PiPowerFlow.piFromReactive` carrier with zero charging susceptance. -/
def branchReactiveFlow {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (v θ : N → ℝ) (e : L) : ℝ :=
  Optimization.PiPowerFlow.piFromReactive (net.conductance e) (net.susceptance e) 0
    (v (net.fromBus e)) (v (net.toBus e)) (θ (net.fromBus e)) (θ (net.toBus e))

theorem branchReactiveFlow_def {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (v θ : N → ℝ) (e : L) :
    branchReactiveFlow net v θ e =
      Optimization.PiPowerFlow.piFromReactive (net.conductance e) (net.susceptance e) 0
        (v (net.fromBus e)) (v (net.toBus e)) (θ (net.fromBus e)) (θ (net.toBus e)) := by
  rfl

/-- Total outgoing active branch flow at bus `i`: `∑_{(i,j) ∈ L} P_{ij}^l`. -/
def nodalOutActive {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (v θ : N → ℝ) (i : N) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => net.fromBus e = i), branchActiveFlow net v θ e

theorem nodalOutActive_def {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (v θ : N → ℝ) (i : N) :
    nodalOutActive net v θ i =
      ∑ e ∈ Finset.univ.filter (fun e => net.fromBus e = i), branchActiveFlow net v θ e := by
  rfl

/-- Total outgoing reactive branch flow at bus `i`: `∑_{(i,j) ∈ L} Q_{ij}^l`. -/
def nodalOutReactive {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (v θ : N → ℝ) (i : N) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => net.fromBus e = i), branchReactiveFlow net v θ e

theorem nodalOutReactive_def {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (v θ : N → ℝ) (i : N) :
    nodalOutReactive net v θ i =
      ∑ e ∈ Finset.univ.filter (fun e => net.fromBus e = i), branchReactiveFlow net v θ e := by
  rfl

/-- Active power balance residual at bus `i` (`eq:pf_p`):
`P_i^g - P_i^d - ∑_{(i,j) ∈ L} P_{ij}^l`. -/
def activePowerResidual {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (y : ACOPFState N) (i : N) : ℝ :=
  y.pGen i - d.pLoad i - nodalOutActive net y.voltage y.angle i

theorem activePowerResidual_def {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (y : ACOPFState N) (i : N) :
    activePowerResidual net d y i =
      y.pGen i - d.pLoad i - nodalOutActive net y.voltage y.angle i := by
  rfl

/-- Reactive power balance residual at bus `i` (`eq:pf_q`):
`Q_i^g - Q_i^d - ∑_{(i,j) ∈ L} Q_{ij}^l`. -/
def reactivePowerResidual {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (y : ACOPFState N) (i : N) : ℝ :=
  y.qGen i - d.qLoad i - nodalOutReactive net y.voltage y.angle i

theorem reactivePowerResidual_def {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (y : ACOPFState N) (i : N) :
    reactivePowerResidual net d y i =
      y.qGen i - d.qLoad i - nodalOutReactive net y.voltage y.angle i := by
  rfl

/-- Total active power generation cost objective (`eq:objective`): `∑_i c_i(P_i^g)`. -/
def totalGenCost {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (y : ACOPFState N) : ℝ :=
  ∑ i : N, net.genCost i (y.pGen i)

theorem totalGenCost_def {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (y : ACOPFState N) :
    totalGenCost net y = ∑ i : N, net.genCost i (y.pGen i) := by
  rfl

/-- Predicate that `y` satisfies all AC power flow equality constraints (`eq:pf_p`, `eq:pf_q`). -/
def SatisfiesPowerFlow {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (y : ACOPFState N) : Prop :=
  (∀ i : N, activePowerResidual net d y i = 0) ∧
  (∀ i : N, reactivePowerResidual net d y i = 0)

theorem satisfiesPowerFlow_iff {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (y : ACOPFState N) :
    SatisfiesPowerFlow net d y ↔
      (∀ i : N, activePowerResidual net d y i = 0) ∧
      (∀ i : N, reactivePowerResidual net d y i = 0) := by
  rfl

/-- Predicate that `y` satisfies all AC-OPF operational inequality constraints
(`eq:gen_pq_bound`--`eq:v_theta_ineq`). -/
def SatisfiesOperationalLimits {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (y : ACOPFState N) : Prop :=
  (∀ i : N, net.busKind i ≠ BusKind.load →
    net.pGenMin i ≤ y.pGen i ∧ y.pGen i ≤ net.pGenMax i ∧
    net.qGenMin i ≤ y.qGen i ∧ y.qGen i ≤ net.qGenMax i) ∧
  (∀ e : L, (branchActiveFlow net y.voltage y.angle e) ^ 2 +
    (branchReactiveFlow net y.voltage y.angle e) ^ 2 ≤ net.lineThermalMax e) ∧
  (∀ i : N, net.vMin i ≤ y.voltage i ∧ y.voltage i ≤ net.vMax i) ∧
  (∀ i j : N, net.thetaDiffMin i j ≤ y.angle i - y.angle j ∧
    y.angle i - y.angle j ≤ net.thetaDiffMax i j)

theorem satisfiesOperationalLimits_iff {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (y : ACOPFState N) :
    SatisfiesOperationalLimits net y ↔
      (∀ i : N, net.busKind i ≠ BusKind.load →
        net.pGenMin i ≤ y.pGen i ∧ y.pGen i ≤ net.pGenMax i ∧
        net.qGenMin i ≤ y.qGen i ∧ y.qGen i ≤ net.qGenMax i) ∧
      (∀ e : L, (branchActiveFlow net y.voltage y.angle e) ^ 2 +
        (branchReactiveFlow net y.voltage y.angle e) ^ 2 ≤ net.lineThermalMax e) ∧
      (∀ i : N, net.vMin i ≤ y.voltage i ∧ y.voltage i ≤ net.vMax i) ∧
      (∀ i j : N, net.thetaDiffMin i j ≤ y.angle i - y.angle j ∧
        y.angle i - y.angle j ≤ net.thetaDiffMax i j) := by
  rfl

/-- Full AC-OPF feasibility (`eq:acopf`): both power flow equalities and operational limits. -/
def IsACOPFFeasible {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (y : ACOPFState N) : Prop :=
  SatisfiesPowerFlow net d y ∧ SatisfiesOperationalLimits net y

theorem isACOPFFeasible_iff {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (y : ACOPFState N) :
    IsACOPFFeasible net d y ↔
      SatisfiesPowerFlow net d y ∧ SatisfiesOperationalLimits net y := by
  rfl

/-- Primal-dual Lagrangian penalty function (Section 4.1, lines 512--515):
`L(y, λ, ν, d) = f(y, d) + ∑_i λ_i max(0, g_i(y, d)) + ∑_j ν_j |h_j(y, d)|`. -/
def primalDualLagrangian {Y D Ieq Iineq : Type*} [Fintype Ieq] [Fintype Iineq]
    (f : Y → D → ℝ) (g : Y → D → Iineq → ℝ) (h : Y → D → Ieq → ℝ)
    (y : Y) (lam : Iineq → ℝ) (nu : Ieq → ℝ) (d : D) : ℝ :=
  f y d + (∑ i : Iineq, lam i * max 0 (g y d i)) + (∑ j : Ieq, nu j * |h y d j|)

theorem primalDualLagrangian_def {Y D Ieq Iineq : Type*} [Fintype Ieq] [Fintype Iineq]
    (f : Y → D → ℝ) (g : Y → D → Iineq → ℝ) (h : Y → D → Ieq → ℝ)
    (y : Y) (lam : Iineq → ℝ) (nu : Ieq → ℝ) (d : D) :
    primalDualLagrangian f g h y lam nu d =
      f y d + (∑ i : Iineq, lam i * max 0 (g y d i)) + (∑ j : Ieq, nu j * |h y d j|) := by
  rfl

/-! ## Section 4.2: Bus Partition, Variable Partition, and Post-Completion -/

/-- Prediction variables `x = (P^g_G, V_{G ∪ R})` produced by the neural network
(Section 4.2, line 538, and Figure 1). -/
structure PredictionVars {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) where
  /-- Active generation at PV generator buses `G`. -/
  pGenPV : {i : N // net.busKind i = BusKind.generator} → ℝ
  /-- Voltage magnitude at slack and PV generator buses `G ∪ R`. -/
  vGenSlack : {i : N // net.busKind i ≠ BusKind.load} → ℝ

/-- Completion variables `z = (θ_{G ∪ D}, V_D)` solved via the fixed-point PF layer
(Section 4.2, line 541, and Figure 1). -/
structure CompletionVars {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) where
  /-- Voltage phase angles at non-slack buses `G ∪ D`. -/
  thetaNonSlack : {i : N // net.busKind i ≠ BusKind.slack} → ℝ
  /-- Voltage magnitudes at PQ load buses `D`. -/
  vLoad : {i : N // net.busKind i = BusKind.load} → ℝ

/-- Post-completion variables `z̃ = (P^g_R, Q^g_{R ∪ G})` explicitly recovered from power
balance (Section 4.2, line 544, and Figure 1). -/
structure PostCompletionVars {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) where
  /-- Active generation at slack buses `R`. -/
  pGenSlack : {i : N // net.busKind i = BusKind.slack} → ℝ
  /-- Reactive generation at slack and PV generator buses `R ∪ G`. -/
  qGenSlackPV : {i : N // net.busKind i ≠ BusKind.load} → ℝ

/-- Reconstructed voltage magnitude profile `V` from `(x, z)` (Section 4.2). -/
def assembleVoltage {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (x : PredictionVars net) (z : CompletionVars net) (i : N) : ℝ :=
  if h : net.busKind i = BusKind.load then z.vLoad ⟨i, h⟩ else x.vGenSlack ⟨i, h⟩

theorem assembleVoltage_def {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (x : PredictionVars net) (z : CompletionVars net) (i : N) :
    assembleVoltage net x z i =
      if h : net.busKind i = BusKind.load then z.vLoad ⟨i, h⟩ else x.vGenSlack ⟨i, h⟩ := by
  rfl

/-- Reconstructed voltage angle profile `θ` from `z` and slack reference angles `θ_ref`. -/
def assembleAngle {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (θRef : N → ℝ) (z : CompletionVars net) (i : N) : ℝ :=
  if h : net.busKind i = BusKind.slack then θRef i else z.thetaNonSlack ⟨i, h⟩

theorem assembleAngle_def {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (θRef : N → ℝ) (z : CompletionVars net) (i : N) :
    assembleAngle net θRef z i =
      if h : net.busKind i = BusKind.slack then θRef i else z.thetaNonSlack ⟨i, h⟩ := by
  rfl

/-- Explicit post-completion map `z̃(x, z)` computing `P^g_R` from `eq:pf_p` at `R` and
`Q^g_{R ∪ G}` from `eq:pf_q` at `R ∪ G` (Section 4.2, line 545). -/
def postCompletion {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net) : PostCompletionVars net where
  pGenSlack i :=
    d.pLoad i.1 + nodalOutActive net (assembleVoltage net x z) (assembleAngle net θRef z) i.1
  qGenSlackPV i :=
    d.qLoad i.1 + nodalOutReactive net (assembleVoltage net x z) (assembleAngle net θRef z) i.1

@[simp]
theorem postCompletion_pGenSlack {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net)
    (i : {i : N // net.busKind i = BusKind.slack}) :
    (postCompletion net d θRef x z).pGenSlack i =
      d.pLoad i.1 +
        nodalOutActive net (assembleVoltage net x z) (assembleAngle net θRef z) i.1 := by
  rfl

@[simp]
theorem postCompletion_qGenSlackPV {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net)
    (i : {i : N // net.busKind i ≠ BusKind.load}) :
    (postCompletion net d θRef x z).qGenSlackPV i =
      d.qLoad i.1 +
        nodalOutReactive net (assembleVoltage net x z) (assembleAngle net θRef z) i.1 := by
  rfl

/-- Concatenation `y = [V, θ, P^g, Q^g]` of `(x, z, z̃)` (Algorithm 1 line 493, Figure 1).
Load buses have zero generation (`P^g_D = 0`, `Q^g_D = 0`). -/
def concatenateState {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net) (zTilde : PostCompletionVars net) :
    ACOPFState N where
  voltage := assembleVoltage net x z
  angle := assembleAngle net θRef z
  pGen i :=
    match h : net.busKind i with
    | BusKind.slack => zTilde.pGenSlack ⟨i, h⟩
    | BusKind.generator => x.pGenPV ⟨i, h⟩
    | BusKind.load => 0
  qGen i :=
    if h : net.busKind i = BusKind.load then 0 else zTilde.qGenSlackPV ⟨i, h⟩

@[simp]
theorem concatenateState_voltage {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net) (zTilde : PostCompletionVars net) :
    (concatenateState net θRef x z zTilde).voltage = assembleVoltage net x z := by
  rfl

@[simp]
theorem concatenateState_angle {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net) (zTilde : PostCompletionVars net) :
    (concatenateState net θRef x z zTilde).angle = assembleAngle net θRef z := by
  rfl

@[simp]
theorem concatenateState_pGen {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net) (zTilde : PostCompletionVars net) (i : N) :
    (concatenateState net θRef x z zTilde).pGen i =
      match h : net.busKind i with
      | BusKind.slack => zTilde.pGenSlack ⟨i, h⟩
      | BusKind.generator => x.pGenPV ⟨i, h⟩
      | BusKind.load => 0 := by
  rfl

@[simp]
theorem concatenateState_qGen {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net) (zTilde : PostCompletionVars net) (i : N) :
    (concatenateState net θRef x z zTilde).qGen i =
      if h : net.busKind i = BusKind.load then 0 else zTilde.qGenSlackPV ⟨i, h⟩ := by
  rfl

/-! ## Section 4.3 & Appendix A: Fixed-Point Contraction and Gradient Alignment Data -/

/-- Cosine similarity between two vectors in a real inner product space, aliasing the
canonical `InnerProductSpace.cosineSimilarity` carrier from
`PaperLib.Analysis.InnerProductSpace.CosineSimilarity`. -/
public abbrev cosineSimilarity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ℝ :=
  InnerProductSpace.cosineSimilarity u v

theorem cosineSimilarity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    cosineSimilarity u v = Real.cos (InnerProductGeometry.angle u v) :=
  InnerProductSpace.cosineSimilarity_eq_cos_angle u v

theorem cosineSimilarity_eq_inner_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    cosineSimilarity u v = ⟪u, v⟫ / (‖u‖ * ‖v‖) :=
  InnerProductSpace.cosineSimilarity_def u v

/-- Local contraction hypothesis for a fixed-point operator `T : E_z → E_x → E_z`
at fixed input `x` (Lemma 4.1, `lemma:fdpf_contraction`).
The neighborhood `Z` is convex (tacitly used for the mean value theorem) and invariant
under `T(·, x)`, with contraction factor `0 ≤ ρ < 1` on the partial Jacobian `J_z T`. -/
structure LocalContractionData
    {Ez Ex : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    (T : Ez → Ex → Ez) (x : Ex) where
  /-- Fixed point `z⋆ = T(z⋆, x)`. -/
  zStar : Ez
  /-- Invariant convex neighborhood `Z` containing `z⋆`. -/
  Z : Set Ez
  /-- Partial derivative `J_z T(z, x)` with respect to `z`. -/
  JzT : Ez → (Ez →L[ℝ] Ez)
  /-- Contraction constant `ρ ∈ [0, 1)`. -/
  ρ : ℝ
  /-- `0 ≤ ρ`. -/
  hρ_nonneg : 0 ≤ ρ
  /-- `ρ < 1`. -/
  hρ_lt_one : ρ < 1
  /-- `Z` is convex. -/
  hZ_convex : Convex ℝ Z
  /-- The fixed point belongs to `Z`. -/
  hzStar_mem : zStar ∈ Z
  /-- Fixed-point equation `T(z⋆, x) = z⋆`. -/
  hFixed : T zStar x = zStar
  /-- Self-mapping invariance: `T(z, x) ∈ Z` for all `z ∈ Z`. -/
  hMapsTo : ∀ z ∈ Z, T z x ∈ Z
  /-- `JzT z` is the Fréchet derivative of `z' ↦ T(z', x)` at `z ∈ Z`. -/
  hHasFDeriv : ∀ z ∈ Z, HasFDerivAt (fun z' => T z' x) (JzT z) z
  /-- Uniform operator norm contraction bound `‖J_z T(z, x)‖ ≤ ρ` on `Z`. -/
  hOpNorm : ∀ z ∈ Z, ‖JzT z‖ ≤ ρ

/-- Additional Lipschitz regularity assumptions on `T` and `J_x T` for Lemma 4.2
(`lemma:os_id_error`, lines 629--636). -/
structure OneStepJacobianAssumptions
    {Ez Ex : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    (T : Ez → Ex → Ez) (x : Ex) (hc : LocalContractionData T x) where
  /-- Partial derivative `J_x T(z, x)` with respect to `x`. -/
  JxT : Ez → (Ex →L[ℝ] Ez)
  /-- Lipschitz constant `L_T ≥ 0` of `x' ↦ T(z, x')`. -/
  LT : ℝ
  /-- Lipschitz constant `L_J ≥ 0` of `z ↦ J_x T(z, x)` in operator norm on `Z`. -/
  LJ : ℝ
  /-- `0 ≤ L_T`. -/
  hLT_nonneg : 0 ≤ LT
  /-- `0 ≤ L_J`. -/
  hLJ_nonneg : 0 ≤ LJ
  /-- `JxT z` is the Fréchet derivative of `x' ↦ T(z, x')` at `x` for each `z ∈ Z`. -/
  hHasFDerivX : ∀ z ∈ hc.Z, HasFDerivAt (fun x' => T z x') (JxT z) x
  /-- `x' ↦ T(z, x')` is `L_T`-Lipschitz for all `z ∈ Z`. -/
  hLipschitzX : ∀ z ∈ hc.Z, LipschitzWith (Real.toNNReal LT) (fun x' => T z x')
  /-- `z ↦ J_x T(z, x)` is `L_J`-Lipschitz in operator norm on `Z`. -/
  hLipschitzJx : ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖JxT z₁ - JxT z₂‖ ≤ LJ * ‖z₁ - z₂‖

/-- `k`-th fixed-point iterate `z^k = T(·, x)^[k](z^0)`. -/
def fpIterate {Ez Ex : Type*} (T : Ez → Ex → Ez) (x : Ex) (z0 : Ez) (k : ℕ) : Ez :=
  (fun z => T z x)^[k] z0

@[simp]
theorem fpIterate_zero {Ez Ex : Type*} (T : Ez → Ex → Ez) (x : Ex) (z0 : Ez) :
    fpIterate T x z0 0 = z0 := by
  rfl

@[simp]
theorem fpIterate_succ {Ez Ex : Type*} (T : Ez → Ex → Ez) (x : Ex) (z0 : Ez) (k : ℕ) :
    fpIterate T x z0 (k + 1) = T (fpIterate T x z0 k) x := by
  exact Function.iterate_succ_apply' (fun z => T z x) k z0

/-- `K`-fold composite fixed-point operator `T^[K](z, x)` (Section 4.3 line 777,
Section 4.4.2 line 789). -/
def compositeOp {Ez Ex : Type*} (T : Ez → Ex → Ez) (K : ℕ) (z : Ez) (x : Ex) : Ez :=
  (fun w => T w x)^[K] z

@[simp]
theorem compositeOp_zero {Ez Ex : Type*} (T : Ez → Ex → Ez) (z : Ez) (x : Ex) :
    compositeOp T 0 z x = z := by
  rfl

@[simp]
theorem compositeOp_succ {Ez Ex : Type*} (T : Ez → Ex → Ez) (K : ℕ) (z : Ez) (x : Ex) :
    compositeOp T (K + 1) z x = T (compositeOp T K z x) x := by
  exact Function.iterate_succ_apply' (fun w => T w x) K z

/-- Exact implicit sensitivity Jacobian `J^{ID}_x z⋆ = (I - J_z T(z⋆, x))⁻¹ ∘ J_x T(z⋆, x)`
(`eq:ift_fixed_point`, lines 604--614). -/
def exactImplicitJacobian
    {Ez Ex : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    {T : Ez → Ex → Ez} {x : Ex} (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc) : Ex →L[ℝ] Ez :=
  let hNormLt : ‖hc.JzT hc.zStar‖ < 1 :=
    lt_of_le_of_lt (hc.hOpNorm hc.zStar hc.hzStar_mem) hc.hρ_lt_one
  ((Units.oneSub (hc.JzT hc.zStar) hNormLt)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val.comp (ho.JxT hc.zStar)

theorem exactImplicitJacobian_def
    {Ez Ex : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    {T : Ez → Ex → Ez} {x : Ex} (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc) :
    exactImplicitJacobian hc ho =
      ((Units.oneSub (hc.JzT hc.zStar)
        (lt_of_le_of_lt (hc.hOpNorm hc.zStar hc.hzStar_mem) hc.hρ_lt_one))⁻¹ :
          (Ez →L[ℝ] Ez)ˣ).val.comp (ho.JxT hc.zStar) := by
  rfl

/-- One-step approximate Jacobian `J^{OS}_x z^{k+1} = J_x T(z^k, x)` (line 624). -/
def oneStepJacobian
    {Ez Ex : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    {T : Ez → Ex → Ez} {x : Ex} {hc : LocalContractionData T x}
    (ho : OneStepJacobianAssumptions T x hc) (z0 : Ez) (k : ℕ) : Ex →L[ℝ] Ez :=
  ho.JxT (fpIterate T x z0 k)

theorem oneStepJacobian_def
    {Ez Ex : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    {T : Ez → Ex → Ez} {x : Ex} {hc : LocalContractionData T x}
    (ho : OneStepJacobianAssumptions T x hc) (z0 : Ez) (k : ℕ) :
    oneStepJacobian ho z0 k = ho.JxT (fpIterate T x z0 k) := by
  rfl

/-- Assumptions 4.1--4.4 (`ass:lipschitz_loss_grad`--`ass:op_norm_bound`, lines 668--701)
for the gradient directional alignment theorem (Theorem 4.1). -/
structure GradientAlignmentAssumptions
    {Ez Ex : Type*} (Eφ : Type*)
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex} (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc) where
  /-- Intermediate partial derivative `∂_x L_part(x, z) ∈ Ex →L[ℝ] ℝ` (line 660). -/
  aPart : Ez → (Ex →L[ℝ] ℝ)
  /-- Intermediate total derivative `∂_z L_total(x, z) ∈ Ez →L[ℝ] ℝ` (line 664). -/
  bTotal : Ez → (Ez →L[ℝ] ℝ)
  /-- Neural network parameter Jacobian `A = ∂x / ∂φ ∈ Eφ →L[ℝ] Ex` (Assumption 4.4). -/
  netJac : Eφ →L[ℝ] Ex
  /-- Lipschitz constant `L_x ≥ 0` of `∂_x L_part(x, ·)` on `Z` (Assumption 4.1). -/
  Lx : ℝ
  /-- Lipschitz constant `L_z ≥ 0` of `∂_z L_total(x, ·)` on `Z` (Assumption 4.1). -/
  Lz : ℝ
  /-- Upper bound `C_z > 0` on `‖∂_z L_total(x, z)‖` for `z ∈ Z` (Assumption 4.2). -/
  Cz : ℝ
  /-- Lower bound `C_g > 0` on `‖∂L / ∂φ‖` (Assumption 4.3). -/
  Cg : ℝ
  /-- Upper bound `σ_A > 0` on `‖A‖_op` (Assumption 4.4). -/
  σA : ℝ
  /-- Upper bound `σ_J > 0` on `‖J^{ID}_x z⋆‖_op` (Assumption 4.4). -/
  σJ : ℝ
  /-- `0 ≤ L_x`. -/
  hLx_nonneg : 0 ≤ Lx
  /-- `0 ≤ L_z`. -/
  hLz_nonneg : 0 ≤ Lz
  /-- `0 < C_z`. -/
  hCz_pos : 0 < Cz
  /-- `0 < C_g`. -/
  hCg_pos : 0 < Cg
  /-- `0 < σ_A`. -/
  hσA_pos : 0 < σA
  /-- `0 < σ_J`. -/
  hσJ_pos : 0 < σJ
  /-- Assumption 4.1 (first inequality): `L_x`-Lipschitz continuity of `∂_x L_part(x, ·)`. -/
  hLipA : ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖aPart z₁ - aPart z₂‖ ≤ Lx * ‖z₁ - z₂‖
  /-- Assumption 4.1 (second inequality): `L_z`-Lipschitz continuity of `∂_z L_total(x, ·)`. -/
  hLipB : ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖bTotal z₁ - bTotal z₂‖ ≤ Lz * ‖z₁ - z₂‖
  /-- Assumption 4.2: boundedness of `∂_z L_total(x, z)` on `Z`. -/
  hBoundB : ∀ z ∈ hc.Z, ‖bTotal z‖ ≤ Cz
  /-- Assumption 4.3: non-vanishing true parameter gradient `‖g⋆‖ ≥ C_g`. -/
  hNonVanish :
    Cg ≤ ‖(aPart hc.zStar + (bTotal hc.zStar).comp (exactImplicitJacobian hc ho)).comp netJac‖
  /-- Assumption 4.4 (first bound): `‖A‖_op ≤ σ_A`. -/
  hBoundA : ‖netJac‖ ≤ σA
  /-- Assumption 4.4 (second bound): `‖J^{ID}_x z⋆‖_op ≤ σ_J`. -/
  hBoundJ : ‖exactImplicitJacobian hc ho‖ ≤ σJ

/-- Intermediate exact covector `v⋆ = a⋆ + b⋆ J⋆` (Appendix A, line 1288). -/
def vStarCov
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex} {hc : LocalContractionData T x}
    {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho) : Ex →L[ℝ] ℝ :=
  ha.aPart hc.zStar + (ha.bTotal hc.zStar).comp (exactImplicitJacobian hc ho)

theorem vStarCov_def
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex} {hc : LocalContractionData T x}
    {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho) :
    vStarCov ha = ha.aPart hc.zStar + (ha.bTotal hc.zStar).comp (exactImplicitJacobian hc ho) := by
  rfl

/-- Intermediate approximate covector `v^{k+1} = a^{k+1} + b^{k+1} J^{k+1}`
(Appendix A, line 1290). -/
def vApproxCov
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex} {hc : LocalContractionData T x}
    {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho) (z0 : Ez) (k : ℕ) : Ex →L[ℝ] ℝ :=
  ha.aPart (fpIterate T x z0 (k + 1)) +
    (ha.bTotal (fpIterate T x z0 (k + 1))).comp (oneStepJacobian ho z0 k)

theorem vApproxCov_def
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex} {hc : LocalContractionData T x}
    {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho) (z0 : Ez) (k : ℕ) :
    vApproxCov ha z0 k =
      ha.aPart (fpIterate T x z0 (k + 1)) +
        (ha.bTotal (fpIterate T x z0 (k + 1))).comp (oneStepJacobian ho z0 k) := by
  rfl

/-- Exact parameter gradient vector `g⋆ = ∂L / ∂φ ∈ Eφ` via Riesz representation of
`v⋆ ∘ A` (`eq:loss_grad_for_phi`, Appendix A line 1297). -/
def trueGrad
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex} {hc : LocalContractionData T x}
    {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho) : Eφ :=
  (InnerProductSpace.toDual ℝ Eφ).symm ((vStarCov ha).comp ha.netJac)

theorem trueGrad_def
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex} {hc : LocalContractionData T x}
    {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho) :
    trueGrad ha = (InnerProductSpace.toDual ℝ Eφ).symm ((vStarCov ha).comp ha.netJac) := by
  rfl

/-- One-step approximate parameter gradient vector `ĝ^{k+1} ∈ Eφ` via Riesz representation
of `v^{k+1} ∘ A` (`eq:grad_for_phi_by_os`, Appendix A line 1299). -/
def approxGrad
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex} {hc : LocalContractionData T x}
    {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho) (z0 : Ez) (k : ℕ) : Eφ :=
  (InnerProductSpace.toDual ℝ Eφ).symm ((vApproxCov ha z0 k).comp ha.netJac)

theorem approxGrad_def
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex} {hc : LocalContractionData T x}
    {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho) (z0 : Ez) (k : ℕ) :
    approxGrad ha z0 k =
      (InnerProductSpace.toDual ℝ Eφ).symm ((vApproxCov ha z0 k).comp ha.netJac) := by
  rfl

/-- Initial distance `d_0 = ‖z_0 - z⋆‖` (Theorem 4.1, line 723). -/
def initialDist {Ez : Type*} [NormedAddCommGroup Ez] (z0 zStar : Ez) : ℝ :=
  ‖z0 - zStar‖

theorem initialDist_def {Ez : Type*} [NormedAddCommGroup Ez] (z0 zStar : Ez) :
    initialDist z0 zStar = ‖z0 - zStar‖ := by
  rfl

/-- Composite transient constant `C_1 = ρ (L_x + L_z σ_J) + C_z L_J` (Theorem 4.1, line 723). -/
def alignC1 (ρ Lx Lz σJ Cz LJ : ℝ) : ℝ :=
  ρ * (Lx + Lz * σJ) + Cz * LJ

theorem alignC1_def (ρ Lx Lz σJ Cz LJ : ℝ) :
    alignC1 ρ Lx Lz σJ Cz LJ = ρ * (Lx + Lz * σJ) + Cz * LJ := by
  rfl

/-- Irreducible asymptotic error bound `ε_∞ = (σ_A / C_g) * (ρ L_T C_z / (1 - ρ))`
(Remark 4.1, line 742). -/
def epsInf (σA Cg ρ LT Cz : ℝ) : ℝ :=
  (σA / Cg) * (ρ * LT * Cz / (1 - ρ))

theorem epsInf_def (σA Cg ρ LT Cz : ℝ) :
    epsInf σA Cg ρ LT Cz = (σA / Cg) * (ρ * LT * Cz / (1 - ρ)) := by
  rfl

/-- Transient forward-pass error term `Δε_k = (σ_A / C_g) * ρ^k d_0 C_1`
(Remark 4.1, line 742). -/
def deltaEpsK (σA Cg ρ d0 C1 : ℝ) (k : ℕ) : ℝ :=
  (σA / Cg) * (ρ ^ k * d0 * C1)

theorem deltaEpsK_def (σA Cg ρ d0 C1 : ℝ) (k : ℕ) :
    deltaEpsK σA Cg ρ d0 C1 k = (σA / Cg) * (ρ ^ k * d0 * C1) := by
  rfl

/-- Total relative gradient error bound `ε_k = (σ_A / C_g) (ρ L_T C_z / (1 - ρ) + ρ^k d_0 C_1)`
(Theorem 4.1, line 724). -/
def epsK (σA Cg ρ LT Cz d0 C1 : ℝ) (k : ℕ) : ℝ :=
  (σA / Cg) * (ρ * LT * Cz / (1 - ρ) + ρ ^ k * d0 * C1)

theorem epsK_def (σA Cg ρ LT Cz d0 C1 : ℝ) (k : ℕ) :
    epsK σA Cg ρ LT Cz d0 C1 k = (σA / Cg) * (ρ * LT * Cz / (1 - ρ) + ρ ^ k * d0 * C1) := by
  rfl

/-- Decoupling identity `ε_k = ε_∞ + Δε_k` (Remark 4.1, line 742). -/
theorem epsK_eq_epsInf_add_deltaEpsK (σA Cg ρ LT Cz d0 C1 : ℝ) (k : ℕ) :
    epsK σA Cg ρ LT Cz d0 C1 k = epsInf σA Cg ρ LT Cz + deltaEpsK σA Cg ρ d0 C1 k := by
  rw [epsK_def, epsInf_def, deltaEpsK_def, mul_add]

end

end

end Papers.arxiv_2604_23548
