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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_23548.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# AC-OPF Post-Completion, Two-Bus FDPF Contraction Witness, and Complexity Analysis

This module formalizes four parts of Zhang et al.,
*Unsupervised Learning for AC Optimal Power Flow with Fast Physics-Aware Layer*
(`arXiv:2604.23548v2`, `eenergy26-28-arxiv.tex`) under standard Lean axioms:

1. **AC-OPF branch power flows, primal-dual Lagrangian properties, and post-completion exactness**
   (Sections 3, 4.1, and 4.2): exact equivalence between the canonical
   `Optimization.PiPowerFlow` branch and nodal formulas and the paper's equations
   (`eq:pf_p`--`eq:pl_q`), exact zero nodal residuals on slack and PV buses after explicit
   post-completion, and exactness of the primal-dual penalty on feasible states.
2. **Hybrid two-phase iterative solver** (Section 4.4, Algorithm 2 `alg:hybrid_solver`):
   definition of the guide phase and refinement phase, and proof that `K_G` guide FDPF steps
   followed by `K_R` differentiable FDPF steps equals `K_G + K_R` total FDPF iterations.
3. **Concrete two-bus AC power network FDPF contraction, AC-OPF feasibility, and joint
   non-vacuity witness** (Sections 4.2--4.3, Lemmas 4.1--4.2, and Assumptions 4.1--4.4): a
   concrete lossless 2-bus `ACOPFNetwork` whose exact FDPF update is strictly contractive on a
   convex invariant neighborhood containing both the flat start and the fixed point, full AC-OPF
   feasibility (`IsACOPFFeasible`) at the fixed point `z⋆ = (0, 9/10)`, and a simultaneous
   non-degenerate witness satisfying every assumption of Lemma 4.1, Lemma 4.2, and
   Assumptions 4.1--4.4 with `epsInf < 1` and `epsK < 1`.
4. **Asymptotic time and memory complexity analysis** (Section 4.5, Table 2
   `tab:complexity_analysis`): exact cost models and `Asymptotics.IsBigO` / `Asymptotics.IsLittleO`
   comparisons for Implicit Differentiation, Single NR, and K-Step FDPF.
-/

namespace Papers.arxiv_2604_23548

public section

noncomputable section

open Asymptotics Filter PaperLib

/-! ## Section 3 & 4.1--4.2: AC-OPF Branch Flows, Post-Completion, and Lagrangian -/

/-- Exact match between `branchActiveFlow` and the active branch flow equation
(Section 3, `eq:pl_p`). -/
theorem branchActiveFlow_eq_paper_formula {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (v θ : N → ℝ) (e : L) :
    branchActiveFlow net v θ e =
      net.conductance e * v (net.fromBus e) ^ 2 -
        v (net.fromBus e) * v (net.toBus e) *
          (net.susceptance e * Real.sin (θ (net.fromBus e) - θ (net.toBus e)) +
            net.conductance e * Real.cos (θ (net.fromBus e) - θ (net.toBus e))) := by
  rw [branchActiveFlow_def, Optimization.PiPowerFlow.piFromActive_def]
  ring

/-- Exact match between `branchReactiveFlow` and the reactive branch flow equation
(Section 3, `eq:pl_q`). -/
theorem branchReactiveFlow_eq_paper_formula {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (v θ : N → ℝ) (e : L) :
    branchReactiveFlow net v θ e =
      -net.susceptance e * v (net.fromBus e) ^ 2 -
        v (net.fromBus e) * v (net.toBus e) *
          (net.conductance e * Real.sin (θ (net.fromBus e) - θ (net.toBus e)) -
            net.susceptance e * Real.cos (θ (net.fromBus e) - θ (net.toBus e))) := by
  rw [branchReactiveFlow_def, Optimization.PiPowerFlow.piFromReactive_def]
  ring

/-- Exact equivalence between the directed-branch active nodal sum `nodalOutActive` (Section 3,
`eq:pf_p`) and the canonical undirected `Optimization.PiPowerFlow.nodalPiOutActive` carrier when
`equiv : E ⊕ E ≃ L` pairs each undirected transmission line `e : E` with its forward branch
`equiv (Sum.inl e)` and symmetric reverse branch `equiv (Sum.inr e)`. -/
theorem nodalOutActive_eq_nodalPiOutActive {N L E : Type*} [Fintype N] [DecidableEq N]
    [Fintype L] [Fintype E] (net : ACOPFNetwork N L) (equiv : E ⊕ E ≃ L)
    (hFrom : ∀ e : E, net.fromBus (equiv (Sum.inr e)) = net.toBus (equiv (Sum.inl e)))
    (hTo : ∀ e : E, net.toBus (equiv (Sum.inr e)) = net.fromBus (equiv (Sum.inl e)))
    (hG : ∀ e : E, net.conductance (equiv (Sum.inr e)) = net.conductance (equiv (Sum.inl e)))
    (hB : ∀ e : E, net.susceptance (equiv (Sum.inr e)) = net.susceptance (equiv (Sum.inl e)))
    (v θ : N → ℝ) (i : N) :
    nodalOutActive net v θ i =
      Optimization.PiPowerFlow.nodalPiOutActive
        (fun e => net.fromBus (equiv (Sum.inl e)))
        (fun e => net.toBus (equiv (Sum.inl e)))
        (fun _ => 0)
        (fun e => net.conductance (equiv (Sum.inl e)))
        (fun e => net.susceptance (equiv (Sum.inl e)))
        v θ i := by
  rw [nodalOutActive_def, Finset.sum_filter,
    Optimization.PiPowerFlow.nodalPiOutActive_apply, zero_mul, zero_add]
  rw [← Equiv.sum_comp equiv, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp only [branchActiveFlow_def]
  · apply Finset.sum_congr rfl
    intro e _
    simp only [branchActiveFlow_def, hFrom, hTo, hG, hB,
      Optimization.PiPowerFlow.piFromActive_swap]

/-- Exact equivalence between the directed-branch reactive nodal sum `nodalOutReactive` (Section 3,
`eq:pf_q`) and the canonical undirected `Optimization.PiPowerFlow.nodalPiOutReactive` carrier when
`equiv : E ⊕ E ≃ L` pairs each undirected transmission line `e : E` with its forward branch
`equiv (Sum.inl e)` and symmetric reverse branch `equiv (Sum.inr e)`. -/
theorem nodalOutReactive_eq_nodalPiOutReactive {N L E : Type*} [Fintype N] [DecidableEq N]
    [Fintype L] [Fintype E] (net : ACOPFNetwork N L) (equiv : E ⊕ E ≃ L)
    (hFrom : ∀ e : E, net.fromBus (equiv (Sum.inr e)) = net.toBus (equiv (Sum.inl e)))
    (hTo : ∀ e : E, net.toBus (equiv (Sum.inr e)) = net.fromBus (equiv (Sum.inl e)))
    (hG : ∀ e : E, net.conductance (equiv (Sum.inr e)) = net.conductance (equiv (Sum.inl e)))
    (hB : ∀ e : E, net.susceptance (equiv (Sum.inr e)) = net.susceptance (equiv (Sum.inl e)))
    (v θ : N → ℝ) (i : N) :
    nodalOutReactive net v θ i =
      Optimization.PiPowerFlow.nodalPiOutReactive
        (fun e => net.fromBus (equiv (Sum.inl e)))
        (fun e => net.toBus (equiv (Sum.inl e)))
        (fun _ => 0)
        (fun e => net.conductance (equiv (Sum.inl e)))
        (fun e => net.susceptance (equiv (Sum.inl e)))
        (fun _ => 0)
        v θ i := by
  rw [nodalOutReactive_def, Finset.sum_filter,
    Optimization.PiPowerFlow.nodalPiOutReactive_apply, neg_zero, zero_mul, zero_add]
  rw [← Equiv.sum_comp equiv, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp only [branchReactiveFlow_def]
  · apply Finset.sum_congr rfl
    intro e _
    simp only [branchReactiveFlow_def, hFrom, hTo, hG, hB,
      Optimization.PiPowerFlow.piFromReactive_swap]

/-- On a symmetric bidirectional directed branch set `L` with orientation-reversing equivalence
`rev : L ≃ L`, evaluating `Optimization.PiPowerFlow.nodalPiOutActive` directly on `L` double-counts
each undirected line and equals `2 * nodalOutActive net v θ i`. -/
theorem nodalPiOutActive_eq_two_mul_nodalOutActive {N L : Type*} [Fintype N] [DecidableEq N]
    [Fintype L] (net : ACOPFNetwork N L) (rev : L ≃ L)
    (hFrom : ∀ e : L, net.fromBus (rev e) = net.toBus e)
    (hTo : ∀ e : L, net.toBus (rev e) = net.fromBus e)
    (hG : ∀ e : L, net.conductance (rev e) = net.conductance e)
    (hB : ∀ e : L, net.susceptance (rev e) = net.susceptance e)
    (v θ : N → ℝ) (i : N) :
    Optimization.PiPowerFlow.nodalPiOutActive net.fromBus net.toBus (fun _ => 0)
      net.conductance net.susceptance v θ i = 2 * nodalOutActive net v θ i := by
  rw [Optimization.PiPowerFlow.nodalPiOutActive_apply, nodalOutActive_def, Finset.sum_filter,
    zero_mul, zero_add, two_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp only [branchActiveFlow_def]
  · rw [← Equiv.sum_comp rev]
    apply Finset.sum_congr rfl
    intro e _
    simp only [branchActiveFlow_def, hFrom, hTo, hG, hB,
      Optimization.PiPowerFlow.piToActive_swap]

/-- On a symmetric bidirectional directed branch set `L` with orientation-reversing equivalence
`rev : L ≃ L`, evaluating `Optimization.PiPowerFlow.nodalPiOutReactive` directly on `L`
double-counts each undirected line and equals `2 * nodalOutReactive net v θ i`. -/
theorem nodalPiOutReactive_eq_two_mul_nodalOutReactive {N L : Type*} [Fintype N] [DecidableEq N]
    [Fintype L] (net : ACOPFNetwork N L) (rev : L ≃ L)
    (hFrom : ∀ e : L, net.fromBus (rev e) = net.toBus e)
    (hTo : ∀ e : L, net.toBus (rev e) = net.fromBus e)
    (hG : ∀ e : L, net.conductance (rev e) = net.conductance e)
    (hB : ∀ e : L, net.susceptance (rev e) = net.susceptance e)
    (v θ : N → ℝ) (i : N) :
    Optimization.PiPowerFlow.nodalPiOutReactive net.fromBus net.toBus (fun _ => 0)
      net.conductance net.susceptance (fun _ => 0) v θ i = 2 * nodalOutReactive net v θ i := by
  rw [Optimization.PiPowerFlow.nodalPiOutReactive_apply, nodalOutReactive_def, Finset.sum_filter,
    neg_zero, zero_mul, zero_add, two_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp only [branchReactiveFlow_def]
  · rw [← Equiv.sum_comp rev]
    apply Finset.sum_congr rfl
    intro e _
    simp only [branchReactiveFlow_def, hFrom, hTo, hG, hB,
      Optimization.PiPowerFlow.piToReactive_swap]

/-- Explicit post-completion enforces exact active power balance at every slack bus `i ∈ R`
(Section 4.2, `eq:pf_p`). -/
theorem postCompletion_activeResidual_slack {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]
    (net : ACOPFNetwork N L) (d : LoadProfile N) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net) (i : N)
    (hi : net.busKind i = BusKind.slack) :
    activePowerResidual net d
      (concatenateState net θRef x z (postCompletion net d θRef x z)) i = 0 := by
  rw [activePowerResidual_def, concatenateState_pGen, concatenateState_voltage,
    concatenateState_angle]
  split
  · simp only [postCompletion_pGenSlack]
    ring
  · simp_all
  · simp_all

/-- Explicit post-completion enforces exact reactive power balance at every slack or PV generator
bus `i ∈ R ∪ G` (Section 4.2, `eq:pf_q`). -/
theorem postCompletion_reactiveResidual_nonLoad {N L : Type*} [Fintype N] [DecidableEq N]
    [Fintype L] (net : ACOPFNetwork N L) (d : LoadProfile N) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net) (i : N)
    (hi : net.busKind i ≠ BusKind.load) :
    reactivePowerResidual net d
      (concatenateState net θRef x z (postCompletion net d θRef x z)) i = 0 := by
  rw [reactivePowerResidual_def, concatenateState_qGen, concatenateState_voltage,
    concatenateState_angle]
  simp only [hi, ↓reduceDIte, postCompletion_qGenSlackPV]
  ring

/-- If the completion variables `z` satisfy active power balance at PV generator buses `G` and load
buses `D`, and reactive power balance at load buses `D`, then concatenating `(x, z)` with the
explicit post-completion `postCompletion net d θRef x z` satisfies full AC power flow balance on
all buses `N` (Section 4.2, `eq:pf_p`--`eq:pf_q`). -/
theorem concatenateState_satisfiesPowerFlow_of_completion {N L : Type*} [Fintype N] [DecidableEq N]
    [Fintype L] (net : ACOPFNetwork N L) (d : LoadProfile N) (θRef : N → ℝ)
    (x : PredictionVars net) (z : CompletionVars net)
    (hPGen : ∀ i (hi : net.busKind i = BusKind.generator),
      x.pGenPV ⟨i, hi⟩ - d.pLoad i =
        nodalOutActive net (assembleVoltage net x z) (assembleAngle net θRef z) i)
    (hPLoad : ∀ i, net.busKind i = BusKind.load →
      -d.pLoad i =
        nodalOutActive net (assembleVoltage net x z) (assembleAngle net θRef z) i)
    (hQLoad : ∀ i, net.busKind i = BusKind.load →
      -d.qLoad i =
        nodalOutReactive net (assembleVoltage net x z) (assembleAngle net θRef z) i) :
    SatisfiesPowerFlow net d
      (concatenateState net θRef x z (postCompletion net d θRef x z)) := by
  rw [satisfiesPowerFlow_iff]
  constructor
  · intro i
    cases hi : net.busKind i with
    | slack =>
      exact postCompletion_activeResidual_slack net d θRef x z i hi
    | generator =>
      rw [activePowerResidual_def, concatenateState_pGen, concatenateState_voltage,
        concatenateState_angle]
      split
      · simp_all
      · linarith [hPGen i hi]
      · simp_all
    | load =>
      rw [activePowerResidual_def, concatenateState_pGen, concatenateState_voltage,
        concatenateState_angle]
      split
      · simp_all
      · simp_all
      · linarith [hPLoad i hi]
  · intro i
    cases hi : net.busKind i with
    | slack =>
      exact postCompletion_reactiveResidual_nonLoad net d θRef x z i (by simp [hi])
    | generator =>
      exact postCompletion_reactiveResidual_nonLoad net d θRef x z i (by simp [hi])
    | load =>
      rw [reactivePowerResidual_def, concatenateState_qGen, concatenateState_voltage,
        concatenateState_angle]
      simp only [hi, ↓reduceDIte]
      linarith [hQLoad i hi]

/-- For nonnegative dual multipliers `lam ≥ 0` and `nu ≥ 0`, the primal-dual Lagrangian upper
bounds the objective `f(y, d)` (Section 4.1). -/
theorem primalDualLagrangian_ge_objective {Y D Ieq Iineq : Type*} [Fintype Ieq] [Fintype Iineq]
    (f : Y → D → ℝ) (g : Y → D → Iineq → ℝ) (h : Y → D → Ieq → ℝ)
    (y : Y) (lam : Iineq → ℝ) (nu : Ieq → ℝ) (d : D)
    (hlam : ∀ i, 0 ≤ lam i) (hnu : ∀ j, 0 ≤ nu j) :
    f y d ≤ primalDualLagrangian f g h y lam nu d := by
  rw [primalDualLagrangian_def]
  have h1 : 0 ≤ ∑ i : Iineq, lam i * max 0 (g y d i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (le_max_left 0 _)
  have h2 : 0 ≤ ∑ j : Ieq, nu j * |h y d j| :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hnu j) (abs_nonneg _)
  linarith

/-- On any feasible state satisfying `g(y, d) ≤ 0` and `h(y, d) = 0`, the primal-dual Lagrangian
agrees exactly with the objective `f(y, d)` (Section 4.1). -/
theorem primalDualLagrangian_eq_objective_of_feasible {Y D Ieq Iineq : Type*} [Fintype Ieq]
    [Fintype Iineq] (f : Y → D → ℝ) (g : Y → D → Iineq → ℝ) (h : Y → D → Ieq → ℝ)
    (y : Y) (lam : Iineq → ℝ) (nu : Ieq → ℝ) (d : D)
    (hg : ∀ i, g y d i ≤ 0) (hh : ∀ j, h y d j = 0) :
    primalDualLagrangian f g h y lam nu d = f y d := by
  rw [primalDualLagrangian_def]
  have h1 : ∑ i : Iineq, lam i * max 0 (g y d i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [max_eq_left (hg i), mul_zero]
  have h2 : ∑ j : Ieq, nu j * |h y d j| = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hh j, abs_zero, mul_zero]
  linarith

/-! ## Section 4.4: Hybrid Two-Phase Iterative Solver (Algorithm 2) -/

/-- Guide phase of Section 4.4 / Algorithm 2 (`alg:hybrid_solver`): `K_G` non-differentiable guide
iterations from `z0` at fixed prediction `x`. -/
def hybridSolverGuide {Ez Ex : Type*} (T_guide : Ez → Ex → Ez) (KG : ℕ) (z0 : Ez) (x : Ex) : Ez :=
  fpIterate T_guide x z0 KG

theorem hybridSolverGuide_def {Ez Ex : Type*} (T_guide : Ez → Ex → Ez) (KG : ℕ) (z0 : Ez)
    (x : Ex) :
    hybridSolverGuide T_guide KG z0 x = fpIterate T_guide x z0 KG := by
  rfl

/-- Full two-phase hybrid forward pass of Section 4.4 / Algorithm 2 (`alg:hybrid_solver`): `K_G`
guide steps followed by the differentiable refinement map `T_ref`. -/
def hybridSolver {Ez Ex : Type*} (T_guide T_ref : Ez → Ex → Ez) (KG : ℕ) (z0 : Ez) (x : Ex) : Ez :=
  T_ref (hybridSolverGuide T_guide KG z0 x) x

theorem hybridSolver_def {Ez Ex : Type*} (T_guide T_ref : Ez → Ex → Ez) (KG : ℕ) (z0 : Ez)
    (x : Ex) :
    hybridSolver T_guide T_ref KG z0 x = T_ref (hybridSolverGuide T_guide KG z0 x) x := by
  rfl

/-- When the guide solver is `T` and the refinement block is `K_R` steps of `T`
(`compositeOp T KR`), the hybrid solver of Section 4.4.2 / Algorithm 2 (`alg:hybrid_solver`)
computes exactly `K_G + K_R` iterations of `T`. -/
theorem hybridSolver_kStepFDPF_eq {Ez Ex : Type*} (T : Ez → Ex → Ez) (KG KR : ℕ) (z0 : Ez)
    (x : Ex) :
    hybridSolver T (compositeOp T KR) KG z0 x = fpIterate T x z0 (KG + KR) := by
  rw [hybridSolver_def, hybridSolverGuide_def]
  induction KR with
  | zero =>
    simp [compositeOp_zero]
  | succ k ih =>
    rw [compositeOp_succ, ih, Nat.add_succ, fpIterate_succ]

/-! ## Concrete 2-Bus AC Power Network FDPF Contraction and Joint Non-Vacuity Witness -/

/-- Concrete lossless 2-bus AC power network with bus `0` as slack (`R`), bus `1` as PQ load (`D`),
and bidirectional lossless branches `(0, 1)` and `(1, 0)` of series susceptance `B`. -/
def twoBusNetwork (B : ℝ) : ACOPFNetwork (Fin 2) (Fin 2) where
  busKind i := if i = 0 then BusKind.slack else BusKind.load
  fromBus e := if e = 0 then 0 else 1
  toBus e := if e = 0 then 1 else 0
  conductance _ := 0
  susceptance _ := B
  genCost _ p := p
  pGenMin _ := -10
  pGenMax _ := 10
  qGenMin _ := -10
  qGenMax _ := 10
  lineThermalMax _ := 100
  vMin _ := 0
  vMax _ := 2
  thetaDiffMin _ _ := -1
  thetaDiffMax _ _ := 1

/-- Zero-load profile on a 2-bus network. -/
def twoBusZeroLoad : LoadProfile (Fin 2) where
  pLoad _ := 0
  qLoad _ := 0

/-- Concrete 2-bus Fast Decoupled Power Flow (FDPF) fixed-point operator
`T((θ_1, V_1), V_0) = (θ_1 - V_0 sin θ_1, V_0 cos θ_1)`. -/
def twoBusFDPF (z : ℝ × ℝ) (v0 : ℝ) : ℝ × ℝ :=
  (z.1 - v0 * Real.sin z.1, v0 * Real.cos z.1)

theorem twoBusFDPF_def (z : ℝ × ℝ) (v0 : ℝ) :
    twoBusFDPF z v0 = (z.1 - v0 * Real.sin z.1, v0 * Real.cos z.1) := by
  rfl

/-- Helper converting `(θ_1, V_1)` and slack voltage `V_0` into a 2-bus `ACOPFState` with
`θ_0 = 0` and zero load-bus generation. -/
def twoBusState (z : ℝ × ℝ) (v0 : ℝ) : ACOPFState (Fin 2) where
  voltage i := if i = 0 then v0 else z.2
  angle i := if i = 0 then 0 else z.1
  pGen _ := 0
  qGen _ := 0

/-- Exact correspondence between `twoBusFDPF` and the FDPF update equations (`ΔP / V`, `ΔQ / V`
with constant decoupling scalars `B' = B'' = -B`) computed directly from `activePowerResidual` and
`reactivePowerResidual` of `twoBusNetwork B`. -/
theorem twoBusFDPF_eq_acopf_update (B : ℝ) (hB : B ≠ 0) (z : ℝ × ℝ) (hz : z.2 ≠ 0) (v0 : ℝ) :
    twoBusFDPF z v0 =
      (z.1 + (-B)⁻¹ * (activePowerResidual (twoBusNetwork B) twoBusZeroLoad (twoBusState z v0) 1 /
          z.2),
       z.2 + (-B)⁻¹ * (reactivePowerResidual (twoBusNetwork B) twoBusZeroLoad (twoBusState z v0) 1 /
          z.2)) := by
  have hFilt :
      Finset.univ.filter (fun e : Fin 2 => (twoBusNetwork B).fromBus e = 1) = {1} := by
    ext e
    fin_cases e <;> simp [twoBusNetwork]
  have hAct :
      activePowerResidual (twoBusNetwork B) twoBusZeroLoad (twoBusState z v0) 1 =
        B * z.2 * v0 * Real.sin z.1 := by
    rw [activePowerResidual_def, nodalOutActive_def, hFilt, Finset.sum_singleton,
      branchActiveFlow_eq_paper_formula]
    simp [twoBusNetwork, twoBusZeroLoad, twoBusState]
    ring
  have hRea :
      reactivePowerResidual (twoBusNetwork B) twoBusZeroLoad (twoBusState z v0) 1 =
        B * z.2 * (z.2 - v0 * Real.cos z.1) := by
    rw [reactivePowerResidual_def, nodalOutReactive_def, hFilt, Finset.sum_singleton,
      branchReactiveFlow_eq_paper_formula]
    simp [twoBusNetwork, twoBusZeroLoad, twoBusState]
    ring
  rw [twoBusFDPF_def, hAct, hRea]
  ext <;> simp <;> field_simp [hB, hz] <;> ring

/-- Convex neighborhood `Z = {(θ, V) | |θ| ≤ 1/4, 1/2 ≤ V ≤ 3/2}` containing both the flat start
`(0, 1)` and the 2-bus fixed point `(0, 9/10)`. -/
def twoBusZone : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | |z.1| ≤ 1 / 4 ∧ 1 / 2 ≤ z.2 ∧ z.2 ≤ 3 / 2}

theorem twoBusZone_def :
    twoBusZone = {z : ℝ × ℝ | |z.1| ≤ 1 / 4 ∧ 1 / 2 ≤ z.2 ∧ z.2 ≤ 3 / 2} := by
  rfl

/-- The flat start `(0, 1)` lies in `twoBusZone`. -/
theorem twoBus_flatStart_mem_zone : ((0 : ℝ), (1 : ℝ)) ∈ twoBusZone := by
  rw [twoBusZone_def]
  norm_num

private lemma cos_ge_of_abs_le_quarter {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    31 / 32 ≤ Real.cos θ := by
  have h1 : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have h2 : θ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
  linarith

private lemma abs_one_sub_nine_tenths_cos_le {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    |1 - (9 / 10 : ℝ) * Real.cos θ| ≤ 1 / 4 := by
  have hcos_lo : 31 / 32 ≤ Real.cos θ := cos_ge_of_abs_le_quarter hθ
  have hcos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  rw [abs_le]
  constructor <;> linarith

private lemma abs_nine_tenths_sin_le {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    |(9 / 10 : ℝ) * Real.sin θ| ≤ 1 / 4 := by
  have hsin : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  linarith

private lemma abs_theta_sub_nine_tenths_sin_le {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    |θ - (9 / 10 : ℝ) * Real.sin θ| ≤ 1 / 4 := by
  have hconv : Convex ℝ (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) := convex_Icc _ _
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := by constructor <;> norm_num
  have hmemθ : θ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := abs_le.mp hθ
  have hderiv : ∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      HasDerivWithinAt (fun u : ℝ => u - (9 / 10 : ℝ) * Real.sin u)
        (1 - (9 / 10 : ℝ) * Real.cos t) (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) t := by
    intro t _
    exact ((hasDerivAt_id t).sub ((Real.hasDerivAt_sin t).const_mul (9 / 10 : ℝ))).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      ‖1 - (9 / 10 : ℝ) * Real.cos t‖ ≤ (1 / 4 : ℝ) := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact abs_one_sub_nine_tenths_cos_le (abs_le.mpr ht)
  have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hmem0 hmemθ
  simp only [Real.sin_zero, mul_zero, sub_zero, Real.norm_eq_abs] at hmv
  linarith

private def twoBusJz (v0 : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (((1 - v0 * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (((-v0 * Real.sin z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))

private def twoBusJx (z : ℝ × ℝ) : ℝ →L[ℝ] (ℝ × ℝ) :=
  (((-Real.sin z.1) • ContinuousLinearMap.id ℝ ℝ)).prod
    ((Real.cos z.1 • ContinuousLinearMap.id ℝ ℝ))

private lemma twoBusFDPF_hasFDerivAt_z (v0 : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun z' : ℝ × ℝ => twoBusFDPF z' v0) (twoBusJz v0 z) z := by
  have h1 : HasFDerivAt (fun z' : ℝ × ℝ => z'.1 - v0 * Real.sin z'.1)
      ((1 - v0 * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have hfst : HasFDerivAt (fun z' : ℝ × ℝ => z'.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      hasFDerivAt_fst
    have hsin : HasFDerivAt (fun z' : ℝ × ℝ => Real.sin z'.1)
        (Real.cos z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (Real.hasDerivAt_sin z.1).comp_hasFDerivAt z hfst
    have hsub := hfst.sub (hsin.const_mul v0)
    convert hsub using 1
    exact ContinuousLinearMap.ext fun w => by simp; ring
  have h2 : HasFDerivAt (fun z' : ℝ × ℝ => v0 * Real.cos z'.1)
      ((-v0 * Real.sin z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have hfst : HasFDerivAt (fun z' : ℝ × ℝ => z'.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      hasFDerivAt_fst
    have hcos : HasFDerivAt (fun z' : ℝ × ℝ => Real.cos z'.1)
        ((-Real.sin z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (Real.hasDerivAt_cos z.1).comp_hasFDerivAt z hfst
    convert hcos.const_mul v0 using 1
    exact ContinuousLinearMap.ext fun w => by simp; ring
  exact h1.prodMk h2

private lemma twoBusFDPF_hasFDerivAt_x (z : ℝ × ℝ) (v0 : ℝ) :
    HasFDerivAt (fun x' : ℝ => twoBusFDPF z x') (twoBusJx z) v0 := by
  have h1 : HasFDerivAt (fun x' : ℝ => z.1 - x' * Real.sin z.1)
      ((-Real.sin z.1) • ContinuousLinearMap.id ℝ ℝ) v0 := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) z.1 v0).sub
      ((hasFDerivAt_id (𝕜 := ℝ) v0).mul_const (Real.sin z.1))
    change HasFDerivAt (fun x' : ℝ => z.1 - x' * Real.sin z.1) _ v0 at h
    convert h using 1
    exact ContinuousLinearMap.ext fun w => by simp
  have h2 : HasFDerivAt (fun x' : ℝ => x' * Real.cos z.1)
      (Real.cos z.1 • ContinuousLinearMap.id ℝ ℝ) v0 := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) v0).mul_const (Real.cos z.1)
    change HasFDerivAt (fun x' : ℝ => x' * Real.cos z.1) _ v0 at h
    convert h using 1
  exact h1.prodMk h2

/-- Concrete `LocalContractionData` witness (Lemma 4.1) for the 2-bus FDPF operator at
`V_0 = 9/10`, fixed point `z⋆ = (0, 9/10)`, convex invariant neighborhood `twoBusZone`, and
strict contraction factor `ρ = 1/4`. -/
def twoBusFDPF_localContraction :
    LocalContractionData twoBusFDPF (9 / 10 : ℝ) where
  zStar := (0, 9 / 10)
  Z := twoBusZone
  JzT := twoBusJz (9 / 10)
  ρ := 1 / 4
  hρ_nonneg := by norm_num
  hρ_lt_one := by norm_num
  hZ_convex := by
    intro u hu v hv a b ha hb hab
    rw [twoBusZone_def] at hu hv ⊢
    rcases hu with ⟨hu1, hu2, hu3⟩
    rcases hv with ⟨hv1, hv2, hv3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      calc |a * u.1 + b * v.1|
          ≤ |a * u.1| + |b * v.1| := abs_add_le _ _
        _ = a * |u.1| + b * |v.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 / 4) + b * (1 / 4) := by nlinarith
        _ = 1 / 4 := by linarith
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      nlinarith
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      nlinarith
  hzStar_mem := by
    rw [twoBusZone_def]
    norm_num
  hFixed := by
    simp [twoBusFDPF]
  hMapsTo := by
    intro z hz
    rw [twoBusZone_def] at hz ⊢
    have hcos_lo : 31 / 32 ≤ Real.cos z.1 := cos_ge_of_abs_le_quarter hz.1
    have hcos_hi : Real.cos z.1 ≤ 1 := Real.cos_le_one z.1
    refine ⟨abs_theta_sub_nine_tenths_sin_le hz.1, ?_, ?_⟩
    · simp only [twoBusFDPF]
      linarith
    · simp only [twoBusFDPF]
      linarith
  hHasFDeriv := fun z _ => twoBusFDPF_hasFDerivAt_z (9 / 10) z
  hOpNorm := by
    intro z hz
    rw [twoBusZone_def] at hz
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    have h1 : |1 - (9 / 10 : ℝ) * Real.cos z.1| ≤ 1 / 4 :=
      abs_one_sub_nine_tenths_cos_le hz.1
    have h2 : |-(9 / 10 : ℝ) * Real.sin z.1| ≤ 1 / 4 := by
      rw [neg_mul, abs_neg]
      exact abs_nine_tenths_sin_le hz.1
    have hw1 : |w.1| ≤ ‖w‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le w
    rw [Prod.norm_def]
    apply max_le
    · simp only [twoBusJz, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul, Real.norm_eq_abs]
      rw [abs_mul]
      exact mul_le_mul h1 hw1 (abs_nonneg _) (by norm_num)
    · simp only [twoBusJz, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul, Real.norm_eq_abs]
      rw [abs_mul]
      exact mul_le_mul h2 hw1 (abs_nonneg _) (by norm_num)

/-- Concrete `OneStepJacobianAssumptions` witness (Lemma 4.2) for the 2-bus FDPF operator with
strictly positive Lipschitz constants `L_T = 1` and `L_J = 1`. -/
def twoBusFDPF_oneStepAssumptions :
    OneStepJacobianAssumptions twoBusFDPF (9 / 10 : ℝ) twoBusFDPF_localContraction where
  JxT := twoBusJx
  LT := 1
  LJ := 1
  hLT_nonneg := by norm_num
  hLJ_nonneg := by norm_num
  hHasFDerivX := fun z _ => twoBusFDPF_hasFDerivAt_x z (9 / 10)
  hLipschitzX := by
    intro z _
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    simp only [Real.toNNReal_one, NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq,
      twoBusFDPF_def]
    apply max_le
    · have h : z.1 - x₁ * Real.sin z.1 - (z.1 - x₂ * Real.sin z.1) =
          -(x₁ - x₂) * Real.sin z.1 := by ring
      rw [h, abs_mul, abs_neg]
      calc |x₁ - x₂| * |Real.sin z.1| ≤ |x₁ - x₂| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one z.1) (abs_nonneg _)
        _ = |x₁ - x₂| := mul_one _
    · have h : x₁ * Real.cos z.1 - x₂ * Real.cos z.1 = (x₁ - x₂) * Real.cos z.1 := by ring
      rw [h, abs_mul]
      calc |x₁ - x₂| * |Real.cos z.1| ≤ |x₁ - x₂| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one z.1) (abs_nonneg _)
        _ = |x₁ - x₂| := mul_one _
  hLipschitzJx := by
    intro z₁ _ z₂ _
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg _))
    intro w
    have hw : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
    have hsin : |Real.sin z₁.1 - Real.sin z₂.1| ≤ |z₁.1 - z₂.1| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul z₁.1 z₂.1
    have hcos : |Real.cos z₁.1 - Real.cos z₂.1| ≤ |z₁.1 - z₂.1| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul z₁.1 z₂.1
    rw [Prod.norm_def]
    apply max_le
    · simp only [twoBusJx, sub_apply, ContinuousLinearMap.prod_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Prod.fst_sub, Real.norm_eq_abs]
      have h : -Real.sin z₁.1 * w - -Real.sin z₂.1 * w = -(Real.sin z₁.1 - Real.sin z₂.1) * w := by
        ring
      rw [h, abs_mul, abs_neg, one_mul]
      exact mul_le_mul_of_nonneg_right (hsin.trans hw) (abs_nonneg w)
    · simp only [twoBusJx, sub_apply, ContinuousLinearMap.prod_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Prod.snd_sub, Real.norm_eq_abs]
      have h : Real.cos z₁.1 * w - Real.cos z₂.1 * w = (Real.cos z₁.1 - Real.cos z₂.1) * w := by
        ring
      rw [h, abs_mul, one_mul]
      exact mul_le_mul_of_nonneg_right (hcos.trans hw) (abs_nonneg w)

private lemma twoBusFDPF_exactImplicitJacobian_eq :
    exactImplicitJacobian twoBusFDPF_localContraction twoBusFDPF_oneStepAssumptions =
      twoBusJx (0, 9 / 10) := by
  rw [exactImplicitJacobian_def]
  set hNormLt :
      ‖twoBusFDPF_localContraction.JzT twoBusFDPF_localContraction.zStar‖ < 1 :=
    lt_of_le_of_lt
      (twoBusFDPF_localContraction.hOpNorm _ twoBusFDPF_localContraction.hzStar_mem)
      twoBusFDPF_localContraction.hρ_lt_one
  set u := Units.oneSub (twoBusFDPF_localContraction.JzT twoBusFDPF_localContraction.zStar) hNormLt
  have hFix : u.val.comp (twoBusJx (0, 9 / 10)) = twoBusJx (0, 9 / 10) := by
    apply ContinuousLinearMap.ext
    intro w
    apply Prod.ext
    · simp [u, twoBusFDPF_localContraction, twoBusJz, twoBusJx]
    · simp [u, twoBusFDPF_localContraction, twoBusJz, twoBusJx]
  have hInv : (u⁻¹ : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))ˣ).val.comp u.val =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have h := congrArg Units.val (inv_mul_cancel u)
    simpa only [Units.val_mul, Units.val_one, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.one_def] using h
  change (u⁻¹ : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))ˣ).val.comp (twoBusJx (0, 9 / 10)) = twoBusJx (0, 9 / 10)
  calc (u⁻¹ : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))ˣ).val.comp (twoBusJx (0, 9 / 10))
      = (u⁻¹ : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))ˣ).val.comp (u.val.comp (twoBusJx (0, 9 / 10))) := by
        rw [hFix]
    _ = ((u⁻¹ : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))ˣ).val.comp u.val).comp (twoBusJx (0, 9 / 10)) := by
        rw [ContinuousLinearMap.comp_assoc]
    _ = twoBusJx (0, 9 / 10) := by
        rw [hInv, ContinuousLinearMap.id_comp]

private lemma twoBusFDPF_exactImplicitJacobian_norm_le :
    ‖exactImplicitJacobian twoBusFDPF_localContraction twoBusFDPF_oneStepAssumptions‖ ≤ 1 := by
  rw [twoBusFDPF_exactImplicitJacobian_eq]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  simp [twoBusJx, Prod.norm_def]

/-- Concrete `GradientAlignmentAssumptions` witness on `Eφ = EuclideanSpace ℝ (Fin 2)` for the
2-bus FDPF operator, with all Lipschitz and norm constants strictly positive. -/
def twoBusFDPF_gradientAlignmentAssumptions :
    GradientAlignmentAssumptions (EuclideanSpace ℝ (Fin 2))
      twoBusFDPF_localContraction twoBusFDPF_oneStepAssumptions where
  aPart z := (4 + z.1 / 4) • ContinuousLinearMap.id ℝ ℝ
  bTotal z := (1 / 2 + z.1 / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ
  netJac := EuclideanSpace.proj (0 : Fin 2)
  Lx := 1 / 4
  Lz := 1 / 4
  Cz := 1
  Cg := 4
  σA := 1
  σJ := 1
  hLx_nonneg := by norm_num
  hLz_nonneg := by norm_num
  hCz_pos := by norm_num
  hCg_pos := by norm_num
  hσA_pos := by norm_num
  hσJ_pos := by norm_num
  hLipA := by
    intro z₁ _ z₂ _
    have hsub :
        (4 + z₁.1 / 4) • ContinuousLinearMap.id ℝ ℝ -
          (4 + z₂.1 / 4) • ContinuousLinearMap.id ℝ ℝ =
          ((z₁.1 - z₂.1) / 4) • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun w => by simp; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hw : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
    calc |z₁.1 - z₂.1| / 4 * ‖ContinuousLinearMap.id ℝ ℝ‖
        ≤ |z₁.1 - z₂.1| / 4 * 1 :=
          mul_le_mul_of_nonneg_left hid (div_nonneg (abs_nonneg _) (by norm_num))
      _ ≤ 1 / 4 * ‖z₁ - z₂‖ := by linarith
  hLipB := by
    intro z₁ _ z₂ _
    have hsub :
        (1 / 2 + z₁.1 / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ -
          (1 / 2 + z₂.1 / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ =
          ((z₁.1 - z₂.1) / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun w => by simp; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simpa using norm_snd_le w
    have hw : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
    calc |z₁.1 - z₂.1| / 4 * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
        ≤ |z₁.1 - z₂.1| / 4 * 1 :=
          mul_le_mul_of_nonneg_left hsnd (div_nonneg (abs_nonneg _) (by norm_num))
      _ ≤ 1 / 4 * ‖z₁ - z₂‖ := by linarith
  hBoundB := by
    intro z hz
    change z ∈ twoBusZone at hz
    rw [twoBusZone_def] at hz
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simpa using norm_snd_le w
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |1 / 2 + z.1 / 4| ≤ 1 := by
      rw [abs_le]
      have h := abs_le.mp hz.1
      constructor <;> linarith
    calc |1 / 2 + z.1 / 4| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
        ≤ 1 * 1 := mul_le_mul habs hsnd (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  hNonVanish := by
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by
      simp [e0]
    set L :=
      ((4 + twoBusFDPF_localContraction.zStar.1 / 4) • ContinuousLinearMap.id ℝ ℝ +
        ((1 / 2 + twoBusFDPF_localContraction.zStar.1 / 4) •
          ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (exactImplicitJacobian twoBusFDPF_localContraction twoBusFDPF_oneStepAssumptions)).comp
        (EuclideanSpace.proj (0 : Fin 2))
    have hEval : L e0 = 9 / 2 := by
      change
        ((4 + twoBusFDPF_localContraction.zStar.1 / 4) • ContinuousLinearMap.id ℝ ℝ +
          ((1 / 2 + twoBusFDPF_localContraction.zStar.1 / 4) •
            ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (exactImplicitJacobian twoBusFDPF_localContraction twoBusFDPF_oneStepAssumptions))
          (EuclideanSpace.proj (0 : Fin 2) e0) = 9 / 2
      rw [twoBusFDPF_exactImplicitJacobian_eq]
      have hp : EuclideanSpace.proj (0 : Fin 2) e0 = 1 := by
        simp [e0, EuclideanSpace.proj]
      rw [hp]
      simp [twoBusFDPF_localContraction, twoBusJx]
      norm_num
    have hle := ContinuousLinearMap.le_opNorm L e0
    rw [hEval, he0, mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2)] at hle
    linarith
  hBoundA := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    simpa [EuclideanSpace.proj] using PiLp.norm_apply_le w (0 : Fin 2)
  hBoundJ := twoBusFDPF_exactImplicitJacobian_norm_le

/-- Joint non-vacuity witness for the entire theoretical stack (Lemmas 4.1--4.2,
Assumptions 4.1--4.4, Theorem 4.1, and Remark 4.1): on the concrete 2-bus AC network FDPF
operator, all structural hypotheses hold simultaneously at a non-degenerate initial point
`z0 = (1/4, 1) ∈ Z` with `z0 ≠ zStar`, strictly positive constants `ρ, L_T, L_J > 0`, and strict
alignment thresholds `epsInf < 1` and `epsK ... 0 < 1`. -/
theorem twoBusFDPF_joint_nonvacuity :
    let hc := twoBusFDPF_localContraction
    let ho := twoBusFDPF_oneStepAssumptions
    let ha := twoBusFDPF_gradientAlignmentAssumptions
    let z0 : ℝ × ℝ := (1 / 4, 1)
    let d0 := initialDist z0 hc.zStar
    let C1 := alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ
    z0 ∈ hc.Z ∧ z0 ≠ hc.zStar ∧
      0 < hc.ρ ∧ 0 < ho.LT ∧ 0 < ho.LJ ∧
      epsInf ha.σA ha.Cg hc.ρ ho.LT ha.Cz < 1 ∧
      epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 0 < 1 := by
  dsimp only
  have hd0 : initialDist ((1 / 4 : ℝ), (1 : ℝ)) twoBusFDPF_localContraction.zStar = 1 / 4 := by
    rw [initialDist_def]
    simp [twoBusFDPF_localContraction, Prod.norm_def]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((1 / 4 : ℝ), (1 : ℝ)) ∈ twoBusZone
    rw [twoBusZone_def]
    norm_num
  · intro h
    have h1 := congrArg Prod.fst h
    simp [twoBusFDPF_localContraction] at h1
  · simp [twoBusFDPF_localContraction]
  · simp [twoBusFDPF_oneStepAssumptions]
  · simp [twoBusFDPF_oneStepAssumptions]
  · simp [epsInf_def, twoBusFDPF_localContraction, twoBusFDPF_oneStepAssumptions,
      twoBusFDPF_gradientAlignmentAssumptions]
    norm_num
  · rw [hd0]
    simp [epsK_def, alignC1_def, twoBusFDPF_localContraction, twoBusFDPF_oneStepAssumptions,
      twoBusFDPF_gradientAlignmentAssumptions]
    norm_num

/-- Full AC-OPF feasibility of the concrete 2-bus inductive network (`B = -1`, `V_0 = 9/10`,
`θ_ref = 0`) at the FDPF fixed point `z⋆ = (0, 9/10)` (Section 3, `eq:acopf`, and Section 4.2):
the concatenated post-completed state built from prediction variables `x` (`vGenSlack _ := 9/10`,
empty PV generator set) and completion variables `z` (`thetaNonSlack _ := 0`, `vLoad _ := 9/10`)
satisfies both exact AC power flow balance (`SatisfiesPowerFlow`) and all operational security
limits (`SatisfiesOperationalLimits`). -/
theorem twoBusFDPF_zStar_isACOPFFeasible :
    let net := twoBusNetwork (-1)
    let θRef : Fin 2 → ℝ := fun _ => 0
    let x : PredictionVars net :=
      { pGenPV := fun _ => 0
        vGenSlack := fun _ => 9 / 10 }
    let z : CompletionVars net :=
      { thetaNonSlack := fun _ => 0
        vLoad := fun _ => 9 / 10 }
    IsACOPFFeasible net twoBusZeroLoad
      (concatenateState net θRef x z (postCompletion net twoBusZeroLoad θRef x z)) := by
  dsimp only
  set net := twoBusNetwork (-1)
  set θRef : Fin 2 → ℝ := fun _ => 0
  set x : PredictionVars net :=
    { pGenPV := fun _ => 0
      vGenSlack := fun _ => 9 / 10 }
  set z : CompletionVars net :=
    { thetaNonSlack := fun _ => 0
      vLoad := fun _ => 9 / 10 }
  have hV : ∀ i : Fin 2, assembleVoltage net x z i = 9 / 10 := by
    intro i
    rw [assembleVoltage_def]
    split_ifs <;> rfl
  have hθ : ∀ i : Fin 2, assembleAngle net θRef z i = 0 := by
    intro i
    rw [assembleAngle_def]
    split_ifs <;> rfl
  have hPBranch : ∀ e : Fin 2,
      branchActiveFlow net (assembleVoltage net x z) (assembleAngle net θRef z) e = 0 := by
    intro e
    rw [branchActiveFlow_eq_paper_formula, hV, hV, hθ, hθ]
    simp [net, twoBusNetwork]
  have hQBranch : ∀ e : Fin 2,
      branchReactiveFlow net (assembleVoltage net x z) (assembleAngle net θRef z) e = 0 := by
    intro e
    rw [branchReactiveFlow_eq_paper_formula, hV, hV, hθ, hθ]
    simp [net, twoBusNetwork]
    ring
  have hPOut : ∀ i : Fin 2,
      nodalOutActive net (assembleVoltage net x z) (assembleAngle net θRef z) i = 0 := by
    intro i
    rw [nodalOutActive_def]
    exact Finset.sum_eq_zero fun e _ => hPBranch e
  have hQOut : ∀ i : Fin 2,
      nodalOutReactive net (assembleVoltage net x z) (assembleAngle net θRef z) i = 0 := by
    intro i
    rw [nodalOutReactive_def]
    exact Finset.sum_eq_zero fun e _ => hQBranch e
  rw [isACOPFFeasible_iff]
  refine ⟨?_, ?_⟩
  · apply concatenateState_satisfiesPowerFlow_of_completion
    · intro i hi
      fin_cases i <;> simp [net, twoBusNetwork] at hi
    · intro i _
      rw [hPOut i]
      simp [twoBusZeroLoad]
    · intro i _
      rw [hQOut i]
      simp [twoBusZeroLoad]
  · rw [satisfiesOperationalLimits_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · simp [net, twoBusNetwork] at hi
      subst hi0
      have hKind : net.busKind 0 = BusKind.slack := by simp [net, twoBusNetwork]
      have hP : (concatenateState net θRef x z (postCompletion net twoBusZeroLoad θRef x z)).pGen 0
          = 0 := by
        rw [concatenateState_pGen]
        split
        · simp [postCompletion_pGenSlack, twoBusZeroLoad, hPOut]
        · simp_all
        · simp_all
      have hQ : (concatenateState net θRef x z (postCompletion net twoBusZeroLoad θRef x z)).qGen 0
          = 0 := by
        rw [concatenateState_qGen]
        simp [hKind, postCompletion_qGenSlackPV, twoBusZeroLoad, hQOut]
      rw [hP, hQ]
      simp [net, twoBusNetwork]
    · intro e
      rw [concatenateState_voltage, concatenateState_angle, hPBranch e, hQBranch e]
      simp [net, twoBusNetwork]
    · intro i
      rw [concatenateState_voltage, hV i]
      simp [net, twoBusNetwork]
      norm_num
    · intro i j
      rw [concatenateState_angle, hθ i, hθ j]
      simp [net, twoBusNetwork]

/-! ## Section 4.5: Time and Computation Cost Analysis (Table 2, `tab:complexity_analysis`) -/

/-- Forward time cost model for Implicit Differentiation: `k (n^3 + n^2)` (Section 4.5). -/
def idForwardTime (k n : ℕ) : ℝ :=
  (k : ℝ) * ((n : ℝ) ^ 3 + (n : ℝ) ^ 2)

theorem idForwardTime_def (k n : ℕ) :
    idForwardTime k n = (k : ℝ) * ((n : ℝ) ^ 3 + (n : ℝ) ^ 2) := by
  rfl

/-- Backward time cost model for Implicit Differentiation: `n m + n^2` (Section 4.5). -/
def idBackwardTime (m n : ℕ) : ℝ :=
  (n : ℝ) * (m : ℝ) + (n : ℝ) ^ 2

theorem idBackwardTime_def (m n : ℕ) :
    idBackwardTime m n = (n : ℝ) * (m : ℝ) + (n : ℝ) ^ 2 := by
  rfl

/-- Memory cost model for Implicit Differentiation: `n^2` (Table 2). -/
def idMemory (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2

theorem idMemory_def (n : ℕ) : idMemory n = (n : ℝ) ^ 2 := by
  rfl

/-- Forward time cost model for Single NR refinement: `K_G (n^2 + (n/2)^2) + n^3` (Section 4.5). -/
def singleNRForwardTime (KG n : ℕ) : ℝ :=
  (KG : ℝ) * ((n : ℝ) ^ 2 + ((n : ℝ) / 2) ^ 2) + (n : ℝ) ^ 3

theorem singleNRForwardTime_def (KG n : ℕ) :
    singleNRForwardTime KG n = (KG : ℝ) * ((n : ℝ) ^ 2 + ((n : ℝ) / 2) ^ 2) + (n : ℝ) ^ 3 := by
  rfl

/-- Backward time cost model for Single NR refinement: `ω n^2` (Table 2). -/
def singleNRBackwardTime (ω : ℝ) (n : ℕ) : ℝ :=
  ω * (n : ℝ) ^ 2

theorem singleNRBackwardTime_def (ω : ℝ) (n : ℕ) :
    singleNRBackwardTime ω n = ω * (n : ℝ) ^ 2 := by
  rfl

/-- Memory cost model for Single NR refinement: `n^2 + n` (Section 4.5). -/
def singleNRMemory (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 + (n : ℝ)

theorem singleNRMemory_def (n : ℕ) : singleNRMemory n = (n : ℝ) ^ 2 + (n : ℝ) := by
  rfl

/-- Forward time cost model for K-Step FDPF refinement: `(K_G + K_R) n^2` (Section 4.5). -/
def kStepFDPFForwardTime (KG KR n : ℕ) : ℝ :=
  ((KG + KR : ℕ) : ℝ) * (n : ℝ) ^ 2

theorem kStepFDPFForwardTime_def (KG KR n : ℕ) :
    kStepFDPFForwardTime KG KR n = ((KG + KR : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
  rfl

/-- Backward time cost model for K-Step FDPF refinement: `K_R ω n^2` (Section 4.5). -/
def kStepFDPFBackwardTime (KR : ℕ) (ω : ℝ) (n : ℕ) : ℝ :=
  (KR : ℝ) * ω * (n : ℝ) ^ 2

theorem kStepFDPFBackwardTime_def (KR : ℕ) (ω : ℝ) (n : ℕ) :
    kStepFDPFBackwardTime KR ω n = (KR : ℝ) * ω * (n : ℝ) ^ 2 := by
  rfl

/-- Memory cost model for K-Step FDPF refinement: `n^2` (Table 2). -/
def kStepFDPFMemory (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2

theorem kStepFDPFMemory_def (n : ℕ) : kStepFDPFMemory n = (n : ℝ) ^ 2 := by
  rfl

private lemma sq_le_cube_nat (n : ℕ) : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
  cases n with
  | zero => norm_num
  | succ m =>
    have h1 : (1 : ℝ) ≤ (m.succ : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith [sq_nonneg (m.succ : ℝ)]

/-- Exact algebraic upper bound for Implicit Differentiation forward time:
`k (n^3 + n^2) ≤ 2 k n^3`. -/
theorem idForwardTime_le (k n : ℕ) :
    idForwardTime k n ≤ 2 * (k : ℝ) * (n : ℝ) ^ 3 := by
  rw [idForwardTime_def]
  have h := sq_le_cube_nat n
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- Implicit Differentiation forward time is `O(n^3)` for fixed iteration count `k`. -/
theorem idForwardTime_isBigO (k : ℕ) :
    (fun n : ℕ => idForwardTime k n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 3) := by
  rw [isBigO_iff]
  refine ⟨2 * (k : ℝ), Filter.Eventually.of_forall fun n => ?_⟩
  have hnn : 0 ≤ idForwardTime k n := by
    rw [idForwardTime_def]
    positivity
  have hc : 0 ≤ (n : ℝ) ^ 3 := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hc]
  exact idForwardTime_le k n

/-- Implicit Differentiation backward time is `O(n^2)` whenever `m = O(n)`. -/
theorem idBackwardTime_isBigO (m : ℕ → ℕ)
    (hm : (fun n : ℕ => (m n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))) :
    (fun n : ℕ => idBackwardTime (m n) n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  have h1 : (fun n : ℕ => (n : ℝ) * (m n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
    simpa [pow_two] using (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul hm
  have h2 : (fun n : ℕ => (n : ℝ) ^ 2) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) :=
    isBigO_refl _ _
  simpa [idBackwardTime_def] using h1.add h2

/-- Exact algebraic upper bound for Single NR forward time:
`K_G (n^2 + (n/2)^2) + n^3 ≤ (5/4 K_G + 1) n^3`. -/
theorem singleNRForwardTime_le (KG n : ℕ) :
    singleNRForwardTime KG n ≤ (5 / 4 * (KG : ℝ) + 1) * (n : ℝ) ^ 3 := by
  rw [singleNRForwardTime_def]
  have h := sq_le_cube_nat n
  have hKG : (0 : ℝ) ≤ (KG : ℝ) := Nat.cast_nonneg KG
  nlinarith

/-- Single NR forward time is `O(n^3)` for fixed guide count `K_G`. -/
theorem singleNRForwardTime_isBigO (KG : ℕ) :
    (fun n : ℕ => singleNRForwardTime KG n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 3) := by
  rw [isBigO_iff]
  refine ⟨5 / 4 * (KG : ℝ) + 1, Filter.Eventually.of_forall fun n => ?_⟩
  have hnn : 0 ≤ singleNRForwardTime KG n := by
    rw [singleNRForwardTime_def]
    positivity
  have hc : 0 ≤ (n : ℝ) ^ 3 := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hc]
  exact singleNRForwardTime_le KG n

/-- Single NR backward time is `O(n^2)` for fixed overhead `ω`. -/
theorem singleNRBackwardTime_isBigO (ω : ℝ) :
    (fun n : ℕ => singleNRBackwardTime ω n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨|ω|, Filter.Eventually.of_forall fun n => ?_⟩
  rw [singleNRBackwardTime_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

/-- Single NR memory is `O(n^2)`. -/
theorem singleNRMemory_isBigO :
    (fun n : ℕ => singleNRMemory n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨2, Filter.Eventually.of_forall fun n => ?_⟩
  have hnn : 0 ≤ singleNRMemory n := by
    rw [singleNRMemory_def]
    positivity
  have hsq : 0 ≤ (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hsq, singleNRMemory_def]
  cases n with
  | zero => norm_num
  | succ m =>
    have h1 : (1 : ℝ) ≤ (m.succ : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith

/-- K-Step FDPF forward time is `O(n^2)` for fixed `K_G, K_R`. -/
theorem kStepFDPFForwardTime_isBigO (KG KR : ℕ) :
    (fun n : ℕ => kStepFDPFForwardTime KG KR n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨((KG + KR : ℕ) : ℝ), Filter.Eventually.of_forall fun n => ?_⟩
  have hnn : 0 ≤ kStepFDPFForwardTime KG KR n := by
    rw [kStepFDPFForwardTime_def]
    positivity
  have hsq : 0 ≤ (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hsq, kStepFDPFForwardTime_def]

/-- K-Step FDPF backward time is `O(n^2)` for fixed `K_R` and `ω`. -/
theorem kStepFDPFBackwardTime_isBigO (KR : ℕ) (ω : ℝ) :
    (fun n : ℕ => kStepFDPFBackwardTime KR ω n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨|(KR : ℝ) * ω|, Filter.Eventually.of_forall fun n => ?_⟩
  rw [kStepFDPFBackwardTime_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

/-- Implicit Differentiation memory is `O(n^2)`. -/
theorem idMemory_isBigO :
    (fun n : ℕ => idMemory n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  simpa only [idMemory_def] using isBigO_refl (fun n : ℕ => (n : ℝ) ^ 2) atTop

/-- K-Step FDPF memory is `O(n^2)`. -/
theorem kStepFDPFMemory_isBigO :
    (fun n : ℕ => kStepFDPFMemory n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  simpa only [kStepFDPFMemory_def] using isBigO_refl (fun n : ℕ => (n : ℝ) ^ 2) atTop

/-- K-Step FDPF has strictly smaller asymptotic forward time complexity than Single NR
(`o(n^3)` versus `Θ(n^3)`). -/
theorem kStepFDPFForwardTime_isLittleO_singleNRForwardTime (KG KR KG' : ℕ) :
    (fun n : ℕ => kStepFDPFForwardTime KG KR n) =o[atTop]
      (fun n : ℕ => singleNRForwardTime KG' n) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (((KG + KR : ℕ) : ℝ) / c)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hnn1 : 0 ≤ kStepFDPFForwardTime KG KR n := by
    rw [kStepFDPFForwardTime_def]
    positivity
  have hnn2 : 0 ≤ singleNRForwardTime KG' n := by
    rw [singleNRForwardTime_def]
    positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, kStepFDPFForwardTime_def,
    singleNRForwardTime_def]
  have hlt : ((KG + KR : ℕ) : ℝ) < c * (n : ℝ) := by
    have hdiv : ((KG + KR : ℕ) : ℝ) / c < (n : ℝ) := lt_of_lt_of_le hN hnN
    linarith [(div_lt_iff₀ hc).mp hdiv]
  have hnr : (n : ℝ) ^ 3 ≤ (KG' : ℝ) * ((n : ℝ) ^ 2 + ((n : ℝ) / 2) ^ 2) + (n : ℝ) ^ 3 := by
    have : 0 ≤ (KG' : ℝ) * ((n : ℝ) ^ 2 + ((n : ℝ) / 2) ^ 2) := by positivity
    linarith
  have hsq : 0 ≤ (n : ℝ) ^ 2 := by positivity
  calc ((KG + KR : ℕ) : ℝ) * (n : ℝ) ^ 2
      ≤ (c * (n : ℝ)) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hlt.le hsq
    _ = c * (n : ℝ) ^ 3 := by ring
    _ ≤ c * ((KG' : ℝ) * ((n : ℝ) ^ 2 + ((n : ℝ) / 2) ^ 2) + (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hnr hc.le

/-- K-Step FDPF has strictly smaller asymptotic forward time complexity than Implicit
Differentiation (`o(n^3)` versus `Θ(n^3)`) for any positive iteration count `k > 0`. -/
theorem kStepFDPFForwardTime_isLittleO_idForwardTime {k : ℕ} (hk : 0 < k) (KG KR : ℕ) :
    (fun n : ℕ => kStepFDPFForwardTime KG KR n) =o[atTop]
      (fun n : ℕ => idForwardTime k n) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (((KG + KR : ℕ) : ℝ) / c)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnn1 : 0 ≤ kStepFDPFForwardTime KG KR n := by
    rw [kStepFDPFForwardTime_def]
    positivity
  have hnn2 : 0 ≤ idForwardTime k n := by
    rw [idForwardTime_def]
    positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, kStepFDPFForwardTime_def,
    idForwardTime_def]
  have hlt : ((KG + KR : ℕ) : ℝ) < c * (n : ℝ) := by
    have hdiv : ((KG + KR : ℕ) : ℝ) / c < (n : ℝ) := lt_of_lt_of_le hN hnN
    linarith [(div_lt_iff₀ hc).mp hdiv]
  have hid : (n : ℝ) ^ 3 ≤ (k : ℝ) * ((n : ℝ) ^ 3 + (n : ℝ) ^ 2) := by
    have hsq : 0 ≤ (n : ℝ) ^ 2 := by positivity
    have hcube : 0 ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  have hsq : 0 ≤ (n : ℝ) ^ 2 := by positivity
  calc ((KG + KR : ℕ) : ℝ) * (n : ℝ) ^ 2
      ≤ (c * (n : ℝ)) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hlt.le hsq
    _ = c * (n : ℝ) ^ 3 := by ring
    _ ≤ c * ((k : ℝ) * ((n : ℝ) ^ 3 + (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hid hc.le

end

end

end Papers.arxiv_2604_23548
