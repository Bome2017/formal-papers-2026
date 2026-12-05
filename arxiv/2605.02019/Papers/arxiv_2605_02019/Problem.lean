module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anja Hellander, Daniel Axehill,
   "Multi-Agent Motion Planning for Simultaneous Arrival using Time-Reversed Search and
   Distributed Optimal Control", arXiv:2605.02019, https://arxiv.org/abs/2605.02019. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Agent Motion Planning Problem Formulation and Conflict-Based Search

Formalizes the continuous-time Multi-Agent Motion Planning (MAMP) problem with simultaneous
arrival and the Conflict-Based Search (CBS) conflict-tree optimality principle.

## Main declarations

- `Workspace2D`, `AgentDynamics`, `MampProblem`: planar workspace `ℝ²`, agent dynamics, control
  set, footprint, running cost, obstacle containment, and boundary states.
- `MampProblem.stateSpace`, `MampProblem.obstacleSpace`, `MampProblem.freeSpace`,
  `MampProblem.freeSpace_eq_sdiff`: configuration, obstacle, and collision-free state spaces.
- `MampProblem.IsAgentTrajFeasible`, `MampProblem.IsPairwiseCollisionFree`,
  `MampProblem.IsSimArrivalFeasible`: single-agent admissibility via
  `Dynamics.IsPiecewiseAdmissibleProcess`, pairwise collision avoidance, and joint feasibility.
- `MampProblem.agentCost`, `MampProblem.totalCost`, `MampProblem.totalCost_eq_mul_of_const_one`,
  `MampProblem.totalCost_nonneg`, `MampProblem.IsSimArrivalOptimal`: integral objectives via
  `Dynamics.bolzaCost` and simultaneous-arrival optimality.
- `CbsPlan`, `CbsNode`, `agentOptimalCost`, `planCost`, `cbs_agent_cost_mono`,
  `cbs_node_cost_mono`, `cbs_root_openInvariant`, `cbs_expand_preserves_openInvariant`,
  `cbs_optimal_of_min_open_conflict_free`, `mamp_conflict_split_sound`: CBS conflict-tree model,
  monotonicity, open-frontier optimality, and MAMP conflict-splitting soundness.

## Source correspondence

Section II (`problem.tex`) and the CBS optimality argument in
Section III.B (`search.tex`):
- `problem.tex` (`\mathcal{X}_i`, `\mathcal{X}_{i,\text{obs}}`, `\mathcal{X}_{i,\text{free}}`,
  `\eqref{eq:opt-mamp}`, `\eqref{eq:costl}`): `MampProblem`, `MampProblem.stateSpace`,
  `MampProblem.obstacleSpace`, `MampProblem.freeSpace`, `MampProblem.IsAgentTrajFeasible`,
  `MampProblem.IsPairwiseCollisionFree`, `MampProblem.IsSimArrivalFeasible`,
  `MampProblem.agentCost`, `MampProblem.totalCost`, `MampProblem.IsSimArrivalOptimal`.
- `problem.tex` and `search.tex`: `CbsPlan`, `CbsNode`,
  `cbs_agent_cost_mono`, `cbs_node_cost_mono`, `cbs_optimal_of_min_open_conflict_free`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02019

open MeasureTheory Set

/-! ### Workspace, agent dynamics, and MAMP problem specification -/

/-- The two-dimensional Euclidean workspace `ℝ²` in which all agents operate. -/
abbrev Workspace2D := EuclideanSpace ℝ (Fin 2)

/-- Continuous-time dynamics, control constraint set, geometric workspace footprint, and running
cost for a single agent with state dimension `n` and control dimension `m`. -/
@[ext]
structure AgentDynamics (n m : ℕ) where
  /-- Continuous-time state vector field `f_i(x_i, u_i)`. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  /-- Admissible control set `𝒰_i ⊆ ℝ^{m_i}`. -/
  controlSet : Set (EuclideanSpace ℝ (Fin m))
  /-- Workspace geometric footprint `R_i(x_i) ⊆ ℝ²` occupied at state `x_i`. -/
  footprint : EuclideanSpace ℝ (Fin n) → Set Workspace2D
  /-- Instantaneous running cost `l_i(x_i, u_i)`. -/
  runningCost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ

/-- Specification of a `K`-agent multi-agent motion planning problem in a planar workspace
`workspace ⊆ ℝ²` with obstacle region `obstacle ⊆ workspace`. -/
@[ext]
structure MampProblem (K : ℕ) where
  /-- Planar workspace `W ⊆ ℝ²`. -/
  workspace : Set Workspace2D
  /-- Obstacle subset `O ⊆ W`. -/
  obstacle : Set Workspace2D
  /-- Obstacles lie inside the workspace (`O ⊆ W`). -/
  obstacle_subset : obstacle ⊆ workspace
  /-- State space dimension `n_i` of agent `i`. -/
  stateDim : Fin K → ℕ
  /-- Control space dimension `m_i` of agent `i`. -/
  controlDim : Fin K → ℕ
  /-- Single-agent dynamics, control constraints, footprint, and running cost for agent `i`. -/
  agent : (i : Fin K) → AgentDynamics (stateDim i) (controlDim i)
  /-- Initial state `x_{s, i}` of agent `i`. -/
  initState : (i : Fin K) → EuclideanSpace ℝ (Fin (stateDim i))
  /-- Goal state `x_{g, i}` of agent `i`. -/
  goalState : (i : Fin K) → EuclideanSpace ℝ (Fin (stateDim i))

namespace MampProblem

variable {K : ℕ}

/-- The configuration space `𝒳_i = {x ∈ ℝ^{n_i} | R_i(x) ⊆ W}`. -/
def stateSpace (P : MampProblem K) (i : Fin K) :
    Set (EuclideanSpace ℝ (Fin (P.stateDim i))) :=
  {x | (P.agent i).footprint x ⊆ P.workspace}

lemma stateSpace_def (P : MampProblem K) (i : Fin K) :
    P.stateSpace i = {x | (P.agent i).footprint x ⊆ P.workspace} := rfl

@[simp, grind =]
lemma mem_stateSpace_iff (P : MampProblem K) (i : Fin K)
    (x : EuclideanSpace ℝ (Fin (P.stateDim i))) :
    x ∈ P.stateSpace i ↔ (P.agent i).footprint x ⊆ P.workspace := Iff.rfl

/-- The obstacle configuration space `𝒳_{i,obs} = {x ∈ 𝒳_i | (R_i(x) ∩ O).Nonempty}`. -/
def obstacleSpace (P : MampProblem K) (i : Fin K) :
    Set (EuclideanSpace ℝ (Fin (P.stateDim i))) :=
  {x ∈ P.stateSpace i | ((P.agent i).footprint x ∩ P.obstacle).Nonempty}

lemma obstacleSpace_def (P : MampProblem K) (i : Fin K) :
    P.obstacleSpace i = {x ∈ P.stateSpace i | ((P.agent i).footprint x ∩ P.obstacle).Nonempty} :=
  rfl

@[simp, grind =]
lemma mem_obstacleSpace_iff (P : MampProblem K) (i : Fin K)
    (x : EuclideanSpace ℝ (Fin (P.stateDim i))) :
    x ∈ P.obstacleSpace i ↔
      x ∈ P.stateSpace i ∧ ((P.agent i).footprint x ∩ P.obstacle).Nonempty := Iff.rfl

/-- The free configuration space `𝒳_{i,free}` of states whose footprint lies in `W` and is
disjoint from `O`. -/
def freeSpace (P : MampProblem K) (i : Fin K) :
    Set (EuclideanSpace ℝ (Fin (P.stateDim i))) :=
  {x | (P.agent i).footprint x ⊆ P.workspace ∧ Disjoint ((P.agent i).footprint x) P.obstacle}

lemma freeSpace_def (P : MampProblem K) (i : Fin K) :
    P.freeSpace i =
      {x | (P.agent i).footprint x ⊆ P.workspace ∧ Disjoint ((P.agent i).footprint x) P.obstacle} :=
  rfl

@[simp, grind =]
lemma mem_freeSpace_iff (P : MampProblem K) (i : Fin K)
    (x : EuclideanSpace ℝ (Fin (P.stateDim i))) :
    x ∈ P.freeSpace i ↔
      (P.agent i).footprint x ⊆ P.workspace ∧ Disjoint ((P.agent i).footprint x) P.obstacle :=
  Iff.rfl

/-- Identity `𝒳_{i,free} = 𝒳_i \ 𝒳_{i,obs}`. -/
theorem freeSpace_eq_sdiff (P : MampProblem K) (i : Fin K) :
    P.freeSpace i = P.stateSpace i \ P.obstacleSpace i := by
  ext x
  simp only [Set.mem_sdiff, mem_freeSpace_iff, mem_stateSpace_iff, mem_obstacleSpace_iff,
    Set.disjoint_iff_inter_eq_empty, Set.nonempty_iff_ne_empty]
  tauto

/-- Equivalence between `P.freeSpace i` and footprint containment in `W \ O`. -/
theorem freeSpace_eq_footprint_subset_sdiff (P : MampProblem K) (i : Fin K) :
    P.freeSpace i = {x | (P.agent i).footprint x ⊆ P.workspace \ P.obstacle} := by
  ext x; simp only [mem_freeSpace_iff, Set.mem_ofPred_eq, Set.subset_sdiff]

/-! ### Feasible trajectories, collision avoidance, and simultaneous-arrival optimality -/

/-- Single-agent trajectory feasibility on `[t₀, t_f]`: `t₀ ≤ t_f`, `(x, u)` is a piecewise
admissible process starting at `P.initState i`, `x t_f = P.goalState i`, and `x t ∈ P.freeSpace i`
for all `t ∈ [t₀, t_f]`. -/
def IsAgentTrajFeasible (P : MampProblem K) (i : Fin K) (t₀ t_f : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : Prop :=
  t₀ ≤ t_f ∧
    Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ (P.agent i).f)
      (fun _ ↦ (P.agent i).runningCost) (P.agent i).controlSet t₀ t_f (P.initState i) x u ∧
    x t_f = P.goalState i ∧ ∀ t ∈ Icc t₀ t_f, x t ∈ P.freeSpace i

lemma isAgentTrajFeasible_def (P : MampProblem K) (i : Fin K) (t₀ t_f : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.IsAgentTrajFeasible i t₀ t_f x u =
      (t₀ ≤ t_f ∧
        Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ (P.agent i).f)
          (fun _ ↦ (P.agent i).runningCost) (P.agent i).controlSet t₀ t_f (P.initState i) x u ∧
        x t_f = P.goalState i ∧ ∀ t ∈ Icc t₀ t_f, x t ∈ P.freeSpace i) := rfl

@[simp, grind =]
lemma isAgentTrajFeasible_iff (P : MampProblem K) (i : Fin K) (t₀ t_f : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.IsAgentTrajFeasible i t₀ t_f x u ↔
      t₀ ≤ t_f ∧
        Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ (P.agent i).f)
          (fun _ ↦ (P.agent i).runningCost) (P.agent i).controlSet t₀ t_f (P.initState i) x u ∧
        x t_f = P.goalState i ∧ ∀ t ∈ Icc t₀ t_f, x t ∈ P.freeSpace i := Iff.rfl

/-- Pairwise collision avoidance over `[t₀, t_f]`: distinct agents have disjoint footprints. -/
def IsPairwiseCollisionFree (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) : Prop :=
  ∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc t₀ t_f,
    Disjoint ((P.agent i).footprint (x i t)) ((P.agent j).footprint (x j t))

lemma isPairwiseCollisionFree_def (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) :
    P.IsPairwiseCollisionFree t₀ t_f x =
      (∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc t₀ t_f,
        Disjoint ((P.agent i).footprint (x i t)) ((P.agent j).footprint (x j t))) := rfl

@[simp, grind =]
lemma isPairwiseCollisionFree_iff (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) :
    P.IsPairwiseCollisionFree t₀ t_f x ↔
      ∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc t₀ t_f,
        Disjoint ((P.agent i).footprint (x i t)) ((P.agent j).footprint (x j t)) := Iff.rfl

/-- Joint feasibility for the simultaneous-arrival MAMP problem on `[t₀, t_f]`. -/
def IsSimArrivalFeasible (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : Prop :=
  t₀ ≤ t_f ∧ (∀ i : Fin K, P.IsAgentTrajFeasible i t₀ t_f (x i) (u i)) ∧
    P.IsPairwiseCollisionFree t₀ t_f x

lemma isSimArrivalFeasible_def (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.IsSimArrivalFeasible t₀ t_f x u =
      (t₀ ≤ t_f ∧ (∀ i : Fin K, P.IsAgentTrajFeasible i t₀ t_f (x i) (u i)) ∧
        P.IsPairwiseCollisionFree t₀ t_f x) := rfl

@[simp, grind =]
lemma isSimArrivalFeasible_iff (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.IsSimArrivalFeasible t₀ t_f x u ↔
      t₀ ≤ t_f ∧ (∀ i : Fin K, P.IsAgentTrajFeasible i t₀ t_f (x i) (u i)) ∧
        P.IsPairwiseCollisionFree t₀ t_f x := Iff.rfl

/-- Individual agent objective `J_i(x, u, t_f) = ∫ t in t₀..t_f, l_i(x(t), u(t))` via
`Dynamics.bolzaCost` with zero terminal cost `Φ = 0`. -/
noncomputable def agentCost (P : MampProblem K) (i : Fin K) (t₀ t_f : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : ℝ :=
  Dynamics.bolzaCost (fun _ ↦ (P.agent i).runningCost) (fun _ ↦ 0) t₀ t_f x u

lemma agentCost_def (P : MampProblem K) (i : Fin K) (t₀ t_f : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.agentCost i t₀ t_f x u =
      Dynamics.bolzaCost (fun _ ↦ (P.agent i).runningCost) (fun _ ↦ 0) t₀ t_f x u := rfl

@[simp, grind =]
lemma agentCost_apply (P : MampProblem K) (i : Fin K) (t₀ t_f : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.agentCost i t₀ t_f x u = ∫ t in t₀..t_f, (P.agent i).runningCost (x t) (u t) := by
  rw [agentCost_def, Dynamics.bolzaCost_apply, add_zero]

/-- Total multi-agent objective `J = ∑ i, J_i(x_i, u_i, t_f)`. -/
noncomputable def totalCost (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : ℝ :=
  ∑ i : Fin K, P.agentCost i t₀ t_f (x i) (u i)

lemma totalCost_def (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.totalCost t₀ t_f x u = ∑ i : Fin K, P.agentCost i t₀ t_f (x i) (u i) := rfl

@[simp, grind =]
lemma totalCost_apply (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.totalCost t₀ t_f x u =
      ∑ i : Fin K, ∫ t in t₀..t_f, (P.agent i).runningCost (x i t) (u i t) := by
  simp [totalCost]

/-- For unit running cost `l ≡ 1`, `P.totalCost t₀ t_f x u = K * (t_f - t₀)`. -/
theorem totalCost_eq_mul_of_const_one (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (h_one : ∀ i q v, (P.agent i).runningCost q v = 1) :
    P.totalCost t₀ t_f x u = (K : ℝ) * (t_f - t₀) := by
  simp [totalCost_apply, h_one, intervalIntegral.integral_const]; ring

/-- Nonnegativity of `MampProblem.totalCost` when `t₀ ≤ t_f` and `runningCost ≥ 0`. -/
theorem totalCost_nonneg (P : MampProblem K) {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    (h_nonneg : ∀ i q v, 0 ≤ (P.agent i).runningCost q v)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    0 ≤ P.totalCost t₀ t_f x u := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [agentCost_apply]
  exact intervalIntegral.integral_nonneg ht fun t _ ↦ h_nonneg i (x i t) (u i t)

/-- Global optimality for the simultaneous-arrival MAMP problem starting at `t₀`. -/
def IsSimArrivalOptimal (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : Prop :=
  P.IsSimArrivalFeasible t₀ t_f x u ∧
    ∀ (t_f' : ℝ)
      (x' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
      (u' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
      P.IsSimArrivalFeasible t₀ t_f' x' u' →
        P.totalCost t₀ t_f x u ≤ P.totalCost t₀ t_f' x' u'

lemma isSimArrivalOptimal_def (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.IsSimArrivalOptimal t₀ t_f x u =
      (P.IsSimArrivalFeasible t₀ t_f x u ∧
        ∀ (t_f' : ℝ)
          (x' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
          (u' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
          P.IsSimArrivalFeasible t₀ t_f' x' u' →
            P.totalCost t₀ t_f x u ≤ P.totalCost t₀ t_f' x' u') := rfl

@[simp, grind =]
lemma isSimArrivalOptimal_iff (P : MampProblem K) (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.IsSimArrivalOptimal t₀ t_f x u ↔
      P.IsSimArrivalFeasible t₀ t_f x u ∧
        ∀ (t_f' : ℝ)
          (x' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
          (u' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
          P.IsSimArrivalFeasible t₀ t_f' x' u' →
            P.totalCost t₀ t_f x u ≤ P.totalCost t₀ t_f' x' u' := Iff.rfl

end MampProblem

/-! ### Conflict-Based Search (CBS) conflict-tree monotonicity and optimality -/

section ConflictBasedSearch

/-- A joint plan in Conflict-Based Search assigns a single-agent trajectory to each agent `i`. -/
abbrev CbsPlan (K : ℕ) (Traj : Fin K → Type*) := (i : Fin K) → Traj i

/-- A conflict-tree node in CBS stores per-agent constraint sets and a joint plan. -/
@[ext]
structure CbsNode (K : ℕ) (C : Type*) (Traj : Fin K → Type*) where
  /-- Per-agent constraint sets `C_i` accumulated along the conflict tree branch. -/
  constraints : Fin K → Set C
  /-- Joint candidate plan `(τ_0, ..., τ_{K-1})` satisfying `constraints`. -/
  plan : CbsPlan K Traj

variable {K : ℕ} {C : Type*} {Traj : Fin K → Type*}

/-- Total cost of a CBS joint plan `plan`. -/
def planCost (agentCost : (i : Fin K) → Traj i → ℝ) (plan : CbsPlan K Traj) : ℝ :=
  ∑ i : Fin K, agentCost i (plan i)

lemma planCost_def (agentCost : (i : Fin K) → Traj i → ℝ) (plan : CbsPlan K Traj) :
    planCost agentCost plan = ∑ i : Fin K, agentCost i (plan i) := rfl

@[simp, grind =]
lemma planCost_apply (agentCost : (i : Fin K) → Traj i → ℝ) (plan : CbsPlan K Traj) :
    planCost agentCost plan = ∑ i : Fin K, agentCost i (plan i) := rfl

/-- Infimal single-agent cost for agent `i` under constraint set `cs`. -/
noncomputable def agentOptimalCost (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ) (i : Fin K) (cs : Set C) : ℝ :=
  sInf (agentCost i '' agentFeasible i cs)

lemma agentOptimalCost_def (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ) (i : Fin K) (cs : Set C) :
    agentOptimalCost agentFeasible agentCost i cs = sInf (agentCost i '' agentFeasible i cs) := rfl

@[simp, grind =]
lemma agentOptimalCost_apply (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ) (i : Fin K) (cs : Set C) :
    agentOptimalCost agentFeasible agentCost i cs = sInf (agentCost i '' agentFeasible i cs) := rfl

/-- A CBS node `n` is low-level optimal if each `n.plan i` minimizes `agentCost i` over
`agentFeasible i (n.constraints i)`. -/
def CbsNode.IsLowLevelOptimal (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ) (n : CbsNode K C Traj) : Prop :=
  ∀ i : Fin K, n.plan i ∈ agentFeasible i (n.constraints i) ∧
    ∀ τ ∈ agentFeasible i (n.constraints i), agentCost i (n.plan i) ≤ agentCost i τ

lemma CbsNode.isLowLevelOptimal_def (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ) (n : CbsNode K C Traj) :
    n.IsLowLevelOptimal agentFeasible agentCost =
      (∀ i : Fin K, n.plan i ∈ agentFeasible i (n.constraints i) ∧
        ∀ τ ∈ agentFeasible i (n.constraints i), agentCost i (n.plan i) ≤ agentCost i τ) := rfl

@[simp, grind =]
lemma CbsNode.isLowLevelOptimal_iff (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ) (n : CbsNode K C Traj) :
    n.IsLowLevelOptimal agentFeasible agentCost ↔
      ∀ i : Fin K, n.plan i ∈ agentFeasible i (n.constraints i) ∧
        ∀ τ ∈ agentFeasible i (n.constraints i), agentCost i (n.plan i) ≤ agentCost i τ := Iff.rfl

private lemma cbs_agentCost_eq_sInf {agentFeasible : (i : Fin K) → Set C → Set (Traj i)}
    {agentCost : (i : Fin K) → Traj i → ℝ} {n : CbsNode K C Traj}
    (hn : n.IsLowLevelOptimal agentFeasible agentCost) (i : Fin K) :
    agentCost i (n.plan i) = agentOptimalCost agentFeasible agentCost i (n.constraints i) := by
  obtain ⟨hmem, hmin⟩ := hn i
  exact le_antisymm
    (le_csInf ⟨agentCost i (n.plan i), Set.mem_image_of_mem _ hmem⟩
      fun _ ⟨τ, hτ, h⟩ ↦ h ▸ hmin τ hτ)
    (csInf_le ⟨agentCost i (n.plan i), fun _ ⟨τ, hτ, h⟩ ↦ h ▸ hmin τ hτ⟩
      (Set.mem_image_of_mem _ hmem))

/-- Global optimality of a joint plan `p_star` among all unconstrained, conflict-free plans. -/
def IsGlobalCbsOptimal (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ)
    (conflictFree : CbsPlan K Traj → Prop) (p_star : CbsPlan K Traj) : Prop :=
  (∀ i : Fin K, p_star i ∈ agentFeasible i ∅) ∧ conflictFree p_star ∧
    ∀ p : CbsPlan K Traj, (∀ i : Fin K, p i ∈ agentFeasible i ∅) → conflictFree p →
      planCost agentCost p_star ≤ planCost agentCost p

lemma isGlobalCbsOptimal_def (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ)
    (conflictFree : CbsPlan K Traj → Prop) (p_star : CbsPlan K Traj) :
    IsGlobalCbsOptimal agentFeasible agentCost conflictFree p_star =
      ((∀ i : Fin K, p_star i ∈ agentFeasible i ∅) ∧ conflictFree p_star ∧
        ∀ p : CbsPlan K Traj, (∀ i : Fin K, p i ∈ agentFeasible i ∅) → conflictFree p →
          planCost agentCost p_star ≤ planCost agentCost p) := rfl

@[simp, grind =]
lemma isGlobalCbsOptimal_iff (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ)
    (conflictFree : CbsPlan K Traj → Prop) (p_star : CbsPlan K Traj) :
    IsGlobalCbsOptimal agentFeasible agentCost conflictFree p_star ↔
      (∀ i : Fin K, p_star i ∈ agentFeasible i ∅) ∧ conflictFree p_star ∧
        ∀ p : CbsPlan K Traj, (∀ i : Fin K, p i ∈ agentFeasible i ∅) → conflictFree p →
          planCost agentCost p_star ≤ planCost agentCost p := Iff.rfl

/-- Adding a constraint `c` to an agent's constraint set cannot decrease the infimal single-agent
cost when bounded below under `cs` and nonempty under `insert c cs`. -/
theorem cbs_agent_cost_mono (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ) (h_anti : ∀ i, Antitone (agentFeasible i))
    (i : Fin K) (cs : Set C) (c : C)
    (h_bdd : BddBelow (agentCost i '' agentFeasible i cs))
    (h_ne : (agentFeasible i (insert c cs)).Nonempty) :
    sInf (agentCost i '' agentFeasible i cs) ≤
      sInf (agentCost i '' agentFeasible i (insert c cs)) :=
  csInf_le_csInf h_bdd (h_ne.image (agentCost i))
    (Set.image_mono (h_anti i (Set.subset_insert c cs)))

/-- Total plan cost monotonicity across a CBS parent-child expansion: adding a constraint `c` to
agent `k` of a low-level optimal node `n` gives a low-level optimal child `n'` with
`planCost agentCost n.plan ≤ planCost agentCost n'.plan`. -/
theorem cbs_node_cost_mono (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ) (h_anti : ∀ i, Antitone (agentFeasible i))
    {n n' : CbsNode K C Traj} {k : Fin K} {c : C}
    (h_k : n'.constraints k = insert c (n.constraints k))
    (h_other : ∀ i, i ≠ k → n'.constraints i = n.constraints i)
    (hn : n.IsLowLevelOptimal agentFeasible agentCost)
    (hn' : n'.IsLowLevelOptimal agentFeasible agentCost) :
    planCost agentCost n.plan ≤ planCost agentCost n'.plan := by
  classical
  have hsum : ∀ node : CbsNode K C Traj, node.IsLowLevelOptimal agentFeasible agentCost →
      planCost agentCost node.plan =
        ∑ i : Fin K, agentOptimalCost agentFeasible agentCost i (node.constraints i) :=
    fun node hnode ↦ Finset.sum_congr rfl fun i _ ↦ cbs_agentCost_eq_sInf hnode i
  rw [hsum n hn, hsum n' hn']
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hik : i = k
  · subst hik
    have h_bdd : BddBelow (agentCost i '' agentFeasible i (n.constraints i)) :=
      ⟨agentCost i (n.plan i), fun _ ⟨τ, hτ, h⟩ ↦ h ▸ (hn i).2 τ hτ⟩
    rw [agentOptimalCost_apply, agentOptimalCost_apply, h_k]
    exact cbs_agent_cost_mono agentFeasible agentCost h_anti i (n.constraints i) c
      h_bdd (h_k ▸ ⟨n'.plan i, (hn' i).1⟩)
  · rw [agentOptimalCost_apply, agentOptimalCost_apply, h_other i hik]

/-- CBS open-frontier completeness invariant: every unconstrained conflict-free joint plan
satisfies the constraints of at least one node in `openNodes`. -/
def CbsOpenInvariant (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (conflictFree : CbsPlan K Traj → Prop) (openNodes : Set (CbsNode K C Traj)) : Prop :=
  ∀ p : CbsPlan K Traj, (∀ i : Fin K, p i ∈ agentFeasible i ∅) → conflictFree p →
    ∃ n ∈ openNodes, ∀ i : Fin K, p i ∈ agentFeasible i (n.constraints i)

lemma cbsOpenInvariant_def (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (conflictFree : CbsPlan K Traj → Prop) (openNodes : Set (CbsNode K C Traj)) :
    CbsOpenInvariant agentFeasible conflictFree openNodes =
      (∀ p : CbsPlan K Traj, (∀ i : Fin K, p i ∈ agentFeasible i ∅) → conflictFree p →
        ∃ n ∈ openNodes, ∀ i : Fin K, p i ∈ agentFeasible i (n.constraints i)) := rfl

@[simp, grind =]
lemma cbsOpenInvariant_iff (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (conflictFree : CbsPlan K Traj → Prop) (openNodes : Set (CbsNode K C Traj)) :
    CbsOpenInvariant agentFeasible conflictFree openNodes ↔
      ∀ p : CbsPlan K Traj, (∀ i : Fin K, p i ∈ agentFeasible i ∅) → conflictFree p →
        ∃ n ∈ openNodes, ∀ i : Fin K, p i ∈ agentFeasible i (n.constraints i) := Iff.rfl

/-- The initial open list `{root}` with empty constraints satisfies `CbsOpenInvariant`. -/
theorem cbs_root_openInvariant (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (conflictFree : CbsPlan K Traj → Prop)
    {root : CbsNode K C Traj} (h_root : ∀ i : Fin K, root.constraints i = ∅) :
    CbsOpenInvariant agentFeasible conflictFree {root} := fun _ hp _ ↦
  ⟨root, Set.mem_singleton root, fun i ↦ (h_root i).symm ▸ hp i⟩

/-- Binary conflict-split node expansion preserves `CbsOpenInvariant`. -/
theorem cbs_expand_preserves_openInvariant (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (conflictFree : CbsPlan K Traj → Prop)
    {openNodes : Set (CbsNode K C Traj)} {n n₁ n₂ : CbsNode K C Traj}
    {i₁ i₂ : Fin K} {c₁ c₂ : C}
    (h_inv : CbsOpenInvariant agentFeasible conflictFree openNodes)
    (h_n₁_k : n₁.constraints i₁ = insert c₁ (n.constraints i₁))
    (h_n₁_other : ∀ i, i ≠ i₁ → n₁.constraints i = n.constraints i)
    (h_n₂_k : n₂.constraints i₂ = insert c₂ (n.constraints i₂))
    (h_n₂_other : ∀ i, i ≠ i₂ → n₂.constraints i = n.constraints i)
    (h_split : ∀ p : CbsPlan K Traj, (∀ i, p i ∈ agentFeasible i (n.constraints i)) →
      conflictFree p → p i₁ ∈ agentFeasible i₁ (insert c₁ (n.constraints i₁)) ∨
        p i₂ ∈ agentFeasible i₂ (insert c₂ (n.constraints i₂))) :
    CbsOpenInvariant agentFeasible conflictFree ((openNodes \ {n}) ∪ {n₁, n₂}) := by
  classical
  intro p hp_empty hp_cf
  obtain ⟨m, hm_open, hm_feas⟩ := h_inv p hp_empty hp_cf
  by_cases hmn : m = n
  · subst hmn
    rcases h_split p hm_feas hp_cf with h₁ | h₂
    · exact ⟨n₁, Or.inr (Or.inl rfl), fun i ↦ if hi : i = i₁ then by subst hi; rwa [h_n₁_k]
        else by rw [h_n₁_other i hi]; exact hm_feas i⟩
    · exact ⟨n₂, Or.inr (Or.inr rfl), fun i ↦ if hi : i = i₂ then by subst hi; rwa [h_n₂_k]
        else by rw [h_n₂_other i hi]; exact hm_feas i⟩
  · exact ⟨m, Or.inl ⟨hm_open, hmn⟩, hm_feas⟩

/-- **Global optimality of CBS.** Under `CbsOpenInvariant` and low-level optimality of open nodes,
a conflict-free node `n_star ∈ openNodes` minimizing `planCost` over `openNodes` yields a globally
optimal feasible conflict-free joint plan. -/
theorem cbs_optimal_of_min_open_conflict_free
    (agentFeasible : (i : Fin K) → Set C → Set (Traj i))
    (agentCost : (i : Fin K) → Traj i → ℝ)
    (conflictFree : CbsPlan K Traj → Prop) (h_anti : ∀ i, Antitone (agentFeasible i))
    {openNodes : Set (CbsNode K C Traj)} {n_star : CbsNode K C Traj}
    (h_mem : n_star ∈ openNodes) (h_cf : conflictFree n_star.plan)
    (h_low : ∀ n ∈ openNodes, n.IsLowLevelOptimal agentFeasible agentCost)
    (h_inv : CbsOpenInvariant agentFeasible conflictFree openNodes)
    (h_min : ∀ n ∈ openNodes, planCost agentCost n_star.plan ≤ planCost agentCost n.plan) :
    IsGlobalCbsOptimal agentFeasible agentCost conflictFree n_star.plan := by
  refine ⟨fun i ↦ h_anti i (Set.empty_subset _) (h_low n_star h_mem i).1, h_cf,
    fun p hp_empty hp_cf ↦ ?_⟩
  obtain ⟨n, hn_open, hn_feas⟩ := h_inv p hp_empty hp_cf
  exact (h_min n hn_open).trans
    (Finset.sum_le_sum fun i _ ↦ (h_low n hn_open i).2 (p i) (hn_feas i))

/-- Single-agent feasible trajectories on `[t₀, t_f]` augmented by state-time workspace exclusion
constraints `(t, S) ∈ cs`. -/
def mampStateTimeFeasible (P : MampProblem K) (t₀ t_f : ℝ) (i : Fin K)
    (cs : Set (ℝ × Set Workspace2D)) :
    Set ((ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) ×
      (ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))) :=
  {τ | P.IsAgentTrajFeasible i t₀ t_f τ.1 τ.2 ∧
    ∀ c ∈ cs, c.1 ∈ Icc t₀ t_f → Disjoint ((P.agent i).footprint (τ.1 c.1)) c.2}

lemma mampStateTimeFeasible_def (P : MampProblem K) (t₀ t_f : ℝ) (i : Fin K)
    (cs : Set (ℝ × Set Workspace2D)) :
    mampStateTimeFeasible P t₀ t_f i cs =
      {τ | P.IsAgentTrajFeasible i t₀ t_f τ.1 τ.2 ∧
        ∀ c ∈ cs, c.1 ∈ Icc t₀ t_f → Disjoint ((P.agent i).footprint (τ.1 c.1)) c.2} := rfl

@[simp, grind =]
lemma mem_mampStateTimeFeasible_iff (P : MampProblem K) (t₀ t_f : ℝ) (i : Fin K)
    (cs : Set (ℝ × Set Workspace2D))
    (τ : (ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) ×
      (ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))) :
    τ ∈ mampStateTimeFeasible P t₀ t_f i cs ↔
      P.IsAgentTrajFeasible i t₀ t_f τ.1 τ.2 ∧
        ∀ c ∈ cs, c.1 ∈ Icc t₀ t_f → Disjoint ((P.agent i).footprint (τ.1 c.1)) c.2 := Iff.rfl

lemma mampStateTimeFeasible_antitone (P : MampProblem K) (t₀ t_f : ℝ) (i : Fin K) :
    Antitone (mampStateTimeFeasible P t₀ t_f i) :=
  fun _ _ hsub _ hτ ↦ ⟨hτ.1, fun c hc ht ↦ hτ.2 c (hsub hc) ht⟩

/-- Soundness of pointwise conflict splitting in continuous-time MAMP. -/
theorem mamp_conflict_split_sound (P : MampProblem K) (t₀ t_f : ℝ)
    (constraints : Fin K → Set (ℝ × Set Workspace2D))
    {i₁ i₂ : Fin K} (hne : i₁ ≠ i₂) {t : ℝ} (ht : t ∈ Icc t₀ t_f) (q : Workspace2D)
    (p : CbsPlan K fun i ↦ (ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) ×
      (ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))))
    (hp_feas : ∀ i, p i ∈ mampStateTimeFeasible P t₀ t_f i (constraints i))
    (hp_cf : P.IsPairwiseCollisionFree t₀ t_f fun i ↦ (p i).1) :
    p i₁ ∈ mampStateTimeFeasible P t₀ t_f i₁ (insert (t, {q}) (constraints i₁)) ∨
      p i₂ ∈ mampStateTimeFeasible P t₀ t_f i₂ (insert (t, {q}) (constraints i₂)) := by
  have hdisj := hp_cf i₁ i₂ hne t ht
  by_cases hq₁ : q ∈ (P.agent i₁).footprint ((p i₁).1 t)
  · refine Or.inr ⟨(hp_feas i₂).1, fun c hc hct ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hc with rfl | hc_old
    · exact Set.disjoint_singleton_right.mpr fun hq₂ ↦ Set.disjoint_left.mp hdisj hq₁ hq₂
    · exact (hp_feas i₂).2 c hc_old hct
  · refine Or.inl ⟨(hp_feas i₁).1, fun c hc hct ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hc with rfl | hc_old
    · exact Set.disjoint_singleton_right.mpr hq₁
    · exact (hp_feas i₁).2 c hc_old hct

end ConflictBasedSearch

/-! ### Non-degenerate two-agent planar instantiation -/

section NonDegenerateExample

/-- Planar velocity-controlled integrator agent with half-width-`1/2` box footprint and unit cost.
-/
noncomputable def planarBoxAgent : AgentDynamics 2 2 where
  f _ u := u
  controlSet := Set.univ
  footprint x := {q : Workspace2D | |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2}
  runningCost _ _ := 1

lemma planarBoxAgent_def :
    planarBoxAgent =
      { f := fun _ u ↦ u
        controlSet := Set.univ
        footprint := fun x ↦ {q : Workspace2D | |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2}
        runningCost := fun _ _ ↦ 1 } := rfl

lemma planarBoxAgent_f (x u : EuclideanSpace ℝ (Fin 2)) :
    planarBoxAgent.f x u = u := rfl

lemma planarBoxAgent_controlSet :
    planarBoxAgent.controlSet = Set.univ := rfl

lemma planarBoxAgent_footprint (x : EuclideanSpace ℝ (Fin 2)) :
    planarBoxAgent.footprint x =
      {q : Workspace2D | |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2} := rfl

lemma planarBoxAgent_runningCost (x u : EuclideanSpace ℝ (Fin 2)) :
    planarBoxAgent.runningCost x u = 1 := rfl

/-- Two-agent planar MAMP problem in `[-10, 10]²` with obstacle `[-1, 1]²` and agents crossing
opposite corridors `y = ±3`. -/
noncomputable def twoAgentCorridorProblem : MampProblem 2 where
  workspace := {q : Workspace2D | |q 0| ≤ 10 ∧ |q 1| ≤ 10}
  obstacle := {q : Workspace2D | |q 0| ≤ 1 ∧ |q 1| ≤ 1}
  obstacle_subset := fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩
  stateDim _ := 2
  controlDim _ := 2
  agent _ := planarBoxAgent
  initState i := if i = 0 then !₂[-2, 3] else !₂[2, -3]
  goalState i := if i = 0 then !₂[2, 3] else !₂[-2, -3]

lemma twoAgentCorridorProblem_workspace :
    twoAgentCorridorProblem.workspace = {q : Workspace2D | |q 0| ≤ 10 ∧ |q 1| ≤ 10} := rfl

lemma twoAgentCorridorProblem_obstacle :
    twoAgentCorridorProblem.obstacle = {q : Workspace2D | |q 0| ≤ 1 ∧ |q 1| ≤ 1} := rfl

lemma twoAgentCorridorProblem_stateDim (i : Fin 2) :
    twoAgentCorridorProblem.stateDim i = 2 := rfl

lemma twoAgentCorridorProblem_controlDim (i : Fin 2) :
    twoAgentCorridorProblem.controlDim i = 2 := rfl

lemma twoAgentCorridorProblem_agent (i : Fin 2) :
    twoAgentCorridorProblem.agent i = planarBoxAgent := rfl

lemma twoAgentCorridorProblem_initState (i : Fin 2) :
    twoAgentCorridorProblem.initState i = if i = 0 then !₂[-2, 3] else !₂[2, -3] := rfl

lemma twoAgentCorridorProblem_goalState (i : Fin 2) :
    twoAgentCorridorProblem.goalState i = if i = 0 then !₂[2, 3] else !₂[-2, -3] := rfl

/-- Constant-velocity state trajectory for agent `i` in `twoAgentCorridorProblem`. -/
noncomputable def twoAgentCorridorTraj (i : Fin 2) (t : ℝ) : Workspace2D :=
  if i = 0 then !₂[-2, 3] + t • !₂[4, 0] else !₂[2, -3] + t • !₂[-4, 0]

lemma twoAgentCorridorTraj_def (i : Fin 2) (t : ℝ) :
    twoAgentCorridorTraj i t =
      if i = 0 then !₂[-2, 3] + t • !₂[4, 0] else !₂[2, -3] + t • !₂[-4, 0] := rfl

lemma twoAgentCorridorTraj_apply (i : Fin 2) (t : ℝ) :
    twoAgentCorridorTraj i t =
      if i = 0 then !₂[-2, 3] + t • !₂[4, 0] else !₂[2, -3] + t • !₂[-4, 0] := rfl

/-- Constant control input for agent `i` in `twoAgentCorridorProblem`. -/
noncomputable def twoAgentCorridorCtrl (i : Fin 2) (_ : ℝ) : Workspace2D :=
  if i = 0 then !₂[4, 0] else !₂[-4, 0]

lemma twoAgentCorridorCtrl_def (i : Fin 2) (t : ℝ) :
    twoAgentCorridorCtrl i t = if i = 0 then !₂[4, 0] else !₂[-4, 0] := rfl

lemma twoAgentCorridorCtrl_apply (i : Fin 2) (t : ℝ) :
    twoAgentCorridorCtrl i t = if i = 0 then !₂[4, 0] else !₂[-4, 0] := rfl

private lemma twoAgentCorridorTraj_hasDerivAt (i : Fin 2) (t : ℝ) :
    HasDerivAt (twoAgentCorridorTraj i) (twoAgentCorridorCtrl i t) t := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [show twoAgentCorridorTraj 0 = fun s ↦ !₂[-2, 3] + s • !₂[4, 0] from
        funext fun _ ↦ ite_eq_left rfl,
      show twoAgentCorridorCtrl 0 t = !₂[4, 0] from ite_eq_left rfl]
    simpa using (HasDerivAt.smul_const (hasDerivAt_id t) (!₂[4, 0] : Workspace2D)).const_add
      (!₂[-2, 3] : Workspace2D)
  · rw [show twoAgentCorridorTraj 1 = fun s ↦ !₂[2, -3] + s • !₂[-4, 0] from
        funext fun _ ↦ ite_eq_right one_ne_zero,
      show twoAgentCorridorCtrl 1 t = !₂[-4, 0] from ite_eq_right one_ne_zero]
    simpa using (HasDerivAt.smul_const (hasDerivAt_id t) (!₂[-4, 0] : Workspace2D)).const_add
      (!₂[2, -3] : Workspace2D)

/-- Joint simultaneous-arrival feasibility and exact objective value `2` on
`twoAgentCorridorProblem` over `[0, 1]`. -/
theorem twoAgentCorridorProblem_feasible_and_cost :
    twoAgentCorridorProblem.IsSimArrivalFeasible 0 1 twoAgentCorridorTraj twoAgentCorridorCtrl ∧
      twoAgentCorridorProblem.totalCost 0 1 twoAgentCorridorTraj twoAgentCorridorCtrl = 2 := by
  refine ⟨⟨by norm_num, fun i ↦ ?_, fun i j hij t _ ↦ ?_⟩, ?_⟩
  · refine ⟨by norm_num, ⟨?_, ?_, fun t _ ↦ Set.mem_univ _, ?_, ?_, ∅, fun t _ ↦ ?_⟩, ?_, ?_⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · simp [twoAgentCorridorTraj, twoAgentCorridorProblem]
      · simp [twoAgentCorridorTraj, twoAgentCorridorProblem]
    · exact Continuous.continuousOn
        (continuous_iff_continuousAt.mpr fun t ↦ (twoAgentCorridorTraj_hasDerivAt i t).continuousAt)
    · change IntervalIntegrable (twoAgentCorridorCtrl i) volume 0 1
      exact continuous_const.intervalIntegrable 0 1
    · change IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume 0 1
      exact continuous_const.intervalIntegrable 0 1
    · exact twoAgentCorridorTraj_hasDerivAt i t
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · ext k; fin_cases k <;> simp [twoAgentCorridorTraj, twoAgentCorridorProblem]; norm_num
      · ext k; fin_cases k <;> simp [twoAgentCorridorTraj, twoAgentCorridorProblem]; norm_num
    · refine fun t ht ↦ (MampProblem.mem_freeSpace_iff twoAgentCorridorProblem i _).mpr ?_
      refine ⟨fun q hq ↦ ?_, Set.disjoint_left.mpr fun q hq hq_obs ↦ ?_⟩
      · change |q 0 - (twoAgentCorridorTraj i t) 0| ≤ 1 / 2 ∧
          |q 1 - (twoAgentCorridorTraj i t) 1| ≤ 1 / 2 at hq
        change |q 0| ≤ 10 ∧ |q 1| ≤ 10
        rcases abs_le.mp hq.1 with ⟨_, _⟩
        rcases abs_le.mp hq.2 with ⟨_, _⟩
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · have hx : (twoAgentCorridorTraj 0 t) 0 = -2 + 4 * t := by
            simp [twoAgentCorridorTraj]; ring
          have hy : (twoAgentCorridorTraj 0 t) 1 = 3 := by simp [twoAgentCorridorTraj]
          exact ⟨abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
            abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · have hx : (twoAgentCorridorTraj 1 t) 0 = 2 - 4 * t := by
            simp [twoAgentCorridorTraj]; ring
          have hy : (twoAgentCorridorTraj 1 t) 1 = -3 := by simp [twoAgentCorridorTraj]
          exact ⟨abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
            abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · change |q 0 - (twoAgentCorridorTraj i t) 0| ≤ 1 / 2 ∧
          |q 1 - (twoAgentCorridorTraj i t) 1| ≤ 1 / 2 at hq
        change |q 0| ≤ 1 ∧ |q 1| ≤ 1 at hq_obs
        rcases abs_le.mp hq.2 with ⟨_, _⟩
        rcases abs_le.mp hq_obs.2 with ⟨_, _⟩
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · have hy : (twoAgentCorridorTraj 0 t) 1 = 3 := by simp [twoAgentCorridorTraj]
          linarith
        · have hy : (twoAgentCorridorTraj 1 t) 1 = -3 := by simp [twoAgentCorridorTraj]
          linarith
  · refine Set.disjoint_left.mpr fun q hqi hqj ↦ ?_
    change |q 0 - (twoAgentCorridorTraj i t) 0| ≤ 1 / 2 ∧
      |q 1 - (twoAgentCorridorTraj i t) 1| ≤ 1 / 2 at hqi
    change |q 0 - (twoAgentCorridorTraj j t) 0| ≤ 1 / 2 ∧
      |q 1 - (twoAgentCorridorTraj j t) 1| ≤ 1 / 2 at hqj
    rcases abs_le.mp hqi.2 with ⟨hi₁, hi₂⟩
    rcases abs_le.mp hqj.2 with ⟨hj₁, hj₂⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · exact absurd rfl hij
      · have hy0 : (twoAgentCorridorTraj 0 t) 1 = 3 := by simp [twoAgentCorridorTraj]
        have hy1 : (twoAgentCorridorTraj 1 t) 1 = -3 := by simp [twoAgentCorridorTraj]
        linarith
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · have hy0 : (twoAgentCorridorTraj 0 t) 1 = 3 := by simp [twoAgentCorridorTraj]
        have hy1 : (twoAgentCorridorTraj 1 t) 1 = -3 := by simp [twoAgentCorridorTraj]
        linarith
      · exact absurd rfl hij
  · rw [twoAgentCorridorProblem.totalCost_eq_mul_of_const_one 0 1
      twoAgentCorridorTraj twoAgentCorridorCtrl (fun _ _ _ ↦ rfl)]
    norm_num

/-- Instantiation of `CbsNode` and global CBS optimality for the two-agent corridor root node. -/
theorem twoAgentCorridor_cbs_root_optimal :
    let root : CbsNode 2 (ℝ × Set Workspace2D)
        (fun i ↦ (ℝ → EuclideanSpace ℝ (Fin (twoAgentCorridorProblem.stateDim i))) ×
          (ℝ → EuclideanSpace ℝ (Fin (twoAgentCorridorProblem.controlDim i)))) :=
      ⟨fun _ ↦ ∅, fun i ↦ (twoAgentCorridorTraj i, twoAgentCorridorCtrl i)⟩
    let cost : (i : Fin 2) →
        ((ℝ → EuclideanSpace ℝ (Fin (twoAgentCorridorProblem.stateDim i))) ×
          (ℝ → EuclideanSpace ℝ (Fin (twoAgentCorridorProblem.controlDim i)))) → ℝ :=
      fun _ _ ↦ 1
    IsGlobalCbsOptimal (mampStateTimeFeasible twoAgentCorridorProblem 0 1) cost
      (fun p ↦ twoAgentCorridorProblem.IsPairwiseCollisionFree 0 1 fun i ↦ (p i).1)
      root.plan := by
  intro root cost
  refine cbs_optimal_of_min_open_conflict_free
    (mampStateTimeFeasible twoAgentCorridorProblem 0 1) cost
    (fun p ↦ twoAgentCorridorProblem.IsPairwiseCollisionFree 0 1 fun i ↦ (p i).1)
    (fun i ↦ mampStateTimeFeasible_antitone twoAgentCorridorProblem 0 1 i)
    (openNodes := {root}) (n_star := root) rfl
    twoAgentCorridorProblem_feasible_and_cost.1.2.2 ?_ ?_ ?_
  · rintro n rfl i
    exact ⟨⟨twoAgentCorridorProblem_feasible_and_cost.1.2.1 i, fun _ hc _ ↦ hc.elim⟩,
      fun _ _ ↦ le_rfl⟩
  · exact cbs_root_openInvariant _ _ fun _ ↦ rfl
  · rintro n rfl; exact le_rfl

end NonDegenerateExample

end Papers.arxiv_2605_02019
