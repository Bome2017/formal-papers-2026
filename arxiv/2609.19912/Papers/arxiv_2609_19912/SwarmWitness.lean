module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorit Geurts, Danilo Saccani, Melanie N.
   Zeilinger, Andrea Carron, "Distributed Model Predictive Control with Connectivity-based
   Contracts", arXiv:2609.19912 (v1), https://arxiv.org/abs/2609.19912v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19912.RecursiveFeasibility

/-!
# Concrete 3-Agent 2D Robotic Swarm Witness (Joint Non-Vacuity)

This module constructs an explicit, non-degenerate 3-agent 2D robotic swarm witness
(`threeAgentSwarm`, `threeAgentInitialStep`, `threeAgentReoptimizingSolver`) for
J. Geurts, D. Saccani, M. N. Zeilinger, and A. Carron, *"Distributed Model Predictive Control with
Connectivity-based Contracts"*, `arXiv:2609.19912v1`, and proves `threeAgentSwarm_joint_nonvacuity`:
all hypotheses of Assumption 1, Definitions 1–2, Proposition 1, and Theorem 1 are jointly
satisfied on a connected sparse spanning tree $\mathcal{T}_0$ ($P_3 \subsetneq K_3$) with genuine
per-step decentralized re-optimization (`(trace 1).u_star 1 0 ≠ 0`).

## Main declarations

- `threeAgentSwarm`, `threeAgentSwarm_positionInvariant`: concrete 3-agent 2D position-velocity
  integrator swarm satisfying Assumption 1 (`PositionInvariant`).
- `threeAgentPathTree`, `threeAgentPathTree_connected`, `threeAgentCollisionContracts`,
  `threeAgentCollisionContracts_implication`: sparse 2-edge spanning tree and separating-ball
  collision-avoidance contracts satisfying Equation 14.
- `threeAgentInitialStep`, `threeAgentReoptimizingSolver`: explicit $t = 0$ contract-based DMPC
  configuration and non-stationary decentralized local FHOCP solver.
- `threeAgentSwarm_joint_nonvacuity`: joint non-vacuity and closed-loop re-optimization theorem.

## Source correspondence

- Joint non-vacuity instantiation of Assumption 1, Definition 1, Definition 2, Proposition 1,
  Theorem 1, and Algorithm 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19912

open Matrix SimpleGraph Metric Set
open scoped BigOperators

/-! ## Concrete 3-Agent 2D Robotic Swarm Witness (Joint Non-Vacuity of All Hypotheses) -/

/-- A concrete 3-agent 2D robotic swarm (`M = Fin 3`, position dimension $n_p = 2$, state
dimension $n_i = 4$ with $(p_{i,x}, p_{i,y}, v_{i,x}, v_{i,y})$, input dimension $m_i = 2$,
bounded local state and input sets $\mathcal{X}_i = B_5(0)$, $\mathcal{U}_i = B_1(0)$,
communication radius $r_{\mathrm{com}} = 2$, and pairwise collision-avoidance safety distance
$d_{\mathrm{min}} = 1 / 2$ across all three agent pairs $(0, 1)$, $(1, 2)$, and $(0, 2)$). -/
noncomputable def threeAgentSwarm : SwarmSystem (Fin 3) where
  n_p := 2
  n _ := 4
  hnp _ := by decide
  m _ := 2
  f _ x u := WithLp.toLp 2 fun k : Fin 4 ↦
    match k with
    | ⟨0, _⟩ => x 0 + x 2
    | ⟨1, _⟩ => x 1 + x 3
    | ⟨2, _⟩ => x 2 + u 0
    | ⟨3, _⟩ => x 3 + u 1
  X _ := closedBall (0 : Euc 4) 5
  U _ := closedBall (0 : Euc 2) 1
  n_c := 3
  c p := fun r : Fin 3 ↦
    match r with
    | ⟨0, _⟩ => (1 / 2 : ℝ) - ‖p 0 - p 1‖
    | ⟨1, _⟩ => (1 / 2 : ℝ) - ‖p 1 - p 2‖
    | ⟨2, _⟩ => (1 / 2 : ℝ) - ‖p 0 - p 2‖
  r_com := 2
  hr_com := by norm_num

@[simp]
theorem threeAgentSwarm_n_p : threeAgentSwarm.n_p = 2 := rfl

@[simp]
theorem threeAgentSwarm_n (i : Fin 3) : threeAgentSwarm.n i = 4 := rfl

@[simp]
theorem threeAgentSwarm_m (i : Fin 3) : threeAgentSwarm.m i = 2 := rfl

@[simp]
theorem threeAgentSwarm_r_com : threeAgentSwarm.r_com = 2 := rfl

theorem threeAgentSwarm_agentPos (i : Fin 3) (x : Euc 4) :
    threeAgentSwarm.agentPos i x = posProj 2 4 x := rfl

/-- The concrete 3-agent 2D position-velocity integrator swarm satisfies **Assumption 1**
(`PositionInvariant`, Equation 3). -/
theorem threeAgentSwarm_positionInvariant :
    threeAgentSwarm.PositionInvariant := by
  intro i (x : Euc 4) (u : Euc 2) (Δp : Euc 2)
  have h : (WithLp.toLp 2 fun k : Fin 4 ↦
      match k with
      | ⟨0, _⟩ => (x + posEmbed 2 4 Δp) 0 + (x + posEmbed 2 4 Δp) 2
      | ⟨1, _⟩ => (x + posEmbed 2 4 Δp) 1 + (x + posEmbed 2 4 Δp) 3
      | ⟨2, _⟩ => (x + posEmbed 2 4 Δp) 2 + u 0
      | ⟨3, _⟩ => (x + posEmbed 2 4 Δp) 3 + u 1) =
    (WithLp.toLp 2 fun k : Fin 4 ↦
      match k with
      | ⟨0, _⟩ => x 0 + x 2
      | ⟨1, _⟩ => x 1 + x 3
      | ⟨2, _⟩ => x 2 + u 0
      | ⟨3, _⟩ => x 3 + u 1) + posEmbed 2 4 Δp := by
    ext ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | k
    · simp [posEmbed_apply]
      ring
    · simp [posEmbed_apply]
      ring
    · simp [posEmbed_apply]
    · simp [posEmbed_apply]
    · omega
  exact h

/-- The path spanning tree $\mathcal{T}_0$ on 3 agents (`Fin 3`) with edges $\{0, 1\}$ and
$\{1, 2\}$ (a sparse spanning tree with 2 edges, strictly sparser than the complete graph $K_3$). -/
def threeAgentPathTree : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> contradiction⟩

/-- The 3-agent path tree $\mathcal{T}_0$ is connected. -/
theorem threeAgentPathTree_connected : threeAgentPathTree.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun j ↦ ?_⟩
  fin_cases j
  · exact SimpleGraph.Adj.reachable (by simp [threeAgentPathTree])
  · exact SimpleGraph.Reachable.refl 1
  · exact SimpleGraph.Adj.reachable (by simp [threeAgentPathTree])

/-- Initial states of the 3 agents in $\mathbb{R}^4$:
agent 0 at $(-1, 0, 0, 0)$, agent 1 at $(0, 0, 0, 0)$, and agent 2 at $(1, 0, 0, 0)$
(spaced 1 m apart, strictly greater than $d_{\mathrm{min}} = 0.5\text{ m}$ and within
$r_{\mathrm{com}} = 2\text{ m}$). -/
noncomputable def threeAgentInitState (i : Fin 3) : Euc 4 :=
  WithLp.toLp 2 fun k : Fin 4 ↦
    if (k : ℕ) = 0 then ((i : ℕ) : ℝ) - 1 else 0

/-- Separating-ball collision contracts $\mathcal{D}_i = B_{1/8}(p_i(0))$ of radius $1/8$ around
each agent's nominal position. -/
noncomputable def threeAgentCollisionContracts (i : Fin 3) (_ : ℕ) : Set (Euc 2) :=
  closedBall (posProj 2 4 (threeAgentInitState i)) (1 / 8 : ℝ)

theorem threeAgentCollisionContracts_def (i : Fin 3) (k : ℕ) :
    threeAgentCollisionContracts i k =
      closedBall (posProj 2 4 (threeAgentInitState i)) (1 / 8 : ℝ) := rfl

/-- Distance between initial positions of agents 0 and 1 in the 3-agent witness is 1. -/
theorem threeAgentInitPos_sub_norm_zero_one :
    ‖posProj 2 4 (threeAgentInitState 0) - posProj 2 4 (threeAgentInitState 1)‖ = 1 := by
  have h0 : posProj 2 4 (threeAgentInitState 0) -
      posProj 2 4 (threeAgentInitState 1) =
      -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    ext ⟨r, hr⟩
    rcases r with _ | _ | r
    · simp [threeAgentInitState]
    · simp [threeAgentInitState]
    · omega
  rw [h0, norm_neg, PiLp.norm_single, norm_one]

/-- Distance between initial positions of agents 1 and 2 in the 3-agent witness is 1. -/
theorem threeAgentInitPos_sub_norm_one_two :
    ‖posProj 2 4 (threeAgentInitState 1) - posProj 2 4 (threeAgentInitState 2)‖ = 1 := by
  have h1 : posProj 2 4 (threeAgentInitState 1) -
      posProj 2 4 (threeAgentInitState 2) =
      -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    ext ⟨r, hr⟩
    rcases r with _ | _ | r
    · simp [threeAgentInitState]
      ring
    · simp [threeAgentInitState]
    · omega
  rw [h1, norm_neg, PiLp.norm_single, norm_one]

/-- Distance between initial positions of agents 0 and 2 in the 3-agent witness is 2. -/
theorem threeAgentInitPos_sub_norm_zero_two :
    ‖posProj 2 4 (threeAgentInitState 0) - posProj 2 4 (threeAgentInitState 2)‖ = 2 := by
  have h2 : posProj 2 4 (threeAgentInitState 0) -
      posProj 2 4 (threeAgentInitState 2) =
      -(EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) := by
    ext ⟨r, hr⟩
    rcases r with _ | _ | r
    · simp [threeAgentInitState]
      ring
    · simp [threeAgentInitState]
    · omega
  rw [h2, norm_neg, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Each initial state lies inside the bounded admissible state ball $\mathcal{X}_i = B_5(0)$. -/
theorem threeAgentInitState_mem_X (i : Fin 3) :
    threeAgentInitState i ∈ threeAgentSwarm.X i := by
  change threeAgentInitState i ∈ closedBall (0 : Euc 4) 5
  rw [mem_closedBall, dist_zero_right]
  have heq : threeAgentInitState i =
      EuclideanSpace.single (0 : Fin 4) (((i : ℕ) : ℝ) - 1) := by
    ext ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | k
    · simp [threeAgentInitState]
    · simp [threeAgentInitState]
    · simp [threeAgentInitState]
    · simp [threeAgentInitState]
    · omega
  rw [heq, PiLp.norm_single, Real.norm_eq_abs]
  fin_cases i <;> norm_num

/-- Each initial state in the 3-agent witness is a zero-input steady-state equilibrium. -/
theorem threeAgentInitState_steady (i : Fin 3) :
    threeAgentInitState i = threeAgentSwarm.f i (threeAgentInitState i) 0 := by
  ext ⟨k, hk⟩
  rcases k with _ | _ | _ | _ | k
  · simp [threeAgentSwarm, threeAgentInitState]
  · simp [threeAgentSwarm, threeAgentInitState]
  · simp [threeAgentSwarm, threeAgentInitState]
    rfl
  · simp [threeAgentSwarm, threeAgentInitState]
    rfl
  · omega

/-- Every edge of `threeAgentPathTree` lies within the communication radius $r_{\mathrm{com}} = 2$
at the initial configuration. -/
theorem threeAgentPathTree_dist_le_r_com {i j : Fin 3}
    (hadj : threeAgentPathTree.Adj i j) :
    ‖posProj 2 4 (threeAgentInitState i) - posProj 2 4 (threeAgentInitState j)‖ ≤
      threeAgentSwarm.r_com := by
  rw [threeAgentSwarm_r_com]
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [threeAgentInitPos_sub_norm_zero_one]
    norm_num
  · rw [norm_sub_rev, threeAgentInitPos_sub_norm_zero_one]
    norm_num
  · rw [threeAgentInitPos_sub_norm_one_two]
    norm_num
  · rw [norm_sub_rev, threeAgentInitPos_sub_norm_one_two]
    norm_num

/-- The separating-ball collision contracts of radius $1/8$ satisfy Equation 14
(`CollisionContractImplication`) for any horizon $N$ across all three pairs $(0, 1)$, $(1, 2)$,
and $(0, 2)$: any positions inside the balls maintain inter-agent distance at least $1/2$. -/
theorem threeAgentCollisionContracts_implication (N : ℕ) :
    threeAgentSwarm.CollisionContractImplication N threeAgentCollisionContracts := by
  intro k _ x hmem ⟨r, hr⟩
  have hr3 : r < 3 := hr
  rcases r with _ | _ | _ | r
  · have hsep : (1 / 2 : ℝ) + (1 / 8 : ℝ) + (1 / 8 : ℝ) ≤
        ‖posProj 2 4 (threeAgentInitState 0) - posProj 2 4 (threeAgentInitState 1)‖ := by
      rw [threeAgentInitPos_sub_norm_zero_one]
      norm_num
    have hdist := norm_sub_ge_of_mem_closedBall_contracts hsep (hmem 0) (hmem 1)
    change (1 / 2 : ℝ) - ‖threeAgentSwarm.agentPos 0 (x 0) - threeAgentSwarm.agentPos 1 (x 1)‖ ≤ 0
    exact sub_nonpos.mpr hdist
  · have hsep : (1 / 2 : ℝ) + (1 / 8 : ℝ) + (1 / 8 : ℝ) ≤
        ‖posProj 2 4 (threeAgentInitState 1) - posProj 2 4 (threeAgentInitState 2)‖ := by
      rw [threeAgentInitPos_sub_norm_one_two]
      norm_num
    have hdist := norm_sub_ge_of_mem_closedBall_contracts hsep (hmem 1) (hmem 2)
    change (1 / 2 : ℝ) - ‖threeAgentSwarm.agentPos 1 (x 1) - threeAgentSwarm.agentPos 2 (x 2)‖ ≤ 0
    exact sub_nonpos.mpr hdist
  · have hsep : (1 / 2 : ℝ) + (1 / 8 : ℝ) + (1 / 8 : ℝ) ≤
        ‖posProj 2 4 (threeAgentInitState 0) - posProj 2 4 (threeAgentInitState 2)‖ := by
      rw [threeAgentInitPos_sub_norm_zero_two]
      norm_num
    have hdist := norm_sub_ge_of_mem_closedBall_contracts hsep (hmem 0) (hmem 2)
    change (1 / 2 : ℝ) - ‖threeAgentSwarm.agentPos 0 (x 0) - threeAgentSwarm.agentPos 2 (x 2)‖ ≤ 0
    exact sub_nonpos.mpr hdist
  · omega

/-- Explicit initial contract-based DMPC configuration `step₀` at $t = 0$ for the concrete 3-agent
2D robotic swarm with prediction horizon $N = 2$ and connected path tree $\mathcal{T}_0$. -/
noncomputable def threeAgentInitialStep : threeAgentSwarm.ContractDMPCStep 2 :=
  let p_tilde : Fin 3 → ℕ → Euc 2 :=
    fun i _ ↦ posProj 2 4 (threeAgentInitState i)
  have hzeroU : ∀ i : Fin 3, (0 : Euc 2) ∈ threeAgentSwarm.U i :=
    fun _ ↦ mem_closedBall_self (by norm_num)
  have hcompat : threeAgentSwarm.CompatibleProposedTrajectory 2 threeAgentInitState
      threeAgentCollisionContracts threeAgentPathTree p_tilde :=
    ⟨{ x_tilde := fun i _ ↦ threeAgentInitState i
       u_tilde := fun _ _ ↦ 0
       init := fun _ ↦ rfl
       dyn := fun i _ _ ↦ threeAgentInitState_steady i
       input_mem := fun i _ _ ↦ hzeroU i
       state_mem := fun i _ _ ↦ threeAgentInitState_mem_X i
       pos_eq := fun _ _ _ ↦ rfl
       collision_mem := fun i _ _ ↦ mem_closedBall_self (by norm_num)
       tree_compat := fun _ _ hadj _ _ ↦ threeAgentPathTree_dist_le_r_com hadj }⟩
  have hvalid : ValidConnectivityContracts 2 threeAgentSwarm.r_com
      threeAgentPathTree p_tilde
      (ballConnectivityContract threeAgentSwarm.r_com threeAgentPathTree p_tilde) :=
    ballConnectivityContract_valid fun _ _ hadj _ _ ↦
      threeAgentPathTree_dist_le_r_com hadj
  { x_t := threeAgentInitState
    p_tilde := p_tilde
    T := threeAgentPathTree
    D := threeAgentCollisionContracts
    hT := threeAgentPathTree_connected
    hD_impl := threeAgentCollisionContracts_implication 2
    hcompat := hcompat
    x_star := fun i _ ↦ threeAgentInitState i
    u_star := fun _ _ ↦ 0
    x_bar := threeAgentInitState
    u_bar := fun _ ↦ 0
    hfeas := fun i ↦ {
      init := rfl
      dyn := fun _ _ ↦ threeAgentInitState_steady i
      state_mem := fun _ _ ↦ threeAgentInitState_mem_X i
      input_mem := fun _ _ ↦ hzeroU i
      collision_mem := fun _ _ ↦ mem_closedBall_self (by norm_num)
      connectivity_mem := fun k hk ↦ hvalid.proposed_mem i k hk
      terminal_eq := rfl
      terminal_ss := threeAgentInitState_steady i
      terminal_state_mem := threeAgentInitState_mem_X i
      terminal_input_mem := hzeroU i
    } }

/-- Non-stationary feasible local state trajectory for agent 1 in `threeAgentSwarm` starting at
$(0, 0, 0, 0)$: moves to $(1/16, 0, 0, 0)$ in two steps via $u_0 = (1/16, 0)$, $u_1 = (-1/16, 0)$
and settles at the translated steady state $\bar x = (1/16, 0, 0, 0)$ with $\bar u = 0$, staying
strictly inside the collision ball $B_{1/8}(0)$ and connectivity contract. -/
noncomputable def threeAgentAgent1MoveX : ℕ → Euc 4
  | 0 => threeAgentInitState 1
  | 1 => WithLp.toLp 2 fun k : Fin 4 ↦
      match k with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => (1 / 16 : ℝ)
      | ⟨3, _⟩ => 0
  | _ => WithLp.toLp 2 fun k : Fin 4 ↦
      match k with
      | ⟨0, _⟩ => (1 / 16 : ℝ)
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => 0

/-- Non-stationary feasible local input trajectory for agent 1 corresponding to
`threeAgentAgent1MoveX`: $u_0 = (1/16, 0)$, $u_1 = (-1/16, 0)$, and $0$ thereafter. -/
noncomputable def threeAgentAgent1MoveU : ℕ → Euc 2
  | 0 => WithLp.toLp 2 fun k : Fin 2 ↦ if (k : ℕ) = 0 then (1 / 16 : ℝ) else 0
  | 1 => WithLp.toLp 2 fun k : Fin 2 ↦ if (k : ℕ) = 0 then (-1 / 16 : ℝ) else 0
  | _ => 0

/-- Concrete non-stationary decentralized local FHOCP solver for `threeAgentSwarm` at horizon
$N = 2$: whenever agent 1's local FHOCP admits the genuinely moving trajectory
`threeAgentAgent1MoveX`/`threeAgentAgent1MoveU`, the solver selects that re-optimized trajectory;
otherwise it selects a feasible local solution via `Classical.choice`. -/
noncomputable def threeAgentReoptimizingSolver : threeAgentSwarm.LocalFHOCPSolver 2 :=
  fun i x_it D_i C_i hfeas_ex ↦ by
    classical
    exact if h : i = 1 ∧
        threeAgentSwarm.LocalFHOCPFeasible 2 i x_it D_i C_i
          threeAgentAgent1MoveX threeAgentAgent1MoveU (threeAgentAgent1MoveX 2) 0 then
      ⟨(threeAgentAgent1MoveX, threeAgentAgent1MoveU, threeAgentAgent1MoveX 2, 0), h.2⟩
    else
      let x_i := hfeas_ex.choose
      let u_i := hfeas_ex.choose_spec.choose
      let x_bar_i := hfeas_ex.choose_spec.choose_spec.choose
      let u_bar_i := hfeas_ex.choose_spec.choose_spec.choose_spec.choose
      ⟨(x_i, u_i, x_bar_i, u_bar_i), hfeas_ex.choose_spec.choose_spec.choose_spec.choose_spec⟩

/-- Auxiliary feasibility proof showing that `threeAgentAgent1MoveX`/`threeAgentAgent1MoveU` is
feasible for agent 1's local FHOCP at time $t = 1$ in `threeAgentSwarm`. -/
private theorem threeAgentAgent1Move_feasible :
    let p_init : Fin 3 → ℕ → Euc 2 :=
      fun i _ ↦ posProj 2 4 (threeAgentInitState i)
    threeAgentSwarm.LocalFHOCPFeasible 2 1
      (threeAgentInitState 1)
      (threeAgentCollisionContracts 1)
      (ballConnectivityContract threeAgentSwarm.r_com threeAgentPathTree p_init 1)
      threeAgentAgent1MoveX threeAgentAgent1MoveU (threeAgentAgent1MoveX 2) 0 := by
  intro p_init
  have hpos_move : ∀ k : ℕ,
      posProj 2 4 (threeAgentAgent1MoveX k) - posProj 2 4 (threeAgentInitState 1) =
        if k ≤ 1 then 0 else EuclideanSpace.single (0 : Fin 2) (1 / 16 : ℝ) := by
    intro k
    ext ⟨r, hr⟩
    rcases k with _ | _ | k
    · rcases r with _ | _ | r
      · simp [threeAgentAgent1MoveX, threeAgentInitState]
      · simp [threeAgentAgent1MoveX, threeAgentInitState]
      · omega
    · rcases r with _ | _ | r
      · simp [threeAgentAgent1MoveX, threeAgentInitState]
      · simp [threeAgentAgent1MoveX, threeAgentInitState]
      · omega
    · rcases r with _ | _ | r
      · simp [threeAgentAgent1MoveX, threeAgentInitState]
      · simp [threeAgentAgent1MoveX, threeAgentInitState]
      · omega
  have hnorm_move : ∀ k : ℕ,
      ‖posProj 2 4 (threeAgentAgent1MoveX k) - posProj 2 4 (threeAgentInitState 1)‖ ≤
        (1 / 16 : ℝ) := by
    intro k
    rw [hpos_move k]
    split_ifs
    · simp
    · rw [PiLp.norm_single]
      norm_num
  refine {
    init := rfl
    dyn := fun k hk ↦ by
      rcases k with _ | _ | k
      · ext ⟨r, hr⟩
        rcases r with _ | _ | _ | _ | r
        · simp [threeAgentSwarm, threeAgentAgent1MoveX, threeAgentInitState]
        · simp [threeAgentSwarm, threeAgentAgent1MoveX, threeAgentInitState]
        · simp [threeAgentSwarm, threeAgentAgent1MoveX, threeAgentAgent1MoveU,
            threeAgentInitState]
        · simp [threeAgentSwarm, threeAgentAgent1MoveX, threeAgentAgent1MoveU,
            threeAgentInitState]
        · omega
      · ext ⟨r, hr⟩
        rcases r with _ | _ | _ | _ | r
        · simp [threeAgentSwarm, threeAgentAgent1MoveX]
        · simp [threeAgentSwarm, threeAgentAgent1MoveX]
        · simp [threeAgentSwarm, threeAgentAgent1MoveX, threeAgentAgent1MoveU]
          norm_num
        · simp [threeAgentSwarm, threeAgentAgent1MoveX, threeAgentAgent1MoveU]
        · omega
      · omega
    state_mem := fun k _ ↦ by
      change threeAgentAgent1MoveX k ∈ closedBall (0 : Euc 4) 5
      rw [mem_closedBall, dist_zero_right]
      rcases k with _ | _ | k
      · have h0 : threeAgentAgent1MoveX 0 = 0 := by
          ext ⟨r, hr⟩
          rcases r with _ | _ | _ | _ | r <;> simp [threeAgentAgent1MoveX, threeAgentInitState]
        rw [h0, norm_zero]; norm_num
      · have h1 : threeAgentAgent1MoveX 1 =
            EuclideanSpace.single (2 : Fin 4) (1 / 16 : ℝ) := by
          ext ⟨r, hr⟩
          rcases r with _ | _ | _ | _ | r <;> simp [threeAgentAgent1MoveX]
          omega
        rw [h1, PiLp.norm_single, Real.norm_eq_abs]; norm_num
      · have h2 : threeAgentAgent1MoveX (k + 2) =
            EuclideanSpace.single (0 : Fin 4) (1 / 16 : ℝ) := by
          ext ⟨r, hr⟩
          rcases r with _ | _ | _ | _ | r <;> simp [threeAgentAgent1MoveX]
          omega
        rw [h2, PiLp.norm_single, Real.norm_eq_abs]; norm_num
    input_mem := fun k _ ↦ by
      change threeAgentAgent1MoveU k ∈ closedBall (0 : Euc 2) 1
      rw [mem_closedBall, dist_zero_right]
      rcases k with _ | _ | k
      · have h0 : threeAgentAgent1MoveU 0 =
            EuclideanSpace.single (0 : Fin 2) (1 / 16 : ℝ) := by
          ext ⟨r, hr⟩
          rcases r with _ | _ | r <;> simp [threeAgentAgent1MoveU]
        rw [h0, PiLp.norm_single, Real.norm_eq_abs]; norm_num
      · have h1 : threeAgentAgent1MoveU 1 =
            EuclideanSpace.single (0 : Fin 2) (-1 / 16 : ℝ) := by
          ext ⟨r, hr⟩
          rcases r with _ | _ | r <;> simp [threeAgentAgent1MoveU]
        rw [h1, PiLp.norm_single, Real.norm_eq_abs]; norm_num
      · simp [threeAgentAgent1MoveU]
    collision_mem := fun k _ ↦ by
      change posProj 2 4 (threeAgentAgent1MoveX k) ∈ threeAgentCollisionContracts 1 k
      rw [threeAgentCollisionContracts_def, mem_closedBall, dist_eq_norm]
      exact (hnorm_move k).trans (by norm_num)
    connectivity_mem := fun k _ ↦ by
      change posProj 2 4 (threeAgentAgent1MoveX k) ∈
        ballConnectivityContract threeAgentSwarm.r_com threeAgentPathTree p_init 1 k
      rw [mem_ballConnectivityContract_iff]
      intro j hadj
      rw [pairwiseBallContract_def, mem_closedBall, dist_eq_norm]
      have hdist_exact : ‖p_init 1 k - p_init j k‖ = 1 := by
        rcases hadj with ⟨h10, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h21, _⟩
        · exact absurd h10 (by decide)
        · rw [norm_sub_rev]
          exact threeAgentInitPos_sub_norm_zero_one
        · exact threeAgentInitPos_sub_norm_one_two
        · exact absurd h21 (by decide)
      have hmid_dist : ‖p_init 1 k - midpoint ℝ (p_init 1 k) (p_init j k)‖ = 1 / 2 := by
        rw [left_sub_midpoint, invOf_eq_inv, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), hdist_exact]
        norm_num
      calc ‖posProj 2 4 (threeAgentAgent1MoveX k) -
              midpoint ℝ (p_init 1 k) (p_init j k)‖
          = ‖(posProj 2 4 (threeAgentAgent1MoveX k) - p_init 1 k) +
              (p_init 1 k - midpoint ℝ (p_init 1 k) (p_init j k))‖ := by
            congr 1; abel
        _ ≤ ‖posProj 2 4 (threeAgentAgent1MoveX k) - p_init 1 k‖ +
              ‖p_init 1 k - midpoint ℝ (p_init 1 k) (p_init j k)‖ := norm_add_le _ _
        _ ≤ 1 / 16 + 1 / 2 := by
            rw [hmid_dist]
            linarith [hnorm_move k]
        _ ≤ threeAgentSwarm.r_com / 2 := by norm_num
    terminal_eq := rfl
    terminal_ss := by
      ext ⟨r, hr⟩
      rcases r with _ | _ | _ | _ | r
      · simp [threeAgentSwarm, threeAgentAgent1MoveX]
      · simp [threeAgentSwarm, threeAgentAgent1MoveX]
      · simp [threeAgentSwarm, threeAgentAgent1MoveX]
        rfl
      · simp [threeAgentSwarm, threeAgentAgent1MoveX]
        rfl
      · omega
    terminal_state_mem := by
      change threeAgentAgent1MoveX 2 ∈ closedBall (0 : Euc 4) 5
      rw [mem_closedBall, dist_zero_right]
      have h2 : threeAgentAgent1MoveX 2 =
          EuclideanSpace.single (0 : Fin 4) (1 / 16 : ℝ) := by
        ext ⟨r, hr⟩
        rcases r with _ | _ | _ | _ | r <;> simp [threeAgentAgent1MoveX]
        omega
      rw [h2, PiLp.norm_single, Real.norm_eq_abs]; norm_num
    terminal_input_mem := mem_closedBall_self (by norm_num)
  }

/-- **Joint Non-Vacuity Theorem**:
The concrete 3-agent 2D robotic swarm with bounded state/input constraint sets
$\mathcal{X}_i = B_5(0) \subsetneq \mathbb{R}^4$, $\mathcal{U}_i = B_1(0) \subsetneq \mathbb{R}^2$,
all-pairs collision avoidance, prediction horizon $N = 2$, connected sparse path tree
$\mathcal{T}_0$, and non-stationary decentralized solver `threeAgentReoptimizingSolver` jointly
satisfies Assumption 1 (`PositionInvariant`), Definitions 1–2, Proposition 1, and Theorem 1
(`thm_recursive_feasibility`), with genuine non-stationary re-optimization
(`(trace 1).u_star 1 0 ≠ 0`). -/
theorem threeAgentSwarm_joint_nonvacuity :
    let trace := threeAgentSwarm.algorithm1Trace (by decide : 0 < 2)
      threeAgentInitialStep (threeAgentSwarm.canonicalCollisionContractUpdate 2)
      threeAgentReoptimizingSolver
    threeAgentSwarm.PositionInvariant ∧
    (∀ i : Fin 3, threeAgentSwarm.X i ≠ Set.univ ∧ threeAgentSwarm.U i ≠ Set.univ) ∧
    (trace 1).u_star 1 0 ≠ 0 ∧
    ∀ t : ℕ,
      (trace t).T.Connected ∧
      (trace t).T ≤ commGraph threeAgentSwarm.r_com (threeAgentSwarm.jointPos (trace t).x_t) ∧
      threeAgentSwarm.CompatibleProposedTrajectory 2
        (trace t).x_t (trace t).D (trace t).T (trace t).p_tilde ∧
      (∀ i : Fin 3,
        threeAgentSwarm.LocalFHOCPFeasible 2 i ((trace t).x_t i) ((trace t).D i)
          (ballConnectivityContract threeAgentSwarm.r_com (trace t).T (trace t).p_tilde i)
          ((trace t).x_star i) ((trace t).u_star i) ((trace t).x_bar i) ((trace t).u_bar i)) ∧
      threeAgentSwarm.SatisfiesLocalConstraints
        (trace t).x_t (fun i ↦ (trace t).u_star i 0) ∧
      threeAgentSwarm.SatisfiesCollisionConstraint
        (threeAgentSwarm.jointPos (trace t).x_t) ∧
      0 < fiedlerEigenvalue threeAgentSwarm.r_com
        (threeAgentSwarm.jointPos (trace t).x_t) := by
  intro trace
  refine ⟨threeAgentSwarm_positionInvariant, ?_, ?_, fun t ↦ ?_⟩
  · intro i
    constructor
    · intro hX
      have hmem : EuclideanSpace.single (0 : Fin 4) (6 : ℝ) ∈ closedBall (0 : Euc 4) 5 := by
        change EuclideanSpace.single (0 : Fin 4) (6 : ℝ) ∈ threeAgentSwarm.X i
        rw [hX]
        exact Set.mem_univ _
      rw [mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs] at hmem
      norm_num at hmem
    · intro hU
      have hmem : EuclideanSpace.single (0 : Fin 2) (2 : ℝ) ∈ closedBall (0 : Euc 2) 1 := by
        change EuclideanSpace.single (0 : Fin 2) (2 : ℝ) ∈ threeAgentSwarm.U i
        rw [hU]
        exact Set.mem_univ _
      rw [mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs] at hmem
      norm_num at hmem
  · have hsol := threeAgentSwarm.contractDMPCClosedLoopTrace_succ_sol (by decide : 0 < 2)
      threeAgentInitialStep (threeAgentSwarm.canonicalCollisionContractUpdate 2)
      (threeAgentSwarm.retainGraphUpdate 2) threeAgentReoptimizingSolver 0 1
    rcases hsol with ⟨hfeas_ex, heq_sol⟩
    have hx1 : (trace 1).x_t 1 = threeAgentInitState 1 := by
      change threeAgentSwarm.f 1 (threeAgentInitState 1) 0 = threeAgentInitState 1
      exact (threeAgentInitState_steady 1).symm
    have hT1 : (trace 1).T = threeAgentPathTree := rfl
    have hD1 : (trace 1).D 1 = threeAgentCollisionContracts 1 := by
      dsimp only [trace]
      rw [SwarmSystem.algorithm1Trace_apply, SwarmSystem.contractDMPCClosedLoopTrace_succ_D,
        SwarmSystem.canonicalCollisionContractUpdate_update]
      rfl
    have hp1 : (trace 1).p_tilde =
        fun i _ ↦ posProj 2 4 (threeAgentInitState i) := by
      dsimp only [trace]
      rw [SwarmSystem.algorithm1Trace_apply, SwarmSystem.contractDMPCClosedLoopTrace_succ_p_tilde]
      funext i k
      change posProj 2 4
        (shiftedState 2 (fun _ ↦ threeAgentInitState i) (threeAgentInitState i) k) =
        posProj 2 4 (threeAgentInitState i)
      by_cases hk : k < 2 <;> simp [hk]
    have hmove : threeAgentSwarm.LocalFHOCPFeasible 2 1 ((trace 1).x_t 1) ((trace 1).D 1)
        (ballConnectivityContract threeAgentSwarm.r_com (trace 1).T (trace 1).p_tilde 1)
        threeAgentAgent1MoveX threeAgentAgent1MoveU (threeAgentAgent1MoveX 2) 0 := by
      rw [hx1, hD1, hT1, hp1]
      exact threeAgentAgent1Move_feasible
    have hu1 : (trace 1).u_star 1 = threeAgentAgent1MoveU := by
      have hpair := congrArg (fun p ↦ p.2.1) heq_sol
      dsimp only [threeAgentReoptimizingSolver] at hpair
      split_ifs at hpair with hcond
      · exact hpair
      · exact absurd ⟨rfl, hmove⟩ hcond
    rw [hu1]
    intro hzero
    have hcoord := congrArg (fun v : Euc 2 ↦ v 0) hzero
    change (1 / 16 : ℝ) = (0 : ℝ) at hcoord
    norm_num at hcoord
  · have hthm := threeAgentSwarm.thm_recursive_feasibility (by decide : 0 < 2)
      threeAgentInitialStep (threeAgentSwarm.canonicalCollisionContractUpdate 2)
      threeAgentReoptimizingSolver t
    exact ⟨hthm.1, hthm.2.1, hthm.2.2.1, hthm.2.2.2.2.1, hthm.2.2.2.2.2.2.2.1,
      hthm.2.2.2.2.2.2.2.2.1, hthm.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2609_19912
