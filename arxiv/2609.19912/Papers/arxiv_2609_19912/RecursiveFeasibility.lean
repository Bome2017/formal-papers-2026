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

public import Papers.arxiv_2609_19912.LocalFHOCP

/-!
# Recursive Feasibility (Theorem 1) and Algorithm 1

This module formalizes Section III-C (`\subsection{Theoretical guarantees}`, Theorem 1
`\label{thm:recursive_feasibility}`) and Algorithm 1 and optional adaptive graph updates in
Section III-D
(`\subsection{Distributed contract computation}`) of
J. Geurts, D. Saccani, M. N. Zeilinger, and A. Carron, *"Distributed Model Predictive Control
with Connectivity-based Contracts"*, `arXiv:2609.19912v1`.

## Main declarations

- `SwarmSystem.ContractDMPCStep`, `SwarmSystem.ContractDMPCStep.ofInitial`,
  `SwarmSystem.ContractDMPCStep.nextStep`,
  `SwarmSystem.ContractDMPCStep.nextStepWithGraphUpdate`: closed-loop Algorithm 1 step
  configuration, unbundled $t = 0$ initialization, and one-step shifted feasibility transitions
  (retained-graph and adaptive-graph).
- `SwarmSystem.RecursiveCollisionContractUpdate`, `SwarmSystem.canonicalCollisionContractUpdate`:
  recursive collision-contract update interface and canonical shifted update instance.
- `SwarmSystem.LocalFHOCPSolver`, `SwarmSystem.CompatibleGraphUpdate`,
  `SwarmSystem.retainGraphUpdate`, `SwarmSystem.contractDMPCClosedLoopTrace`,
  `SwarmSystem.algorithm1Trace`, `SwarmSystem.contractDMPCTrace`: decentralized local FHOCP
  solver interface, adaptive/retained contract-graph selector, and solver-driven receding-horizon
  closed-loop traces (with `@[simp]` step-`0` and step-`(t+1)` recurrence lemmas).
- `SwarmSystem.thm_recursive_feasibility_closedLoop`,
  `SwarmSystem.thm_recursive_feasibility_of_initial`, `SwarmSystem.thm_recursive_feasibility`,
  `SwarmSystem.thm_recursive_feasibility_step`: Theorem 1
  proved directly for arbitrary decentralized per-step local FHOCP solvers `solver`, recursive
  collision-contract updates `upd`, and compatible graph updates `graphUpd` (as well as fixed
  $\mathcal{T}_{t+1} = \mathcal{T}_t$ in Algorithm 1), with both step-based and unbundled $t = 0$
  hypotheses.

## Source correspondence

- Section III-C, Theorem 1 (`\label{thm:recursive_feasibility}`, `main.tex:829–944`):
  `SwarmSystem.thm_recursive_feasibility_closedLoop`,
  `SwarmSystem.thm_recursive_feasibility_of_initial`, `SwarmSystem.thm_recursive_feasibility`,
  `SwarmSystem.thm_recursive_feasibility_step`.
- Section III-D, adaptive graph updates (`main.tex:966–974`) and Algorithm 1
  (`\label{alg:contract_dmpc}`, `main.tex:994–1011`): `SwarmSystem.ContractDMPCStep`,
  `SwarmSystem.ContractDMPCStep.nextStepWithGraphUpdate`, `SwarmSystem.contractDMPCClosedLoopTrace`,
  `SwarmSystem.algorithm1Trace`, `SwarmSystem.contractDMPCTrace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19912

open Matrix SimpleGraph Metric Set
open scoped BigOperators

variable {M : Type*}

namespace SwarmSystem

variable (sys : SwarmSystem M)

/-! ## Section III-C & III-D: Theorem 1 (Recursive Feasibility) and Algorithm 1 -/

/-- Closed-loop state and contract configuration of **Algorithm 1** at time step $t \in \mathbb{N}$:
- `x_t` is the current swarm state $x(t)$,
- `p_tilde` is the proposed position trajectory $\{\tilde p_{i,0:N|t}\}_{i \in \mathcal{M}}$,
- `T` is the contract graph $\mathcal{T}_t$,
- `D` is the collision-avoidance contract family $\{\mathcal{D}_{i,k|t}\}$,
- `hT` certifies that $\mathcal{T}_t$ is connected,
- `hD_impl` certifies that $\mathcal{D}_{i,k|t}$ satisfies Equation 14
  (`CollisionContractImplication`),
- `hcompat` certifies that $\tilde p_{0:N|t}$ satisfies Definition 1
  (`CompatibleProposedTrajectory`),
- `x_star`, `u_star`, `x_bar`, `u_bar` are the local FHOCP solution trajectories at time $t$,
- `hfeas` certifies that `(x_star i, u_star i, x_bar i, u_bar i)` is feasible for agent $i$'s local
  FHOCP (Equations 28b–28j) with connectivity contracts constructed by Equations 23–24
  (`ballConnectivityContract`). -/
structure ContractDMPCStep (N : ℕ) where
  /-- Current swarm state $x(t) = (x_i(t))_{i \in \mathcal{M}}$. -/
  x_t : ∀ i : M, Euc (sys.n i)
  /-- Proposed position trajectories $\{\tilde p_{i,0:N|t}\}_{i \in \mathcal{M}}$. -/
  p_tilde : M → ℕ → Euc sys.n_p
  /-- Contract graph $\mathcal{T}_t = (\mathcal{M}, \mathcal{E}_{\mathcal{T}}(t))$. -/
  T : SimpleGraph M
  /-- Collision-avoidance contracts $\{\mathcal{D}_{i,k|t}\}_{i \in \mathcal{M},\, k=0}^N$. -/
  D : M → ℕ → Set (Euc sys.n_p)
  /-- Connectedness of the contract graph $\mathcal{T}_t$. -/
  hT : T.Connected
  /-- Collision-avoidance contract implication (Equation 14). -/
  hD_impl : sys.CollisionContractImplication N D
  /-- Compatibility of the proposed trajectories (Definition 1). -/
  hcompat : sys.CompatibleProposedTrajectory N x_t D T p_tilde
  /-- Local FHOCP state trajectory solution $x^\star_{i,k|t}$. -/
  x_star : ∀ i : M, ℕ → Euc (sys.n i)
  /-- Local FHOCP input trajectory solution $u^\star_{i,k|t}$. -/
  u_star : ∀ i : M, ℕ → Euc (sys.m i)
  /-- Local FHOCP terminal steady state $\bar x^\star_{i|t}$. -/
  x_bar : ∀ i : M, Euc (sys.n i)
  /-- Local FHOCP terminal steady-state input $\bar u^\star_{i|t}$. -/
  u_bar : ∀ i : M, Euc (sys.m i)
  /-- Feasibility of the local FHOCP (Equations 28b–28j) for every agent $i \in \mathcal{M}$
  under the connectivity contracts constructed by Equations 23–24. -/
  hfeas : ∀ i : M,
    sys.LocalFHOCPFeasible N i (x_t i) (D i)
      (ballConnectivityContract sys.r_com T p_tilde i)
      (x_star i) (u_star i) (x_bar i) (u_bar i)

/-- One warm-start shift step of **Algorithm 1**:
Given a valid contract-based DMPC configuration `step_t` at time $t$ (with horizon $N \ge 1$) and
any recursive collision-contract update `D_next` at time $t + 1$ satisfying Equation 14 and
containing the shifted proposed positions $\tilde p_{i,k|t+1} = C_i \tilde x_{i,k|t+1}$
(as in Bodmer et al., 2026; lines 834–836), applying the control input $u_i(t) = u^\star_{i,0|t}$,
retaining $\mathcal{T}_{t+1} = \mathcal{T}_t$, and shifting the trajectories via Equations 29–32
yields a valid, feasible contract-based DMPC configuration at time $t + 1$. -/
noncomputable def ContractDMPCStep.nextStep
    {N : ℕ} (hN : 0 < N)
    (step_t : sys.ContractDMPCStep N)
    (D_next : M → ℕ → Set (Euc sys.n_p))
    (hD_next_impl : sys.CollisionContractImplication N D_next)
    (hD_next_shift : ∀ (i : M) (k : ℕ), k ≤ N →
      sys.shiftedPos N step_t.x_star step_t.x_bar i k ∈ D_next i k) :
    sys.ContractDMPCStep N :=
  have hC_t : ValidConnectivityContracts N sys.r_com step_t.T step_t.p_tilde
      (ballConnectivityContract sys.r_com step_t.T step_t.p_tilde) :=
    ballConnectivityContract_valid fun _ _ hadj _ hk ↦
      step_t.hcompat.tree_compat hadj hk
  { x_t := fun i ↦ sys.f i (step_t.x_t i) (step_t.u_star i 0)
    p_tilde := sys.shiftedPos N step_t.x_star step_t.x_bar
    T := step_t.T
    D := D_next
    hT := step_t.hT
    hD_impl := hD_next_impl
    hcompat := sys.shifted_compatibleProposedTrajectory hN hC_t step_t.hfeas hD_next_shift
    x_star := fun i k ↦ shiftedState N (step_t.x_star i) (step_t.x_bar i) k
    u_star := fun i k ↦ shiftedInput N (step_t.u_star i) (step_t.u_bar i) k
    x_bar := step_t.x_bar
    u_bar := step_t.u_bar
    hfeas := fun i ↦ sys.shifted_localFHOCPFeasible hN hC_t step_t.hfeas hD_next_shift i }

/-- Optional adaptive contract-graph update at time $t + 1$
(Section III-D, p. 5, lines 968–974):
if $\mathcal{T}_{t+1}$ is chosen as any connected spanning subgraph whose edges are compatible
with the shifted proposed trajectories ($\|\tilde p_{i,k|t+1} - \tilde p_{j,k|t+1}\|_2 \le
r_{\mathrm{com}}$ for all $(i, j) \in \mathcal{E}_{\mathcal{T}}(t+1)$ and $k \in \mathbb{N}_0^N$),
then the shifted candidate remains compatible with $\mathcal{T}_{t+1}$ and feasible for the local
FHOCPs at time $t + 1$. -/
noncomputable def ContractDMPCStep.nextStepWithGraphUpdate
    {N : ℕ} (hN : 0 < N)
    (step_t : sys.ContractDMPCStep N)
    (T_next : SimpleGraph M) (hT_next : T_next.Connected)
    (hT_next_compat : ∀ (i j : M), T_next.Adj i j → ∀ k : ℕ, k ≤ N →
      ‖sys.shiftedPos N step_t.x_star step_t.x_bar i k -
        sys.shiftedPos N step_t.x_star step_t.x_bar j k‖ ≤ sys.r_com)
    (D_next : M → ℕ → Set (Euc sys.n_p))
    (hD_next_impl : sys.CollisionContractImplication N D_next)
    (hD_next_shift : ∀ (i : M) (k : ℕ), k ≤ N →
      sys.shiftedPos N step_t.x_star step_t.x_bar i k ∈ D_next i k) :
    sys.ContractDMPCStep N :=
  have hvalid_next : ValidConnectivityContracts N sys.r_com T_next
      (sys.shiftedPos N step_t.x_star step_t.x_bar)
      (ballConnectivityContract sys.r_com T_next (sys.shiftedPos N step_t.x_star step_t.x_bar)) :=
    ballConnectivityContract_valid hT_next_compat
  { x_t := fun i ↦ sys.f i (step_t.x_t i) (step_t.u_star i 0)
    p_tilde := sys.shiftedPos N step_t.x_star step_t.x_bar
    T := T_next
    D := D_next
    hT := hT_next
    hD_impl := hD_next_impl
    hcompat := ⟨{
      x_tilde := fun i k ↦ shiftedState N (step_t.x_star i) (step_t.x_bar i) k
      u_tilde := fun i k ↦ shiftedInput N (step_t.u_star i) (step_t.u_bar i) k
      init := fun i ↦ (step_t.hfeas i).shiftedState_zero hN
      dyn := fun i _ hk ↦ (step_t.hfeas i).shiftedState_dyn hk
      input_mem := fun i k _ ↦ (step_t.hfeas i).shiftedInput_mem k
      state_mem := fun i _ hk ↦ (step_t.hfeas i).shiftedState_mem hk
      pos_eq := fun _ _ _ ↦ rfl
      collision_mem := hD_next_shift
      tree_compat := hT_next_compat
    }⟩
    x_star := fun i k ↦ shiftedState N (step_t.x_star i) (step_t.x_bar i) k
    u_star := fun i k ↦ shiftedInput N (step_t.u_star i) (step_t.u_bar i) k
    x_bar := step_t.x_bar
    u_bar := step_t.u_bar
    hfeas := fun i ↦ {
      init := (step_t.hfeas i).shiftedState_zero hN
      dyn := fun _ hk ↦ (step_t.hfeas i).shiftedState_dyn hk
      state_mem := fun _ hk ↦ (step_t.hfeas i).shiftedState_mem hk
      input_mem := fun k _ ↦ (step_t.hfeas i).shiftedInput_mem k
      collision_mem := fun k hk ↦ hD_next_shift i k hk
      connectivity_mem := fun k hk ↦ hvalid_next.proposed_mem i k hk
      terminal_eq := shiftedState_self N (step_t.x_star i) (step_t.x_bar i)
      terminal_ss := (step_t.hfeas i).terminal_ss
      terminal_state_mem := (step_t.hfeas i).terminal_state_mem
      terminal_input_mem := (step_t.hfeas i).terminal_input_mem
    } }

/-- Canonical shifted collision-avoidance contract update
$\mathcal{D}_{i,k|t+1} := \mathcal{D}_{i,\min(k+1, N)|t}$, which shifts the time-$t$ collision
contracts by one step and repeats the terminal collision contract $\mathcal{D}_{i,N|t}$ at step
$k = N$. -/
def shiftedCollisionContract (N : ℕ) (D : M → ℕ → Set (Euc sys.n_p))
    (i : M) (k : ℕ) : Set (Euc sys.n_p) :=
  D i (if k < N then k + 1 else N)

/-- If $\mathcal{D}$ satisfies the collision-avoidance implication (Equation 14) over horizon $N$,
then `shiftedCollisionContract N D` also satisfies Equation 14 over horizon $N$. -/
theorem CollisionContractImplication.shifted
    {sys : SwarmSystem M} {N : ℕ} {D : M → ℕ → Set (Euc sys.n_p)}
    (hD : sys.CollisionContractImplication N D) :
    sys.CollisionContractImplication N (sys.shiftedCollisionContract N D) := by
  intro k _ x hmem
  have hle : (if k < N then k + 1 else N) ≤ N := by
    split_ifs <;> omega
  exact hD (if k < N then k + 1 else N) hle x hmem

/-- For any feasible solution of agent $i$'s local FHOCP at time $t$, the shifted proposed
positions $\tilde p_{i,k|t+1} = C_i \tilde x_{i,k|t+1}$ lie inside
`shiftedCollisionContract N D i k` for all $k \le N$. -/
theorem LocalFHOCPFeasible.shiftedPos_mem_shiftedCollisionContract
    {sys : SwarmSystem M} {N : ℕ} {i : M} {x_it : Euc (sys.n i)}
    {D C : M → ℕ → Set (Euc sys.n_p)}
    {x_star : ∀ i : M, ℕ → Euc (sys.n i)}
    {u_star : ∀ i : M, ℕ → Euc (sys.m i)}
    {x_bar : ∀ i : M, Euc (sys.n i)}
    {u_bar : ∀ i : M, Euc (sys.m i)}
    (hfeas : sys.LocalFHOCPFeasible N i x_it (D i) (C i)
      (x_star i) (u_star i) (x_bar i) (u_bar i))
    {k : ℕ} (hk : k ≤ N) :
    sys.shiftedPos N x_star x_bar i k ∈ sys.shiftedCollisionContract N D i k := by
  rw [shiftedPos_def]
  dsimp [shiftedCollisionContract]
  by_cases hlt : k < N
  · simp only [hlt, ↓reduceIte, shiftedState_of_lt _ _ hlt]
    exact hfeas.collision_mem (k + 1) (Nat.succ_le_of_lt hlt)
  · simp only [hlt, ↓reduceIte]
    have heq : k = N := by omega
    rw [heq, shiftedState_self, ← hfeas.terminal_eq]
    exact hfeas.collision_mem N (le_refl N)

/-- A valid recursive collision-contract update operator at horizon $N$: given the current
collision contract family `D` satisfying Equation 14 and the shifted proposed trajectory `p_next`
satisfying `p_next i k ∈ shiftedCollisionContract N D i k`, produces the next collision contract
family `D_next` at time $t + 1$ satisfying Equation 14 and containing `p_next`. -/
structure RecursiveCollisionContractUpdate (N : ℕ) where
  /-- Maps the previous collision contract family and shifted proposed trajectory to the next
  collision contract family $\mathcal{D}_{t+1}$. -/
  update : (M → ℕ → Set (Euc sys.n_p)) → (M → ℕ → Euc sys.n_p) → (M → ℕ → Set (Euc sys.n_p))
  /-- Preserves the collision-avoidance implication (Equation 14). -/
  update_implication : ∀ D p_next,
    sys.CollisionContractImplication N D →
    (∀ (i : M) (k : ℕ), k ≤ N → p_next i k ∈ sys.shiftedCollisionContract N D i k) →
    sys.CollisionContractImplication N (update D p_next)
  /-- Contains the shifted proposed positions at time $t + 1$ (Section III-C, lines 835–836). -/
  update_mem : ∀ D p_next,
    sys.CollisionContractImplication N D →
    (∀ (i : M) (k : ℕ), k ≤ N → p_next i k ∈ sys.shiftedCollisionContract N D i k) →
    ∀ (i : M) (k : ℕ), k ≤ N → p_next i k ∈ update D p_next i k

/-- The canonical shifted collision-contract update rule
$\mathcal{D}_{i,k|t+1} := \mathcal{D}_{i,\min(k+1, N)|t}$ as a
`RecursiveCollisionContractUpdate`. -/
def canonicalCollisionContractUpdate (N : ℕ) :
    sys.RecursiveCollisionContractUpdate N where
  update D _ := sys.shiftedCollisionContract N D
  update_implication _ _ hD _ := hD.shifted
  update_mem _ _ _ hmem i k hk := hmem i k hk

@[simp]
theorem canonicalCollisionContractUpdate_update (N : ℕ)
    (D : M → ℕ → Set (Euc sys.n_p)) (p_next : M → ℕ → Euc sys.n_p) :
    (sys.canonicalCollisionContractUpdate N).update D p_next =
      sys.shiftedCollisionContract N D := rfl

/-- A decentralized per-agent local FHOCP solver at horizon $N$ (Algorithm 1, line 6):
whenever agent $i$'s local FHOCP (Equations 28a–28j) from state $x_{i,t}$ with collision contracts
$\mathcal{D}_i$ and connectivity contracts $\mathcal{C}_i$ is feasible, `solver i` returns a
feasible (e.g., optimal) local solution $(x^\star_i, u^\star_i, \bar x^\star_i, \bar u^\star_i)$.
Because `solver` depends only on agent $i$'s local state and local contract sets, agents solve
their local FHOCPs independently in parallel. -/
abbrev LocalFHOCPSolver (N : ℕ) :=
  ∀ (i : M) (x_it : Euc (sys.n i)) (D_i C_i : ℕ → Set (Euc sys.n_p)),
    (∃ x_i u_i x_bar_i u_bar_i,
      sys.LocalFHOCPFeasible N i x_it D_i C_i x_i u_i x_bar_i u_bar_i) →
    {sol : (ℕ → Euc (sys.n i)) × (ℕ → Euc (sys.m i)) × Euc (sys.n i) × Euc (sys.m i) //
      sys.LocalFHOCPFeasible N i x_it D_i C_i sol.1 sol.2.1 sol.2.2.1 sol.2.2.2}

/-- A compatible contract-graph update rule at horizon $N$ (Section III-D, lines 966–974):
given a connected contract graph $\mathcal{T}_t$ compatible with the shifted proposed position
trajectories $\tilde p_{0:N|t+1}$, selects a connected contract graph $\mathcal{T}_{t+1}$ whose
edges remain within communication radius $r_{\mathrm{com}}$ along $\tilde p_{0:N|t+1}$. -/
abbrev CompatibleGraphUpdate (N : ℕ) :=
  ∀ (T : SimpleGraph M) (p_next : M → ℕ → Euc sys.n_p),
    T.Connected →
    (∀ i j : M, T.Adj i j → ∀ k ≤ N, ‖p_next i k - p_next j k‖ ≤ sys.r_com) →
    {T_next : SimpleGraph M //
      T_next.Connected ∧
      ∀ i j : M, T_next.Adj i j → ∀ k ≤ N, ‖p_next i k - p_next j k‖ ≤ sys.r_com}

/-- The fixed-graph retention rule $\mathcal{T}_{t+1} = \mathcal{T}_t$ used in Algorithm 1
(`\label{alg:contract_dmpc}`, line 8) and the proof of Theorem 1 (line 913). -/
def retainGraphUpdate (N : ℕ) : sys.CompatibleGraphUpdate N :=
  fun T _ hT hcompat ↦ ⟨T, hT, hcompat⟩

/-- One genuine receding-horizon closed-loop step of **Algorithm 1**
with optional adaptive graph update `graphUpd`, recursive collision-contract update `upd`, and
arbitrary decentralized local FHOCP re-optimization `solver`:
1. Apply $u_i(t) = u^\star_{i,0|t}$ to advance $x_i(t+1) = f_i(x_i(t), u^\star_{i,0|t})$.
2. Build shifted proposed positions $\tilde p_{i,k|t+1} = C_i \tilde x_{i,k|t+1}$ (Equations 29–30).
3. Update the contract graph $\mathcal{T}_{t+1}$ via `graphUpd` (e.g., $\mathcal{T}_{t+1} =
   \mathcal{T}_t$ via `retainGraphUpdate`).
4. Update the collision contracts $\mathcal{D}_{t+1} = \mathrm{upd}(\mathcal{D}_t,
   \tilde p_{t+1})$.
5. Construct connectivity contracts $\mathcal{C}_{i,k|t+1}$ via Equations 23–24
   (`ballConnectivityContract`).
6. Re-solve every agent $i$'s local FHOCP (Equation 28) independently via `solver i`, using the
   shifted candidate to certify feasibility. -/
noncomputable def ContractDMPCStep.nextClosedLoopStep
    {N : ℕ} (hN : 0 < N)
    (step_t : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (graphUpd : sys.CompatibleGraphUpdate N)
    (solver : sys.LocalFHOCPSolver N) :
    sys.ContractDMPCStep N :=
  let p_next := sys.shiftedPos N step_t.x_star step_t.x_bar
  have hC_t : ValidConnectivityContracts N sys.r_com step_t.T step_t.p_tilde
      (ballConnectivityContract sys.r_com step_t.T step_t.p_tilde) :=
    ballConnectivityContract_valid fun _ _ hadj _ hk ↦
      step_t.hcompat.tree_compat hadj hk
  have hshift_tree : ∀ i j : M, step_t.T.Adj i j → ∀ k ≤ N,
      ‖p_next i k - p_next j k‖ ≤ sys.r_com :=
    fun _ _ hadj _ hk ↦ sys.shiftedPos_tree_compat hC_t step_t.hfeas hadj hk
  let T_pair := graphUpd step_t.T p_next step_t.hT hshift_tree
  have hshift_mem : ∀ (i : M) (k : ℕ), k ≤ N →
      p_next i k ∈ sys.shiftedCollisionContract N step_t.D i k :=
    fun i _ hk ↦ (step_t.hfeas i).shiftedPos_mem_shiftedCollisionContract hk
  let D_next := upd.update step_t.D p_next
  have hD_next_impl := upd.update_implication step_t.D p_next step_t.hD_impl hshift_mem
  have hD_next_shift := upd.update_mem step_t.D p_next step_t.hD_impl hshift_mem
  let cand := step_t.nextStepWithGraphUpdate sys hN
    T_pair.1 T_pair.2.1 T_pair.2.2 D_next hD_next_impl hD_next_shift
  let sol := fun i ↦
    solver i (cand.x_t i) (D_next i)
      (ballConnectivityContract sys.r_com T_pair.1 p_next i)
      ⟨cand.x_star i, cand.u_star i, cand.x_bar i, cand.u_bar i, cand.hfeas i⟩
  { x_t := cand.x_t
    p_tilde := cand.p_tilde
    T := cand.T
    D := cand.D
    hT := cand.hT
    hD_impl := cand.hD_impl
    hcompat := cand.hcompat
    x_star := fun i ↦ (sol i).1.1
    u_star := fun i ↦ (sol i).1.2.1
    x_bar := fun i ↦ (sol i).1.2.2.1
    u_bar := fun i ↦ (sol i).1.2.2.2
    hfeas := fun i ↦ (sol i).2 }

/-- Recursive receding-horizon closed-loop execution trace of contract-based DMPC over all
discrete time steps $t \in \mathbb{N}$, parameterized by initial configuration `step₀`,
collision-contract update rule `upd`, compatible contract-graph update rule `graphUpd`, and
decentralized local FHOCP solver `solver` (Theorem 1 & Section III-D). -/
noncomputable def contractDMPCClosedLoopTrace
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (graphUpd : sys.CompatibleGraphUpdate N)
    (solver : sys.LocalFHOCPSolver N) :
    ℕ → sys.ContractDMPCStep N
  | 0 => step₀
  | t + 1 =>
      (contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).nextClosedLoopStep
        sys hN upd graphUpd solver

/-- Closed-loop execution trace of **Algorithm 1** with fixed
retained contract graph $\mathcal{T}_{t+1} = \mathcal{T}_t$ and arbitrary per-step decentralized
local FHOCP re-optimization `solver`. -/
noncomputable def algorithm1Trace
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (solver : sys.LocalFHOCPSolver N) :
    ℕ → sys.ContractDMPCStep N :=
  sys.contractDMPCClosedLoopTrace hN step₀ upd (sys.retainGraphUpdate N) solver

theorem algorithm1Trace_apply
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (solver : sys.LocalFHOCPSolver N) (t : ℕ) :
    sys.algorithm1Trace hN step₀ upd solver t =
      sys.contractDMPCClosedLoopTrace hN step₀ upd (sys.retainGraphUpdate N) solver t := rfl

/-- At time $t = 0$, `contractDMPCClosedLoopTrace` starts at `step₀`. -/
@[simp]
theorem contractDMPCClosedLoopTrace_zero
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (graphUpd : sys.CompatibleGraphUpdate N)
    (solver : sys.LocalFHOCPSolver N) :
    sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver 0 = step₀ := rfl

/-- At time $t + 1$, the closed-loop state of `contractDMPCClosedLoopTrace` evolves by applying
$u_i(t) = u^\star_{i,0|t}$ (Algorithm 1, line 7). -/
@[simp]
theorem contractDMPCClosedLoopTrace_succ_x_t
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (graphUpd : sys.CompatibleGraphUpdate N)
    (solver : sys.LocalFHOCPSolver N) (t : ℕ) (i : M) :
    (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver (t + 1)).x_t i =
      sys.f i ((sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_t i)
        ((sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).u_star i 0) := rfl

/-- At time $t + 1$, the proposed position trajectory of `contractDMPCClosedLoopTrace` is the
shifted position trajectory $\tilde p_{i,k|t+1} = C_i \tilde x_{i,k|t+1}$
(Equations 29–30, Algorithm 1, line 8). -/
@[simp]
theorem contractDMPCClosedLoopTrace_succ_p_tilde
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (graphUpd : sys.CompatibleGraphUpdate N)
    (solver : sys.LocalFHOCPSolver N) (t : ℕ) :
    (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver (t + 1)).p_tilde =
      sys.shiftedPos N
        (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_star
        (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_bar := rfl

/-- At time $t + 1$, the collision-avoidance contracts of `contractDMPCClosedLoopTrace` are
computed by the recursive update operator `upd` (Algorithm 1, line 5). -/
@[simp]
theorem contractDMPCClosedLoopTrace_succ_D
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (graphUpd : sys.CompatibleGraphUpdate N)
    (solver : sys.LocalFHOCPSolver N) (t : ℕ) :
    (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver (t + 1)).D =
      upd.update
        (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).D
        (sys.shiftedPos N
          (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_star
          (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_bar) := rfl

/-- At time $t + 1$, the contract graph $\mathcal{T}_{t+1}$ of `contractDMPCClosedLoopTrace` is
selected by `graphUpd` (Algorithm 1, line 8 / Section III-D). -/
theorem contractDMPCClosedLoopTrace_succ_T
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (graphUpd : sys.CompatibleGraphUpdate N)
    (solver : sys.LocalFHOCPSolver N) (t : ℕ) :
    ∃ (hT : (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).T.Connected)
      (hcompat : ∀ i j : M,
        (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).T.Adj i j →
        ∀ k ≤ N,
          ‖sys.shiftedPos N
            (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_star
            (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_bar i k -
          sys.shiftedPos N
            (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_star
            (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_bar j k‖ ≤
            sys.r_com),
      (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver (t + 1)).T =
        (graphUpd
          (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).T
          (sys.shiftedPos N
            (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_star
            (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t).x_bar)
          hT hcompat).1 := by
  let prev := sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t
  have hC_t : ValidConnectivityContracts N sys.r_com prev.T prev.p_tilde
      (ballConnectivityContract sys.r_com prev.T prev.p_tilde) :=
    ballConnectivityContract_valid fun _ _ hadj _ hk ↦ prev.hcompat.tree_compat hadj hk
  exact ⟨prev.hT, fun _ _ hadj _ hk ↦ sys.shiftedPos_tree_compat hC_t prev.hfeas hadj hk, rfl⟩

/-- At time $t + 1$, every agent $i$'s local FHOCP solution
`(x_star i, u_star i, x_bar i, u_bar i)` in `contractDMPCClosedLoopTrace` is precisely the
solution returned by `solver i` on agent $i$'s updated state $x_i(t+1)$ and updated contracts
`D_{i,t+1}` and `C_{i,t+1}` (Algorithm 1, line 6). -/
theorem contractDMPCClosedLoopTrace_succ_sol
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (graphUpd : sys.CompatibleGraphUpdate N)
    (solver : sys.LocalFHOCPSolver N) (t : ℕ) (i : M) :
    let next := sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver (t + 1)
    let C_next := ballConnectivityContract sys.r_com next.T next.p_tilde i
    ∃ hfeas_ex : ∃ x_i u_i x_bar_i u_bar_i,
        sys.LocalFHOCPFeasible N i (next.x_t i) (next.D i) C_next x_i u_i x_bar_i u_bar_i,
      (next.x_star i, next.u_star i, next.x_bar i, next.u_bar i) =
        (solver i (next.x_t i) (next.D i) C_next hfeas_ex).1 := by
  let prev := sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver t
  let next := sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver (t + 1)
  have hC_t : ValidConnectivityContracts N sys.r_com prev.T prev.p_tilde
      (ballConnectivityContract sys.r_com prev.T prev.p_tilde) :=
    ballConnectivityContract_valid fun _ _ hadj _ hk ↦ prev.hcompat.tree_compat hadj hk
  have hshift_tree : ∀ a b : M, prev.T.Adj a b → ∀ k ≤ N,
      ‖sys.shiftedPos N prev.x_star prev.x_bar a k -
        sys.shiftedPos N prev.x_star prev.x_bar b k‖ ≤ sys.r_com :=
    fun _ _ hadj _ hk ↦ sys.shiftedPos_tree_compat hC_t prev.hfeas hadj hk
  let T_pair := graphUpd prev.T (sys.shiftedPos N prev.x_star prev.x_bar) prev.hT hshift_tree
  have hshift_mem : ∀ (a : M) (k : ℕ), k ≤ N →
      sys.shiftedPos N prev.x_star prev.x_bar a k ∈
        sys.shiftedCollisionContract N prev.D a k :=
    fun a _ hk ↦ (prev.hfeas a).shiftedPos_mem_shiftedCollisionContract hk
  let D_next := upd.update prev.D (sys.shiftedPos N prev.x_star prev.x_bar)
  have hD_next_impl := upd.update_implication prev.D _ prev.hD_impl hshift_mem
  have hD_next_shift := upd.update_mem prev.D _ prev.hD_impl hshift_mem
  let cand := prev.nextStepWithGraphUpdate sys hN
    T_pair.1 T_pair.2.1 T_pair.2.2 D_next hD_next_impl hD_next_shift
  exact ⟨⟨cand.x_star i, cand.u_star i, cand.x_bar i, cand.u_bar i, cand.hfeas i⟩, rfl⟩

/-- In `algorithm1Trace`, the contract graph is retained at every step:
$\mathcal{T}_t = \mathcal{T}_0$ for all $t \in \mathbb{N}$ (Algorithm 1, line 8). -/
@[simp]
theorem algorithm1Trace_T
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (solver : sys.LocalFHOCPSolver N) (t : ℕ) :
    (sys.algorithm1Trace hN step₀ upd solver t).T = step₀.T := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- Warm-start-only specialization of `algorithm1Trace` (shifting the $t = 0$ solution forward
without re-optimization at $t \ge 1$). -/
noncomputable def contractDMPCTrace
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N) :
    ℕ → sys.ContractDMPCStep N
  | 0 => step₀
  | t + 1 =>
      let prev := contractDMPCTrace hN step₀ upd t
      let p_next := sys.shiftedPos N prev.x_star prev.x_bar
      have hshift_mem : ∀ (i : M) (k : ℕ), k ≤ N →
          p_next i k ∈ sys.shiftedCollisionContract N prev.D i k :=
        fun i _ hk ↦ (prev.hfeas i).shiftedPos_mem_shiftedCollisionContract hk
      prev.nextStep sys hN (upd.update prev.D p_next)
        (upd.update_implication prev.D p_next prev.hD_impl hshift_mem)
        (upd.update_mem prev.D p_next prev.hD_impl hshift_mem)

/-- Construct the initial $t = 0$ `ContractDMPCStep` directly from unbundled Algorithm 1 /
Theorem 1 initial hypotheses by invoking the decentralized `solver` at $t = 0$. -/
noncomputable def ContractDMPCStep.ofInitial {N : ℕ}
    (x₀ : ∀ i : M, Euc (sys.n i))
    (p_tilde₀ : M → ℕ → Euc sys.n_p)
    (T₀ : SimpleGraph M) (D₀ : M → ℕ → Set (Euc sys.n_p))
    (hT₀ : T₀.Connected)
    (hD₀ : sys.CollisionContractImplication N D₀)
    (hcompat₀ : sys.CompatibleProposedTrajectory N x₀ D₀ T₀ p_tilde₀)
    (hfeas₀ : ∀ i : M, ∃ x_i u_i x_bar_i u_bar_i,
      sys.LocalFHOCPFeasible N i (x₀ i) (D₀ i)
        (ballConnectivityContract sys.r_com T₀ p_tilde₀ i)
        x_i u_i x_bar_i u_bar_i)
    (solver : sys.LocalFHOCPSolver N) :
    sys.ContractDMPCStep N :=
  let sol := fun i ↦ solver i (x₀ i) (D₀ i)
    (ballConnectivityContract sys.r_com T₀ p_tilde₀ i) (hfeas₀ i)
  { x_t := x₀
    p_tilde := p_tilde₀
    T := T₀
    D := D₀
    hT := hT₀
    hD_impl := hD₀
    hcompat := hcompat₀
    x_star := fun i ↦ (sol i).1.1
    u_star := fun i ↦ (sol i).1.2.1
    x_bar := fun i ↦ (sol i).1.2.2.1
    u_bar := fun i ↦ (sol i).1.2.2.2
    hfeas := fun i ↦ (sol i).2 }

/-- Full closed-loop recursive feasibility, constraint satisfaction, rollout agreement, and
connected spanning-subgraph guarantees along a contract-based DMPC trace `trace`
(Theorem 1). -/
abbrev ClosedLoopGuarantees [Fintype M] (N : ℕ)
    (trace : ℕ → sys.ContractDMPCStep N) : Prop :=
  let x_cl : ℕ → ∀ i : M, Euc (sys.n i) := fun t ↦ (trace t).x_t
  let u_cl : ℕ → ∀ i : M, Euc (sys.m i) := fun t i ↦ (trace t).u_star i 0
  ∀ t : ℕ,
    (trace t).T.Connected ∧
    (trace t).T ≤ commGraph sys.r_com (sys.jointPos (x_cl t)) ∧
    sys.CompatibleProposedTrajectory N (x_cl t) (trace t).D (trace t).T (trace t).p_tilde ∧
    ValidConnectivityContracts N sys.r_com (trace t).T (trace t).p_tilde
      (ballConnectivityContract sys.r_com (trace t).T (trace t).p_tilde) ∧
    (∀ i : M,
      sys.LocalFHOCPFeasible N i (x_cl t i) ((trace t).D i)
        (ballConnectivityContract sys.r_com (trace t).T (trace t).p_tilde i)
        ((trace t).x_star i) ((trace t).u_star i) ((trace t).x_bar i) ((trace t).u_bar i)) ∧
    (∀ i : M, x_cl (t + 1) i = sys.f i (x_cl t i) (u_cl t i)) ∧
    (∀ i : M, x_cl t i = sys.agentStateRollout i ((trace 0).x_t i) (fun s ↦ u_cl s i) t) ∧
    sys.SatisfiesLocalConstraints (x_cl t) (u_cl t) ∧
    sys.SatisfiesCollisionConstraint (sys.jointPos (x_cl t)) ∧
    0 < fiedlerEigenvalue sys.r_com (sys.jointPos (x_cl t))

/-- **Theorem 1 (General Closed-Loop Recursive Feasibility with Re-Optimization and Optional
Adaptive Graph Updates)** (`\label{thm:recursive_feasibility}`, Section III-C, lines 829–944;
Section III-D, lines 968–974):
For any valid initial configuration `step₀`, recursive collision-contract update `upd`, compatible
connected-graph update `graphUpd`, and decentralized local FHOCP solver `solver`, along
`trace := sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver` we have for all
$t \in \mathbb{N}$: connectedness and communication-subgraph inclusion of $\mathcal{T}_t$,
Definition 1 & 2 validity, local FHOCP recursive feasibility, closed-loop dynamics and rollout
agreement, local constraints (Eq. 4), collision avoidance (Eq. 5), and Fiedler connectivity
$\lambda_2(L(p(t))) > 0$ (Eq. 10). -/
theorem thm_recursive_feasibility_closedLoop [Fintype M] [Nontrivial M]
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (graphUpd : sys.CompatibleGraphUpdate N)
    (solver : sys.LocalFHOCPSolver N) :
    sys.ClosedLoopGuarantees N
      (sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver) := by
  let trace := sys.contractDMPCClosedLoopTrace hN step₀ upd graphUpd solver
  let x_cl : ℕ → ∀ i : M, Euc (sys.n i) := fun t ↦ (trace t).x_t
  let u_cl : ℕ → ∀ i : M, Euc (sys.m i) := fun t i ↦ (trace t).u_star i 0
  have hstep_dyn : ∀ (s : ℕ) (i : M), x_cl (s + 1) i = sys.f i (x_cl s i) (u_cl s i) :=
    fun s i ↦ sys.contractDMPCClosedLoopTrace_succ_x_t hN step₀ upd graphUpd solver s i
  intro t
  have hvalid : ValidConnectivityContracts N sys.r_com (trace t).T (trace t).p_tilde
      (ballConnectivityContract sys.r_com (trace t).T (trace t).p_tilde) :=
    ballConnectivityContract_valid fun _ _ hadj _ hk ↦
      (trace t).hcompat.tree_compat hadj hk
  have hsub : (trace t).T ≤ commGraph sys.r_com (sys.jointPos (x_cl t)) := by
    refine hvalid.subgraph_commGraph (k := 0) (Nat.zero_le N) ?_
    intro i
    have hfi := (trace t).hfeas i
    rw [SwarmSystem.jointPos_apply]
    dsimp only [x_cl]
    rw [← hfi.init]
    exact hfi.connectivity_mem 0 (Nat.zero_le N)
  refine ⟨(trace t).hT, hsub, (trace t).hcompat, hvalid, (trace t).hfeas,
    fun i ↦ hstep_dyn t i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact PaperLib.Dynamics.eq_stateRollout_of_lt (x := fun s ↦ x_cl s i) (T := t) rfl
      (fun s _ ↦ hstep_dyn s i) (le_refl t)
  · intro i
    have hfi := (trace t).hfeas i
    dsimp only [x_cl, u_cl]
    rw [← hfi.init]
    exact ⟨hfi.state_mem 0 (Nat.zero_le N), hfi.input_mem 0 hN⟩
  · refine (trace t).hD_impl.satisfiesCollisionConstraint (k := 0) (Nat.zero_le N) ?_
    intro i
    have hfi := (trace t).hfeas i
    dsimp only [x_cl]
    rw [← hfi.init]
    exact hfi.collision_mem 0 (Nat.zero_le N)
  · exact fiedlerEigenvalue_pos_of_connected_subgraph (trace t).hT hsub

/-- **Theorem 1 (Unbundled Initial-Hypotheses Entry Point)** (`\label{thm:recursive_feasibility}`,
Section III-C, lines 829–944; Algorithm 1, lines 994–1011):
Direct 1-to-1 statement of Theorem 1 taking unbundled $t = 0$ hypotheses (connected $\mathcal{T}_0$,
Equation 14 for $\mathcal{D}_0$, Definition 1 compatibility, and initial local FHOCP feasibility)
and invoking `solver` from $t = 0$ onward along `contractDMPCClosedLoopTrace`. -/
theorem thm_recursive_feasibility_of_initial [Fintype M] [Nontrivial M]
    {N : ℕ} (hN : 0 < N)
    (x₀ : ∀ i : M, Euc (sys.n i))
    (p_tilde₀ : M → ℕ → Euc sys.n_p)
    (T₀ : SimpleGraph M) (D₀ : M → ℕ → Set (Euc sys.n_p))
    (hT₀ : T₀.Connected)
    (hD₀ : sys.CollisionContractImplication N D₀)
    (hcompat₀ : sys.CompatibleProposedTrajectory N x₀ D₀ T₀ p_tilde₀)
    (hfeas₀ : ∀ i : M, ∃ x_i u_i x_bar_i u_bar_i,
      sys.LocalFHOCPFeasible N i (x₀ i) (D₀ i)
        (ballConnectivityContract sys.r_com T₀ p_tilde₀ i)
        x_i u_i x_bar_i u_bar_i)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (graphUpd : sys.CompatibleGraphUpdate N)
    (solver : sys.LocalFHOCPSolver N) :
    sys.ClosedLoopGuarantees N
      (sys.contractDMPCClosedLoopTrace hN
        (ContractDMPCStep.ofInitial sys x₀ p_tilde₀ T₀ D₀ hT₀ hD₀ hcompat₀ hfeas₀ solver)
        upd graphUpd solver) :=
  sys.thm_recursive_feasibility_closedLoop hN
    (ContractDMPCStep.ofInitial sys x₀ p_tilde₀ T₀ D₀ hT₀ hD₀ hcompat₀ hfeas₀ solver)
    upd graphUpd solver

/-- **Theorem 1 (Algorithm 1: Fixed-Graph Recursive Feasibility and Closed-Loop Guarantees)**
(`\label{thm:recursive_feasibility}`, Section III-C, lines 829–944; Algorithm 1, lines 994–1011):
Specializes `thm_recursive_feasibility_closedLoop` to Algorithm 1's fixed retained contract graph
$\mathcal{T}_{t+1} = \mathcal{T}_t$ (`algorithm1Trace`). -/
theorem thm_recursive_feasibility [Fintype M] [Nontrivial M]
    {N : ℕ} (hN : 0 < N)
    (step₀ : sys.ContractDMPCStep N)
    (upd : sys.RecursiveCollisionContractUpdate N)
    (solver : sys.LocalFHOCPSolver N) :
    sys.ClosedLoopGuarantees N (sys.algorithm1Trace hN step₀ upd solver) :=
  sys.thm_recursive_feasibility_closedLoop hN step₀ upd (sys.retainGraphUpdate N) solver

/-- One-step induction lemma underlying Theorem 1:
every feasible step $t$ satisfies the local constraints (Equation 4), collision avoidance
(Equation 5), and Fiedler-eigenvalue connectivity $\lambda_2(L(p(t))) > 0$ (Equation 10), and
guarantees that the local FHOCPs at time $t + 1$ possess a feasible solution for some connected
contract graph $\mathcal{T}_{t+1}$ (namely $\mathcal{T}_{t+1} = \mathcal{T}_t$). -/
theorem thm_recursive_feasibility_step [Fintype M] [Nontrivial M]
    {N : ℕ} (hN : 0 < N)
    (step_t : sys.ContractDMPCStep N)
    (D_next : M → ℕ → Set (Euc sys.n_p))
    (hD_next_impl : sys.CollisionContractImplication N D_next)
    (hD_next_shift : ∀ (i : M) (k : ℕ), k ≤ N →
      sys.shiftedPos N step_t.x_star step_t.x_bar i k ∈ D_next i k) :
    sys.SatisfiesLocalConstraints step_t.x_t (fun i ↦ step_t.u_star i 0) ∧
    sys.SatisfiesCollisionConstraint (sys.jointPos step_t.x_t) ∧
    0 < fiedlerEigenvalue sys.r_com (sys.jointPos step_t.x_t) ∧
    ∃ T_next : SimpleGraph M,
      T_next.Connected ∧
      sys.CompatibleProposedTrajectory N
        (fun i ↦ sys.f i (step_t.x_t i) (step_t.u_star i 0))
        D_next T_next (sys.shiftedPos N step_t.x_star step_t.x_bar) ∧
      ∀ i : M,
        ∃ (x_i : ℕ → Euc (sys.n i)) (u_i : ℕ → Euc (sys.m i))
          (x_bar_i : Euc (sys.n i)) (u_bar_i : Euc (sys.m i)),
          sys.LocalFHOCPFeasible N i
            (sys.f i (step_t.x_t i) (step_t.u_star i 0))
            (D_next i)
            (ballConnectivityContract sys.r_com T_next
              (sys.shiftedPos N step_t.x_star step_t.x_bar) i)
            x_i u_i x_bar_i u_bar_i := by
  have hvalid : ValidConnectivityContracts N sys.r_com step_t.T step_t.p_tilde
      (ballConnectivityContract sys.r_com step_t.T step_t.p_tilde) :=
    ballConnectivityContract_valid fun _ _ hadj _ hk ↦
      step_t.hcompat.tree_compat hadj hk
  let next := step_t.nextStep sys hN D_next hD_next_impl hD_next_shift
  refine ⟨?_, ?_, ?_, next.T, next.hT, next.hcompat, fun i ↦
    ⟨next.x_star i, next.u_star i, next.x_bar i, next.u_bar i, next.hfeas i⟩⟩
  · intro i
    have hfi := step_t.hfeas i
    rw [← hfi.init]
    exact ⟨hfi.state_mem 0 (Nat.zero_le N), hfi.input_mem 0 hN⟩
  · refine step_t.hD_impl.satisfiesCollisionConstraint (k := 0) (Nat.zero_le N) ?_
    intro i
    have hfi := step_t.hfeas i
    rw [← hfi.init]
    exact hfi.collision_mem 0 (Nat.zero_le N)
  · refine hvalid.fiedlerEigenvalue_pos step_t.hT (k := 0) (Nat.zero_le N) ?_
    intro i
    have hfi := step_t.hfeas i
    rw [SwarmSystem.jointPos_apply, ← hfi.init]
    exact hfi.connectivity_mem 0 (Nat.zero_le N)

end SwarmSystem

end Papers.arxiv_2609_19912
