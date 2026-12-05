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

public import Papers.arxiv_2609_19912.ConnectivityContracts

/-!
# Local FHOCP and Standard MPC Shift Operator

This module formalizes Section III-B (`\subsection{Local FHOCP}`,
Equations 27–28j) and the MPC shift construction (Equations 29–32) from Section III-C of
J. Geurts, D. Saccani, M. N. Zeilinger, and A. Carron, *"Distributed Model Predictive Control
with Connectivity-based Contracts"*, `arXiv:2609.19912v1`.

## Main declarations

- `SwarmSystem.localFHOCPCost`, `SwarmSystem.decomposedStageCost`,
  `SwarmSystem.decomposedTerminalCost`, `SwarmSystem.sum_localFHOCPCost_eq_centralizedCost`:
  additive cost decomposition (Equation 27) and sum identity with the centralized FHOCP cost.
- `SwarmSystem.LocalFHOCPFeasible`, `SwarmSystem.IsLocalFHOCPOptimal`,
  `SwarmSystem.centralizedFHOCPFeasible_of_localFHOCPFeasible`,
  `SwarmSystem.terminal_steadyState_position_translation`: local FHOCP (Equations 28a–28j),
  centralized feasibility bridge, and terminal steady-state translation under Assumption 1.
- `shiftedState`, `shiftedInput`, `SwarmSystem.shiftedPos`, `SwarmSystem.shiftedPos_tree_compat`,
  `SwarmSystem.shifted_compatibleProposedTrajectory`, `SwarmSystem.shifted_localFHOCPFeasible`:
  standard MPC shift operator (Equations 29–32) and one-step compatibility/feasibility lemmas.

## Source correspondence

- Section III-B, Equations 27–28j (`\label{eq:local_contract_fhocp}`, `main.tex:744–820`):
  `SwarmSystem.localFHOCPCost`, `SwarmSystem.sum_localFHOCPCost_eq_centralizedCost`,
  `SwarmSystem.LocalFHOCPFeasible`, `SwarmSystem.IsLocalFHOCPOptimal`,
  `SwarmSystem.centralizedFHOCPFeasible_of_localFHOCPFeasible`,
  `SwarmSystem.terminal_steadyState_position_translation`.
- Section III-C, Equations 29–32 (`\label{eq:shifted_state_1}`–`\label{eq:shifted_input_2}`,
  `main.tex:855–914`): `shiftedState`, `shiftedInput`, `SwarmSystem.shiftedPos`,
  `SwarmSystem.shiftedPos_tree_compat`, `SwarmSystem.shifted_compatibleProposedTrajectory`,
  `SwarmSystem.shifted_localFHOCPFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19912

open Matrix SimpleGraph Metric Set
open scoped BigOperators

variable {M : Type*}

/-! ## Section III-B: Local FHOCP (Equations 27–28j) -/

namespace SwarmSystem

variable (sys : SwarmSystem M)

/-- Agent $i$'s local finite-horizon objective cost
(Equation 28a):
$\sum_{k=0}^{N-1} \ell_i(x_{i,k|t}, u_{i,k|t}) + \ell_{f,i}(\bar x_{i|t})$. -/
def localFHOCPCost (N : ℕ) (i : M)
    (ℓ_i : Euc (sys.n i) → Euc (sys.m i) → ℝ)
    (ℓ_fi : Euc (sys.n i) → ℝ)
    (x_i : ℕ → Euc (sys.n i))
    (u_i : ℕ → Euc (sys.m i))
    (x_bar_i : Euc (sys.n i)) : ℝ :=
  (∑ k ∈ Finset.range N, ℓ_i (x_i k) (u_i k)) + ℓ_fi x_bar_i

/-- Additively decomposed swarm stage cost
$\ell(x, u) = \sum_{i \in \mathcal{M}} \ell_i(x_i, u_i)$ (Section III-B, Equation 27). -/
def decomposedStageCost [Fintype M]
    (ℓ_loc : ∀ i : M, Euc (sys.n i) → Euc (sys.m i) → ℝ)
    (x : ∀ i : M, Euc (sys.n i)) (u : ∀ i : M, Euc (sys.m i)) : ℝ :=
  ∑ i : M, ℓ_loc i (x i) (u i)

/-- Additively decomposed swarm terminal cost
$\ell_f(x) = \sum_{i \in \mathcal{M}} \ell_{f,i}(x_i)$ (Section III-B, Equation 27). -/
def decomposedTerminalCost [Fintype M]
    (ℓ_f_loc : ∀ i : M, Euc (sys.n i) → ℝ)
    (x : ∀ i : M, Euc (sys.n i)) : ℝ :=
  ∑ i : M, ℓ_f_loc i (x i)

/-- Under the additive cost decomposition (Equation 27) and the terminal equality constraint
$x_{i,N|t} = \bar x_{i|t}$ (Equation 28h), the sum of the local FHOCP objectives across all agents
$i \in \mathcal{M}$ equals the centralized FHOCP cost (Equation 11a). -/
theorem sum_localFHOCPCost_eq_centralizedCost [Fintype M] (N : ℕ)
    (ℓ_loc : ∀ i : M, Euc (sys.n i) → Euc (sys.m i) → ℝ)
    (ℓ_f_loc : ∀ i : M, Euc (sys.n i) → ℝ)
    (x_pred : ℕ → ∀ i : M, Euc (sys.n i))
    (u_pred : ℕ → ∀ i : M, Euc (sys.m i))
    (x_bar : ∀ i : M, Euc (sys.n i))
    (hterm : ∀ i : M, x_pred N i = x_bar i) :
    (∑ i : M, sys.localFHOCPCost N i (ℓ_loc i) (ℓ_f_loc i)
      (fun k ↦ x_pred k i) (fun k ↦ u_pred k i) (x_bar i)) =
      sys.centralizedCost N (sys.decomposedStageCost ℓ_loc)
        (sys.decomposedTerminalCost ℓ_f_loc) x_pred u_pred := by
  simp only [localFHOCPCost, centralizedCost_def, decomposedStageCost, decomposedTerminalCost,
    Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm i]

/-- **Local FHOCP Feasibility** for agent $i \in \mathcal{M}$ at time $t$
(Section III-B, Equations 28b–28j):
given agent $i$'s current state $x_{i,t} = x_i(t)$, collision contracts $\mathcal{D}_{i,k|t}$, and
connectivity contracts $\mathcal{C}_{i,k|t}$, a local candidate solution
$(\{x_{i,k|t}\}_{k=0}^N, \{u_{i,k|t}\}_{k=0}^{N-1}, \bar x_{i|t}, \bar u_{i|t})$ satisfies:
- `(init)` Equation 28b: $x_{i,0|t} = x_i(t)$,
- `(dyn)` Equation 28c:
  $x_{i,k+1|t} = f_i(x_{i,k|t}, u_{i,k|t})$ for all $k \in \mathbb{N}_0^{N-1}$,
- `(state_mem)` Equation 28d:
  $x_{i,k|t} \in \mathcal{X}_i$ for all $k \in \mathbb{N}_0^N$,
- `(input_mem)` Equation 28e:
  $u_{i,k|t} \in \mathcal{U}_i$ for all $k \in \mathbb{N}_0^{N-1}$,
- `(collision_mem)` Equation 28f:
  $C_i x_{i,k|t} \in \mathcal{D}_{i,k|t}$ for all $k \in \mathbb{N}_0^N$,
- `(connectivity_mem)` Equation 28g:
  $C_i x_{i,k|t} \in \mathcal{C}_{i,k|t}$ for all $k \in \mathbb{N}_0^N$,
- `(terminal_eq)` Equation 28h:
  $x_{i,N|t} = \bar x_{i|t}$,
- `(terminal_ss)` Equation 28i:
  $\bar x_{i|t} = f_i(\bar x_{i|t}, \bar u_{i|t})$,
- `(terminal_state_mem)` and `(terminal_input_mem)` Equation 28j:
  $\bar x_{i|t} \in \mathcal{X}_i$ and $\bar u_{i|t} \in \mathcal{U}_i$. -/
structure LocalFHOCPFeasible (N : ℕ) (i : M) (x_it : Euc (sys.n i))
    (D_i C_i : ℕ → Set (Euc sys.n_p))
    (x_i : ℕ → Euc (sys.n i)) (u_i : ℕ → Euc (sys.m i))
    (x_bar_i : Euc (sys.n i)) (u_bar_i : Euc (sys.m i)) : Prop where
  /-- Equation 28b: $x_{i,0|t} = x_i(t)$. -/
  init : x_i 0 = x_it
  /-- Equation 28c:
  $x_{i,k+1|t} = f_i(x_{i,k|t}, u_{i,k|t})$ for $k < N$. -/
  dyn : ∀ k : ℕ, k < N → x_i (k + 1) = sys.f i (x_i k) (u_i k)
  /-- Equation 28d:
  $x_{i,k|t} \in \mathcal{X}_i$ for $k \le N$. -/
  state_mem : ∀ k : ℕ, k ≤ N → x_i k ∈ sys.X i
  /-- Equation 28e:
  $u_{i,k|t} \in \mathcal{U}_i$ for $k < N$. -/
  input_mem : ∀ k : ℕ, k < N → u_i k ∈ sys.U i
  /-- Equation 28f:
  $C_i x_{i,k|t} \in \mathcal{D}_{i,k|t}$ for $k \le N$. -/
  collision_mem : ∀ k : ℕ, k ≤ N → sys.agentPos i (x_i k) ∈ D_i k
  /-- Equation 28g:
  $C_i x_{i,k|t} \in \mathcal{C}_{i,k|t}$ for $k \le N$. -/
  connectivity_mem : ∀ k : ℕ, k ≤ N → sys.agentPos i (x_i k) ∈ C_i k
  /-- Equation 28h:
  $x_{i,N|t} = \bar x_{i|t}$. -/
  terminal_eq : x_i N = x_bar_i
  /-- Equation 28i:
  $\bar x_{i|t} = f_i(\bar x_{i|t}, \bar u_{i|t})$. -/
  terminal_ss : x_bar_i = sys.f i x_bar_i u_bar_i
  /-- Equation 28j:
  $\bar x_{i|t} \in \mathcal{X}_i$. -/
  terminal_state_mem : x_bar_i ∈ sys.X i
  /-- Equation 28j:
  $\bar u_{i|t} \in \mathcal{U}_i$. -/
  terminal_input_mem : u_bar_i ∈ sys.U i

/-- Optimality predicate for agent $i$'s local FHOCP (Equations 28a–28j): the candidate solution
is feasible and minimizes agent $i$'s
local cost (Equation 28a) over all locally feasible candidates for agent $i$. -/
def IsLocalFHOCPOptimal (N : ℕ) (i : M)
    (ℓ_i : Euc (sys.n i) → Euc (sys.m i) → ℝ)
    (ℓ_fi : Euc (sys.n i) → ℝ)
    (x_it : Euc (sys.n i))
    (D_i C_i : ℕ → Set (Euc sys.n_p))
    (x_star_i : ℕ → Euc (sys.n i)) (u_star_i : ℕ → Euc (sys.m i))
    (x_bar_star_i : Euc (sys.n i)) (u_bar_star_i : Euc (sys.m i)) : Prop :=
  sys.LocalFHOCPFeasible N i x_it D_i C_i x_star_i u_star_i x_bar_star_i u_bar_star_i ∧
    ∀ (x_i : ℕ → Euc (sys.n i)) (u_i : ℕ → Euc (sys.m i))
      (x_bar_i : Euc (sys.n i)) (u_bar_i : Euc (sys.m i)),
      sys.LocalFHOCPFeasible N i x_it D_i C_i x_i u_i x_bar_i u_bar_i →
      sys.localFHOCPCost N i ℓ_i ℓ_fi x_star_i u_star_i x_bar_star_i ≤
        sys.localFHOCPCost N i ℓ_i ℓ_fi x_i u_i x_bar_i

/-- **Centralized Feasibility Bridge** (Section III-B, p. 4):
If every agent $i \in \mathcal{M}$ satisfies the local FHOCP constraints (Equations 28b–28j),
where the collision contracts $\mathcal{D}$ satisfy Equation 14 (`CollisionContractImplication`)
and the connectivity contracts $\mathcal{C}$ satisfy Definition 2 (`ValidConnectivityContracts`)
with respect to a connected contract graph $\mathcal{T}_t$, then the joint predicted trajectory
$(x_{0:N|t}, u_{0:N-1|t})$ is feasible for the centralized FHOCP (Equations 11b–11g,
`CentralizedFHOCPFeasible`). -/
theorem centralizedFHOCPFeasible_of_localFHOCPFeasible [Fintype M] [Nontrivial M]
    {N : ℕ} {x_t : ∀ i : M, Euc (sys.n i)}
    {D C : M → ℕ → Set (Euc sys.n_p)}
    {T : SimpleGraph M} {p_tilde : M → ℕ → Euc sys.n_p}
    {x_star : ∀ i : M, ℕ → Euc (sys.n i)}
    {u_star : ∀ i : M, ℕ → Euc (sys.m i)}
    {x_bar : ∀ i : M, Euc (sys.n i)}
    {u_bar : ∀ i : M, Euc (sys.m i)}
    (hD : sys.CollisionContractImplication N D)
    (hC : ValidConnectivityContracts N sys.r_com T p_tilde C)
    (hT : T.Connected)
    (hloc : ∀ i : M,
      sys.LocalFHOCPFeasible N i (x_t i) (D i) (C i)
        (x_star i) (u_star i) (x_bar i) (u_bar i)) :
    sys.CentralizedFHOCPFeasible N x_t
      (fun k i ↦ x_star i k) (fun k i ↦ u_star i k) where
  init i := (hloc i).init
  dyn i k hk := (hloc i).dyn k hk
  input_mem i k hk := (hloc i).input_mem k hk
  state_mem i k hk := (hloc i).state_mem k hk
  collision k hk :=
    hD.satisfiesCollisionConstraint hk (fun i ↦ (hloc i).collision_mem k hk)
  connectivity k hk :=
    hC.fiedlerEigenvalue_pos hT hk (fun i ↦ (hloc i).connectivity_mem k hk)

/-- **Terminal Steady-State Position Translation** (Section III-B, p. 4, lines 801–805):
By Assumption 1 (`PositionInvariant`), any steady-state equilibrium $(\bar x_i, \bar u_i)$
satisfying $\bar x_i = f_i(\bar x_i, \bar u_i)$ with $\bar u_i \in \mathcal{U}_i$ can be
translated in position to any target terminal position
$p_{\mathrm{term}} \in \mathcal{D}_{i,N|t} \cap \mathcal{C}_{i,N|t}$ via
$\bar x_i' := \bar x_i + \varphi_i(p_{\mathrm{term}} - C_i \bar x_i)$ without changing the
steady-state input $\bar u_i$, yielding an equilibrium $\bar x_i' = f_i(\bar x_i', \bar u_i)$ whose
position $C_i \bar x_i' = p_{\mathrm{term}}$ lies inside both the terminal collision contract
$\mathcal{D}_{i,N|t}$ and the terminal connectivity contract $\mathcal{C}_{i,N|t}$. -/
theorem terminal_steadyState_position_translation
    (hpos : sys.PositionInvariant) (N : ℕ) (i : M)
    {D_i C_i : ℕ → Set (Euc sys.n_p)}
    {x_bar_i : Euc (sys.n i)} {u_bar_i : Euc (sys.m i)}
    (hss : x_bar_i = sys.f i x_bar_i u_bar_i)
    (hu : u_bar_i ∈ sys.U i)
    {p_term : Euc sys.n_p}
    (hpD : p_term ∈ D_i N) (hpC : p_term ∈ C_i N)
    (hxX : x_bar_i + sys.agentEmbed i (p_term - sys.agentPos i x_bar_i) ∈ sys.X i) :
    let x_bar_i' := x_bar_i + sys.agentEmbed i (p_term - sys.agentPos i x_bar_i)
    x_bar_i' = sys.f i x_bar_i' u_bar_i ∧
      x_bar_i' ∈ sys.X i ∧
      u_bar_i ∈ sys.U i ∧
      sys.agentPos i x_bar_i' ∈ D_i N ∧
      sys.agentPos i x_bar_i' ∈ C_i N := by
  dsimp only
  rw [sys.agentPos_translate_to i x_bar_i p_term]
  exact ⟨hpos.steadyState_translate i hss _, hxX, hu, hpD, hpC⟩

/-- Admissible-domain version of `terminal_steadyState_position_translation` requiring only
`PositionInvariantOn` (Assumption 1, `main.tex:303`) together with $\bar x_i \in \mathcal{X}_i$. -/
theorem terminal_steadyState_position_translation_on
    (hpos : sys.PositionInvariantOn) (N : ℕ) (i : M)
    {D_i C_i : ℕ → Set (Euc sys.n_p)}
    {x_bar_i : Euc (sys.n i)} {u_bar_i : Euc (sys.m i)}
    (hx : x_bar_i ∈ sys.X i) (hu : u_bar_i ∈ sys.U i)
    (hss : x_bar_i = sys.f i x_bar_i u_bar_i)
    {p_term : Euc sys.n_p}
    (hpD : p_term ∈ D_i N) (hpC : p_term ∈ C_i N)
    (hxX : x_bar_i + sys.agentEmbed i (p_term - sys.agentPos i x_bar_i) ∈ sys.X i) :
    let x_bar_i' := x_bar_i + sys.agentEmbed i (p_term - sys.agentPos i x_bar_i)
    x_bar_i' = sys.f i x_bar_i' u_bar_i ∧
      x_bar_i' ∈ sys.X i ∧
      u_bar_i ∈ sys.U i ∧
      sys.agentPos i x_bar_i' ∈ D_i N ∧
      sys.agentPos i x_bar_i' ∈ C_i N := by
  dsimp only
  rw [sys.agentPos_translate_to i x_bar_i p_term]
  exact ⟨hpos.steadyState_translate i hx hu hss _ hxX, hxX, hu, hpD, hpC⟩

end SwarmSystem

/-! ## Section III-C: Standard MPC Shift Operator (Equations 29–32) -/

/-- Shifted candidate state trajectory $\tilde x_{i,k|t+1}$ at time $t + 1$
(Equations 29–30):
$\tilde x_{i,k|t+1} := x^\star_{i,k+1|t}$ for $k \in \mathbb{N}_0^{N-1}$, and
$\tilde x_{i,N|t+1} := \bar x^\star_{i|t}$. -/
def shiftedState {d : ℕ} (N : ℕ) (x_star : ℕ → Euc d) (x_bar : Euc d) (k : ℕ) : Euc d :=
  if k < N then x_star (k + 1) else x_bar

/-- Shifted candidate input trajectory $\tilde u_{i,k|t+1}$ at time $t + 1$
(Equations 31–32):
$\tilde u_{i,k|t+1} := u^\star_{i,k+1|t}$ for $k \in \mathbb{N}_0^{N-2}$, and
$\tilde u_{i,N-1|t+1} := \bar u^\star_{i|t}$. -/
def shiftedInput {d : ℕ} (N : ℕ) (u_star : ℕ → Euc d) (u_bar : Euc d) (k : ℕ) : Euc d :=
  if k + 1 < N then u_star (k + 1) else u_bar

@[simp]
theorem shiftedState_of_lt {d : ℕ} {N : ℕ} (x_star : ℕ → Euc d) (x_bar : Euc d)
    {k : ℕ} (hk : k < N) :
    shiftedState N x_star x_bar k = x_star (k + 1) := by
  simp [shiftedState, hk]

@[simp]
theorem shiftedState_self {d : ℕ} (N : ℕ) (x_star : ℕ → Euc d) (x_bar : Euc d) :
    shiftedState N x_star x_bar N = x_bar := by
  simp [shiftedState]

@[simp]
theorem shiftedState_of_not_lt {d : ℕ} {N : ℕ} (x_star : ℕ → Euc d) (x_bar : Euc d)
    {k : ℕ} (hk : ¬ k < N) :
    shiftedState N x_star x_bar k = x_bar := by
  simp [shiftedState, hk]

@[simp]
theorem shiftedInput_of_add_one_lt {d : ℕ} {N : ℕ} (u_star : ℕ → Euc d) (u_bar : Euc d)
    {k : ℕ} (hk : k + 1 < N) :
    shiftedInput N u_star u_bar k = u_star (k + 1) := by
  simp [shiftedInput, hk]

@[simp]
theorem shiftedInput_pred {d : ℕ} (N : ℕ) (u_star : ℕ → Euc d) (u_bar : Euc d) :
    shiftedInput N u_star u_bar (N - 1) = u_bar := by
  have hnot : ¬ (N - 1 + 1 < N) := by omega
  simp [shiftedInput, hnot]

/-- Under the terminal equality constraint $x^\star_{i,N|t} = \bar x^\star_{i|t}$ (Equation 28h),
the shifted state trajectory at $k = N$ also equals $x^\star_{i,N|t}$
(Equation 30). -/
theorem shiftedState_self_eq_x_star {d : ℕ} {N : ℕ} {x_star : ℕ → Euc d} {x_bar : Euc d}
    (hterm : x_star N = x_bar) :
    shiftedState N x_star x_bar N = x_star N := by
  rw [shiftedState_self, hterm]

namespace SwarmSystem

variable (sys : SwarmSystem M)

/-- Shifted proposed position trajectory $\tilde p_{i,k|t+1} := C_i \tilde x_{i,k|t+1}$ at time
$t + 1$ (Section III-C & Algorithm 1 line 8). -/
noncomputable def shiftedPos (N : ℕ)
    (x_star : ∀ i : M, ℕ → Euc (sys.n i))
    (x_bar : ∀ i : M, Euc (sys.n i))
    (i : M) (k : ℕ) : Euc sys.n_p :=
  sys.agentPos i (shiftedState N (x_star i) (x_bar i) k)

theorem shiftedPos_def (N : ℕ)
    (x_star : ∀ i : M, ℕ → Euc (sys.n i))
    (x_bar : ∀ i : M, Euc (sys.n i))
    (i : M) (k : ℕ) :
    sys.shiftedPos N x_star x_bar i k =
      sys.agentPos i (shiftedState N (x_star i) (x_bar i) k) := rfl

namespace LocalFHOCPFeasible

variable {sys : SwarmSystem M} {N : ℕ} {i : M} {x_it : Euc (sys.n i)}
  {D_i C_i : ℕ → Set (Euc sys.n_p)}
  {x_star_i : ℕ → Euc (sys.n i)} {u_star_i : ℕ → Euc (sys.m i)}
  {x_bar_i : Euc (sys.n i)} {u_bar_i : Euc (sys.m i)}

/-- After applying the first optimal control input $u_i(t) = u^\star_{i,0|t}$ so that
$x_i(t+1) = f_i(x_i(t), u^\star_{i,0|t})$, the shifted state trajectory satisfies the initial
condition $\tilde x_{i,0|t+1} = x^\star_{i,1|t} = x_i(t+1)$ at time $t + 1$
(Proof of Theorem 1, p. 4, lines 882–883). -/
theorem shiftedState_zero (hN : 0 < N)
    (hfeas : sys.LocalFHOCPFeasible N i x_it D_i C_i x_star_i u_star_i x_bar_i u_bar_i) :
    shiftedState N x_star_i x_bar_i 0 = sys.f i x_it (u_star_i 0) := by
  rw [shiftedState_of_lt _ _ hN, zero_add, hfeas.dyn 0 hN, hfeas.init]

/-- The shifted candidate trajectory satisfies the agent dynamics
$\tilde x_{i,k+1|t+1} = f_i(\tilde x_{i,k|t+1}, \tilde u_{i,k|t+1})$ for all $k < N$
(Proof of Theorem 1, p. 4, lines 883–886). -/
theorem shiftedState_dyn
    (hfeas : sys.LocalFHOCPFeasible N i x_it D_i C_i x_star_i u_star_i x_bar_i u_bar_i)
    {k : ℕ} (hk : k < N) :
    shiftedState N x_star_i x_bar_i (k + 1) =
      sys.f i (shiftedState N x_star_i x_bar_i k) (shiftedInput N u_star_i u_bar_i k) := by
  rw [shiftedState_of_lt _ _ hk]
  by_cases hk1 : k + 1 < N
  · rw [shiftedState_of_lt _ _ hk1, shiftedInput_of_add_one_lt _ _ hk1]
    exact hfeas.dyn (k + 1) hk1
  · have hk_eq : k + 1 = N := by omega
    have hu : shiftedInput N u_star_i u_bar_i k = u_bar_i := by
      simp [shiftedInput, hk1]
    rw [hk_eq, shiftedState_self, hu, hfeas.terminal_eq]
    exact hfeas.terminal_ss

/-- The shifted candidate state trajectory satisfies the local state constraints
$\tilde x_{i,k|t+1} \in \mathcal{X}_i$ for all $k \le N$
(Proof of Theorem 1, p. 4, lines 883–886). -/
theorem shiftedState_mem
    (hfeas : sys.LocalFHOCPFeasible N i x_it D_i C_i x_star_i u_star_i x_bar_i u_bar_i)
    {k : ℕ} (hk : k ≤ N) :
    shiftedState N x_star_i x_bar_i k ∈ sys.X i := by
  by_cases hlt : k < N
  · rw [shiftedState_of_lt _ _ hlt]
    exact hfeas.state_mem (k + 1) (Nat.succ_le_of_lt hlt)
  · have heq : k = N := by omega
    rw [heq, shiftedState_self]
    exact hfeas.terminal_state_mem

/-- The shifted candidate input trajectory satisfies the local input constraints
$\tilde u_{i,k|t+1} \in \mathcal{U}_i$ for all $k \in \mathbb{N}$
(Proof of Theorem 1, p. 4, lines 883–886). -/
theorem shiftedInput_mem
    (hfeas : sys.LocalFHOCPFeasible N i x_it D_i C_i x_star_i u_star_i x_bar_i u_bar_i)
    (k : ℕ) :
    shiftedInput N u_star_i u_bar_i k ∈ sys.U i := by
  by_cases hk1 : k + 1 < N
  · rw [shiftedInput_of_add_one_lt _ _ hk1]
    exact hfeas.input_mem (k + 1) hk1
  · have hu : shiftedInput N u_star_i u_bar_i k = u_bar_i := by
      simp [shiftedInput, hk1]
    rw [hu]
    exact hfeas.terminal_input_mem

/-- At every step $k \le N$, the shifted position $C_i \tilde x_{i,k|t+1}$ lies inside the time-$t$
connectivity contract $\mathcal{C}_{i,\min(k+1, N)|t}$ (specifically $\mathcal{C}_{i,k+1|t}$ for
$k < N$ and $\mathcal{C}_{i,N|t}$ for $k = N$ by repeated terminal steady state). -/
theorem shiftedPos_mem_prev_contract
    (hfeas : sys.LocalFHOCPFeasible N i x_it D_i C_i x_star_i u_star_i x_bar_i u_bar_i)
    {k : ℕ} (hk : k ≤ N) :
    sys.agentPos i (shiftedState N x_star_i x_bar_i k) ∈ C_i (if k < N then k + 1 else N) := by
  by_cases hlt : k < N
  · simp only [hlt, ↓reduceIte, shiftedState_of_lt _ _ hlt]
    exact hfeas.connectivity_mem (k + 1) (Nat.succ_le_of_lt hlt)
  · simp only [hlt, ↓reduceIte]
    have heq : k = N := by omega
    rw [heq, shiftedState_self, ← hfeas.terminal_eq]
    exact hfeas.connectivity_mem N (le_refl N)

end LocalFHOCPFeasible

/-- **Preservation of Contract-Graph Edges Under the MPC Shift**
(Proof of Theorem 1, p. 4, lines 899–913):
If all agents satisfy the local FHOCP constraints at time $t$ for valid connectivity contracts
$\mathcal{C}_{i,k|t}$ with respect to $\mathcal{T}_t$, then the shifted proposed positions
$\tilde p_{i,k|t+1} = C_i \tilde x_{i,k|t+1}$ satisfy
$\|\tilde p_{i,k|t+1} - \tilde p_{j,k|t+1}\|_2 \le r_{\mathrm{com}}$ for every edge
$(i, j) \in \mathcal{E}_{\mathcal{T}}(t)$ and every prediction step $k \in \mathbb{N}_0^N$. -/
theorem shiftedPos_tree_compat
    {N : ℕ} {x_t : ∀ i : M, Euc (sys.n i)}
    {D C : M → ℕ → Set (Euc sys.n_p)}
    {T : SimpleGraph M} {p_tilde : M → ℕ → Euc sys.n_p}
    {x_star : ∀ i : M, ℕ → Euc (sys.n i)}
    {u_star : ∀ i : M, ℕ → Euc (sys.m i)}
    {x_bar : ∀ i : M, Euc (sys.n i)}
    {u_bar : ∀ i : M, Euc (sys.m i)}
    (hC : ValidConnectivityContracts N sys.r_com T p_tilde C)
    (hloc : ∀ i : M,
      sys.LocalFHOCPFeasible N i (x_t i) (D i) (C i)
        (x_star i) (u_star i) (x_bar i) (u_bar i))
    {i j : M} (hadj : T.Adj i j) {k : ℕ} (hk : k ≤ N) :
    ‖sys.shiftedPos N x_star x_bar i k - sys.shiftedPos N x_star x_bar j k‖ ≤ sys.r_com := by
  have hstep_le : (if k < N then k + 1 else N) ≤ N := by
    split_ifs with hlt <;> omega
  exact hC.pairwise_bound i j hadj (if k < N then k + 1 else N) hstep_le
    (sys.shiftedPos N x_star x_bar i k) ((hloc i).shiftedPos_mem_prev_contract hk)
    (sys.shiftedPos N x_star x_bar j k) ((hloc j).shiftedPos_mem_prev_contract hk)

/-- **Shifted Proposed Trajectory Compatibility at Time $t + 1$**
(Proof of Theorem 1, p. 4, lines 882–914):
Given feasible local FHOCP solutions at time $t$ (with horizon $N \ge 1$) and updated collision
contracts $\mathcal{D}_{i,k|t+1}$ containing the shifted proposed positions
$\tilde p_{i,k|t+1} = C_i \tilde x_{i,k|t+1}$, the shifted proposed position trajectories satisfy
**Definition 1 (`CompatibleProposedTrajectory`)** at time $t + 1$ from the next state
$x_i(t+1) = f_i(x_i(t), u^\star_{i,0|t})$ with respect to the retained contract graph
$\mathcal{T}_{t+1} = \mathcal{T}_t$. -/
theorem shifted_compatibleProposedTrajectory
    {N : ℕ} (hN : 0 < N)
    {x_t : ∀ i : M, Euc (sys.n i)}
    {D D_next C : M → ℕ → Set (Euc sys.n_p)}
    {T : SimpleGraph M} {p_tilde : M → ℕ → Euc sys.n_p}
    {x_star : ∀ i : M, ℕ → Euc (sys.n i)}
    {u_star : ∀ i : M, ℕ → Euc (sys.m i)}
    {x_bar : ∀ i : M, Euc (sys.n i)}
    {u_bar : ∀ i : M, Euc (sys.m i)}
    (hC : ValidConnectivityContracts N sys.r_com T p_tilde C)
    (hloc : ∀ i : M,
      sys.LocalFHOCPFeasible N i (x_t i) (D i) (C i)
        (x_star i) (u_star i) (x_bar i) (u_bar i))
    (hD_next : ∀ (i : M) (k : ℕ), k ≤ N →
      sys.shiftedPos N x_star x_bar i k ∈ D_next i k) :
    sys.CompatibleProposedTrajectory N
      (fun i ↦ sys.f i (x_t i) (u_star i 0))
      D_next T (sys.shiftedPos N x_star x_bar) := by
  refine ⟨{
    x_tilde := fun i k ↦ shiftedState N (x_star i) (x_bar i) k
    u_tilde := fun i k ↦ shiftedInput N (u_star i) (u_bar i) k
    init := fun i ↦ (hloc i).shiftedState_zero hN
    dyn := fun i _ hk ↦ (hloc i).shiftedState_dyn hk
    input_mem := fun i k _ ↦ (hloc i).shiftedInput_mem k
    state_mem := fun i _ hk ↦ (hloc i).shiftedState_mem hk
    pos_eq := fun _ _ _ ↦ rfl
    collision_mem := hD_next
    tree_compat := fun _ _ hadj _ hk ↦ sys.shiftedPos_tree_compat hC hloc hadj hk
  }⟩

/-- **One-Step Recursive Feasibility of the Local FHOCP**
(Proof of Theorem 1, p. 4, lines 933–938):
When the connectivity contracts at time $t + 1$ are constructed via Equations 23–24
(`ballConnectivityContract`) around the shifted proposed trajectory
$\tilde p_{i,k|t+1} = C_i \tilde x_{i,k|t+1}$, the shifted candidate
$(\tilde x_{i,0:N|t+1}, \tilde u_{i,0:N-1|t+1}, \bar x^\star_{i|t}, \bar u^\star_{i|t})$ is a
feasible solution of agent $i$'s local FHOCP (Equations 28b–28j) at time $t + 1$. -/
theorem shifted_localFHOCPFeasible
    {N : ℕ} (hN : 0 < N)
    {x_t : ∀ i : M, Euc (sys.n i)}
    {D D_next C : M → ℕ → Set (Euc sys.n_p)}
    {T : SimpleGraph M} {p_tilde : M → ℕ → Euc sys.n_p}
    {x_star : ∀ i : M, ℕ → Euc (sys.n i)}
    {u_star : ∀ i : M, ℕ → Euc (sys.m i)}
    {x_bar : ∀ i : M, Euc (sys.n i)}
    {u_bar : ∀ i : M, Euc (sys.m i)}
    (hC : ValidConnectivityContracts N sys.r_com T p_tilde C)
    (hloc : ∀ i : M,
      sys.LocalFHOCPFeasible N i (x_t i) (D i) (C i)
        (x_star i) (u_star i) (x_bar i) (u_bar i))
    (hD_next : ∀ (i : M) (k : ℕ), k ≤ N →
      sys.shiftedPos N x_star x_bar i k ∈ D_next i k)
    (i : M) :
    sys.LocalFHOCPFeasible N i
      (sys.f i (x_t i) (u_star i 0))
      (D_next i)
      (ballConnectivityContract sys.r_com T (sys.shiftedPos N x_star x_bar) i)
      (shiftedState N (x_star i) (x_bar i))
      (shiftedInput N (u_star i) (u_bar i))
      (x_bar i) (u_bar i) := by
  have hvalid_next : ValidConnectivityContracts N sys.r_com T
      (sys.shiftedPos N x_star x_bar)
      (ballConnectivityContract sys.r_com T (sys.shiftedPos N x_star x_bar)) :=
    ballConnectivityContract_valid fun _ _ hadj _ hk ↦
      sys.shiftedPos_tree_compat hC hloc hadj hk
  exact {
    init := (hloc i).shiftedState_zero hN
    dyn := fun _ hk ↦ (hloc i).shiftedState_dyn hk
    state_mem := fun _ hk ↦ (hloc i).shiftedState_mem hk
    input_mem := fun k _ ↦ (hloc i).shiftedInput_mem k
    collision_mem := fun k hk ↦ hD_next i k hk
    connectivity_mem := fun k hk ↦ hvalid_next.proposed_mem i k hk
    terminal_eq := shiftedState_self N (x_star i) (x_bar i)
    terminal_ss := (hloc i).terminal_ss
    terminal_state_mem := (hloc i).terminal_state_mem
    terminal_input_mem := (hloc i).terminal_input_mem
  }

end SwarmSystem

end Papers.arxiv_2609_19912
