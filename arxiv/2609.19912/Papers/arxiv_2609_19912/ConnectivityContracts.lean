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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Papers.arxiv_2609_19912.ProblemFormulation

/-!
# Connectivity Contracts and Proposition 1

This module formalizes Section III (`\section{Contract-based distributed MPC}`), Section III-A
(`\subsection{Connectivity contracts}`), and the
contract-construction properties of Section III-D (`\subsection{Distributed contract
computation}`) of J. Geurts, D. Saccani, M. N. Zeilinger, and A. Carron,
*"Distributed Model Predictive Control with Connectivity-based Contracts"*,
`arXiv:2609.19912v1`.

## Main declarations

- `SwarmSystem.CollisionContractImplication`, `norm_sub_ge_of_mem_closedBall_contracts`:
  collision-avoidance contract implication (Equation 14) and separating-ball geometric condition.
- `SwarmSystem.ProposedTrajectoryWitness`, `SwarmSystem.CompatibleProposedTrajectory`,
  `SwarmSystem.CompatibleProposedTrajectory.subgraph_commGraph`: Definition 1
  (`\label{def:compatible_proposed_trajectory}`, Equations 16–20).
- `ValidConnectivityContracts`,
  `pairwise_contract_bound_iff_pointwise_add_neg_subset_closedBall`,
  `pairwise_contract_bound_iff_pointwise_sub_subset_closedBall`,
  `ValidConnectivityContracts.fiedlerEigenvalue_pos`: Definition 2
  (`\label{def:connectivity_contracts}`, Equations 21–22) and Minkowski difference equivalence.
- `pairwiseBallContract`, `ballConnectivityContract`, `convex_ballConnectivityContract`,
  `ballConnectivityContract_valid`, `SwarmSystem.prop_ball_contracts_preserve_connectivity`:
  midpoint ball and intersection contracts using Mathlib's `midpoint ℝ` (Equations 23–24),
  convexity, and Proposition 1.
- `innerApprox_validConnectivityContracts`, `ballConnectivityContract_one_hop_local`,
  `tightened_radius_robust_connectivity`: inner-approximation preservation, one-hop distributed
  locality, and tightened-radius robustness buffer $r_{\mathrm{com}} - \delta$.

## Source correspondence

- Section III, Equations 12–14 (`\label{eq:collision_contract_implication}`, `main.tex:428–458`):
  `SwarmSystem.CollisionContractImplication`, `norm_sub_ge_of_mem_closedBall_contracts`.
- Section III-A, Definition 1, Equations 16–20 (`\label{def:compatible_proposed_trajectory}`,
  `main.tex:492–537`): `SwarmSystem.ProposedTrajectoryWitness`,
  `SwarmSystem.CompatibleProposedTrajectory`.
- Section III-A, Definition 2, Equations 21–22 (`\label{def:connectivity_contracts}`,
  `main.tex:550–582`): `ValidConnectivityContracts`,
  `pairwise_contract_bound_iff_pointwise_add_neg_subset_closedBall`.
- Section III-A, Equations 23–24 (`\label{eq:pairwise_ball_contract}`, `main.tex:596–623`):
  `pairwiseBallContract`,
  `ballConnectivityContract`, `convex_ballConnectivityContract`.
- Section III-A, Proposition 1 (`\label{prop:ball_contracts_preserve_connectivity}`,
  `main.tex:693–736`) and polytopic inner-approximation remark (`main.tex:738–741`):
  `ballConnectivityContract_valid`, `SwarmSystem.prop_ball_contracts_preserve_connectivity`,
  `innerApprox_validConnectivityContracts`.
- Section III-D (`main.tex:949–964`, `982–986`): `ballConnectivityContract_one_hop_local`,
  `tightened_radius_robust_connectivity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19912

open Matrix SimpleGraph Metric Set
open scoped BigOperators Pointwise

variable {M : Type*}

/-! ## Section III: Collision-Avoidance Contract Implication (Equations 12–14) -/

namespace SwarmSystem

variable (sys : SwarmSystem M)

/-- The collision-avoidance contract implication condition
(Section III, Equation 14):
at prediction step $k$, if every agent's predicted position $C_i x_{i,k|t}$ lies inside its
assigned collision contract $\mathcal{D}_{i,k|t} \subseteq \mathbb{R}^{n_p}$, then the coupled
collision-avoidance constraint $c(p_{k|t}) \le 0$ is satisfied. -/
def CollisionContractImplication (N : ℕ) (D : M → ℕ → Set (Euc sys.n_p)) : Prop :=
  ∀ k ≤ N, ∀ x : (∀ i : M, Euc (sys.n i)),
    (∀ i : M, sys.agentPos i (x i) ∈ D i k) →
    sys.SatisfiesCollisionConstraint (sys.jointPos x)

/-- Equivalent position-level statement of `CollisionContractImplication`: if $p_{i,k|t} \in
\mathcal{D}_{i,k|t}$ for all $i \in \mathcal{M}$, then $c(p_{k|t}) \le 0$ whenever
$p_{k|t} = C x_{k|t}$. -/
theorem CollisionContractImplication.satisfiesCollisionConstraint
    {sys : SwarmSystem M} {N : ℕ} {D : M → ℕ → Set (Euc sys.n_p)}
    (hD : sys.CollisionContractImplication N D)
    {k : ℕ} (hk : k ≤ N) {x : ∀ i : M, Euc (sys.n i)}
    (hmem : ∀ i : M, sys.agentPos i (x i) ∈ D i k) :
    sys.SatisfiesCollisionConstraint (sys.jointPos x) :=
  hD k hk x hmem

end SwarmSystem

/-- Concrete geometric lemma for ball-based collision-avoidance contracts: if two agents $i, j$
have nominal positions $\tilde p_i, \tilde p_j \in \mathbb{R}^{n_p}$ separated by at least
$d_{\mathrm{min}} + r_i + r_j$, and their collision contracts are balls
$\mathcal{D}_i \subseteq B_{r_i}(\tilde p_i)$ and $\mathcal{D}_j \subseteq B_{r_j}(\tilde p_j)$,
then any positions $p_i \in \mathcal{D}_i$ and $p_j \in \mathcal{D}_j$ satisfy the inter-agent
safety distance $\|p_i - p_j\|_2 \ge d_{\mathrm{min}}$. -/
theorem norm_sub_ge_of_mem_closedBall_contracts {n_p : ℕ}
    {p_tilde_i p_tilde_j p_i p_j : Euc n_p} {r_i r_j d_min : ℝ}
    (hsep : d_min + r_i + r_j ≤ ‖p_tilde_i - p_tilde_j‖)
    (hi : p_i ∈ closedBall p_tilde_i r_i)
    (hj : p_j ∈ closedBall p_tilde_j r_j) :
    d_min ≤ ‖p_i - p_j‖ := by
  rw [mem_closedBall, dist_eq_norm] at hi hj
  have hdecomp : p_tilde_i - p_tilde_j =
      (p_tilde_i - p_i) + (p_i - p_j) + (p_j - p_tilde_j) := by abel
  have htri : ‖p_tilde_i - p_tilde_j‖ ≤
      ‖p_tilde_i - p_i‖ + ‖p_i - p_j‖ + ‖p_j - p_tilde_j‖ := by
    calc ‖p_tilde_i - p_tilde_j‖
        = ‖(p_tilde_i - p_i) + (p_i - p_j) + (p_j - p_tilde_j)‖ := by rw [← hdecomp]
      _ ≤ ‖(p_tilde_i - p_i) + (p_i - p_j)‖ + ‖p_j - p_tilde_j‖ := norm_add_le _ _
      _ ≤ ‖p_tilde_i - p_i‖ + ‖p_i - p_j‖ + ‖p_j - p_tilde_j‖ := by
          linarith [norm_add_le (p_tilde_i - p_i) (p_i - p_j)]
  rw [norm_sub_rev p_tilde_i p_i] at htri
  linarith

/-! ## Section III-A: Definition 1 (Compatible Proposed Trajectory, Equations 16–20) -/

namespace SwarmSystem

variable (sys : SwarmSystem M)

/-- Explicit state and input trajectory witness for **Definition 1 (Compatible proposed
trajectory)** (`\label{def:compatible_proposed_trajectory}`, Equations 16–20):
for each agent $i \in \mathcal{M}$, trajectories $\{\tilde x_{i,k|t}\}_{k=0}^N$ and
$\{\tilde u_{i,k|t}\}_{k=0}^{N-1}$ such that:
- `(init)` Equation 16:
  $\tilde x_{i,0|t} = x_i(t)$,
- `(dyn)` and `(input_mem)` Equation 17:
  $\tilde x_{i,k+1|t} = f_i(\tilde x_{i,k|t}, \tilde u_{i,k|t})$ and
  $\tilde u_{i,k|t} \in \mathcal{U}_i$ for $k \in \mathbb{N}_0^{N-1}$,
- `(state_mem)` and `(pos_eq)` Equation 18:
  $\tilde x_{i,k|t} \in \mathcal{X}_i$ and $\tilde p_{i,k|t} = C_i \tilde x_{i,k|t}$ for
  $k \in \mathbb{N}_0^N$,
- `(collision_mem)` Equation 19:
  $\tilde p_{i,k|t} \in \mathcal{D}_{i,k|t}$ for all $i \in \mathcal{M}$ and $k \in \mathbb{N}_0^N$,
- `(tree_compat)` Equation 20:
  $\|\tilde p_{i,k|t} - \tilde p_{j,k|t}\|_2 \le r_{\mathrm{com}}$ for all
  $(i, j) \in \mathcal{E}_{\mathcal{T}}(t)$ and $k \in \mathbb{N}_0^N$. -/
structure ProposedTrajectoryWitness (N : ℕ) (x_t : ∀ i : M, Euc (sys.n i))
    (D : M → ℕ → Set (Euc sys.n_p)) (T : SimpleGraph M)
    (p_tilde : M → ℕ → Euc sys.n_p) where
  /-- Proposed state trajectory $\tilde x_{i,k|t}$ for agent $i$ at step $k$. -/
  x_tilde : ∀ i : M, ℕ → Euc (sys.n i)
  /-- Proposed input trajectory $\tilde u_{i,k|t}$ for agent $i$ at step $k$. -/
  u_tilde : ∀ i : M, ℕ → Euc (sys.m i)
  /-- Equation 16: $\tilde x_{i,0|t} = x_i(t)$. -/
  init : ∀ i : M, x_tilde i 0 = x_t i
  /-- Equation 17:
  $\tilde x_{i,k+1|t} = f_i(\tilde x_{i,k|t}, \tilde u_{i,k|t})$ for $k < N$. -/
  dyn : ∀ (i : M) (k : ℕ), k < N → x_tilde i (k + 1) = sys.f i (x_tilde i k) (u_tilde i k)
  /-- Equation 17:
  $\tilde u_{i,k|t} \in \mathcal{U}_i$ for $k < N$. -/
  input_mem : ∀ (i : M) (k : ℕ), k < N → u_tilde i k ∈ sys.U i
  /-- Equation 18:
  $\tilde x_{i,k|t} \in \mathcal{X}_i$ for $k \le N$. -/
  state_mem : ∀ (i : M) (k : ℕ), k ≤ N → x_tilde i k ∈ sys.X i
  /-- Equation 18:
  $\tilde p_{i,k|t} = C_i \tilde x_{i,k|t}$ for $k \le N$. -/
  pos_eq : ∀ (i : M) (k : ℕ), k ≤ N → p_tilde i k = sys.agentPos i (x_tilde i k)
  /-- Equation 19:
  $\tilde p_{i,k|t} \in \mathcal{D}_{i,k|t}$ for $k \le N$. -/
  collision_mem : ∀ (i : M) (k : ℕ), k ≤ N → p_tilde i k ∈ D i k
  /-- Equation 20:
  $\|\tilde p_{i,k|t} - \tilde p_{j,k|t}\|_2 \le r_{\mathrm{com}}$ for all
  $(i, j) \in \mathcal{E}_{\mathcal{T}}(t)$ and $k \le N$. -/
  tree_compat : ∀ (i j : M), T.Adj i j → ∀ k : ℕ, k ≤ N →
    ‖p_tilde i k - p_tilde j k‖ ≤ sys.r_com

/-- **Definition 1 (Compatible proposed trajectory)** (`\label{def:compatible_proposed_trajectory}`,
Equations 16–20):
The proposed position trajectories $\{\tilde p_{i,0:N|t}\}_{i \in \mathcal{M}}$ are compatible
with the local constraints, collision contracts $\mathcal{D}_{i,k|t}$, and contract graph
$\mathcal{T}_t$ from current state $x(t)$ if there exist state and input trajectories
$\{\tilde x_{i,k|t}\}_{k=0}^N$ and $\{\tilde u_{i,k|t}\}_{k=0}^{N-1}$ satisfying
Equations 16–20. -/
def CompatibleProposedTrajectory (N : ℕ) (x_t : ∀ i : M, Euc (sys.n i))
    (D : M → ℕ → Set (Euc sys.n_p)) (T : SimpleGraph M)
    (p_tilde : M → ℕ → Euc sys.n_p) : Prop :=
  Nonempty (sys.ProposedTrajectoryWitness N x_t D T p_tilde)

/-- Any explicit `ProposedTrajectoryWitness` establishes `CompatibleProposedTrajectory`
(Definition 1). -/
theorem ProposedTrajectoryWitness.compatible
    {sys : SwarmSystem M} {N : ℕ} {x_t : ∀ i : M, Euc (sys.n i)}
    {D : M → ℕ → Set (Euc sys.n_p)} {T : SimpleGraph M}
    {p_tilde : M → ℕ → Euc sys.n_p}
    (w : sys.ProposedTrajectoryWitness N x_t D T p_tilde) :
    sys.CompatibleProposedTrajectory N x_t D T p_tilde :=
  ⟨w⟩

/-- Under Definition 1 (`CompatibleProposedTrajectory`), the initial proposed position of each
agent equals its current position: $\tilde p_{i,0|t} = C_i x_i(t) = p_i(t)$
(Section III-A, p. 3). -/
theorem CompatibleProposedTrajectory.init_pos
    {sys : SwarmSystem M} {N : ℕ} {x_t : ∀ i : M, Euc (sys.n i)}
    {D : M → ℕ → Set (Euc sys.n_p)} {T : SimpleGraph M}
    {p_tilde : M → ℕ → Euc sys.n_p}
    (hcompat : sys.CompatibleProposedTrajectory N x_t D T p_tilde) (i : M) :
    p_tilde i 0 = sys.agentPos i (x_t i) := by
  rcases hcompat with ⟨w⟩
  rw [w.pos_eq i 0 (Nat.zero_le N), w.init i]

/-- Under Definition 1 (`CompatibleProposedTrajectory`), all proposed positions lie inside the
collision contracts: $\tilde p_{i,k|t} \in \mathcal{D}_{i,k|t}$ for all $k \le N$
(Equation 19). -/
theorem CompatibleProposedTrajectory.collision_mem
    {sys : SwarmSystem M} {N : ℕ} {x_t : ∀ i : M, Euc (sys.n i)}
    {D : M → ℕ → Set (Euc sys.n_p)} {T : SimpleGraph M}
    {p_tilde : M → ℕ → Euc sys.n_p}
    (hcompat : sys.CompatibleProposedTrajectory N x_t D T p_tilde)
    (i : M) {k : ℕ} (hk : k ≤ N) :
    p_tilde i k ∈ D i k := by
  rcases hcompat with ⟨w⟩
  exact w.collision_mem i k hk

/-- Under Definition 1 (`CompatibleProposedTrajectory`), every edge $(i, j) \in
\mathcal{E}_{\mathcal{T}}(t)$ satisfies $\|\tilde p_{i,k|t} - \tilde p_{j,k|t}\|_2 \le
r_{\mathrm{com}}$ for all $k \le N$
(Equation 20). -/
theorem CompatibleProposedTrajectory.tree_compat
    {sys : SwarmSystem M} {N : ℕ} {x_t : ∀ i : M, Euc (sys.n i)}
    {D : M → ℕ → Set (Euc sys.n_p)} {T : SimpleGraph M}
    {p_tilde : M → ℕ → Euc sys.n_p}
    (hcompat : sys.CompatibleProposedTrajectory N x_t D T p_tilde)
    {i j : M} (hadj : T.Adj i j) {k : ℕ} (hk : k ≤ N) :
    ‖p_tilde i k - p_tilde j k‖ ≤ sys.r_com := by
  rcases hcompat with ⟨w⟩
  exact w.tree_compat i j hadj k hk

/-- Under Definition 1 (`CompatibleProposedTrajectory`), the contract graph $\mathcal{T}_t$ is a
spanning subgraph of the communication graph $\mathcal{G}(\tilde p_{k|t})$ at every prediction step
$k \in \mathbb{N}_0^N$. -/
theorem CompatibleProposedTrajectory.subgraph_commGraph
    {sys : SwarmSystem M} {N : ℕ} {x_t : ∀ i : M, Euc (sys.n i)}
    {D : M → ℕ → Set (Euc sys.n_p)} {T : SimpleGraph M}
    {p_tilde : M → ℕ → Euc sys.n_p}
    (hcompat : sys.CompatibleProposedTrajectory N x_t D T p_tilde)
    {k : ℕ} (hk : k ≤ N) :
    T ≤ commGraph sys.r_com (fun i ↦ p_tilde i k) := by
  intro i j hadj
  rw [commGraph_adj_iff_norm_sub_le]
  exact ⟨T.ne_of_adj hadj, hcompat.tree_compat hadj hk⟩

end SwarmSystem

/-! ## Section III-A: Definition 2 (Connectivity Contracts, Equations 21–22) -/

/-- **Definition 2 (Connectivity contracts)** (`\label{def:connectivity_contracts}`,
Equations 21–22):
A family of sets $\{\mathcal{C}_{i,k|t}\}_{i \in \mathcal{M},\, k=0}^N$ with
$\mathcal{C}_{i,k|t} \subseteq \mathbb{R}^{n_p}$ is a valid family of connectivity contracts with
respect to $\mathcal{T}_t$ and proposed trajectories $\tilde p$ if:
1. `(proposed_mem)` Equation 21:
   the proposed positions are contained in the contracts,
   $\tilde p_{i,k|t} \in \mathcal{C}_{i,k|t}$ for all $i \in \mathcal{M}$ and
   $k \in \mathbb{N}_0^N$;
2. `(pairwise_bound)` Equation 22:
   for every edge $(i, j) \in \mathcal{E}_{\mathcal{T}}(t)$ and every prediction step
   $k \in \mathbb{N}_0^N$, $\|p_i - p_j\|_2 \le r_{\mathrm{com}}$ for all
   $p_i \in \mathcal{C}_{i,k|t}$ and $p_j \in \mathcal{C}_{j,k|t}$. -/
structure ValidConnectivityContracts {n_p : ℕ} (N : ℕ) (r_com : ℝ)
    (T : SimpleGraph M) (p_tilde : M → ℕ → Euc n_p)
    (C : M → ℕ → Set (Euc n_p)) : Prop where
  /-- Equation 21:
  $\tilde p_{i,k|t} \in \mathcal{C}_{i,k|t}$ for all $i \in \mathcal{M}$ and $k \le N$. -/
  proposed_mem : ∀ (i : M) (k : ℕ), k ≤ N → p_tilde i k ∈ C i k
  /-- Equation 22:
  $\|p_i - p_j\|_2 \le r_{\mathrm{com}}$ for all $p_i \in \mathcal{C}_{i,k|t}$ and
  $p_j \in \mathcal{C}_{j,k|t}$ along every maintained edge
  $(i, j) \in \mathcal{E}_{\mathcal{T}}(t)$. -/
  pairwise_bound : ∀ (i j : M), T.Adj i j → ∀ k : ℕ, k ≤ N →
    ∀ p_i ∈ C i k, ∀ p_j ∈ C j k, ‖p_i - p_j‖ ≤ r_com

/-- Equivalence in **Definition 2** (Section III-A, p. 3, lines 578–580):
the pairwise distance condition $\|p_i - p_j\|_2 \le r_{\mathrm{com}}$ for all
$p_i \in \mathcal{C}_{i,k|t}$ and $p_j \in \mathcal{C}_{j,k|t}$ is equivalent to the Minkowski
sum inclusion
$\mathcal{C}_{i,k|t} \oplus (-\mathcal{C}_{j,k|t}) \subseteq B_{r_{\mathrm{com}}}(0)$. -/
theorem pairwise_contract_bound_iff_pointwise_add_neg_subset_closedBall {n_p : ℕ}
    (r_com : ℝ) (C_i C_j : Set (Euc n_p)) :
    (∀ p_i ∈ C_i, ∀ p_j ∈ C_j, ‖p_i - p_j‖ ≤ r_com) ↔
      C_i + (-C_j) ⊆ closedBall (0 : Euc n_p) r_com := by
  constructor
  · rintro h _ ⟨p_i, hp_i, neg_p_j, hneg_p_j, rfl⟩
    dsimp only
    rw [mem_neg] at hneg_p_j
    rw [mem_closedBall, dist_zero_right]
    have heq : p_i + neg_p_j = p_i - (-neg_p_j) := by abel
    rw [heq]
    exact h p_i hp_i (-neg_p_j) hneg_p_j
  · intro h p_i hp_i p_j hp_j
    have hmem : p_i + (-p_j) ∈ C_i + (-C_j) :=
      add_mem_add hp_i (neg_mem_neg.mpr hp_j)
    have hball := h hmem
    rw [mem_closedBall, dist_zero_right, ← sub_eq_add_neg] at hball
    exact hball

/-- Equivalent Minkowski difference formulation $\mathcal{C}_{i,k|t} - \mathcal{C}_{j,k|t}
\subseteq B_{r_{\mathrm{com}}}(0)$ of Equation 22. -/
theorem pairwise_contract_bound_iff_pointwise_sub_subset_closedBall {n_p : ℕ}
    (r_com : ℝ) (C_i C_j : Set (Euc n_p)) :
    (∀ p_i ∈ C_i, ∀ p_j ∈ C_j, ‖p_i - p_j‖ ≤ r_com) ↔
      C_i - C_j ⊆ closedBall (0 : Euc n_p) r_com := by
  rw [sub_eq_add_neg]
  exact pairwise_contract_bound_iff_pointwise_add_neg_subset_closedBall r_com C_i C_j

/-- If $\{\mathcal{C}_{i,k|t}\}$ is a valid family of connectivity contracts with respect to
$\mathcal{T}_t$ (Definition 2), and at step $k \le N$ the agent positions satisfy
$p_{i,k|t} \in \mathcal{C}_{i,k|t}$ for all $i \in \mathcal{M}$, then every edge of
$\mathcal{T}_t$ is present in the communication graph $\mathcal{G}(p_{k|t})$:
$\mathcal{T}_t \le \mathcal{G}(p_{k|t})$. -/
theorem ValidConnectivityContracts.subgraph_commGraph {n_p : ℕ} {N : ℕ} {r_com : ℝ}
    {T : SimpleGraph M} {p_tilde : M → ℕ → Euc n_p} {C : M → ℕ → Set (Euc n_p)}
    (hvalid : ValidConnectivityContracts N r_com T p_tilde C)
    {k : ℕ} (hk : k ≤ N) {p : M → Euc n_p}
    (hp : ∀ i : M, p i ∈ C i k) :
    T ≤ commGraph r_com p := by
  intro i j hadj
  rw [commGraph_adj_iff_norm_sub_le]
  exact ⟨T.ne_of_adj hadj, hvalid.pairwise_bound i j hadj k hk (p i) (hp i) (p j) (hp j)⟩

/-- If $\{\mathcal{C}_{i,k|t}\}$ is a valid family of connectivity contracts with respect to a
connected contract graph $\mathcal{T}_t$, and $p_{i,k|t} \in \mathcal{C}_{i,k|t}$ for all
$i \in \mathcal{M}$, then $\mathcal{G}(p_{k|t})$ is connected. -/
theorem ValidConnectivityContracts.commGraph_connected {n_p : ℕ} {N : ℕ} {r_com : ℝ}
    {T : SimpleGraph M} {p_tilde : M → ℕ → Euc n_p} {C : M → ℕ → Set (Euc n_p)}
    (hvalid : ValidConnectivityContracts N r_com T p_tilde C)
    (hT : T.Connected) {k : ℕ} (hk : k ≤ N) {p : M → Euc n_p}
    (hp : ∀ i : M, p i ∈ C i k) :
    (commGraph r_com p).Connected :=
  hT.mono (hvalid.subgraph_commGraph hk hp)

/-- If $\{\mathcal{C}_{i,k|t}\}$ is a valid family of connectivity contracts with respect to a
connected contract graph $\mathcal{T}_t$, and $p_{i,k|t} \in \mathcal{C}_{i,k|t}$ for all
$i \in \mathcal{M}$, then the Fiedler eigenvalue of the communication graph Laplacian is strictly
positive: $\lambda_2(L(p_{k|t})) > 0$. -/
theorem ValidConnectivityContracts.fiedlerEigenvalue_pos [Fintype M] [Nontrivial M]
    {n_p : ℕ} {N : ℕ} {r_com : ℝ}
    {T : SimpleGraph M} {p_tilde : M → ℕ → Euc n_p} {C : M → ℕ → Set (Euc n_p)}
    (hvalid : ValidConnectivityContracts N r_com T p_tilde C)
    (hT : T.Connected) {k : ℕ} (hk : k ≤ N) {p : M → Euc n_p}
    (hp : ∀ i : M, p i ∈ C i k) :
    0 < fiedlerEigenvalue r_com p :=
  fiedlerEigenvalue_pos_of_connected_subgraph hT (hvalid.subgraph_commGraph hk hp)

/-! ## Section III-A: Pairwise Ball and Intersection Contract Construction (Equations 23–24) -/

/-- The pairwise ball contract $\mathcal{B}_{ij,k|t}$ for an edge $(i, j)$ at prediction step $k$
(Equation 23):
$\mathcal{B}_{ij,k|t} :=
B_{r_{\mathrm{com}}/2}\!\left(\frac{\tilde p_{i,k|t} + \tilde p_{j,k|t}}{2}\right)$,
using Mathlib's canonical `midpoint ℝ`. -/
noncomputable def pairwiseBallContract {n_p : ℕ} (r_com : ℝ)
    (p_tilde : M → ℕ → Euc n_p) (i j : M) (k : ℕ) : Set (Euc n_p) :=
  closedBall (midpoint ℝ (p_tilde i k) (p_tilde j k)) (r_com / 2)

theorem pairwiseBallContract_def {n_p : ℕ} (r_com : ℝ)
    (p_tilde : M → ℕ → Euc n_p) (i j : M) (k : ℕ) :
    pairwiseBallContract r_com p_tilde i j k =
      closedBall (midpoint ℝ (p_tilde i k) (p_tilde j k)) (r_com / 2) := rfl

/-- Symmetry of the pairwise ball contract: $\mathcal{B}_{ij,k|t} = \mathcal{B}_{ji,k|t}$
(Section III-D, p. 5: for each maintained edge $(i, j) \in \mathcal{E}_{\mathcal{T}}(t)$, the two
agents construct the exact same pairwise ball). -/
theorem pairwiseBallContract_symm {n_p : ℕ} (r_com : ℝ)
    (p_tilde : M → ℕ → Euc n_p) (i j : M) (k : ℕ) :
    pairwiseBallContract r_com p_tilde i j k = pairwiseBallContract r_com p_tilde j i k := by
  simp [pairwiseBallContract, midpoint_comm]

/-- Convexity of the pairwise ball contract $\mathcal{B}_{ij,k|t}$ (Section III-A, p. 3). -/
theorem convex_pairwiseBallContract {n_p : ℕ} (r_com : ℝ)
    (p_tilde : M → ℕ → Euc n_p) (i j : M) (k : ℕ) :
    Convex ℝ (pairwiseBallContract r_com p_tilde i j k) :=
  convex_closedBall _ _

/-- If $\|\tilde p_{i,k|t} - \tilde p_{j,k|t}\|_2 \le r_{\mathrm{com}}$ (Equation 20), then the
proposed position $\tilde p_{i,k|t}$ belongs to $\mathcal{B}_{ij,k|t}$
(Section III-A, p. 3, lines 606–608). -/
theorem self_mem_pairwiseBallContract {n_p : ℕ} {r_com : ℝ}
    {p_tilde : M → ℕ → Euc n_p} {i j : M} {k : ℕ}
    (hdist : ‖p_tilde i k - p_tilde j k‖ ≤ r_com) :
    p_tilde i k ∈ pairwiseBallContract r_com p_tilde i j k := by
  rw [pairwiseBallContract, mem_closedBall, dist_eq_norm, left_sub_midpoint, norm_smul,
    invOf_eq_inv, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  linarith

/-- If $\|\tilde p_{i,k|t} - \tilde p_{j,k|t}\|_2 \le r_{\mathrm{com}}$ (Equation 20), then the
neighbor's proposed position $\tilde p_{j,k|t}$ also belongs to $\mathcal{B}_{ij,k|t}$
(Section III-A, p. 3, lines 606–608). -/
theorem neighbor_mem_pairwiseBallContract {n_p : ℕ} {r_com : ℝ}
    {p_tilde : M → ℕ → Euc n_p} {i j : M} {k : ℕ}
    (hdist : ‖p_tilde i k - p_tilde j k‖ ≤ r_com) :
    p_tilde j k ∈ pairwiseBallContract r_com p_tilde i j k := by
  rw [pairwiseBallContract_symm]
  apply self_mem_pairwiseBallContract
  rwa [norm_sub_rev]

/-- Any two points $p_i, p_j \in \mathcal{B}_{ij,k|t}$ in the same pairwise ball of radius
$r_{\mathrm{com}} / 2$ have distance at most the diameter $r_{\mathrm{com}}$:
$\|p_i - p_j\|_2 \le r_{\mathrm{com}}$ (Proof of Proposition 1, p. 4, lines 722–728). -/
theorem norm_sub_le_of_mem_pairwiseBallContract {n_p : ℕ} {r_com : ℝ}
    {p_tilde : M → ℕ → Euc n_p} {i j : M} {k : ℕ} {p_i p_j : Euc n_p}
    (hi : p_i ∈ pairwiseBallContract r_com p_tilde i j k)
    (hj : p_j ∈ pairwiseBallContract r_com p_tilde i j k) :
    ‖p_i - p_j‖ ≤ r_com := by
  rw [pairwiseBallContract, mem_closedBall] at hi hj
  have htri : dist p_i p_j ≤
      dist p_i (midpoint ℝ (p_tilde i k) (p_tilde j k)) +
        dist p_j (midpoint ℝ (p_tilde i k) (p_tilde j k)) :=
    dist_triangle_right p_i p_j (midpoint ℝ (p_tilde i k) (p_tilde j k))
  rw [dist_eq_norm] at htri
  linarith

/-- The intersection connectivity contract $\mathcal{C}_{i,k|t}$ assigned to agent $i$ at
prediction step $k$ (Equation 24):
$\mathcal{C}_{i,k|t} := \bigcap_{j \in \mathcal{N}_i^{\mathcal{T}}(t)} \mathcal{B}_{ij,k|t}$. -/
noncomputable def ballConnectivityContract {n_p : ℕ} (r_com : ℝ)
    (T : SimpleGraph M) (p_tilde : M → ℕ → Euc n_p) (i : M) (k : ℕ) : Set (Euc n_p) :=
  ⋂ j ∈ T.neighborSet i, pairwiseBallContract r_com p_tilde i j k

@[simp]
theorem mem_ballConnectivityContract_iff {n_p : ℕ} (r_com : ℝ)
    (T : SimpleGraph M) (p_tilde : M → ℕ → Euc n_p) (i : M) (k : ℕ) (p : Euc n_p) :
    p ∈ ballConnectivityContract r_com T p_tilde i k ↔
      ∀ j : M, T.Adj i j → p ∈ pairwiseBallContract r_com p_tilde i j k := by
  simp [ballConnectivityContract, SimpleGraph.mem_neighborSet]

/-- For every edge $(i, j) \in \mathcal{E}_{\mathcal{T}}(t)$, agent $i$'s connectivity contract
$\mathcal{C}_{i,k|t}$ is a subset of the pairwise ball $\mathcal{B}_{ij,k|t}$. -/
theorem ballConnectivityContract_subset_pairwiseBallContract {n_p : ℕ} (r_com : ℝ)
    (T : SimpleGraph M) (p_tilde : M → ℕ → Euc n_p) {i j : M} (hadj : T.Adj i j) (k : ℕ) :
    ballConnectivityContract r_com T p_tilde i k ⊆
      pairwiseBallContract r_com p_tilde i j k :=
  fun _ hp ↦ (mem_ballConnectivityContract_iff r_com T p_tilde i k _).mp hp j hadj

/-- Every connectivity contract $\mathcal{C}_{i,k|t}$ defined by Equation 24 is convex as an
intersection of convex balls $\mathcal{B}_{ij,k|t}$ (Section III-A, p. 3, lines 621–622). -/
theorem convex_ballConnectivityContract {n_p : ℕ} (r_com : ℝ)
    (T : SimpleGraph M) (p_tilde : M → ℕ → Euc n_p) (i : M) (k : ℕ) :
    Convex ℝ (ballConnectivityContract r_com T p_tilde i k) :=
  convex_iInter fun j ↦ convex_iInter fun _ ↦ convex_pairwiseBallContract r_com p_tilde i j k

/-! ## Section III-A: Proposition 1 (Ball Contracts Preserve Connectivity) -/

/-- First part of **Proposition 1**:
whenever the proposed trajectories satisfy Equation 20
($\|\tilde p_{i,k|t} - \tilde p_{j,k|t}\|_2 \le r_{\mathrm{com}}$ for all edges $(i, j)$ of
$\mathcal{T}_t$ and $k \in \mathbb{N}_0^N$), the intersection contracts
$\{\mathcal{C}_{i,k|t}\}_{i \in \mathcal{M},\, k=0}^N$ defined by Equation 24 form a valid family
of connectivity contracts in the sense of Definition 2 (`ValidConnectivityContracts`). -/
theorem ballConnectivityContract_valid {n_p : ℕ} {N : ℕ} {r_com : ℝ}
    {T : SimpleGraph M} {p_tilde : M → ℕ → Euc n_p}
    (htree : ∀ i j : M, T.Adj i j → ∀ k ≤ N, ‖p_tilde i k - p_tilde j k‖ ≤ r_com) :
    ValidConnectivityContracts N r_com T p_tilde
      (ballConnectivityContract r_com T p_tilde) where
  proposed_mem i k hk := by
    rw [mem_ballConnectivityContract_iff]
    intro j hadj
    exact self_mem_pairwiseBallContract (htree i j hadj k hk)
  pairwise_bound i j hadj k _ p_i hp_i p_j hp_j := by
    have hi : p_i ∈ pairwiseBallContract r_com p_tilde i j k :=
      ballConnectivityContract_subset_pairwiseBallContract r_com T p_tilde hadj k hp_i
    have hj : p_j ∈ pairwiseBallContract r_com p_tilde i j k := by
      rw [pairwiseBallContract_symm]
      exact ballConnectivityContract_subset_pairwiseBallContract r_com T p_tilde
        hadj.symm k hp_j
    exact norm_sub_le_of_mem_pairwiseBallContract hi hj

namespace SwarmSystem

variable (sys : SwarmSystem M)

/-- **Proposition 1 (Ball contracts preserve connectivity)**
(`\label{prop:ball_contracts_preserve_connectivity}`, Section III-A, p. 4, lines 693–736):
Let the proposed trajectories $\tilde p$ be compatible in the sense of Definition 1
(`CompatibleProposedTrajectory`), and let $\mathcal{T}_t$ be connected (`T.Connected`). Then:
1. The sets $\{\mathcal{C}_{i,k|t}\}_{i \in \mathcal{M},\, k=0}^N$ defined by Equation 24
   (`ballConnectivityContract`) are valid connectivity contracts in the sense of Definition 2
   (`ValidConnectivityContracts`).
2. Moreover, if $C_i x_{i,k|t} \in \mathcal{C}_{i,k|t}$ for all $i \in \mathcal{M}$ and
   $k \in \mathbb{N}_0^N$, then $\lambda_2(L(p_{k|t})) > 0$ for all $k \in \mathbb{N}_0^N$
   (where $p_{k|t} = C x_{k|t}$). -/
theorem prop_ball_contracts_preserve_connectivity [Fintype M] [Nontrivial M]
    {N : ℕ} {x_t : ∀ i : M, Euc (sys.n i)}
    {D : M → ℕ → Set (Euc sys.n_p)} {T : SimpleGraph M}
    {p_tilde : M → ℕ → Euc sys.n_p}
    (hcompat : sys.CompatibleProposedTrajectory N x_t D T p_tilde)
    (hT : T.Connected) :
    ValidConnectivityContracts N sys.r_com T p_tilde
      (ballConnectivityContract sys.r_com T p_tilde) ∧
    ∀ x_pred : (ℕ → ∀ i : M, Euc (sys.n i)),
      (∀ (i : M) (k : ℕ), k ≤ N →
        sys.agentPos i (x_pred k i) ∈ ballConnectivityContract sys.r_com T p_tilde i k) →
      ∀ k : ℕ, k ≤ N → 0 < fiedlerEigenvalue sys.r_com (sys.jointPos (x_pred k)) := by
  have hvalid : ValidConnectivityContracts N sys.r_com T p_tilde
      (ballConnectivityContract sys.r_com T p_tilde) :=
    ballConnectivityContract_valid fun i j hadj k hk ↦ hcompat.tree_compat hadj hk
  refine ⟨hvalid, fun x_pred hx k hk ↦ ?_⟩
  exact hvalid.fiedlerEigenvalue_pos hT hk (fun i ↦ hx i k hk)

end SwarmSystem

/-! ## Section III-A & III-D: Inner Approximations, One-Hop Locality, and Robustness Buffer -/

/-- **Polytopic / Convex Inner-Approximation Preservation** (Section III-A, p. 4, lines 738–741):
Replacing the ball-intersection contracts $\mathcal{C}_{i,k|t}$ of Equation 24 by any inner
approximations $\widehat{\mathcal{C}}_{i,k|t} \subseteq \mathcal{C}_{i,k|t}$ that still contain the
proposed positions $\tilde p_{i,k|t}$ preserves Definition 2 (`ValidConnectivityContracts`) and
consequently preserves the connectivity guarantee $\lambda_2(L(p_{k|t})) > 0$. -/
theorem innerApprox_validConnectivityContracts {n_p : ℕ} {N : ℕ} {r_com : ℝ}
    {T : SimpleGraph M} {p_tilde : M → ℕ → Euc n_p}
    {C C_inner : M → ℕ → Set (Euc n_p)}
    (hvalid : ValidConnectivityContracts N r_com T p_tilde C)
    (hsub : ∀ (i : M) (k : ℕ), k ≤ N → C_inner i k ⊆ C i k)
    (hmem : ∀ (i : M) (k : ℕ), k ≤ N → p_tilde i k ∈ C_inner i k) :
    ValidConnectivityContracts N r_com T p_tilde C_inner where
  proposed_mem := hmem
  pairwise_bound i j hadj k hk p_i hp_i p_j hp_j :=
    hvalid.pairwise_bound i j hadj k hk
      p_i (hsub i k hk hp_i) p_j (hsub j k hk hp_j)

/-- **One-Hop Distributed Locality of Contract Computation**
(Section III-D, p. 5, lines 949–964):
Agent $i$'s connectivity contract $\mathcal{C}_{i,k|t}$ in Equation 24 depends solely on agent $i$'s
own proposed position $\tilde p_{i,k|t}$ and the proposed positions
$\{\tilde p_{j,k|t}\}_{j \in \mathcal{N}_i^{\mathcal{T}}(t)}$ of its one-hop neighbors in the
maintained contract graph $\mathcal{T}_t$; no multi-hop trajectory information is used. -/
theorem ballConnectivityContract_one_hop_local {n_p : ℕ} (r_com : ℝ)
    (T : SimpleGraph M) {p_tilde₁ p_tilde₂ : M → ℕ → Euc n_p} (i : M) (k : ℕ)
    (hself : p_tilde₁ i k = p_tilde₂ i k)
    (hneigh : ∀ j : M, T.Adj i j → p_tilde₁ j k = p_tilde₂ j k) :
    ballConnectivityContract r_com T p_tilde₁ i k =
      ballConnectivityContract r_com T p_tilde₂ i k := by
  ext p
  simp only [mem_ballConnectivityContract_iff]
  refine forall_congr' fun j ↦ imp_congr_right fun hadj ↦ ?_
  simp [pairwiseBallContract, hself, hneigh j hadj]

/-- **Tightened-Radius Robustness Buffer** (Section III-D, p. 5, lines 982–986 and
Section IV-A, p. 5, line 1031):
If connectivity contracts are constructed using a tightened communication radius
$r_{\mathrm{com}} - \delta$ (where $\delta \ge 0$ is a robustness buffer for state-estimation
errors, model mismatch, and bounded communication delays), and the planned positions
$p_{i,k|t} \in \mathcal{C}_{i,k|t}^{(r_{\mathrm{com}} - \delta)}$ experience perturbations
$\|\hat p_{i,k|t} - p_{i,k|t}\|_2 \le \delta / 2$, then the actual positions $\hat p_{k|t}$ still
preserve every edge of the connected contract graph $\mathcal{T}_t$ within the true communication
radius $r_{\mathrm{com}}$ and therefore satisfy $\lambda_2(L(\hat p_{k|t})) > 0$. -/
theorem tightened_radius_robust_connectivity [Fintype M] [Nontrivial M]
    {n_p : ℕ} {N : ℕ} {r_com δ : ℝ}
    {T : SimpleGraph M} {p_tilde : M → ℕ → Euc n_p}
    {C : M → ℕ → Set (Euc n_p)}
    (hvalid : ValidConnectivityContracts N (r_com - δ) T p_tilde C)
    (hT : T.Connected) {k : ℕ} (hk : k ≤ N)
    {p p_actual : M → Euc n_p}
    (hp : ∀ i : M, p i ∈ C i k)
    (herr : ∀ i : M, ‖p_actual i - p i‖ ≤ δ / 2) :
    0 < fiedlerEigenvalue r_com p_actual := by
  refine fiedlerEigenvalue_pos_of_connected_subgraph hT ?_
  intro i j hadj
  rw [commGraph_adj_iff_norm_sub_le]
  refine ⟨T.ne_of_adj hadj, ?_⟩
  have hplan : ‖p i - p j‖ ≤ r_com - δ :=
    hvalid.pairwise_bound i j hadj k hk (p i) (hp i) (p j) (hp j)
  have hdecomp : p_actual i - p_actual j =
      (p_actual i - p i) + (p i - p j) + (p j - p_actual j) := by abel
  have htri : ‖p_actual i - p_actual j‖ ≤
      ‖p_actual i - p i‖ + ‖p i - p j‖ + ‖p j - p_actual j‖ := by
    calc ‖p_actual i - p_actual j‖
        = ‖(p_actual i - p i) + (p i - p j) + (p j - p_actual j)‖ := by rw [← hdecomp]
      _ ≤ ‖(p_actual i - p i) + (p i - p j)‖ + ‖p j - p_actual j‖ := norm_add_le _ _
      _ ≤ ‖p_actual i - p i‖ + ‖p i - p j‖ + ‖p j - p_actual j‖ := by
          linarith [norm_add_le (p_actual i - p i) (p i - p j)]
  rw [norm_sub_rev (p j) (p_actual j)] at htri
  linarith [herr i, herr j]

end Papers.arxiv_2609_19912
