module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haotian Xu, Bohui Wang, Shuai Liu, Chao
   Shen, Xiangyu Meng, Guanghui Wen, "A Network Transformation Mapping Approach to
   Synchronization of Multi-Agent Systems With Disconnected Switching Topologies",
   arXiv:2604.23203, https://arxiv.org/abs/2604.23203. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic

/-!
# Core Definitions for Network Transformation Synchronization

This module formalizes the foundational mathematical objects of Haotian Xu, Bohui Wang,
Shuai Liu, Chao Shen, Xiangyu Meng, and Guanghui Wen, *A Network Transformation Mapping
Approach to Synchronization of Multi-Agent Systems With Disconnected Switching Topologies*
(`arXiv:2604.23203`).

## Main declarations

- `Papers.«arxiv-2604.23203».DirectedCommNetwork`, `Papers.«arxiv-2604.23203».SwitchingNetwork`:
  directed follower communication topologies ($\alpha_{ij} \in \{0, 1\}$, arc $j \to i$),
  pinning indicators ($\iota_i \in \{0, 1\}$), and switching topology signals.
- `Papers.«arxiv-2604.23203».isLeaderReachable`, `Papers.«arxiv-2604.23203».transformDelta`,
  `Papers.«arxiv-2604.23203».transformNetwork`,
  `Papers.«arxiv-2604.23203».reachableSubnetwork`,
  `Papers.«arxiv-2604.23203».unreachableSubnetwork`,
  `Papers.«arxiv-2604.23203».augmentedReachableLaplacian`: network transformation mapping,
  reachable/unreachable partition, and augmented Laplacian $\mathcal{H}_\star^\sigma$.
- `Papers.«arxiv-2604.23203».euclidNorm`, `Papers.«arxiv-2604.23203».IsElementwiseLipschitz`,
  `Papers.«arxiv-2604.23203».IsHurwitzRiccatiPair`,
  `Papers.«arxiv-2604.23203».IsObserverHurwitzRiccatiPair`: Euclidean 2-norm, nonlinearity
  assumption, and Hurwitz–Riccati control/observer gain conditions.
- `Papers.«arxiv-2604.23203».IsSwitchingFixedGainTrajectory`,
  `Papers.«arxiv-2604.23203».IsSwitchingAdaptiveTrajectory`,
  `Papers.«arxiv-2604.23203».IsSwitchingObserverTrajectory`,
  `Papers.«arxiv-2604.23203».IsSwitchingAdaptiveObserverTrajectory`: closed-loop piecewise-smooth
  switching trajectories.
- `Papers.«arxiv-2604.23203».SatisfiesAssumption1`,
  `Papers.«arxiv-2604.23203».IsJointlyConnectedWithDirectedPath`,
  `Papers.«arxiv-2604.23203».wpStar`, `Papers.«arxiv-2604.23203».wpDiamond`: exponential
  link-failure Assumption 1, joint connectivity with directed path condition, and rate parameters.

## Source correspondence

- Notation `(N1)`–`(N3)` (`IEEE_TAC2022-V2.tex:213-218`).
- Multi-agent dynamics `(1)`–`(2)` (`IEEE_TAC2022-V2.tex:256-262`), Assumption 1
  (`\label{assum-n}`, `IEEE_TAC2022-V2.tex:268-273`), Assumption 2 (`\label{assum1}`,
  `IEEE_TAC2022-V2.tex:302-305`), Assumption 3 (`\label{assum2}`, `IEEE_TAC2022-V2.tex:307-309`).
- Network transformation mapping (`\label{b1}`–`\label{b2}`, `IEEE_TAC2022-V2.tex:357-362`),
  fixed-gain control law (`\label{u1}`, `IEEE_TAC2022-V2.tex:355`), Theorems 1–2 rates
  (`\label{thm2,rela}`, `\label{thm3}`, `IEEE_TAC2022-V2.tex:432-483`), adaptive control law
  (`\label{u2}`–`\label{u3}`, `IEEE_TAC2022-V2.tex:558-560`), Corollary 1 joint connectivity
  (`IEEE_TAC2022-V2.tex:697-713`), and distributed observers (`\label{do21}`–`\label{do32}`,
  `IEEE_TAC2022-V2.tex:734-751`).

## Formalization notes

See `Papers/arxiv-2604.23203/README.md` (`## Formalization Notes`) for shape notes on observer
equations (`IEEE_TAC2022-V2.tex:744,750`).
-/

namespace Papers.arxiv_2604_23203

open Filter Matrix MeasureTheory ProbabilityTheory BigOperators

public section

noncomputable section

/-! ### 1. Directed Communication Networks and Switching Topologies -/

/-- A directed follower communication network on vertex type `V` with virtual leader pinning.
Following notation `(N2)`, `adj i j = true` encodes a directed communication link $j \to i$
($\alpha_{ij} = 1$), and `pinning i = true` encodes direct access to the virtual leader
($\iota_i = 1$). -/
@[ext]
structure DirectedCommNetwork (V : Type*) where
  /-- Adjacency indicator `adj i j = true` iff there is a directed arc $j \to i$. -/
  adj : V → V → Bool
  /-- Pinning indicator `pinning i = true` iff follower `i` receives the leader state directly. -/
  pinning : V → Bool
  /-- No self-loops in the follower communication graph. -/
  adj_self : ∀ i : V, adj i i = false

/-- Real adjacency matrix $\mathcal{A} = [\alpha_{ij}]$ with entries in $\{0, 1\}$. -/
def DirectedCommNetwork.adjMatrix {V : Type*} (G : DirectedCommNetwork V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.adj i j then 1 else 0

/-- Definitional expansion of `DirectedCommNetwork.adjMatrix`. -/
theorem DirectedCommNetwork.adjMatrix_def {V : Type*} (G : DirectedCommNetwork V) :
    G.adjMatrix = Matrix.of fun i j ↦ if G.adj i j then 1 else 0 := by rfl

/-- Entry evaluation of `DirectedCommNetwork.adjMatrix`. -/
@[simp]
theorem DirectedCommNetwork.adjMatrix_apply {V : Type*} (G : DirectedCommNetwork V) (i j : V) :
    G.adjMatrix i j = if G.adj i j then 1 else 0 := by rfl

/-- In-degree $d_i = \sum_{j \ne i} \alpha_{ij}$ of node `i` in `G`. -/
def DirectedCommNetwork.inDegree {V : Type*} [Fintype V] (G : DirectedCommNetwork V) (i : V) : ℝ :=
  ∑ j : V, G.adjMatrix i j

/-- Definitional expansion of `DirectedCommNetwork.inDegree`. -/
theorem DirectedCommNetwork.inDegree_def {V : Type*} [Fintype V]
    (G : DirectedCommNetwork V) (i : V) :
    G.inDegree i = ∑ j : V, G.adjMatrix i j := by rfl

/-- Graph Laplacian matrix $\mathcal{L} = \mathcal{D} - \mathcal{A}$ of `G`. -/
def DirectedCommNetwork.laplacianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) : Matrix V V ℝ :=
  Matrix.diagonal G.inDegree - G.adjMatrix

/-- Definitional expansion of `DirectedCommNetwork.laplacianMatrix`. -/
theorem DirectedCommNetwork.laplacianMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) :
    G.laplacianMatrix = Matrix.diagonal G.inDegree - G.adjMatrix := by rfl

/-- Diagonal pinning matrix $\mathcal{S} = \mathrm{diag}\{\iota_1, \dots, \iota_N\}$. -/
def DirectedCommNetwork.pinningMatrix {V : Type*} [DecidableEq V]
    (G : DirectedCommNetwork V) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ if G.pinning i then 1 else 0

/-- Definitional expansion of `DirectedCommNetwork.pinningMatrix`. -/
theorem DirectedCommNetwork.pinningMatrix_def {V : Type*} [DecidableEq V]
    (G : DirectedCommNetwork V) :
    G.pinningMatrix = Matrix.diagonal fun i ↦ if G.pinning i then 1 else 0 := by rfl

/-- Augmented Laplacian matrix $\mathcal{H} = \mathcal{L} + \mathcal{S}$ of `G`. -/
def DirectedCommNetwork.augmentedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) : Matrix V V ℝ :=
  G.laplacianMatrix + G.pinningMatrix

/-- Definitional expansion of `DirectedCommNetwork.augmentedLaplacian`. -/
theorem DirectedCommNetwork.augmentedLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) :
    G.augmentedLaplacian = G.laplacianMatrix + G.pinningMatrix := by rfl

/-- A switching communication network indexed by mode set `P` over followers `V`, with
switching signal $\sigma : \mathbb{R} \to P$. -/
@[ext]
structure SwitchingNetwork (P V : Type*) where
  /-- Network topology in mode `p`. -/
  modeGraph : P → DirectedCommNetwork V
  /-- Time-varying switching signal $\sigma(t)$. -/
  signal : ℝ → P

/-- Active communication network $\mathcal{G}^{\sigma(t)}$ at time `t`. -/
def SwitchingNetwork.activeGraph {P V : Type*} (S : SwitchingNetwork P V) (t : ℝ) :
    DirectedCommNetwork V :=
  S.modeGraph (S.signal t)

/-- Definitional expansion of `SwitchingNetwork.activeGraph`. -/
theorem SwitchingNetwork.activeGraph_def {P V : Type*} (S : SwitchingNetwork P V) (t : ℝ) :
    S.activeGraph t = S.modeGraph (S.signal t) := by rfl

/-- Directed walk predicate from `u` to `v` in `G` (arc $a \to b$ corresponds to `G.adj b a`). -/
def HasDirectedPath {V : Type*} (G : DirectedCommNetwork V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ G.adj b a = true) u v

/-- Definitional expansion of `HasDirectedPath`. -/
theorem hasDirectedPath_def {V : Type*} (G : DirectedCommNetwork V) (u v : V) :
    HasDirectedPath G u v = Relation.ReflTransGen (fun a b ↦ G.adj b a = true) u v := by rfl

/-- Node `i` is leader-reachable ($\ell_i^\sigma = 1$) if there is a directed path from some
pinning node $k \in \mathcal{I}^\sigma$ to `i` (including $0$-hop paths when `i` is itself
pinned). -/
def isLeaderReachable {V : Type*} (G : DirectedCommNetwork V) (i : V) : Prop :=
  ∃ k : V, G.pinning k = true ∧ HasDirectedPath G k i

/-- Definitional expansion of `isLeaderReachable`. -/
theorem isLeaderReachable_def {V : Type*} (G : DirectedCommNetwork V) (i : V) :
    isLeaderReachable G i = ∃ k : V, G.pinning k = true ∧ HasDirectedPath G k i := by rfl

/-- Characterization of `isLeaderReachable`. -/
@[simp]
theorem isLeaderReachable_iff {V : Type*} (G : DirectedCommNetwork V) (i : V) :
    isLeaderReachable G i ↔ ∃ k : V, G.pinning k = true ∧ HasDirectedPath G k i := by rfl

/-- Classical decidability instance for `isLeaderReachable G`. -/
instance instDecidablePredIsLeaderReachable {V : Type*} (G : DirectedCommNetwork V) :
    DecidablePred (isLeaderReachable G) :=
  Classical.decPred _

/-- Network `G` contains a directed spanning tree rooted at the virtual leader iff every
follower `i` is leader-reachable. -/
def HasLeaderSpanningTree {V : Type*} (G : DirectedCommNetwork V) : Prop :=
  ∀ i : V, isLeaderReachable G i

/-- Definitional expansion of `HasLeaderSpanningTree`. -/
theorem hasLeaderSpanningTree_def {V : Type*} (G : DirectedCommNetwork V) :
    HasLeaderSpanningTree G = ∀ i : V, isLeaderReachable G i := by rfl

/-- Union network $\bar{\mathcal{E}}_\cup = \bigcup_{p \in P} \bar{\mathcal{E}}^p$ of a family
of directed communication networks. -/
def unionNetwork {P V : Type*} [Fintype P] (nets : P → DirectedCommNetwork V) :
    DirectedCommNetwork V where
  adj i j := decide (∃ p : P, (nets p).adj i j = true)
  pinning i := decide (∃ p : P, (nets p).pinning i = true)
  adj_self i := by simp [DirectedCommNetwork.adj_self]

/-- Entry evaluation of `unionNetwork.adj`. -/
@[simp]
theorem unionNetwork_adj {P V : Type*} [Fintype P] (nets : P → DirectedCommNetwork V) (i j : V) :
    (unionNetwork nets).adj i j = decide (∃ p : P, (nets p).adj i j = true) := by rfl

/-- Entry evaluation of `unionNetwork.pinning`. -/
@[simp]
theorem unionNetwork_pinning {P V : Type*} [Fintype P] (nets : P → DirectedCommNetwork V) (i : V) :
    (unionNetwork nets).pinning i = decide (∃ p : P, (nets p).pinning i = true) := by rfl

/-- Real-time disconnected and jointly connected topology family (`\label{assum-n}` part 1):
no individual topology contains a leader-rooted spanning tree, while their union does. -/
def IsRealTimeDisconnectedJointlyConnected {P V : Type*} [Fintype P]
    (nets : P → DirectedCommNetwork V) : Prop :=
  (∀ p : P, ¬ HasLeaderSpanningTree (nets p)) ∧ HasLeaderSpanningTree (unionNetwork nets)

/-- Definitional expansion of `IsRealTimeDisconnectedJointlyConnected`. -/
theorem isRealTimeDisconnectedJointlyConnected_def {P V : Type*} [Fintype P]
    (nets : P → DirectedCommNetwork V) :
    IsRealTimeDisconnectedJointlyConnected nets =
      ((∀ p : P, ¬ HasLeaderSpanningTree (nets p)) ∧
        HasLeaderSpanningTree (unionNetwork nets)) := by rfl

/-! ### 2. Network Transformation Mapping and Subgraph Decomposition -/

/-- Network transformation filter weight $\delta_{ij}^\sigma = \ell_i^\sigma \wedge \ell_j^\sigma$
(`\label{b2}`). -/
def transformDelta {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (i j : V) : Bool :=
  decide (isLeaderReachable G i) && decide (isLeaderReachable G j)

/-- Definitional expansion of `transformDelta`. -/
theorem transformDelta_def {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (i j : V) :
    transformDelta G i j = (decide (isLeaderReachable G i) && decide (isLeaderReachable G j)) := by
  rfl

/-- Transformed communication network with adjacency $\beta_{ij}^\sigma = \alpha_{ij}^\sigma
\delta_{ij}^\sigma$ (`\label{b1}`) and identical pinning set. -/
def transformNetwork {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] : DirectedCommNetwork V where
  adj i j := G.adj i j && transformDelta G i j
  pinning := G.pinning
  adj_self i := by simp [DirectedCommNetwork.adj_self]

/-- Adjacency evaluation of `transformNetwork`. -/
@[simp]
theorem transformNetwork_adj {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (i j : V) :
    (transformNetwork G).adj i j = (G.adj i j && transformDelta G i j) := by rfl

/-- Pinning evaluation of `transformNetwork`. -/
@[simp]
theorem transformNetwork_pinning {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (i : V) :
    (transformNetwork G).pinning i = G.pinning i := by rfl

/-- Reachable node subtype $\mathcal{V}_\star^\sigma = \{i \in \mathcal{V} \mid
\ell_i^\sigma = 1\}$. -/
abbrev ReachableNode {V : Type*} (G : DirectedCommNetwork V) : Type _ :=
  {i : V // isLeaderReachable G i}

/-- Unreachable node subtype $\mathcal{V}_\diamond^\sigma = \{i \in \mathcal{V} \mid
\ell_i^\sigma = 0\}$. -/
abbrev UnreachableNode {V : Type*} (G : DirectedCommNetwork V) : Type _ :=
  {i : V // ¬ isLeaderReachable G i}

/-- Induced transformed subnetwork $\mathcal{G}_\star^\sigma$ on $\mathcal{V}_\star^\sigma$. -/
def reachableSubnetwork {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] : DirectedCommNetwork (ReachableNode G) where
  adj u v := (transformNetwork G).adj u.1 v.1
  pinning u := G.pinning u.1
  adj_self u := (transformNetwork G).adj_self u.1

/-- Adjacency evaluation of `reachableSubnetwork`. -/
theorem reachableSubnetwork_adj {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u v : ReachableNode G) :
    (reachableSubnetwork G).adj u v = (transformNetwork G).adj u.1 v.1 := by rfl

/-- Pinning evaluation of `reachableSubnetwork`. -/
@[simp]
theorem reachableSubnetwork_pinning {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u : ReachableNode G) :
    (reachableSubnetwork G).pinning u = G.pinning u.1 := by rfl

/-- Induced transformed subnetwork $\mathcal{G}_\diamond^\sigma$ on
$\mathcal{V}_\diamond^\sigma$. -/
def unreachableSubnetwork {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] : DirectedCommNetwork (UnreachableNode G) where
  adj u v := (transformNetwork G).adj u.1 v.1
  pinning u := G.pinning u.1
  adj_self u := (transformNetwork G).adj_self u.1

/-- Adjacency evaluation of `unreachableSubnetwork`. -/
theorem unreachableSubnetwork_adj {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u v : UnreachableNode G) :
    (unreachableSubnetwork G).adj u v = (transformNetwork G).adj u.1 v.1 := by rfl

/-- Pinning evaluation of `unreachableSubnetwork`. -/
@[simp]
theorem unreachableSubnetwork_pinning {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u : UnreachableNode G) :
    (unreachableSubnetwork G).pinning u = G.pinning u.1 := by rfl

/-- Reachable subgraph Laplacian $\mathcal{L}_\star^\sigma$. -/
def reachableLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)] :
    Matrix (ReachableNode G) (ReachableNode G) ℝ :=
  (reachableSubnetwork G).laplacianMatrix

/-- Definitional expansion of `reachableLaplacian`. -/
theorem reachableLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)] :
    reachableLaplacian G = (reachableSubnetwork G).laplacianMatrix := by rfl

/-- Unreachable subgraph Laplacian $\mathcal{L}_\diamond^\sigma$. -/
def unreachableLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)] :
    Matrix (UnreachableNode G) (UnreachableNode G) ℝ :=
  (unreachableSubnetwork G).laplacianMatrix

/-- Definitional expansion of `unreachableLaplacian`. -/
theorem unreachableLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)] :
    unreachableLaplacian G = (unreachableSubnetwork G).laplacianMatrix := by rfl

/-- Reachable subgraph pinning matrix $\mathcal{S}_\star^\sigma$. -/
def reachablePinningMatrix {V : Type*} [DecidableEq V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)] :
    Matrix (ReachableNode G) (ReachableNode G) ℝ :=
  (reachableSubnetwork G).pinningMatrix

/-- Definitional expansion of `reachablePinningMatrix`. -/
theorem reachablePinningMatrix_def {V : Type*} [DecidableEq V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)] :
    reachablePinningMatrix G = (reachableSubnetwork G).pinningMatrix := by rfl

/-- Augmented Laplacian $\mathcal{H}_\star^\sigma = \mathcal{L}_\star^\sigma +
\mathcal{S}_\star^\sigma$ of the reachable subgraph. -/
def augmentedReachableLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)] :
    Matrix (ReachableNode G) (ReachableNode G) ℝ :=
  (reachableSubnetwork G).augmentedLaplacian

/-- Definitional expansion of `augmentedReachableLaplacian`. -/
theorem augmentedReachableLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)] :
    augmentedReachableLaplacian G = (reachableSubnetwork G).augmentedLaplacian := by rfl

/-! ### 3. Norms, Multi-Agent Dynamics, Control Laws, and Observers -/

/-- Matrix symmetrization $\mathrm{sym}\{M\} = M + M^T$ (`(N1)`). -/
def symMat {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ :=
  M + Mᵀ

/-- Definitional expansion of `symMat`. -/
theorem symMat_def {n : Type*} (M : Matrix n n ℝ) :
    symMat M = M + Mᵀ := by rfl

/-- Entry evaluation of `symMat`. -/
@[simp]
theorem symMat_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    symMat M i j = M i j + M j i := by rfl

/-- Symmetric form property of `symMat`. -/
@[simp]
theorem symMat_transpose {n : Type*} (M : Matrix n n ℝ) :
    (symMat M)ᵀ = symMat M := by
  simp [symMat, add_comm]

/-- Hermitian property of `symMat`. -/
theorem isHermitian_symMat {n : Type*} (M : Matrix n n ℝ) :
    (symMat M).IsHermitian :=
  symMat_transpose M

/-- Euclidean 2-norm $\|x\|_2 = \sqrt{x^T x}$ (`(N3)`). -/
def euclidNorm {n : Type*} [Fintype n] (x : n → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ x)

/-- Definitional expansion of `euclidNorm`. -/
theorem euclidNorm_def {n : Type*} [Fintype n] (x : n → ℝ) :
    euclidNorm x = Real.sqrt (x ⬝ᵥ x) := by rfl

/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

/-- Squared Euclidean 2-norm equals the self dot product. -/
theorem euclidNorm_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    euclidNorm x ^ 2 = x ⬝ᵥ x := by
  refine Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_self_nonneg (x i)

/-- Coordinate bound $|x_k| \le \|x\|_2$. -/
theorem abs_apply_le_euclidNorm {n : Type*} [Fintype n] (x : n → ℝ) (k : n) :
    |x k| ≤ euclidNorm x := by
  rw [euclidNorm_def, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  calc
    x k ^ 2 = x k * x k := sq _
    _ ≤ ∑ i : n, x i * x i :=
      Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ k)

/-- Sup-norm vs Euclidean 2-norm bound `‖x‖ ≤ euclidNorm x`. -/
theorem piNorm_le_euclidNorm {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖x‖ ≤ euclidNorm x := by
  rw [pi_norm_le_iff_of_nonneg (euclidNorm_nonneg x)]
  intro k
  simpa [Real.norm_eq_abs] using abs_apply_le_euclidNorm x k

/-- Weighted quadratic form $\|x\|_P = x^T P x$ (`(N3)`). -/
def weightedQuadNorm {n : Type*} [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x)

/-- Definitional expansion of `weightedQuadNorm`. -/
theorem weightedQuadNorm_def {n : Type*} [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) :
    weightedQuadNorm P x = x ⬝ᵥ (P *ᵥ x) := by rfl

/-- Elementwise Lipschitz condition with constant $\rho \ge 0$ (`\label{assum1}`). -/
def IsElementwiseLipschitz {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ (x y : Fin n → ℝ) (k : Fin n), |f x k - f y k| ≤ ρ * euclidNorm (x - y)

/-- Definitional expansion of `IsElementwiseLipschitz`. -/
theorem isElementwiseLipschitz_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (ρ : ℝ) :
    IsElementwiseLipschitz f ρ =
      (0 ≤ ρ ∧ ∀ (x y : Fin n → ℝ) (k : Fin n), |f x k - f y k| ≤ ρ * euclidNorm (x - y)) := by
  rfl

/-- Hurwitz feedback gain `K` and Lyapunov matrix `P > 0` satisfying
$\mathrm{sym}\{P(A - \kappa_* B K)\} = -\kappa_* I_n$ (`\label{thm2}`, `\label{thm1}`). -/
def IsHurwitzRiccatiPair {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (κstar : ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < κstar ∧
    (A - κstar • (B * K)).IsHurwitzStable ∧
    P.PosDef ∧
    symMat (P * (A - κstar • (B * K))) = -κstar • 1

/-- Definitional expansion of `IsHurwitzRiccatiPair`. -/
theorem isHurwitzRiccatiPair_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (κstar : ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsHurwitzRiccatiPair A B κstar K P =
      (0 < κstar ∧ (A - κstar • (B * K)).IsHurwitzStable ∧ P.PosDef ∧
        symMat (P * (A - κstar • (B * K))) = -κstar • 1) := by rfl

/-- Combined neighbor synchronization error $\xi_i = \sum_{j} \beta_{ij}(x_j - x_i) +
\iota_i(x_0 - x_i)$ under the transformed network. -/
def neighborSyncSignal {V : Type*} [Fintype V] {n : ℕ}
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (x₀ : Fin n → ℝ) (x : V → Fin n → ℝ) (i : V) : Fin n → ℝ :=
  (∑ j : V, (transformNetwork G).adjMatrix i j • (x j - x i)) +
    (if G.pinning i then (1 : ℝ) else 0) • (x₀ - x i)

/-- Definitional expansion of `neighborSyncSignal`. -/
theorem neighborSyncSignal_def {V : Type*} [Fintype V] {n : ℕ}
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (x₀ : Fin n → ℝ) (x : V → Fin n → ℝ) (i : V) :
    neighborSyncSignal G x₀ x i =
      (∑ j : V, (transformNetwork G).adjMatrix i j • (x j - x i)) +
        (if G.pinning i then (1 : ℝ) else 0) • (x₀ - x i) := by rfl

/-- Feedback gain matrix $\mathcal{K} = K K^T B^T P \in \mathbb{R}^{m \times n}$
(`\label{app-Th1}`, `\label{thm1}`). -/
def feedbackGainMatrix {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  K * Kᵀ * Bᵀ * P

/-- Definitional expansion of `feedbackGainMatrix`. -/
theorem feedbackGainMatrix_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    feedbackGainMatrix B K P = K * Kᵀ * Bᵀ * P := by rfl

/-- Fixed-gain pinning control input $u_i = \kappa_i \mathcal{K} \xi_i \in \mathbb{R}^m$
(`\label{u1}`). -/
def fixedControlInput {V : Type*} [Fintype V] {n m : ℕ}
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (κ : V → ℝ) (Kcal : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) (x : V → Fin n → ℝ) (i : V) : Fin m → ℝ :=
  κ i • (Kcal *ᵥ neighborSyncSignal G x₀ x i)

/-- Definitional expansion of `fixedControlInput`. -/
theorem fixedControlInput_def {V : Type*} [Fintype V] {n m : ℕ}
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (κ : V → ℝ) (Kcal : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) (x : V → Fin n → ℝ) (i : V) :
    fixedControlInput G κ Kcal x₀ x i = κ i • (Kcal *ᵥ neighborSyncSignal G x₀ x i) := by rfl

/-- Differentiable multi-agent trajectory on `I` under fixed coupling gains `κ` and constant
topology `G` (`(1)`–`(2)`, `\label{u1}`). -/
def IsFixedGainTrajectoryOn {V : Type*} [Fintype V] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (κ : V → ℝ)
    (Kcal : Matrix (Fin m) (Fin n) ℝ) (I : Set ℝ)
    (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x₀ (A *ᵥ x₀ t + f (x₀ t)) t ∧
    ∀ i : V, HasDerivAt (x i)
      (A *ᵥ x i t + f (x i t) +
        B *ᵥ fixedControlInput G κ Kcal (x₀ t) (fun j ↦ x j t) i) t

/-- Definitional expansion of `IsFixedGainTrajectoryOn`. -/
theorem isFixedGainTrajectoryOn_def {V : Type*} [Fintype V] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (κ : V → ℝ)
    (Kcal : Matrix (Fin m) (Fin n) ℝ) (I : Set ℝ)
    (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) :
    IsFixedGainTrajectoryOn A B f G κ Kcal I x₀ x =
      (∀ t ∈ I, HasDerivAt x₀ (A *ᵥ x₀ t + f (x₀ t)) t ∧
        ∀ i : V, HasDerivAt (x i)
          (A *ᵥ x i t + f (x i t) +
            B *ᵥ fixedControlInput G κ Kcal (x₀ t) (fun j ↦ x j t) i) t) := by rfl

/-- Adaptive coupling gain dynamics (`\label{u2}`–`\label{u3}`) on `I`:
$u_i = (\gamma_i + \omega_i)\mathcal{K}\xi_i$ and $\dot{\gamma}_i = \omega_i = \|\xi_i\|_P^2$. -/
def IsAdaptiveTrajectoryOn {V : Type*} [Fintype V] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (P : Matrix (Fin n) (Fin n) ℝ)
    (Kcal : Matrix (Fin m) (Fin n) ℝ) (I : Set ℝ)
    (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) (γ : V → ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x₀ (A *ᵥ x₀ t + f (x₀ t)) t ∧
    ∀ i : V,
      let ξi := neighborSyncSignal G (x₀ t) (fun j ↦ x j t) i
      let ωi := weightedQuadNorm P ξi
      HasDerivAt (γ i) ωi t ∧
      HasDerivAt (x i) (A *ᵥ x i t + f (x i t) + B *ᵥ ((γ i t + ωi) • (Kcal *ᵥ ξi))) t

/-- Definitional expansion of `IsAdaptiveTrajectoryOn`. -/
theorem isAdaptiveTrajectoryOn_def {V : Type*} [Fintype V] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (P : Matrix (Fin n) (Fin n) ℝ)
    (Kcal : Matrix (Fin m) (Fin n) ℝ) (I : Set ℝ)
    (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) (γ : V → ℝ → ℝ) :
    IsAdaptiveTrajectoryOn A B f G P Kcal I x₀ x γ =
      (∀ t ∈ I, HasDerivAt x₀ (A *ᵥ x₀ t + f (x₀ t)) t ∧
        ∀ i : V,
          let ξi := neighborSyncSignal G (x₀ t) (fun j ↦ x j t) i
          let ωi := weightedQuadNorm P ξi
          HasDerivAt (γ i) ωi t ∧
          HasDerivAt (x i)
            (A *ᵥ x i t + f (x i t) + B *ᵥ ((γ i t + ωi) • (Kcal *ᵥ ξi))) t) := by rfl

/-- Observer innovation signal $\zeta_i = \sum_j \beta_{ij}(C \hat{x}_j - C \hat{x}_i) +
\iota_i(C x_0 - C \hat{x}_i)$ (`\label{do22}`). -/
def observerInnovation {V : Type*} [Fintype V] {n p : ℕ}
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (C : Matrix (Fin p) (Fin n) ℝ) (x₀ : Fin n → ℝ) (xhat : V → Fin n → ℝ) (i : V) :
    Fin p → ℝ :=
  (∑ j : V, (transformNetwork G).adjMatrix i j • (C *ᵥ xhat j - C *ᵥ xhat i)) +
    (if G.pinning i then (1 : ℝ) else 0) • (C *ᵥ x₀ - C *ᵥ xhat i)

/-- Definitional expansion of `observerInnovation`. -/
theorem observerInnovation_def {V : Type*} [Fintype V] {n p : ℕ}
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (C : Matrix (Fin p) (Fin n) ℝ) (x₀ : Fin n → ℝ) (xhat : V → Fin n → ℝ) (i : V) :
    observerInnovation G C x₀ xhat i =
      (∑ j : V, (transformNetwork G).adjMatrix i j • (C *ᵥ xhat j - C *ᵥ xhat i)) +
        (if G.pinning i then (1 : ℝ) else 0) • (C *ᵥ x₀ - C *ᵥ xhat i) := by rfl

/-- Observer Hurwitz–Riccati pair: $A - \kappa_* K C$ is Hurwitz stable, $P > 0$, and
$\mathrm{sym}\{P(A - \kappa_* K C)\} = -\kappa_* I_n$ (`IEEE_TAC2022-V2.tex:744`). -/
def IsObserverHurwitzRiccatiPair {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (κstar : ℝ)
    (K : Matrix (Fin n) (Fin p) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < κstar ∧
    (A - κstar • (K * C)).IsHurwitzStable ∧
    P.PosDef ∧
    symMat (P * (A - κstar • (K * C))) = -κstar • 1

/-- Definitional expansion of `IsObserverHurwitzRiccatiPair`. -/
theorem isObserverHurwitzRiccatiPair_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (κstar : ℝ)
    (K : Matrix (Fin n) (Fin p) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsObserverHurwitzRiccatiPair A C κstar K P =
      (0 < κstar ∧ (A - κstar • (K * C)).IsHurwitzStable ∧ P.PosDef ∧
        symMat (P * (A - κstar • (K * C))) = -κstar • 1) := by rfl

/-- Distributed observer gain matrix $\mathcal{K} = P^{-1} C^T K^T P^2 K C$
(`IEEE_TAC2022-V2.tex:744`, for square output $p = n$). -/
def observerGainMatrix {n : ℕ} (P C K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P⁻¹ * Cᵀ * Kᵀ * (P * P) * K * C

/-- Definitional expansion of `observerGainMatrix`. -/
theorem observerGainMatrix_def {n : ℕ} (P C K : Matrix (Fin n) (Fin n) ℝ) :
    observerGainMatrix P C K = P⁻¹ * Cᵀ * Kᵀ * (P * P) * K * C := by rfl

/-- Distributed observer trajectory with fixed coupling gains (`\label{do21}`–`\label{do22}`). -/
def IsDistributedObserverTrajectoryOn {V : Type*} [Fintype V] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (κ : V → ℝ)
    (Kobs : Matrix (Fin n) (Fin p) ℝ) (I : Set ℝ)
    (x₀ : ℝ → Fin n → ℝ) (xhat : V → ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x₀ (A *ᵥ x₀ t + f (x₀ t)) t ∧
    ∀ i : V, HasDerivAt (xhat i)
      (A *ᵥ xhat i t + f (xhat i t) +
        κ i • (Kobs *ᵥ observerInnovation G C (x₀ t) (fun j ↦ xhat j t) i)) t

/-- Definitional expansion of `IsDistributedObserverTrajectoryOn`. -/
theorem isDistributedObserverTrajectoryOn_def {V : Type*} [Fintype V] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (κ : V → ℝ)
    (Kobs : Matrix (Fin n) (Fin p) ℝ) (I : Set ℝ)
    (x₀ : ℝ → Fin n → ℝ) (xhat : V → ℝ → Fin n → ℝ) :
    IsDistributedObserverTrajectoryOn A C f G κ Kobs I x₀ xhat =
      (∀ t ∈ I, HasDerivAt x₀ (A *ᵥ x₀ t + f (x₀ t)) t ∧
        ∀ i : V, HasDerivAt (xhat i)
          (A *ᵥ xhat i t + f (xhat i t) +
            κ i • (Kobs *ᵥ observerInnovation G C (x₀ t) (fun j ↦ xhat j t) i)) t) := by rfl

/-- Adaptive distributed observer trajectory (`\label{do31}`–`\label{do32}`, square output
$p = n$). -/
def IsAdaptiveObserverTrajectoryOn {V : Type*} [Fintype V] {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (P Kobs : Matrix (Fin n) (Fin n) ℝ) (I : Set ℝ)
    (x₀ : ℝ → Fin n → ℝ) (xhat : V → ℝ → Fin n → ℝ) (γ : V → ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x₀ (A *ᵥ x₀ t + f (x₀ t)) t ∧
    ∀ i : V,
      let ζi := observerInnovation G C (x₀ t) (fun j ↦ xhat j t) i
      let ωi := weightedQuadNorm P ζi
      HasDerivAt (γ i) ωi t ∧
      HasDerivAt (xhat i)
        (A *ᵥ xhat i t + f (xhat i t) + (γ i t + ωi) • (Kobs *ᵥ ζi)) t

/-- Definitional expansion of `IsAdaptiveObserverTrajectoryOn`. -/
theorem isAdaptiveObserverTrajectoryOn_def {V : Type*} [Fintype V] {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (P Kobs : Matrix (Fin n) (Fin n) ℝ) (I : Set ℝ)
    (x₀ : ℝ → Fin n → ℝ) (xhat : V → ℝ → Fin n → ℝ) (γ : V → ℝ → ℝ) :
    IsAdaptiveObserverTrajectoryOn A C f G P Kobs I x₀ xhat γ =
      (∀ t ∈ I, HasDerivAt x₀ (A *ᵥ x₀ t + f (x₀ t)) t ∧
        ∀ i : V,
          let ζi := observerInnovation G C (x₀ t) (fun j ↦ xhat j t) i
          let ωi := weightedQuadNorm P ζi
          HasDerivAt (γ i) ωi t ∧
          HasDerivAt (xhat i)
            (A *ᵥ xhat i t + f (xhat i t) + (γ i t + ωi) • (Kobs *ᵥ ζi)) t) := by rfl

/-! ### 4. Switching Trajectories, Assumption 1, and Spectral Quantities -/

/-- A strictly increasing, unbounded partition $0 = t_0 < t_1 < t_2 < \dots \to +\infty$ of
switching instants on $[0, \infty)$. -/
def IsSwitchingPartition (t : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ StrictMono t ∧ Tendsto t atTop atTop

/-- Definitional expansion of `IsSwitchingPartition`. -/
theorem isSwitchingPartition_def (t : ℕ → ℝ) :
    IsSwitchingPartition t = (t 0 = 0 ∧ StrictMono t ∧ Tendsto t atTop atTop) := by rfl

/-- Piecewise-constant switching signal $\sigma : \mathbb{R} \to P$ constant on every dwell
interval $[t_k, t_{k+1})$ of `t` (`(N2)`). -/
def IsPiecewiseConstantOn {P : Type*} (t : ℕ → ℝ) (σ : ℝ → P) : Prop :=
  IsSwitchingPartition t ∧ ∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)), σ s = σ (t k)

/-- Definitional expansion of `IsPiecewiseConstantOn`. -/
theorem isPiecewiseConstantOn_def {P : Type*} (t : ℕ → ℝ) (σ : ℝ → P) :
    IsPiecewiseConstantOn t σ =
      (IsSwitchingPartition t ∧ ∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)), σ s = σ (t k)) := by rfl

/-- Switching fixed-gain closed-loop trajectory on $[0, \infty)$: continuous states matching
the fixed-gain ODE on each open dwell interval $(t_k, t_{k+1})$. -/
def IsSwitchingFixedGainTrajectory {P V : Type*} [Fintype V] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (S : SwitchingNetwork P V)
    [∀ G : DirectedCommNetwork V, DecidablePred (isLeaderReachable G)]
    (κ : V → ℝ) (Kcal : Matrix (Fin m) (Fin n) ℝ) (t : ℕ → ℝ)
    (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) : Prop :=
  IsPiecewiseConstantOn t S.signal ∧
    ContinuousOn x₀ (Set.Ici 0) ∧
    (∀ i : V, ContinuousOn (x i) (Set.Ici 0)) ∧
    ∀ k : ℕ, IsFixedGainTrajectoryOn A B f (S.activeGraph (t k)) κ Kcal
      (Set.Ioo (t k) (t (k + 1))) x₀ x

/-- Definitional expansion of `IsSwitchingFixedGainTrajectory`. -/
theorem isSwitchingFixedGainTrajectory_def {P V : Type*} [Fintype V] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (S : SwitchingNetwork P V)
    [∀ G : DirectedCommNetwork V, DecidablePred (isLeaderReachable G)]
    (κ : V → ℝ) (Kcal : Matrix (Fin m) (Fin n) ℝ) (t : ℕ → ℝ)
    (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) :
    IsSwitchingFixedGainTrajectory A B f S κ Kcal t x₀ x =
      (IsPiecewiseConstantOn t S.signal ∧
        ContinuousOn x₀ (Set.Ici 0) ∧
        (∀ i : V, ContinuousOn (x i) (Set.Ici 0)) ∧
        ∀ k : ℕ, IsFixedGainTrajectoryOn A B f (S.activeGraph (t k)) κ Kcal
          (Set.Ioo (t k) (t (k + 1))) x₀ x) := by rfl

/-- Switching adaptive closed-loop trajectory on $[0, \infty)$ (`\label{u2}`–`\label{u3}`). -/
def IsSwitchingAdaptiveTrajectory {P V : Type*} [Fintype V] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (S : SwitchingNetwork P V)
    [∀ G : DirectedCommNetwork V, DecidablePred (isLeaderReachable G)]
    (Pmat : Matrix (Fin n) (Fin n) ℝ) (Kcal : Matrix (Fin m) (Fin n) ℝ) (t : ℕ → ℝ)
    (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) (γ : V → ℝ → ℝ) : Prop :=
  IsPiecewiseConstantOn t S.signal ∧
    ContinuousOn x₀ (Set.Ici 0) ∧
    (∀ i : V, ContinuousOn (x i) (Set.Ici 0)) ∧
    (∀ i : V, ContinuousOn (γ i) (Set.Ici 0)) ∧
    ∀ k : ℕ, IsAdaptiveTrajectoryOn A B f (S.activeGraph (t k)) Pmat Kcal
      (Set.Ioo (t k) (t (k + 1))) x₀ x γ

/-- Definitional expansion of `IsSwitchingAdaptiveTrajectory`. -/
theorem isSwitchingAdaptiveTrajectory_def {P V : Type*} [Fintype V] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (S : SwitchingNetwork P V)
    [∀ G : DirectedCommNetwork V, DecidablePred (isLeaderReachable G)]
    (Pmat : Matrix (Fin n) (Fin n) ℝ) (Kcal : Matrix (Fin m) (Fin n) ℝ) (t : ℕ → ℝ)
    (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) (γ : V → ℝ → ℝ) :
    IsSwitchingAdaptiveTrajectory A B f S Pmat Kcal t x₀ x γ =
      (IsPiecewiseConstantOn t S.signal ∧
        ContinuousOn x₀ (Set.Ici 0) ∧
        (∀ i : V, ContinuousOn (x i) (Set.Ici 0)) ∧
        (∀ i : V, ContinuousOn (γ i) (Set.Ici 0)) ∧
        ∀ k : ℕ, IsAdaptiveTrajectoryOn A B f (S.activeGraph (t k)) Pmat Kcal
          (Set.Ioo (t k) (t (k + 1))) x₀ x γ) := by rfl

/-- Switching fixed-gain distributed observer trajectory on $[0, \infty)$
(`\label{do21}`–`\label{do22}`). -/
def IsSwitchingObserverTrajectory {P V : Type*} [Fintype V] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (S : SwitchingNetwork P V)
    [∀ G : DirectedCommNetwork V, DecidablePred (isLeaderReachable G)]
    (κ : V → ℝ) (Kobs : Matrix (Fin n) (Fin p) ℝ) (t : ℕ → ℝ)
    (x₀ : ℝ → Fin n → ℝ) (xhat : V → ℝ → Fin n → ℝ) : Prop :=
  IsPiecewiseConstantOn t S.signal ∧
    ContinuousOn x₀ (Set.Ici 0) ∧
    (∀ i : V, ContinuousOn (xhat i) (Set.Ici 0)) ∧
    ∀ k : ℕ, IsDistributedObserverTrajectoryOn A C f (S.activeGraph (t k)) κ Kobs
      (Set.Ioo (t k) (t (k + 1))) x₀ xhat

/-- Definitional expansion of `IsSwitchingObserverTrajectory`. -/
theorem isSwitchingObserverTrajectory_def {P V : Type*} [Fintype V] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (S : SwitchingNetwork P V)
    [∀ G : DirectedCommNetwork V, DecidablePred (isLeaderReachable G)]
    (κ : V → ℝ) (Kobs : Matrix (Fin n) (Fin p) ℝ) (t : ℕ → ℝ)
    (x₀ : ℝ → Fin n → ℝ) (xhat : V → ℝ → Fin n → ℝ) :
    IsSwitchingObserverTrajectory A C f S κ Kobs t x₀ xhat =
      (IsPiecewiseConstantOn t S.signal ∧
        ContinuousOn x₀ (Set.Ici 0) ∧
        (∀ i : V, ContinuousOn (xhat i) (Set.Ici 0)) ∧
        ∀ k : ℕ, IsDistributedObserverTrajectoryOn A C f (S.activeGraph (t k)) κ Kobs
          (Set.Ioo (t k) (t (k + 1))) x₀ xhat) := by rfl

/-- Switching adaptive distributed observer trajectory on $[0, \infty)$
(`\label{do31}`–`\label{do32}`, square output $p = n$). -/
def IsSwitchingAdaptiveObserverTrajectory {P V : Type*} [Fintype V] {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (S : SwitchingNetwork P V)
    [∀ G : DirectedCommNetwork V, DecidablePred (isLeaderReachable G)]
    (Pmat Kobs : Matrix (Fin n) (Fin n) ℝ) (t : ℕ → ℝ)
    (x₀ : ℝ → Fin n → ℝ) (xhat : V → ℝ → Fin n → ℝ) (γ : V → ℝ → ℝ) : Prop :=
  IsPiecewiseConstantOn t S.signal ∧
    ContinuousOn x₀ (Set.Ici 0) ∧
    (∀ i : V, ContinuousOn (xhat i) (Set.Ici 0)) ∧
    (∀ i : V, ContinuousOn (γ i) (Set.Ici 0)) ∧
    ∀ k : ℕ, IsAdaptiveObserverTrajectoryOn A C f (S.activeGraph (t k)) Pmat Kobs
      (Set.Ioo (t k) (t (k + 1))) x₀ xhat γ

/-- Definitional expansion of `IsSwitchingAdaptiveObserverTrajectory`. -/
theorem isSwitchingAdaptiveObserverTrajectory_def {P V : Type*} [Fintype V] {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (S : SwitchingNetwork P V)
    [∀ G : DirectedCommNetwork V, DecidablePred (isLeaderReachable G)]
    (Pmat Kobs : Matrix (Fin n) (Fin n) ℝ) (t : ℕ → ℝ)
    (x₀ : ℝ → Fin n → ℝ) (xhat : V → ℝ → Fin n → ℝ) (γ : V → ℝ → ℝ) :
    IsSwitchingAdaptiveObserverTrajectory A C f S Pmat Kobs t x₀ xhat γ =
      (IsPiecewiseConstantOn t S.signal ∧
        ContinuousOn x₀ (Set.Ici 0) ∧
        (∀ i : V, ContinuousOn (xhat i) (Set.Ici 0)) ∧
        (∀ i : V, ContinuousOn (γ i) (Set.Ici 0)) ∧
        ∀ k : ℕ, IsAdaptiveObserverTrajectoryOn A C f (S.activeGraph (t k)) Pmat Kobs
          (Set.Ioo (t k) (t (k + 1))) x₀ xhat γ) := by rfl

/-- Asymptotic synchronization: $\lim_{t \to \infty} \|x_i(t) - x_0(t)\| = 0$ for all `i`
(`IEEE_TAC2022-V2.tex:259`). -/
def IsSynchronized {V : Type*} {n : ℕ} (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) : Prop :=
  ∀ i : V, Tendsto (fun t ↦ x i t - x₀ t) atTop (nhds 0)

/-- Definitional expansion of `IsSynchronized`. -/
theorem isSynchronized_def {V : Type*} {n : ℕ}
    (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) :
    IsSynchronized x₀ x = ∀ i : V, Tendsto (fun t ↦ x i t - x₀ t) atTop (nhds 0) := by rfl

/-- Euclidean-norm characterization of `IsSynchronized`. -/
theorem isSynchronized_iff_tendsto_euclidNorm {V : Type*} {n : ℕ}
    (x₀ : ℝ → Fin n → ℝ) (x : V → ℝ → Fin n → ℝ) :
    IsSynchronized x₀ x ↔ ∀ i : V, Tendsto (fun t ↦ euclidNorm (x i t - x₀ t)) atTop (nhds 0) := by
  constructor
  · intro h i
    have h0 := (tendsto_zero_iff_norm_tendsto_zero.mp (h i))
    have hsum : Tendsto (fun t ↦ (x i t - x₀ t) ⬝ᵥ (x i t - x₀ t)) atTop (nhds 0) := by
      have hcoord : ∀ j : Fin n,
          Tendsto (fun t ↦ (x i t - x₀ t) j * (x i t - x₀ t) j) atTop (nhds (0 * 0)) := fun j ↦ by
        have ht := ((continuous_apply j).continuousAt.tendsto.comp (h i))
        simpa using ht.mul ht
      simpa [dotProduct] using tendsto_finsetSum Finset.univ fun j _ ↦ hcoord j
    simpa [euclidNorm_def] using hsum.sqrt
  · intro h i
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ piNorm_le_euclidNorm _) (h i)

/-- Unbounded reference trajectory on $[0, \infty)$ (`IEEE_TAC2022-V2.tex:263`). -/
def IsUnboundedOnNonneg {n : ℕ} (x₀ : ℝ → Fin n → ℝ) : Prop :=
  ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < euclidNorm (x₀ t)

/-- Definitional expansion of `IsUnboundedOnNonneg`. -/
theorem isUnboundedOnNonneg_def {n : ℕ} (x₀ : ℝ → Fin n → ℝ) :
    IsUnboundedOnNonneg x₀ = ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < euclidNorm (x₀ t) := by rfl

/-- Jointly connected switching topologies satisfying the directed path condition
(`IEEE_TAC2022-V2.tex:697-713`). -/
def IsJointlyConnectedWithDirectedPath {P V : Type*} [Fintype P]
    (nets : P → DirectedCommNetwork V) (t : ℕ → ℝ) (σ : ℝ → P) : Prop :=
  IsRealTimeDisconnectedJointlyConnected nets ∧
    IsPiecewiseConstantOn t σ ∧
    ∃ (idx : ℕ → ℕ) (ν : ℝ),
      idx 0 = 0 ∧ StrictMono idx ∧ 0 < ν ∧
        (∀ m : ℕ, t (idx (m + 1)) - t (idx m) ≤ ν) ∧
        (∀ m : ℕ, HasLeaderSpanningTree (unionNetwork
          fun j : Finset.Ico (idx m) (idx (m + 1)) ↦ nets (σ (t j.1)))) ∧
        (∀ m : ℕ, ∀ i : V, ∃ k : ℕ,
          idx m ≤ k ∧ k < idx (m + 1) ∧ isLeaderReachable (nets (σ (t k))) i)

/-- Definitional expansion of `IsJointlyConnectedWithDirectedPath`. -/
theorem isJointlyConnectedWithDirectedPath_def {P V : Type*} [Fintype P]
    (nets : P → DirectedCommNetwork V) (t : ℕ → ℝ) (σ : ℝ → P) :
    IsJointlyConnectedWithDirectedPath nets t σ =
      (IsRealTimeDisconnectedJointlyConnected nets ∧
        IsPiecewiseConstantOn t σ ∧
        ∃ (idx : ℕ → ℕ) (ν : ℝ),
          idx 0 = 0 ∧ StrictMono idx ∧ 0 < ν ∧
            (∀ m : ℕ, t (idx (m + 1)) - t (idx m) ≤ ν) ∧
            (∀ m : ℕ, HasLeaderSpanningTree (unionNetwork
              fun j : Finset.Ico (idx m) (idx (m + 1)) ↦ nets (σ (t j.1)))) ∧
            (∀ m : ℕ, ∀ i : V, ∃ k : ℕ,
              idx m ≤ k ∧ k < idx (m + 1) ∧ isLeaderReachable (nets (σ (t k))) i)) := by rfl

/-- Communication links in the healthy union graph $\bar{\mathcal{E}}_\cup$: either a
follower-to-follower arc `j → i` (`Sum.inl ⟨(i, j), _⟩`) or a leader pinning arc (`Sum.inr`). -/
abbrev UnionLink {P V : Type*} [Fintype P] (nets : P → DirectedCommNetwork V) : Type _ :=
  {e : V × V // (unionNetwork nets).adj e.1 e.2 = true} ⊕
    {i : V // (unionNetwork nets).pinning i = true}

/-- Indicator of whether a link `e` of $\bar{\mathcal{E}}_\cup$ is active in network `G`. -/
def isUnionLinkActive {P V : Type*} [Fintype P] {nets : P → DirectedCommNetwork V}
    (G : DirectedCommNetwork V) (e : UnionLink nets) : Bool :=
  match e with
  | Sum.inl ⟨(i, j), _⟩ => G.adj i j
  | Sum.inr ⟨i, _⟩ => G.pinning i

/-- Definitional expansion of `isUnionLinkActive` on adjacency arcs. -/
@[simp]
theorem isUnionLinkActive_inl {P V : Type*} [Fintype P] {nets : P → DirectedCommNetwork V}
    (G : DirectedCommNetwork V) (e : {e : V × V // (unionNetwork nets).adj e.1 e.2 = true}) :
    isUnionLinkActive G (Sum.inl e) = G.adj e.1.1 e.1.2 := by rfl

/-- Definitional expansion of `isUnionLinkActive` on pinning arcs. -/
@[simp]
theorem isUnionLinkActive_inr {P V : Type*} [Fintype P] {nets : P → DirectedCommNetwork V}
    (G : DirectedCommNetwork V) (i : {i : V // (unionNetwork nets).pinning i = true}) :
    isUnionLinkActive G (Sum.inr i) = G.pinning i.1 := by rfl

/-- An alternating renewal phase schedule for a single link starting in state `initUp` with
up-durations `upDur k` ($\sim \mathrm{Exp}(\lambda)$) and down-durations `downDur k`
($\sim \mathrm{Exp}(\mu)$) (`\label{assum-n}` parts 2–3). -/
def HasAlternatingRenewalSchedule {Ω P V : Type*} [MeasurableSpace Ω] [Fintype P]
    (prob : Measure Ω) (nets : P → DirectedCommNetwork V)
    (lam mu : ℝ) (σ : Ω → ℝ → P) (e : UnionLink nets) : Prop :=
  ∃ (initUp : Bool) (upDur downDur : ℕ → Ω → ℝ),
    (∀ k : ℕ, HasLaw (upDur k) (expMeasure lam) prob) ∧
    (∀ k : ℕ, HasLaw (downDur k) (expMeasure mu) prob) ∧
    iIndepFun (fun k ω ↦ if k % 2 = 0 then upDur (k / 2) ω else downDur (k / 2) ω) prob ∧
    ∀ᵐ ω ∂prob,
      let phaseDur : ℕ → ℝ := fun k ↦
        if k % 2 = 0 then (if initUp then upDur (k / 2) ω else downDur (k / 2) ω)
        else (if initUp then downDur (k / 2) ω else upDur (k / 2) ω)
      (∀ k : ℕ, 0 < phaseDur k) ∧
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, phaseDur k) atTop atTop ∧
      ∀ k : ℕ, ∀ s ∈ Set.Ico (∑ j ∈ Finset.range k, phaseDur j)
        (∑ j ∈ Finset.range (k + 1), phaseDur j),
        isUnionLinkActive (nets (σ ω s)) e = (if k % 2 = 0 then initUp else !initUp)

/-- Definitional expansion of `HasAlternatingRenewalSchedule`. -/
theorem hasAlternatingRenewalSchedule_def {Ω P V : Type*} [MeasurableSpace Ω] [Fintype P]
    (prob : Measure Ω) (nets : P → DirectedCommNetwork V)
    (lam mu : ℝ) (σ : Ω → ℝ → P) (e : UnionLink nets) :
    HasAlternatingRenewalSchedule prob nets lam mu σ e =
      (∃ (initUp : Bool) (upDur downDur : ℕ → Ω → ℝ),
        (∀ k : ℕ, HasLaw (upDur k) (expMeasure lam) prob) ∧
        (∀ k : ℕ, HasLaw (downDur k) (expMeasure mu) prob) ∧
        iIndepFun (fun k ω ↦ if k % 2 = 0 then upDur (k / 2) ω else downDur (k / 2) ω) prob ∧
        ∀ᵐ ω ∂prob,
          let phaseDur : ℕ → ℝ := fun k ↦
            if k % 2 = 0 then (if initUp then upDur (k / 2) ω else downDur (k / 2) ω)
            else (if initUp then downDur (k / 2) ω else upDur (k / 2) ω)
          (∀ k : ℕ, 0 < phaseDur k) ∧
          Tendsto (fun N ↦ ∑ k ∈ Finset.range N, phaseDur k) atTop atTop ∧
          ∀ k : ℕ, ∀ s ∈ Set.Ico (∑ j ∈ Finset.range k, phaseDur j)
            (∑ j ∈ Finset.range (k + 1), phaseDur j),
            isUnionLinkActive (nets (σ ω s)) e = (if k % 2 = 0 then initUp else !initUp)) := by
  rfl

/-- Assumption 1 (`\label{assum-n}`, `IEEE_TAC2022-V2.tex:268-273`): the topology family is
real-time disconnected and jointly connected, switching signals are piecewise constant a.s.,
and every communication link in $\bar{\mathcal{E}}_\cup$ undergoes alternating up/down phases
distributed as $\mathrm{Exp}(\lambda)$ and $\mathrm{Exp}(\mu)$ with $\lambda, \mu > 0$. -/
def SatisfiesAssumption1 {Ω P V : Type*} [MeasurableSpace Ω] [Fintype P]
    (prob : Measure Ω) (nets : P → DirectedCommNetwork V) (lam mu : ℝ)
    (σ : Ω → ℝ → P) (part : Ω → ℕ → ℝ) : Prop :=
  IsProbabilityMeasure prob ∧ 0 < lam ∧ 0 < mu ∧
    IsRealTimeDisconnectedJointlyConnected nets ∧
    (∀ᵐ ω ∂prob, IsPiecewiseConstantOn (part ω) (σ ω)) ∧
    ∀ e : UnionLink nets, HasAlternatingRenewalSchedule prob nets lam mu σ e

/-- Definitional expansion of `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_def {Ω P V : Type*} [MeasurableSpace Ω] [Fintype P]
    (prob : Measure Ω) (nets : P → DirectedCommNetwork V) (lam mu : ℝ)
    (σ : Ω → ℝ → P) (part : Ω → ℕ → ℝ) :
    SatisfiesAssumption1 prob nets lam mu σ part =
      (IsProbabilityMeasure prob ∧ 0 < lam ∧ 0 < mu ∧
        IsRealTimeDisconnectedJointlyConnected nets ∧
        (∀ᵐ ω ∂prob, IsPiecewiseConstantOn (part ω) (σ ω)) ∧
        ∀ e : UnionLink nets, HasAlternatingRenewalSchedule prob nets lam mu σ e) := by rfl

/-- Path simultaneous operational probability $m_c = (\mu / (\lambda + \mu))^N$
(Remark `\label{probability}`, Theorem 2 `\label{thm3}`). -/
def pathOperationalProb (lam mu : ℝ) (N : ℕ) : ℝ :=
  (mu / (lam + mu)) ^ N

/-- Definitional expansion of `pathOperationalProb`. -/
theorem pathOperationalProb_def (lam mu : ℝ) (N : ℕ) :
    pathOperationalProb lam mu N = (mu / (lam + mu)) ^ N := by rfl

/-- Positivity of `pathOperationalProb` when $\lambda > 0$ and $\mu > 0$. -/
theorem pathOperationalProb_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (N : ℕ) :
    0 < pathOperationalProb lam mu N :=
  pow_pos (div_pos hmu (add_pos hlam hmu)) N

/-- Upper bound `pathOperationalProb < 1` when $\lambda > 0$, $\mu > 0$, and $1 \le N$. -/
theorem pathOperationalProb_lt_one {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {N : ℕ} (hN : 1 ≤ N) :
    pathOperationalProb lam mu N < 1 :=
  pow_lt_one₀ (div_nonneg hmu.le (add_pos hlam hmu).le)
    ((div_lt_one (add_pos hlam hmu)).mpr (lt_add_of_pos_left mu hlam)) (by omega)

/-- Maximum eigenvalue $\bar{\lambda}(M)$ of a nonempty symmetric real matrix. -/
def maxEigenvalueSym {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional expansion of `maxEigenvalueSym`. -/
theorem maxEigenvalueSym_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    maxEigenvalueSym hM = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl

/-- Minimum eigenvalue $\underline{\lambda}(M)$ of a nonempty symmetric real matrix. -/
def minEigenvalueSym {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩

/-- Definitional expansion of `minEigenvalueSym`. -/
theorem minEigenvalueSym_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    minEigenvalueSym hM =
      hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by rfl

/-- Real matrix $M^T M$ is symmetric (`IsHermitian`). -/
theorem isHermitian_transpose_mul_self {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (Mᵀ * M).IsHermitian := by
  change (Mᵀ * M)ᵀ = Mᵀ * M
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Largest singular value $\bar{\lambda}(M) = \sqrt{\bar{\lambda}(M^T M)}$ of a nonempty
square real matrix. -/
def maxSingularValue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (maxEigenvalueSym (isHermitian_transpose_mul_self M))

/-- Definitional expansion of `maxSingularValue`. -/
theorem maxSingularValue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    maxSingularValue M = Real.sqrt (maxEigenvalueSym (isHermitian_transpose_mul_self M)) := by rfl

/-- Smallest singular value $\underline{\lambda}(M) = \sqrt{\underline{\lambda}(M^T M)}$ of
a nonempty square real matrix. -/
def minSingularValue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (minEigenvalueSym (isHermitian_transpose_mul_self M))

/-- Definitional expansion of `minSingularValue`. -/
theorem minSingularValue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    minSingularValue M = Real.sqrt (minEigenvalueSym (isHermitian_transpose_mul_self M)) := by rfl

/-- Convergence rate expression $\wp_\star$ of Theorem 1 (`\label{rela}`,
`IEEE_TAC2022-V2.tex:434-437`). -/
def wpStar (N : ℕ) (ρ κBarStar κUnderStar θBarStar θUnderStar
    lamBarP lamBarH lamUnderH : ℝ) : ℝ :=
  (2 / (κBarStar * θBarStar)) * (-κBarStar * κUnderStar * θUnderStar + κBarStar * θBarStar ^ 2) +
    4 * Real.sqrt N * ρ * lamBarP * lamBarH * lamUnderH

/-- Definitional expansion of `wpStar`. -/
theorem wpStar_def (N : ℕ) (ρ κBarStar κUnderStar θBarStar θUnderStar
    lamBarP lamBarH lamUnderH : ℝ) :
    wpStar N ρ κBarStar κUnderStar θBarStar θUnderStar lamBarP lamBarH lamUnderH =
      (2 / (κBarStar * θBarStar)) *
        (-κBarStar * κUnderStar * θUnderStar + κBarStar * θBarStar ^ 2) +
        4 * Real.sqrt N * ρ * lamBarP * lamBarH * lamUnderH := by rfl

/-- Divergence rate expression $\wp_\diamond$ of Theorem 2 (`IEEE_TAC2022-V2.tex:480`). -/
def wpDiamond (κBarDiam κUnderDiam θBarDiam θUnderDiam lamBarSymA ρ : ℝ) : ℝ :=
  (κBarDiam * θBarDiam) / (κUnderDiam * θUnderDiam) * ((1 / 2) * lamBarSymA + ρ)

/-- Definitional expansion of `wpDiamond`. -/
theorem wpDiamond_def (κBarDiam κUnderDiam θBarDiam θUnderDiam lamBarSymA ρ : ℝ) :
    wpDiamond κBarDiam κUnderDiam θBarDiam θUnderDiam lamBarSymA ρ =
      (κBarDiam * θBarDiam) / (κUnderDiam * θUnderDiam) * ((1 / 2) * lamBarSymA + ρ) := by rfl

end

end

end Papers.arxiv_2604_23203
