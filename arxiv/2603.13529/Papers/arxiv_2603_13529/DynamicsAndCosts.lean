module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunal Garg and Xi Yu, "Hybrid topology control: a dynamic leader-based distributed edge-addition
and deletion mechanism", arXiv:2603.13529v1 (submitted 2026-03-13, updated 2026-03-17),
https://arxiv.org/abs/2603.13529. Original paper copyright (c) 2026 Kunal Garg and Xi Yu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_13529.Preliminaries

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multi-Robot Closed-Loop Dynamics, Communication Graph, and Maintenance Costs

This module formalizes the dynamical system and edge-maintenance cost model from Section 3
("Problem formulation") of Kunal Garg and Xi Yu, *"Hybrid topology control: a dynamic
leader-based distributed edge-addition and deletion mechanism"*
(`IROS_main.tex`, lines 312–356, `\label{sec: Problem}`), on top of
`Mathlib` inner-product spaces, `SimpleGraph.geometricGraph`, and the Laplacian-spectral
preliminaries from `Papers.arxiv_2603_13529.Preliminaries`:

1. **Multi-robot closed-loop ODE dynamics**:
   - `Papers.arxiv_2603_13529.closedLoopField`: the closed-loop drift
     $F(x) = f(x) + g(x)\,\pi(x)$ under a state-feedback control policy $\pi$.
   - `Papers.arxiv_2603_13529.IsClosedLoopSol`: forward trajectories $\varphi : \mathbb{R} \to
     \mathbb{R}^n$ on $[0, \infty)$ solving $\dot{x}(t) = F(x(t)) + d(t, x(t))$ with
     $\varphi(0) = x_0$, together with right-derivative restriction to $[t, \infty)$ for all
     $t \ge 0$ and interior differentiability for $t > 0$.
   - `Papers.arxiv_2603_13529.closedLoopField_expNeg_witness`: concrete non-degenerate solution
     $\varphi(t) = e^{-t} \cdot !₂[1]$ on $\mathbb{R}^1$.
2. **Communication graph, edge maintenance cost, and total cost**:
   - `Papers.arxiv_2603_13529.commNeighbors` and `Papers.arxiv_2603_13529.commGraph`: the
     $R$-disk communication neighborhood $\mathcal{N}_i$ and the undirected communication graph
     `SimpleGraph.geometricGraph p R`.
   - `Papers.arxiv_2603_13529.edgeCost`: the piecewise distance-based edge maintenance cost
     $c_{ij} \in [0, \infty]$ (zero off edges and when $\|p_i - p_j\| \le \rho_m R$, linear
     $c_{\max}(\|p_i - p_j\| - \rho_m R)$ on $(\rho_m R, R]$, and $\infty$ when an edge violates
     $\|p_i - p_j\| > R$), together with symmetry, vanishing, finiteness, and worst-case
     upper-bound lemmas.
   - `Papers.arxiv_2603_13529.totalGraphCost`: the total network cost
     $c_T(G) = \sum_{i,j \in V} c_{ij} + \mathbb{I}[\lambda_2(L(G)) > 0]$, and the spectral
     finiteness characterization $c_T(G) < \infty \iff G\text{ connected} \land G \le
     \mathrm{commGraph}(p, R)$.

## Main declarations

- **Multi-robot closed-loop ODE dynamics**:
  - `Papers.arxiv_2603_13529.closedLoopField`, `Papers.arxiv_2603_13529.closedLoopField_def`,
    `Papers.arxiv_2603_13529.closedLoopField_apply`
  - `Papers.arxiv_2603_13529.IsClosedLoopSol`, `Papers.arxiv_2603_13529.isClosedLoopSol_def`,
    `Papers.arxiv_2603_13529.isClosedLoopSol_iff`,
    `Papers.arxiv_2603_13529.IsClosedLoopSol.init`,
    `Papers.arxiv_2603_13529.IsClosedLoopSol.continuousOn`,
    `Papers.arxiv_2603_13529.IsClosedLoopSol.hasDerivWithinAt`,
    `Papers.arxiv_2603_13529.IsClosedLoopSol.hasDerivWithinAt_Ici`,
    `Papers.arxiv_2603_13529.IsClosedLoopSol.hasDerivAt`
  - `Papers.arxiv_2603_13529.closedLoopField_expNeg_witness`
- **Communication graph, edge cost & total cost**:
  - `Papers.arxiv_2603_13529.commNeighbors`, `Papers.arxiv_2603_13529.commNeighbors_def`,
    `Papers.arxiv_2603_13529.mem_commNeighbors_iff`,
    `Papers.arxiv_2603_13529.self_mem_commNeighbors`,
    `Papers.arxiv_2603_13529.commNeighbors_symm`
  - `Papers.arxiv_2603_13529.commGraph`, `Papers.arxiv_2603_13529.commGraph_def`,
    `Papers.arxiv_2603_13529.commGraph_adj`,
    `Papers.arxiv_2603_13529.commGraph_neighborSet_eq`,
    `Papers.arxiv_2603_13529.le_commGraph_iff`,
    `Papers.arxiv_2603_13529.dist_le_of_le_commGraph`
  - `Papers.arxiv_2603_13529.edgeCost`, `Papers.arxiv_2603_13529.edgeCost_def`,
    `Papers.arxiv_2603_13529.edgeCost_congr_decidable`,
    `Papers.arxiv_2603_13529.edgeCost_comm`, `Papers.arxiv_2603_13529.edgeCost_of_not_adj`,
    `Papers.arxiv_2603_13529.edgeCost_of_le_mul`,
    `Papers.arxiv_2603_13529.edgeCost_of_mul_lt_of_le`,
    `Papers.arxiv_2603_13529.edgeCost_eq_top_of_gt`,
    `Papers.arxiv_2603_13529.edgeCost_lt_top_iff`,
    `Papers.arxiv_2603_13529.edgeCost_le_bound`, `Papers.arxiv_2603_13529.edgeCost_le_of_le`,
    `Papers.arxiv_2603_13529.sum_edgeCost_le_of_le`
  - `Papers.arxiv_2603_13529.totalGraphCost`, `Papers.arxiv_2603_13529.totalGraphCost_def`,
    `Papers.arxiv_2603_13529.totalGraphCost_eq_sum_of_connected`,
    `Papers.arxiv_2603_13529.totalGraphCost_eq_top_of_not_connected`,
    `Papers.arxiv_2603_13529.totalGraphCost_lt_top_iff`

## Source correspondence

Corresponds to `IROS_main.tex`, Section 3
(`\label{sec: Problem}`, lines 312–356):
- Lines 313–321 (`\label{eq: sys dyn}`, `\label{eq: sys closed loop}`):
  `closedLoopField`, `IsClosedLoopSol`, `closedLoopField_expNeg_witness`.
- Lines 321–322 & 355 (communication neighborhood $\mathcal{N}_i$ and graph
  $\overline{\mathcal{G}}$): `commNeighbors`, `commGraph`.
- Lines 323–331 & 347 (`\label{eq: cost distance}`):
  `edgeCost`.
- Lines 347–355 (total cost $c_T$ and $\lambda_2(L(G)) > 0$ indicator):
  `totalGraphCost`, `totalGraphCost_lt_top_iff`.

## Formalization notes

Two routine formalization conventions are made explicit in signatures (see also
`Papers/arxiv_2603_13529/README.md`):
1. In eq. (3) (lines 325–330), the branches check $\|p_i - p_j\| \le \rho_m R$ before
   $\|p_i - p_j\| \le R$; under $\rho_m R \le R$ (implied by $R \ge 0$ and $\rho_m \le 1$), the two
   thresholds are consistent and `edgeCost < ⊤` characterizes $\|p_i - p_j\| \le R$ on edges.
2. In line 349, $\mathbb{I}[\lambda_2(L(\mathcal{E}(t)) > 0]$ has a missing closing parenthesis in
   the source LaTeX and is formalized as the spectral connectivity indicator
   `if 0 < G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ then 0 else ⊤` on `[Nontrivial V]`,
   matching lines 351–355.
-/

@[expose] public section

namespace Papers.arxiv_2603_13529

open SimpleGraph
open scoped ENNReal

/-! ### 1. Multi-Robot Closed-Loop ODE Dynamics -/

section ClosedLoopDynamics

/-- Closed-loop vector field $F(x) = f(x) + g(x)\,\pi(x)$ associated with drift `f`, control
matrix `g`, and state-feedback policy `π` on $\mathbb{R}^n$. -/
def closedLoopField {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f x + g x (π x)

/-- Definitional unfolding of `closedLoopField`. -/
theorem closedLoopField_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    closedLoopField f g π = fun x ↦ f x + g x (π x) :=
  rfl

@[simp, grind =]
theorem closedLoopField_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopField f g π x = f x + g x (π x) :=
  rfl

/-- Predicate asserting that `φ : ℝ → EuclideanSpace ℝ (Fin n)` is a forward solution on
$[0, \infty)$ of the disturbed closed-loop ODE $\dot{x}(t) = F(x(t)) + d(t, x(t))$ with initial
state $\varphi(0) = x_0$. -/
def IsClosedLoopSol {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  φ 0 = x₀ ∧ ContinuousOn φ (Set.Ici 0) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (F (φ t) + d t (φ t)) (Set.Ici 0) t

/-- Definitional unfolding of `IsClosedLoopSol`. -/
theorem isClosedLoopSol_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClosedLoopSol F d x₀ φ =
      (φ 0 = x₀ ∧ ContinuousOn φ (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (F (φ t) + d t (φ t)) (Set.Ici 0) t) :=
  rfl

@[simp, grind =]
theorem isClosedLoopSol_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClosedLoopSol F d x₀ φ ↔
      φ 0 = x₀ ∧ ContinuousOn φ (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (F (φ t) + d t (φ t)) (Set.Ici 0) t :=
  Iff.rfl

/-- A closed-loop forward solution `φ` with initial state `x₀` satisfies `φ 0 = x₀`. -/
theorem IsClosedLoopSol.init {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsClosedLoopSol F d x₀ φ) : φ 0 = x₀ :=
  hφ.1

/-- A closed-loop forward solution `φ` is continuous on $[0, \infty)$. -/
theorem IsClosedLoopSol.continuousOn {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsClosedLoopSol F d x₀ φ) : ContinuousOn φ (Set.Ici 0) :=
  hφ.2.1

/-- At every $t \ge 0$, a closed-loop forward solution `φ` has within-$[0, \infty)$ derivative
`F (φ t) + d t (φ t)`. -/
theorem IsClosedLoopSol.hasDerivWithinAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsClosedLoopSol F d x₀ φ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt φ (F (φ t) + d t (φ t)) (Set.Ici 0) t :=
  hφ.2.2 t ht

/-- At every $t \ge 0$, a closed-loop forward solution `φ` has right derivative
`F (φ t) + d t (φ t)` on $[t, \infty)$. -/
theorem IsClosedLoopSol.hasDerivWithinAt_Ici {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsClosedLoopSol F d x₀ φ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt φ (F (φ t) + d t (φ t)) (Set.Ici t) t :=
  (hφ.2.2 t ht).mono (Set.Ici_subset_Ici.mpr ht)

/-- At every $t > 0$, a closed-loop forward solution `φ` is differentiable with derivative
`F (φ t) + d t (φ t)`. -/
theorem IsClosedLoopSol.hasDerivAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsClosedLoopSol F d x₀ φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt φ (F (φ t) + d t (φ t)) t :=
  (hφ.2.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Concrete non-degenerate witness for `closedLoopField` and `IsClosedLoopSol`: on $\mathbb{R}^1$,
taking drift $f = 0$, control matrix $g = \mathrm{id}$, feedback policy $\pi(x) = -x$, and zero
disturbance $d = 0$, the decaying exponential curve $\varphi(t) = e^{-t} \cdot !₂[1]$ solves the
closed-loop ODE on $[0, \infty)$ with initial state $!₂[1]$ and $\varphi(1) \ne \varphi(0)$. -/
theorem closedLoopField_expNeg_witness :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) →
      (EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) := fun _ ↦ LinearMap.id
    let π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
    let d : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-t) • x₀
    IsClosedLoopSol (closedLoopField f g π) d x₀ φ ∧ φ 1 ≠ φ 0 := by
  intro f g π d x₀ φ
  have hcont : Continuous φ := (Real.continuous_exp.comp continuous_neg).smul continuous_const
  refine ⟨⟨by simp [φ], hcont.continuousOn, fun t _ ↦ ?_⟩, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp)
    have hφ : HasDerivAt φ ((-Real.exp (-t)) • x₀) t := hd.smul_const x₀
    have heq : (-Real.exp (-t)) • x₀ = closedLoopField f g π (φ t) + d t (φ t) := by
      simp [f, g, π, d, φ, neg_smul]
    rw [heq] at hφ
    exact hφ.hasDerivWithinAt
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [φ, x₀, Real.exp_zero, neg_zero, one_smul, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_one] at h0
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact hlt.ne h0

end ClosedLoopDynamics

/-! ### 2. Communication Graph, Edge Maintenance Cost, and Total Cost -/

section CommGraph

/-- Communication neighbor set $\mathcal{N}_i = \{j \in V \mid \mathrm{dist}(p_i, p_j) \le R\}$
of vertex `i` within communication radius `R`. -/
def commNeighbors {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) (R : ℝ) (i : V) : Set V :=
  {j | Dist.dist (p i) (p j) ≤ R}

/-- Definitional unfolding of `commNeighbors`. -/
theorem commNeighbors_def {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) (R : ℝ) (i : V) :
    commNeighbors p R i = {j | Dist.dist (p i) (p j) ≤ R} :=
  rfl

@[simp, grind =]
theorem mem_commNeighbors_iff {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) (R : ℝ) (i j : V) :
    j ∈ commNeighbors p R i ↔ Dist.dist (p i) (p j) ≤ R :=
  Iff.rfl

/-- Under nonnegative communication radius $R \ge 0$, every vertex belongs to its own
communication neighborhood. -/
theorem self_mem_commNeighbors {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 ≤ R) (i : V) : i ∈ commNeighbors p R i := by
  rw [mem_commNeighbors_iff, _root_.dist_self]
  exact hR

/-- Communication neighborhood membership is symmetric. -/
theorem commNeighbors_symm {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) (R : ℝ) (i j : V) :
    j ∈ commNeighbors p R i ↔ i ∈ commNeighbors p R j := by
  simp only [mem_commNeighbors_iff, _root_.dist_comm]

/-- Undirected communication graph $\overline{G}$ induced by agent positions
`p : V → EuclideanSpace ℝ (Fin 3)` and communication radius `R`, defined directly via
`SimpleGraph.geometricGraph p R`. -/
noncomputable def commGraph {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    SimpleGraph V :=
  geometricGraph p R

/-- Definitional unfolding of `commGraph`. -/
theorem commGraph_def {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    commGraph p R = geometricGraph p R :=
  rfl

@[simp, grind =]
theorem commGraph_adj {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) (R : ℝ) (i j : V) :
    (commGraph p R).Adj i j ↔ i ≠ j ∧ Dist.dist (p i) (p j) ≤ R :=
  geometricGraph_adj p R i j

/-- Neighbor set of `i` in `commGraph p R` equals `commNeighbors p R i \ {i}`. -/
theorem commGraph_neighborSet_eq {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) (R : ℝ) (i : V) :
    (commGraph p R).neighborSet i = commNeighbors p R i \ {i} := by
  ext j
  simp [mem_neighborSet, commGraph_adj, ne_comm, and_comm]

/-- A graph `G` is a subgraph of `commGraph p R` if and only if every edge of `G` connects
agents at Euclidean distance at most `R`. -/
theorem le_commGraph_iff {V : Type*} (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 3))
    (R : ℝ) : G ≤ commGraph p R ↔ ∀ ⦃i j : V⦄, G.Adj i j → Dist.dist (p i) (p j) ≤ R :=
  ⟨fun h _ _ hij ↦ ((commGraph_adj p R _ _).mp (h hij)).2,
   fun h i j hij ↦ (commGraph_adj p R i j).mpr ⟨G.ne_of_adj hij, h hij⟩⟩

/-- Every edge `(i, j)` of a subgraph `G ≤ commGraph p R` satisfies `dist (p i) (p j) ≤ R`. -/
theorem dist_le_of_le_commGraph {V : Type*} {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hG : G ≤ commGraph p R) {i j : V}
    (hij : G.Adj i j) : Dist.dist (p i) (p j) ≤ R :=
  (le_commGraph_iff G p R).mp hG hij

end CommGraph

section EdgeAndTotalCost

/-- Distance-based maintenance cost $c_{ij} \in [0, \infty]$ of pair `(i, j)` in graph `G` at
positions `p : V → EuclideanSpace ℝ (Fin 3)`, communication radius `R`, bottleneck ratio `ρₘ`, and
slope `cMax`: $0$ for non-edges or when $\|p_i - p_j\| \le \rho_m R$, $c_{\max}(\|p_i - p_j\| -
\rho_m R)$ when $\rho_m R < \|p_i - p_j\| \le R$, and $\infty$ when $\|p_i - p_j\| > R$. -/
noncomputable def edgeCost {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) (i j : V) : ℝ≥0∞ :=
  if G.Adj i j then
    if Dist.dist (p i) (p j) ≤ ρₘ * R then 0
    else if Dist.dist (p i) (p j) ≤ R then
      ENNReal.ofReal (cMax * (Dist.dist (p i) (p j) - ρₘ * R))
    else ⊤
  else 0

/-- Definitional unfolding of `edgeCost`. -/
theorem edgeCost_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) (i j : V) :
    edgeCost G p R ρₘ cMax i j =
      if G.Adj i j then
        if Dist.dist (p i) (p j) ≤ ρₘ * R then 0
        else if Dist.dist (p i) (p j) ≤ R then
          ENNReal.ofReal (cMax * (Dist.dist (p i) (p j) - ρₘ * R))
        else ⊤
      else 0 :=
  rfl

/-- `edgeCost` is independent of the choice of `DecidableRel G.Adj` instance. -/
theorem edgeCost_congr_decidable {V : Type*} (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj)
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) (i j : V) :
    @edgeCost V G d₁ p R ρₘ cMax i j = @edgeCost V G d₂ p R ρₘ cMax i j := by
  rw [Subsingleton.elim d₁ d₂]

/-- Symmetry of `edgeCost` in its vertex arguments `(i, j)`. -/
theorem edgeCost_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) (i j : V) :
    edgeCost G p R ρₘ cMax i j = edgeCost G p R ρₘ cMax j i := by
  simp only [edgeCost_def, G.adj_comm i j, _root_.dist_comm (p i) (p j)]

@[simp]
theorem edgeCost_of_not_adj {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) {i j : V} (hn : ¬ G.Adj i j) :
    edgeCost G p R ρₘ cMax i j = 0 := by
  simp [edgeCost_def, hn]

@[simp]
theorem edgeCost_of_le_mul {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) {R ρₘ : ℝ} (cMax : ℝ) {i j : V}
    (hle : Dist.dist (p i) (p j) ≤ ρₘ * R) :
    edgeCost G p R ρₘ cMax i j = 0 := by
  simp [edgeCost_def, hle]

/-- Evaluation of `edgeCost` in the active linear regime
$\rho_m R < \mathrm{dist}(p_i, p_j) \le R$ along an edge of `G`. -/
theorem edgeCost_of_mul_lt_of_le {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) {R ρₘ : ℝ} (cMax : ℝ) {i j : V}
    (hadj : G.Adj i j) (hgt : ρₘ * R < Dist.dist (p i) (p j))
    (hle : Dist.dist (p i) (p j) ≤ R) :
    edgeCost G p R ρₘ cMax i j = ENNReal.ofReal (cMax * (Dist.dist (p i) (p j) - ρₘ * R)) := by
  simp [edgeCost_def, hadj, not_le.mpr hgt, hle]

/-- Under $\rho_m R \le R$, an edge of `G` whose endpoints are farther apart than `R` incurs
infinite maintenance cost $\top$. -/
theorem edgeCost_eq_top_of_gt {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) {R ρₘ : ℝ} (cMax : ℝ) {i j : V}
    (hadj : G.Adj i j) (hρR : ρₘ * R ≤ R) (hgt : R < Dist.dist (p i) (p j)) :
    edgeCost G p R ρₘ cMax i j = ⊤ := by
  have hgt' : ρₘ * R < Dist.dist (p i) (p j) := hρR.trans_lt hgt
  simp [edgeCost_def, hadj, not_le.mpr hgt', not_le.mpr hgt]

/-- Under $\rho_m R \le R$, `edgeCost G p R ρₘ cMax i j < ⊤` holds if and only if adjacency of `i`
and `j` implies $\mathrm{dist}(p_i, p_j) \le R$. -/
theorem edgeCost_lt_top_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) {R ρₘ : ℝ} (cMax : ℝ) (hρR : ρₘ * R ≤ R) (i j : V) :
    edgeCost G p R ρₘ cMax i j < ⊤ ↔ (G.Adj i j → Dist.dist (p i) (p j) ≤ R) := by
  rw [edgeCost_def]
  by_cases hadj : G.Adj i j
  · simp only [hadj, ↓reduceIte, true_imp_iff]
    by_cases h1 : Dist.dist (p i) (p j) ≤ ρₘ * R
    · simp [h1, h1.trans hρR]
    · by_cases h2 : Dist.dist (p i) (p j) ≤ R
      · simp [h1, h2]
      · simp [h1, h2]
  · simp [hadj]

/-- Worst-case maintenance cost bound along a valid communication edge `G.Adj i j` with
$\mathrm{dist}(p_i, p_j) \le R$ and $c_{\max} \ge 0$. -/
theorem edgeCost_le_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) {R ρₘ cMax : ℝ} {i j : V}
    (hadj : G.Adj i j) (hdist : Dist.dist (p i) (p j) ≤ R) (hcMax : 0 ≤ cMax) :
    edgeCost G p R ρₘ cMax i j ≤ ENNReal.ofReal (cMax * R * (1 - ρₘ)) := by
  rw [edgeCost_def, ite_eq_left_iff.mpr fun hn ↦ (hn hadj).elim]
  split_ifs with h1
  · exact bot_le
  · refine ENNReal.ofReal_le_ofReal ?_
    calc cMax * (Dist.dist (p i) (p j) - ρₘ * R)
        ≤ cMax * (R - ρₘ * R) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hdist _) hcMax
      _ = cMax * R * (1 - ρₘ) := by ring

/-- Pointwise monotonicity of `edgeCost` with respect to the subgraph relation `H ≤ G`. -/
theorem edgeCost_le_of_le {V : Type*} {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) (i j : V) :
    edgeCost H p R ρₘ cMax i j ≤ edgeCost G p R ρₘ cMax i j := by
  by_cases hij : H.Adj i j
  · simp only [edgeCost_def, hij, ↓reduceIte, hHG hij, le_rfl]
  · rw [edgeCost_of_not_adj p R ρₘ cMax hij]
    exact bot_le

/-- Monotonicity of the total pairwise edge cost under `H ≤ G`. -/
theorem sum_edgeCost_le_of_le {V : Type*} [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) :
    ∑ i : V, ∑ j : V, edgeCost H p R ρₘ cMax i j ≤
      ∑ i : V, ∑ j : V, edgeCost G p R ρₘ cMax i j :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ edgeCost_le_of_le hHG p R ρₘ cMax i j

/-- Total connectivity-maintenance cost $c_T(G) = \sum_{i, j \in V} c_{ij} +
\mathbb{I}[\lambda_2(L(G)) > 0]$, where the connectivity indicator evaluates to $0$ when
$\lambda_2(L(G)) > 0$ and to $\top$ otherwise. -/
noncomputable def totalGraphCost {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) : ℝ≥0∞ :=
  (∑ i : V, ∑ j : V, edgeCost G p R ρₘ cMax i j) +
    if 0 < G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ then 0 else ⊤

/-- Definitional unfolding of `totalGraphCost`. -/
theorem totalGraphCost_def {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) :
    totalGraphCost G p R ρₘ cMax =
      (∑ i : V, ∑ j : V, edgeCost G p R ρₘ cMax i j) +
        if 0 < G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ then 0 else ⊤ :=
  rfl

/-- For a connected graph `G`, `totalGraphCost` reduces to the sum of all pairwise edge costs. -/
theorem totalGraphCost_eq_sum_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) :
    totalGraphCost G p R ρₘ cMax = ∑ i : V, ∑ j : V, edgeCost G p R ρₘ cMax i j := by
  have hpos : 0 < G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ :=
    (ascLapEigenvalue_one_pos_iff_connected G).mpr hG
  simp [totalGraphCost_def, hpos]

/-- For a disconnected graph `G`, `totalGraphCost` is infinite (`⊤`). -/
theorem totalGraphCost_eq_top_of_not_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ G.Connected)
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) :
    totalGraphCost G p R ρₘ cMax = ⊤ := by
  have hnpos : ¬ 0 < G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ :=
    mt (ascLapEigenvalue_one_pos_iff_connected G).mp hG
  simp [totalGraphCost_def, hnpos]

/-- Spectral finiteness characterization of `totalGraphCost`: under $\rho_m R \le R$,
`totalGraphCost G p R ρₘ cMax < ⊤` if and only if `G` is connected and every edge of `G` lies in
the communication graph `commGraph p R`. -/
theorem totalGraphCost_lt_top_iff {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax : ℝ} (hρR : ρₘ * R ≤ R) :
    totalGraphCost G p R ρₘ cMax < ⊤ ↔ G.Connected ∧ G ≤ commGraph p R := by
  rw [totalGraphCost_def, ENNReal.add_lt_top, ENNReal.sum_lt_top]
  simp only [Finset.mem_univ, forall_true_left, ENNReal.sum_lt_top,
    edgeCost_lt_top_iff G p cMax hρR]
  have hconn :
      ((if 0 < G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ then (0 : ℝ≥0∞) else ⊤) < ⊤) ↔
        G.Connected := by
    rw [← ascLapEigenvalue_one_pos_iff_connected G]
    split_ifs with h <;> simp [h]
  rw [hconn, ← le_commGraph_iff, and_comm]

end EdgeAndTotalCost

end Papers.arxiv_2603_13529
