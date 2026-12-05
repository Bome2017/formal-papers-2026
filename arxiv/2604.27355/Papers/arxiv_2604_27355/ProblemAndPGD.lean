module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Gould, Chih-Yuan Chiu, Antoine P.
   Leeman, Kyriakos G. Vamvoudakis, Samuel Coogan, Glen Chou, "Over-Approximating Minimizer Sets
   of Constrained Convex Programs with Parametric Uncertainty via Reachability Analysis",
   arXiv:2604.27355v1, https://arxiv.org/abs/2604.27355v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.Minimax.ParametricEnvelope
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Statement and Uniform Projected Gradient Descent Convergence

Formalization under standard Lean axioms of the parametric constrained convex optimization
problem, regularity assumptions, Euclidean metric projection (`Optimization.metricProj`), projected
gradient descent (PGD) dynamics, uniform exponential contraction of PGD over compact parameter
uncertainty sets, and Hausdorff/Minkowski over-approximation of the parameterized minimizer set
via forward reachable sets.

## Main declarations (`namespace Papers.«arxiv-2604.27355»`)

* **Problem setup & regularity assumptions**: `gradXi`, `ObjAssumptions`, `ConstraintAssumptions`,
  `ParamAssumptions`, `InitialAssumptions`, `argMinSet`, `xiStar`, `minimizerSet`,
  `minimizerSet_eq_image`.
* **Projection & PGD dynamics**: `pgdStep`, `pgdIterate`, `pgdSeq`, `forwardReachableSet`, and
  regularity bridges `ObjAssumptions.strongConvexOn`, `ObjAssumptions.hasLipschitzGrad`,
  `ObjAssumptions.contDiff_gradXi`, `ObjAssumptions.lipschitz_fderiv_gradXi`,
  `ConstraintAssumptions.isConvexProj`, `continuous_pgdStep`.
* **Minimizer set geometry & uniform PGD convergence**: `isBounded_minimizerSet`,
  `isCompact_minimizerSet`, `continuousOn_xiStar`, `pgdContractRate`,
  `isGreatest_pgdContractRate`, `pgdStep_contraction`, `pgdIterate_norm_sub_xiStar_le`,
  `convergence_of_pgd`.
* **Reachable-set over-approximation**: `maxDistToMinimizerSet`, `convergenceRadius`,
  `hausdorffDist_minimizerSet_forwardReachableSet_le`,
  `minimizerSet_subset_closedThickening_forwardReachableSet`,
  `forwardReachableSet_subset_closedThickening_minimizerSet`, `continuous_convergenceRadius`,
  `uniform_bound_convergenceRadius`, `uniform_bound_forwardReachableSet`.
* **Non-vacuity witness**: `orthantQuadratic_witness`, exhibiting a 2-dimensional constrained
  parametric strongly convex program with non-affine orthant constraint satisfying all assumptions
  with nontrivial boundary clamping.

## Source correspondence

Read against `3_Problem_Statement.tex` and
`4_Preliminaries.tex` (Section `\label{sec: Problem Statement}` and
Subsection `\label{subsec: Iterative Gradient-Based Descent Methods}`):

* `\label{Assump: Objective Properties}`: `ObjAssumptions`, `ObjAssumptions.strongConvexOn`,
  `ObjAssumptions.hasLipschitzGrad`.
* `\label{Assump: Constraint Set is Convex and Closed}`: `ConstraintAssumptions`.
* `\label{Assump: Parameter Set is Convex and Compact}`: `ParamAssumptions`.
* `\label{Eqn: Set of All Parameterized Minimizers}`: `argMinSet`, `xiStar`, `minimizerSet`,
  `minimizerSet_eq_image`.
* `\label{Prop: Minimizer Set is Bounded}`: `isBounded_minimizerSet` (together with
  `isCompact_minimizerSet` and `continuousOn_xiStar`).
* `\label{Assump: PGD Dynamics, Initial Iterate}`: `InitialAssumptions`.
* `\label{Eqn: PGD Updates Notation}`, `\label{Eqn: Projected Gradient Descent (PGD)}`,
  `\label{Eqn: Forward Reachable Set, def}`: `Optimization.metricProj`, `pgdStep`, `pgdIterate`,
  `pgdSeq`, `forwardReachableSet`.
* `\label{Prop: Convergence of PGD}`, `\label{eq:PGD_convergence_rate}`,
  `\label{Eqn: Exponential Bound for PGD Convergence}`: `pgdContractRate`,
  `isGreatest_pgdContractRate`, `pgdIterate_norm_sub_xiStar_le`, `convergence_of_pgd`.
* `\label{Thm: Over-approximating Minimizer Set using Forward Reachable Sets}`,
  `\label{Eqn: Forward Reachable Sets approach Minimizer Sets}`: `convergenceRadius`,
  `hausdorffDist_minimizerSet_forwardReachableSet_le`,
  `minimizerSet_subset_closedThickening_forwardReachableSet`.
* `\label{Remark: Upper bound for convergence radius}`: `continuous_convergenceRadius`,
  `uniform_bound_convergenceRadius`.

## Formalization notes

Nonemptiness of the constraint set `C`, parameter set `Θ`, and initial set `S₀` is treated as a
standard standing assumption.
-/

@[expose] public section

noncomputable section

open Filter Metric Set TauCeti Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2604_27355

section Definitions

variable {n d : ℕ}

/-- Objective gradient $\nabla_\xi J(\xi, \theta)$ with respect to the decision variable
$\xi \in \mathbb{R}^n$. -/
def gradXi (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (fun z ↦ J z θ) ξ

/-- Definitional formula for `gradXi`. -/
theorem gradXi_def (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    gradXi J ξ θ = gradient (fun z ↦ J z θ) ξ :=
  rfl

/-- Regularity assumptions on the parameterized objective $J : \mathbb{R}^n \times \mathbb{R}^d
\to \mathbb{R}$ over a parameter set $\Theta \subset \mathbb{R}^d$: $C^2$ smoothness with globally
Lipschitz second Fréchet derivative, and uniform $m$-strong convexity and $L$-smoothness in $\xi$
with $0 < m \le L$ for every $\theta \in \Theta$. -/
structure ObjAssumptions (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (m L : ℝ) : Prop where
  m_pos : 0 < m
  m_le_L : m ≤ L
  contDiff_two : ContDiff ℝ 2 (Function.uncurry J)
  lipschitz_hessian : ∃ L₂ : ℝ≥0, LipschitzWith L₂ (fderiv ℝ (fderiv ℝ (Function.uncurry J)))
  strongConvex_ineq : ∀ θ ∈ Θ, ∀ ξ ξ' : EuclideanSpace ℝ (Fin n),
    J ξ θ + ⟪gradXi J ξ θ, ξ' - ξ⟫_ℝ + m / 2 * ‖ξ' - ξ‖ ^ 2 ≤ J ξ' θ
  smooth_ineq : ∀ θ ∈ Θ, ∀ ξ ξ' : EuclideanSpace ℝ (Fin n),
    J ξ' θ ≤ J ξ θ + ⟪gradXi J ξ θ, ξ' - ξ⟫_ℝ + L / 2 * ‖ξ' - ξ‖ ^ 2

/-- Assumptions on the constraint set $\mathcal{S}_C \subseteq \mathbb{R}^n$: nonempty, convex, and
closed. -/
structure ConstraintAssumptions (C : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  nonempty : C.Nonempty
  convex : Convex ℝ C
  isClosed : IsClosed C

/-- Assumptions on the parameter uncertainty set $\Theta \subset \mathbb{R}^d$: nonempty, convex,
and compact. -/
structure ParamAssumptions (Θ : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  nonempty : Θ.Nonempty
  convex : Convex ℝ Θ
  isCompact : IsCompact Θ

/-- Assumptions on the initial iterate set $\mathcal{S}_\xi^0 \subseteq \mathcal{S}_C$: nonempty,
contained in $\mathcal{S}_C$, and bounded. -/
structure InitialAssumptions (C S₀ : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  nonempty : S₀.Nonempty
  subset : S₀ ⊆ C
  isBounded : Bornology.IsBounded S₀

/-- Set of constrained minimizers $\arg\min_{\xi \in \mathcal{S}_C} J(\xi, \theta)$ for a fixed
parameter $\theta \in \mathbb{R}^d$. -/
def argMinSet (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ : EuclideanSpace ℝ (Fin n) | ξ ∈ C ∧ IsMinOn (fun z ↦ J z θ) C ξ}

/-- Definitional formula for `argMinSet`. -/
theorem argMinSet_def (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin d)) :
    argMinSet J C θ = {ξ | ξ ∈ C ∧ IsMinOn (fun z ↦ J z θ) C ξ} :=
  rfl

/-- Membership characterization for `argMinSet`. -/
@[simp, grind =]
theorem mem_argMinSet_iff {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin d)}
    {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ argMinSet J C θ ↔ ξ ∈ C ∧ IsMinOn (fun z ↦ J z θ) C ξ :=
  Iff.rfl

/-- Parameterized minimizer $\xi^\star(\theta) = \arg\min_{\xi \in \mathcal{S}_C} J(\xi, \theta)$,
defaulting to `0` if no minimizer exists. -/
def xiStar (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : ∃ ξ, ξ ∈ argMinSet J C θ then Classical.choose h else 0

/-- Definitional formula for `xiStar`. -/
theorem xiStar_def (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin d)) :
    xiStar J C θ = @dite (EuclideanSpace ℝ (Fin n)) (∃ ξ, ξ ∈ argMinSet J C θ)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  rfl

/-- Union minimizer set $\mathcal{S}_\xi^\star := \bigcup_{\theta \in \Theta}
\arg\min_{\xi \in \mathcal{S}_C} J(\xi, \theta)$. -/
def minimizerSet (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ θ ∈ Θ, argMinSet J C θ

/-- Definitional formula for `minimizerSet`. -/
theorem minimizerSet_def (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    minimizerSet J C Θ = ⋃ θ ∈ Θ, argMinSet J C θ :=
  rfl

/-- Membership characterization for `minimizerSet`. -/
@[simp, grind =]
theorem mem_minimizerSet_iff {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ minimizerSet J C Θ ↔ ∃ θ ∈ Θ, ξ ∈ argMinSet J C θ := by
  simp only [minimizerSet_def, mem_iUnion, mem_argMinSet_iff, exists_prop]

/-- One step of the projected gradient descent dynamics:
$f_{\mathrm{PGD}}(\xi, \theta, \alpha) = \mathrm{proj}_{\mathcal{S}_C}
(\xi - \alpha \nabla_\xi J(\xi, \theta))$. -/
def pgdStep (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ξ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj C (ξ - α • gradXi J ξ θ)

/-- Definitional formula for `pgdStep`. -/
theorem pgdStep_def (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ξ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    pgdStep J C ξ θ α = Optimization.metricProj C (ξ - α • gradXi J ξ θ) :=
  rfl

/-- Equivalence between `pgdStep` and `TauCeti.projGradStep`. -/
@[simp, grind =]
theorem pgdStep_eq_projGradStep (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ξ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    pgdStep J C ξ θ α =
      TauCeti.projGradStep (Optimization.metricProj C) (fun z ↦ gradXi J z θ) α ξ :=
  rfl

/-- $k$-th iterate $\phi_k(\xi_0, \theta, \alpha_{0:k-1})$ of the PGD dynamics driven by a
steplength tuple $\alpha : \mathrm{Fin}\,k \to \mathbb{R}$. -/
def pgdIterate (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ξ₀ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) : (k : ℕ) → (Fin k → ℝ) → EuclideanSpace ℝ (Fin n)
  | 0, _ => ξ₀
  | k + 1, α =>
      pgdStep J C (pgdIterate J C ξ₀ θ k (fun j ↦ α j.castSucc)) θ (α (Fin.last k))

/-- Zeroth iterate of `pgdIterate` is the initial point $\xi_0$. -/
@[simp, grind =]
theorem pgdIterate_zero (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ξ₀ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (α : Fin 0 → ℝ) :
    pgdIterate J C ξ₀ θ 0 α = ξ₀ :=
  rfl

/-- Recursive step formula for `pgdIterate`. -/
@[simp, grind =]
theorem pgdIterate_succ (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ξ₀ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (α : Fin (k + 1) → ℝ) :
    pgdIterate J C ξ₀ θ (k + 1) α =
      pgdStep J C (pgdIterate J C ξ₀ θ k (fun j ↦ α j.castSucc)) θ (α (Fin.last k)) :=
  rfl

/-- Sequential PGD trajectory generated by an infinite steplength sequence `α : ℕ → ℝ`. -/
def pgdSeq (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ξ₀ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => ξ₀
  | k + 1 => pgdStep J C (pgdSeq J C ξ₀ θ α k) θ (α k)

/-- Zeroth term of `pgdSeq` is $\xi_0$. -/
@[simp, grind =]
theorem pgdSeq_zero (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ξ₀ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) :
    pgdSeq J C ξ₀ θ α 0 = ξ₀ :=
  rfl

/-- Step recurrence for `pgdSeq`. -/
@[simp, grind =]
theorem pgdSeq_succ (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ξ₀ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (k : ℕ) :
    pgdSeq J C ξ₀ θ α (k + 1) = pgdStep J C (pgdSeq J C ξ₀ θ α k) θ (α k) :=
  rfl

/-- Compatibility between `pgdIterate` and `pgdSeq`. -/
theorem pgdIterate_eq_pgdSeq (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ξ₀ : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (k : ℕ) :
    pgdIterate J C ξ₀ θ k (fun j ↦ α j.val) = pgdSeq J C ξ₀ θ α k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pgdIterate_succ, pgdSeq_succ, Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- Forward reachable set $\mathcal{S}_{\xi,k}(\xi_0, \alpha_{0:k-1}) :=
\{\phi_k(\xi_0, \theta, \alpha_{0:k-1}) : \theta \in \Theta\}$ of the PGD dynamics. -/
def forwardReachableSet (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (α : Fin k → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun θ ↦ pgdIterate J C ξ₀ θ k α) '' Θ

/-- Definitional formula for `forwardReachableSet`. -/
theorem forwardReachableSet_def (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (α : Fin k → ℝ) :
    forwardReachableSet J C Θ ξ₀ k α = (fun θ ↦ pgdIterate J C ξ₀ θ k α) '' Θ :=
  rfl

/-- Membership characterization for `forwardReachableSet`. -/
@[simp, grind =]
theorem mem_forwardReachableSet_iff {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {ξ₀ : EuclideanSpace ℝ (Fin n)} {k : ℕ} {α : Fin k → ℝ} {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ forwardReachableSet J C Θ ξ₀ k α ↔ ∃ θ ∈ Θ, pgdIterate J C ξ₀ θ k α = ξ :=
  Iff.rfl

/-- Uniform PGD contraction rate
$\gamma = \max_{\alpha \in [c_\alpha, C_\alpha]} \max\{|1 - \alpha m|, |1 - \alpha L|\}
= \max(1 - c_\alpha m, C_\alpha L - 1)$. -/
def pgdContractRate (m L cAlpha CAlpha : ℝ) : ℝ :=
  max (1 - cAlpha * m) (CAlpha * L - 1)

/-- Definitional formula for `pgdContractRate`. -/
theorem pgdContractRate_def (m L cAlpha CAlpha : ℝ) :
    pgdContractRate m L cAlpha CAlpha = max (1 - cAlpha * m) (CAlpha * L - 1) :=
  rfl

/-- Maximum distance $\max_{\theta \in \Theta} \|\xi^\star(\theta) - \xi_0\|_2$ from $\xi_0$
to the parameterized minimizer set. -/
def maxDistToMinimizerSet (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun θ ↦ ‖xiStar J C θ - ξ₀‖) '' Θ)

/-- Definitional formula for `maxDistToMinimizerSet`. -/
theorem maxDistToMinimizerSet_def (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) :
    maxDistToMinimizerSet J C Θ ξ₀ = sSup ((fun θ ↦ ‖xiStar J C θ - ξ₀‖) '' Θ) :=
  rfl

/-- Exponentially decaying convergence radius
$\beta_k(\xi_0) := \gamma^k \cdot \max_{\theta \in \Theta} \|\xi^\star(\theta) - \xi_0\|_2$. -/
def convergenceRadius (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (m L cAlpha CAlpha : ℝ) (k : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (pgdContractRate m L cAlpha CAlpha) ^ k * maxDistToMinimizerSet J C Θ ξ₀

/-- Definitional formula for `convergenceRadius`. -/
theorem convergenceRadius_def (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (m L cAlpha CAlpha : ℝ) (k : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin n)) :
    convergenceRadius J C Θ m L cAlpha CAlpha k ξ₀ =
      (pgdContractRate m L cAlpha CAlpha) ^ k * maxDistToMinimizerSet J C Θ ξ₀ :=
  rfl

end Definitions

section CalculusAndRegularity

variable {n d : ℕ}

private lemma toDual_eq_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : InnerProductSpace.toDual ℝ E x = innerSL ℝ x := by
  ext v
  simp

/-- For a $C^2$ parameterized objective, `gradXi J ξ θ` is the exact gradient of
`z ↦ J z θ` at every `(ξ, θ)`. -/
theorem ObjAssumptions.hasGradientAt {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ} (hJ : ObjAssumptions J Θ m L)
    (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ J z θ) (gradXi J ξ θ) ξ := by
  have hdiff_unc : Differentiable ℝ (Function.uncurry J) :=
    hJ.contDiff_two.differentiable (by decide)
  have hslice : DifferentiableAt ℝ (fun z ↦ J z θ) ξ := by
    change DifferentiableAt ℝ (Function.uncurry J ∘ fun z ↦ (z, θ)) ξ
    exact (hdiff_unc (ξ, θ)).comp ξ ((differentiableAt_id).prodMk (differentiableAt_const θ))
  exact hslice.hasGradientAt

/-- Fréchet derivative form of `ObjAssumptions.hasGradientAt`. -/
theorem ObjAssumptions.hasFDerivAt {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ} (hJ : ObjAssumptions J Θ m L)
    (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z ↦ J z θ) (innerSL ℝ (gradXi J ξ θ)) ξ := by
  rw [← toDual_eq_innerSL]
  exact (hJ.hasGradientAt ξ θ).hasFDerivAt

private noncomputable def gradLiftCLM (n d : ℕ) :
    ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d))))

private lemma gradXi_eq_gradLiftCLM_fderiv
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ} (hJ : ObjAssumptions J Θ m L) :
    Function.uncurry (gradXi J) = fun p ↦ gradLiftCLM n d (fderiv ℝ (Function.uncurry J) p) := by
  ext1 p
  have hdiff_unc : DifferentiableAt ℝ (Function.uncurry J) p :=
    (hJ.contDiff_two.differentiable (by decide)) p
  have hpath : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, p.2))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d))) p.1 := by
    simpa [ContinuousLinearMap.inl] using
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hcomp : HasFDerivAt (fun z ↦ J z p.2)
      ((fderiv ℝ (Function.uncurry J) p).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d)))) p.1 := by
    change HasFDerivAt (Function.uncurry J ∘ fun z ↦ (z, p.2)) _ p.1
    exact hdiff_unc.hasFDerivAt.comp p.1 hpath
  exact hcomp.hasGradientAt.gradient

/-- Joint $C^1$ regularity of `(ξ, θ) ↦ gradXi J ξ θ`. -/
theorem ObjAssumptions.contDiff_gradXi
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ} (hJ : ObjAssumptions J Θ m L) :
    ContDiff ℝ 1 (Function.uncurry (gradXi J)) := by
  rw [gradXi_eq_gradLiftCLM_fderiv hJ]
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry J)) :=
    (contDiff_succ_iff_fderiv.mp hJ.contDiff_two).2.2
  exact (gradLiftCLM n d).contDiff.comp hfderiv

/-- Joint continuity of `(ξ, θ) ↦ gradXi J ξ θ`. -/
theorem ObjAssumptions.continuous_gradXi
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ} (hJ : ObjAssumptions J Θ m L) :
    Continuous (Function.uncurry (gradXi J)) :=
  hJ.contDiff_gradXi.continuous

/-- Global Lipschitz continuity of the first Fréchet derivative of `Function.uncurry (gradXi J)`. -/
theorem ObjAssumptions.lipschitz_fderiv_gradXi
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ} (hJ : ObjAssumptions J Θ m L) :
    ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ (Function.uncurry (gradXi J))) := by
  obtain ⟨L₂, hL₂⟩ := hJ.lipschitz_hessian
  have hderiv : fderiv ℝ (Function.uncurry (gradXi J)) =
      fun p ↦ (gradLiftCLM n d).comp (fderiv ℝ (fderiv ℝ (Function.uncurry J)) p) := by
    ext1 p
    have hd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry J)) p :=
      ((contDiff_succ_iff_fderiv.mp hJ.contDiff_two).2.2.differentiable one_ne_zero) p
    rw [gradXi_eq_gradLiftCLM_fderiv hJ]
    exact ((gradLiftCLM n d).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  rw [hderiv]
  refine ⟨‖gradLiftCLM n d‖₊ * L₂, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
  calc ‖(gradLiftCLM n d).comp (fderiv ℝ (fderiv ℝ (Function.uncurry J)) p -
          fderiv ℝ (fderiv ℝ (Function.uncurry J)) q)‖
      ≤ ‖gradLiftCLM n d‖ * ‖fderiv ℝ (fderiv ℝ (Function.uncurry J)) p -
          fderiv ℝ (fderiv ℝ (Function.uncurry J)) q‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖gradLiftCLM n d‖ * (L₂ * ‖p - q‖) := by
        gcongr
        simpa [dist_eq_norm] using hL₂.dist_le_mul p q
    _ = ((‖gradLiftCLM n d‖₊ * L₂ : ℝ≥0) : ℝ) * ‖p - q‖ := by
        push_cast; ring

/-- Strong convexity `StrongConvexOn univ m (fun z ↦ J z θ)` for every `θ ∈ Θ`. -/
theorem ObjAssumptions.strongConvexOn
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ} (hJ : ObjAssumptions J Θ m L)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    StrongConvexOn univ m (fun z ↦ J z θ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : EuclideanSpace ℝ (Fin n) := a • x + b • y
  have hx := hJ.strongConvex_ineq θ hθ z x
  have hy := hJ.strongConvex_ineq θ hθ z y
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    have hz : z = a • x + b • y := rfl
    calc a • (x - z) + b • (y - z)
        = (a • x + b • y) - (a + b) • z := by rw [add_smul, smul_sub, smul_sub]; abel
      _ = z - (1 : ℝ) • z := by rw [hab, ← hz]
      _ = 0 := by rw [one_smul, sub_self]
  have hxz : x - z = b • (x - y) := by
    have hz : z = a • x + b • y := rfl
    calc x - z = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul, hz]
      _ = b • (x - y) := by rw [add_smul, smul_sub]; abel
  have hyz : y - z = -(a • (x - y)) := by
    have hz : z = a • x + b • y := rfl
    calc y - z = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul, hz]
      _ = -(a • (x - y)) := by rw [add_smul, smul_sub]; abel
  have hinner : a * ⟪gradXi J z θ, x - z⟫_ℝ + b * ⟪gradXi J z θ, y - z⟫_ℝ = 0 := by
    calc a * ⟪gradXi J z θ, x - z⟫_ℝ + b * ⟪gradXi J z θ, y - z⟫_ℝ
        = ⟪gradXi J z θ, a • (x - z) + b • (y - z)⟫_ℝ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  have hnorm_sum : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [hxz, hyz, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, mul_pow, mul_pow]
    calc a * (b ^ 2 * ‖x - y‖ ^ 2) + b * (a ^ 2 * ‖x - y‖ ^ 2)
        = (a + b) * (a * b * ‖x - y‖ ^ 2) := by ring
      _ = 1 * (a * b * ‖x - y‖ ^ 2) := by rw [hab]
      _ = a * b * ‖x - y‖ ^ 2 := one_mul _
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  have hz_sum : a * J z θ + b * J z θ = J z θ := by rw [← add_mul, hab, one_mul]
  have hadd := add_le_add hax hby
  have hsimp : a * (J z θ + ⟪gradXi J z θ, x - z⟫_ℝ + m / 2 * ‖x - z‖ ^ 2) +
      b * (J z θ + ⟪gradXi J z θ, y - z⟫_ℝ + m / 2 * ‖y - z‖ ^ 2) =
      J z θ + m / 2 * (a * b * ‖x - y‖ ^ 2) := by
    calc a * (J z θ + ⟪gradXi J z θ, x - z⟫_ℝ + m / 2 * ‖x - z‖ ^ 2) +
          b * (J z θ + ⟪gradXi J z θ, y - z⟫_ℝ + m / 2 * ‖y - z‖ ^ 2)
        = (a * J z θ + b * J z θ) +
            (a * ⟪gradXi J z θ, x - z⟫_ℝ + b * ⟪gradXi J z θ, y - z⟫_ℝ) +
            m / 2 * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) := by ring
      _ = J z θ + 0 + m / 2 * (a * b * ‖x - y‖ ^ 2) := by rw [hz_sum, hinner, hnorm_sum]
      _ = J z θ + m / 2 * (a * b * ‖x - y‖ ^ 2) := by ring
  rw [hsimp] at hadd
  change J z θ ≤ a * J x θ + b * J y θ - a * b * (m / 2 * ‖x - y‖ ^ 2)
  linarith

/-- Global convexity `ConvexOn ℝ univ (fun z ↦ J z θ)` for every `θ ∈ Θ`. -/
theorem ObjAssumptions.convexOn
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ} (hJ : ObjAssumptions J Θ m L)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    ConvexOn ℝ univ (fun z ↦ J z θ) :=
  (hJ.strongConvexOn hθ).convexOn (fun _ ↦ mul_nonneg (div_nonneg hJ.m_pos.le (by norm_num))
    (sq_nonneg _))

/-- Global $L$-Lipschitz gradient property `HasLipschitzGrad L (fun z ↦ J z θ)
(fun z ↦ gradXi J z θ)` for every `θ ∈ Θ`. -/
theorem ObjAssumptions.hasLipschitzGrad
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ} (hJ : ObjAssumptions J Θ m L)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    HasLipschitzGrad L (fun z ↦ J z θ) (fun z ↦ gradXi J z θ) := by
  have hLpos : 0 < L := lt_of_lt_of_le hJ.m_pos hJ.m_le_L
  refine ⟨hLpos.le, fun z ↦ hJ.hasFDerivAt z θ, fun x y ↦ ?_⟩
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLpos (hJ.convexOn hθ)
    (fun z ↦ hJ.hasFDerivAt z θ) (hJ.smooth_ineq θ hθ) x y
  by_cases h0 : ‖gradXi J x θ - gradXi J y θ‖ = 0
  · rw [h0]
    exact mul_nonneg hLpos.le (norm_nonneg _)
  · have hpos : 0 < ‖gradXi J x θ - gradXi J y θ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcs : ‖gradXi J x θ - gradXi J y θ‖ ^ 2 ≤
        (L * ‖x - y‖) * ‖gradXi J x θ - gradXi J y θ‖ := by
      calc ‖gradXi J x θ - gradXi J y θ‖ ^ 2
          ≤ L * ⟪gradXi J x θ - gradXi J y θ, x - y⟫_ℝ := hbh
        _ ≤ L * (‖gradXi J x θ - gradXi J y θ‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hLpos.le
        _ = (L * ‖x - y‖) * ‖gradXi J x θ - gradXi J y θ‖ := by ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hcs) hpos

/-- Smart constructor building `ObjAssumptions` from `StrongConvexOn` and `HasLipschitzGrad`. -/
theorem ObjAssumptions.of_strongConvexOn_hasLipschitzGrad
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    (hc2 : ContDiff ℝ 2 (Function.uncurry J))
    (hlip2 : ∃ L₂ : ℝ≥0, LipschitzWith L₂ (fderiv ℝ (fderiv ℝ (Function.uncurry J))))
    (hsc : ∀ θ ∈ Θ, StrongConvexOn univ m (fun z ↦ J z θ))
    (hsmooth : ∀ θ ∈ Θ, HasLipschitzGrad L (fun z ↦ J z θ) (fun z ↦ gradXi J z θ)) :
    ObjAssumptions J Θ m L := by
  refine ⟨hm, hmL, hc2, hlip2, ?_, ?_⟩
  · intro θ hθ ξ ξ'
    exact (hsc θ hθ).add_inner_add_half_le_of_hasFDerivAt ((hsmooth θ hθ).hasFDerivAt ξ) ξ'
  · intro θ hθ ξ ξ'
    exact (hsmooth θ hθ).apply_le_add_inner_add_div_norm_sq ξ ξ'

end CalculusAndRegularity

section MinimizerAndProjection

variable {n d : ℕ}

/-- Every `ConstraintAssumptions C` endows `Optimization.metricProj C` with the variational
`TauCeti.IsConvexProj` property. -/
theorem ConstraintAssumptions.isConvexProj {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : ConstraintAssumptions C) : IsConvexProj C (Optimization.metricProj C) :=
  fun ξ ↦ ⟨Optimization.metricProj_mem hC.nonempty hC.isClosed hC.convex ξ,
    fun _ hy ↦ Optimization.inner_sub_metricProj_le_zero hC.nonempty hC.isClosed hC.convex ξ hy⟩

/-- Joint continuity of `(ξ, θ, α) ↦ pgdStep J C ξ θ α`. -/
theorem continuous_pgdStep {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      pgdStep J C p.1 p.2.1 p.2.2) := by
  have hg : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      p.1 - p.2.2 • gradXi J p.1 p.2.1) :=
    continuous_fst.sub ((continuous_snd.comp continuous_snd).smul
      (hJ.continuous_gradXi.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
  exact (Optimization.continuous_metricProj C).comp hg

/-- Existence and uniqueness of the constrained minimizer `xiStar J C θ` for every `θ ∈ Θ`. -/
theorem existsUnique_mem_argMinSet
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    ∃! ξ : EuclideanSpace ℝ (Fin n), ξ ∈ argMinSet J C θ := by
  have hcont : Continuous (fun z ↦ J z θ) :=
    continuous_iff_continuousAt.2 fun z ↦ (hJ.hasFDerivAt z θ).continuousAt
  obtain ⟨ξ₀, hξ₀⟩ := hC.nonempty
  let R : ℝ := 2 * ‖gradXi J ξ₀ θ‖ / m
  have hR : 0 ≤ R := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hJ.m_pos.le
  let K : Set (EuclideanSpace ℝ (Fin n)) := C ∩ closedBall ξ₀ R
  have hK_comp : IsCompact K := (isCompact_closedBall ξ₀ R).inter_left hC.isClosed
  have hK_ne : K.Nonempty := ⟨ξ₀, hξ₀, mem_closedBall_self hR⟩
  obtain ⟨ξ, hξK, hξmin⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  have hξ_argMin : ξ ∈ argMinSet J C θ := by
    refine ⟨hξK.1, fun z hzC ↦ ?_⟩
    by_cases hz : z ∈ closedBall ξ₀ R
    · exact hξmin ⟨hzC, hz⟩
    · have hRlt : R < ‖z - ξ₀‖ := by
        simpa only [mem_closedBall, dist_eq_norm, not_le] using hz
      have hz_pos : 0 < ‖z - ξ₀‖ := hR.trans_lt hRlt
      have h2g : 2 * ‖gradXi J ξ₀ θ‖ < m * ‖z - ξ₀‖ := (div_lt_iff₀' hJ.m_pos).1 hRlt
      have hmul : 2 * ‖gradXi J ξ₀ θ‖ * ‖z - ξ₀‖ < m * ‖z - ξ₀‖ ^ 2 := by
        have h := mul_lt_mul_of_pos_right h2g hz_pos
        linarith [show (m * ‖z - ξ₀‖) * ‖z - ξ₀‖ = m * ‖z - ξ₀‖ ^ 2 by ring]
      have hcs : -⟪gradXi J ξ₀ θ, z - ξ₀⟫_ℝ ≤ ‖gradXi J ξ₀ θ‖ * ‖z - ξ₀‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hsc := hJ.strongConvex_ineq θ hθ ξ₀ z
      have hJ0_le : J ξ₀ θ ≤ J z θ := by linarith
      exact (hξmin ⟨hξ₀, mem_closedBall_self hR⟩).trans hJ0_le
  refine ⟨ξ, hξ_argMin, fun y hy ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • y
  have hzC : z ∈ C := hC.convex hξ_argMin.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hxz : ξ - z = (1 / 2 : ℝ) • (ξ - y) := by
    rw [smul_sub]
    dsimp only [z]
    have h1 : (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • ξ = ξ := by
      rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
    calc ξ - ((1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • y)
        = ((1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • ξ) - ((1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • y) := by
          rw [h1]
      _ = (1 / 2 : ℝ) • ξ - (1 / 2 : ℝ) • y := by abel
  have hyz : y - z = -((1 / 2 : ℝ) • (ξ - y)) := by
    rw [smul_sub]
    dsimp only [z]
    have h1 : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by
      rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
    calc y - ((1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • y)
        = ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y) - ((1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • y) := by
          rw [h1]
      _ = -((1 / 2 : ℝ) • ξ - (1 / 2 : ℝ) • y) := by abel
  have hsum_inner : ⟪gradXi J z θ, ξ - z⟫_ℝ + ⟪gradXi J z θ, y - z⟫_ℝ = 0 := by
    rw [← inner_add_right, hxz, hyz, add_neg_cancel, inner_zero_right]
  have hscx := hJ.strongConvex_ineq θ hθ z ξ
  have hscy := hJ.strongConvex_ineq θ hθ z y
  have hminx : J ξ θ ≤ J z θ := hξ_argMin.2 hzC
  have hminy : J y θ ≤ J z θ := hy.2 hzC
  have hsq_nonpos : m / 2 * ‖ξ - z‖ ^ 2 ≤ 0 := by
    have hnn : 0 ≤ m / 2 * ‖y - z‖ ^ 2 :=
      mul_nonneg (div_nonneg hJ.m_pos.le (by norm_num)) (sq_nonneg _)
    linarith
  have hnorm_zero : ‖ξ - z‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖ξ - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hmul_pos : 0 < m / 2 * ‖ξ - z‖ ^ 2 :=
      mul_pos (half_pos hJ.m_pos) (sq_pos_of_pos hpos)
    linarith
  have hxz0 : ξ - z = 0 := norm_eq_zero.mp hnorm_zero
  rw [hxz] at hxz0
  have hxy0 : ξ - y = 0 := by
    rcases smul_eq_zero.mp hxz0 with hhalf | hxy
    · norm_num at hhalf
    · exact hxy
  exact (sub_eq_zero.mp hxy0).symm

/-- `xiStar J C θ` lies in `C` for every `θ ∈ Θ`. -/
theorem xiStar_mem {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    xiStar J C θ ∈ C := by
  have hex := (existsUnique_mem_argMinSet hJ hC hθ).exists
  rw [xiStar_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- `xiStar J C θ` minimizes `J (·, θ)` over `C` for every `θ ∈ Θ`. -/
theorem isMinOn_xiStar {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    IsMinOn (fun z ↦ J z θ) C (xiStar J C θ) := by
  have hex := (existsUnique_mem_argMinSet hJ hC hθ).exists
  rw [xiStar_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Characterization `xiStar J C θ = ξ ↔ ξ ∈ argMinSet J C θ` for `θ ∈ Θ`. -/
theorem xiStar_eq_iff {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (ξ : EuclideanSpace ℝ (Fin n)) :
    xiStar J C θ = ξ ↔ ξ ∈ argMinSet J C θ := by
  constructor
  · rintro rfl
    exact ⟨xiStar_mem hJ hC hθ, isMinOn_xiStar hJ hC hθ⟩
  · intro hξ
    exact (existsUnique_mem_argMinSet hJ hC hθ).unique
      ⟨xiStar_mem hJ hC hθ, isMinOn_xiStar hJ hC hθ⟩ hξ

/-- For `θ ∈ Θ`, `argMinSet J C θ = {xiStar J C θ}`. -/
theorem argMinSet_eq_singleton
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    argMinSet J C θ = {xiStar J C θ} := by
  ext ξ
  rw [mem_singleton_iff, eq_comm, xiStar_eq_iff hJ hC hθ]

/-- The union minimizer set equals the image `{xiStar J C θ | θ ∈ Θ}`. -/
theorem minimizerSet_eq_image
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) :
    minimizerSet J C Θ = xiStar J C '' Θ := by
  ext ξ
  simp only [mem_minimizerSet_iff, mem_image]
  constructor
  · rintro ⟨θ, hθ, hξ⟩
    exact ⟨θ, hθ, (xiStar_eq_iff hJ hC hθ ξ).2 hξ⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, (xiStar_eq_iff hJ hC hθ _).1 rfl⟩

/-- Fixed-point property of `xiStar J C θ` under `pgdStep` for every `θ ∈ Θ` and `α > 0`. -/
theorem pgdStep_xiStar_eq {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {α : ℝ} (hα : 0 < α) :
    pgdStep J C (xiStar J C θ) θ α = xiStar J C θ := by
  rw [pgdStep_eq_projGradStep]
  exact (projGradStep_eq_self_iff_isMinOn hC.convex hC.isConvexProj
    (hJ.convexOn hθ) (xiStar_mem hJ hC hθ) (hJ.hasFDerivAt _ θ) hα).2
    (isMinOn_xiStar hJ hC hθ)

/-- Stability bound `‖xiStar J C θ - xiStar J C θ₀‖ ≤ ‖gradXi J (xiStar J C θ₀) θ -
gradXi J (xiStar J C θ₀) θ₀‖ / m` for `θ, θ₀ ∈ Θ`. -/
theorem norm_xiStar_sub_le {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C)
    {θ₀ θ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ Θ) (hθ : θ ∈ Θ) :
    ‖xiStar J C θ - xiStar J C θ₀‖ ≤
      ‖gradXi J (xiStar J C θ₀) θ - gradXi J (xiStar J C θ₀) θ₀‖ / m := by
  set x₀ := xiStar J C θ₀
  set x₁ := xiStar J C θ
  by_cases h0 : x₁ = x₀
  · rw [h0, sub_self, norm_zero]
    exact div_nonneg (norm_nonneg _) hJ.m_pos.le
  · have hx₀_var : ∀ y ∈ C, 0 ≤ ⟪gradXi J x₀ θ₀, y - x₀⟫_ℝ :=
      (isMinOn_iff_forall_inner_grad_nonneg hC.convex (hJ.convexOn hθ₀)
        (xiStar_mem hJ hC hθ₀) (hJ.hasFDerivAt x₀ θ₀)).1 (isMinOn_xiStar hJ hC hθ₀)
    have hx₁_var : ∀ y ∈ C, 0 ≤ ⟪gradXi J x₁ θ, y - x₁⟫_ℝ :=
      (isMinOn_iff_forall_inner_grad_nonneg hC.convex (hJ.convexOn hθ)
        (xiStar_mem hJ hC hθ) (hJ.hasFDerivAt x₁ θ)).1 (isMinOn_xiStar hJ hC hθ)
    have hx₀_pos : 0 ≤ ⟪gradXi J x₀ θ₀, x₁ - x₀⟫_ℝ := hx₀_var x₁ (xiStar_mem hJ hC hθ)
    have hx₁_pos : 0 ≤ ⟪gradXi J x₁ θ, x₀ - x₁⟫_ℝ := hx₁_var x₀ (xiStar_mem hJ hC hθ₀)
    have hmono := mul_norm_sq_le_inner_grad_sub_of_strongConvexOn (hJ.strongConvexOn hθ)
      (fun z ↦ hJ.hasFDerivAt z θ) x₁ x₀
    have hneg_x₁ : ⟪gradXi J x₁ θ, x₁ - x₀⟫_ℝ ≤ 0 := by
      have hrew : x₀ - x₁ = -(x₁ - x₀) := by abel
      rw [hrew, inner_neg_right] at hx₁_pos
      linarith
    have hdiff : ⟪gradXi J x₁ θ - gradXi J x₀ θ, x₁ - x₀⟫_ℝ ≤
        ⟪gradXi J x₀ θ₀ - gradXi J x₀ θ, x₁ - x₀⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]
      linarith
    have hcs : m * ‖x₁ - x₀‖ ^ 2 ≤ ‖gradXi J x₀ θ - gradXi J x₀ θ₀‖ * ‖x₁ - x₀‖ := by
      calc m * ‖x₁ - x₀‖ ^ 2
          ≤ ⟪gradXi J x₁ θ - gradXi J x₀ θ, x₁ - x₀⟫_ℝ := hmono
        _ ≤ ⟪gradXi J x₀ θ₀ - gradXi J x₀ θ, x₁ - x₀⟫_ℝ := hdiff
        _ ≤ ‖gradXi J x₀ θ₀ - gradXi J x₀ θ‖ * ‖x₁ - x₀‖ := real_inner_le_norm _ _
        _ = ‖gradXi J x₀ θ - gradXi J x₀ θ₀‖ * ‖x₁ - x₀‖ := by rw [norm_sub_rev]
    have hpos : 0 < ‖x₁ - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
    have hlin : m * ‖x₁ - x₀‖ ≤ ‖gradXi J x₀ θ - gradXi J x₀ θ₀‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs) hpos
    exact (le_div_iff₀' hJ.m_pos).2 hlin

/-- Continuity of `xiStar J C` on `Θ`. -/
theorem continuousOn_xiStar {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) :
    ContinuousOn (xiStar J C) Θ := by
  intro θ₀ hθ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont_g : Continuous (fun θ ↦ gradXi J (xiStar J C θ₀) θ) :=
    hJ.continuous_gradXi.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hcont_g.continuousAt (x := θ₀))
    (m * ε) (mul_pos hJ.m_pos hε)
  refine ⟨δ, hδ, fun θ hθ hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hlt : ‖gradXi J (xiStar J C θ₀) θ - gradXi J (xiStar J C θ₀) θ₀‖ < m * ε := by
    simpa [dist_eq_norm] using hball hdist
  have hbd := norm_xiStar_sub_le hJ hC hθ₀ hθ
  exact hbd.trans_lt ((div_lt_iff₀' hJ.m_pos).2 hlt)

/-- Compactness of the minimizer set $\mathcal{S}_\xi^\star$ under compact $\Theta$. -/
theorem isCompact_minimizerSet
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ) :
    IsCompact (minimizerSet J C Θ) := by
  rw [minimizerSet_eq_image hJ hC]
  exact hΘ.isCompact.image_of_continuousOn (continuousOn_xiStar hJ hC)

/-- Boundedness of the minimizer set $\mathcal{S}_\xi^\star$ under objective regularity and
parameter compactness (without requiring convexity or closedness of $C$). -/
theorem isBounded_minimizerSet
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hΘ : ParamAssumptions Θ) :
    Bornology.IsBounded (minimizerSet J C Θ) := by
  by_cases hC_ne : C.Nonempty
  · rcases hC_ne with ⟨ξ₀, hξ₀⟩
    have hgrad_cont : Continuous (fun θ ↦ ‖gradXi J ξ₀ θ‖) :=
      (hJ.contDiff_gradXi.continuous.comp (continuous_const.prodMk continuous_id)).norm
    obtain ⟨M, hM⟩ := hΘ.isCompact.exists_bound_of_continuousOn hgrad_cont.continuousOn
    let B : ℝ := 2 * max M 0 / m
    refine Bornology.IsBounded.subset (isCompact_closedBall ξ₀ B).isBounded ?_
    rintro ξ hξ
    rw [minimizerSet_def, mem_iUnion] at hξ
    rcases hξ with ⟨θ, hξ⟩
    rw [mem_iUnion] at hξ
    rcases hξ with ⟨hθ, hmin⟩
    have hJle : J ξ θ ≤ J ξ₀ θ := hmin.2 hξ₀
    have hsc := hJ.strongConvex_ineq θ hθ ξ₀ ξ
    have hcs : -⟪gradXi J ξ₀ θ, ξ - ξ₀⟫_ℝ ≤ ‖gradXi J ξ₀ θ‖ * ‖ξ - ξ₀‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hMθ : ‖gradXi J ξ₀ θ‖ ≤ max M 0 :=
      ((Real.norm_of_nonneg (norm_nonneg (gradXi J ξ₀ θ))).symm.trans_le (hM θ hθ)).trans
        (le_max_left M 0)
    have hsq : m / 2 * ‖ξ - ξ₀‖ ^ 2 ≤ max M 0 * ‖ξ - ξ₀‖ := by
      have h1 : m / 2 * ‖ξ - ξ₀‖ ^ 2 ≤ -⟪gradXi J ξ₀ θ, ξ - ξ₀⟫_ℝ := by linarith
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_right hMθ (norm_nonneg _)))
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hdist : ‖ξ - ξ₀‖ = 0
    · rw [hdist]
      exact div_nonneg (by positivity) hJ.m_pos.le
    · have hdist_pos : 0 < ‖ξ - ξ₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdist)
      have hlin : m / 2 * ‖ξ - ξ₀‖ ≤ max M 0 := by
        nlinarith [sq (‖ξ - ξ₀‖)]
      rw [le_div_iff₀ hJ.m_pos]
      linarith
  · rw [not_nonempty_iff_eq_empty] at hC_ne
    have hempty : minimizerSet J C Θ = ∅ := by
      ext ξ
      simp only [minimizerSet_def, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
      intro θ _ hmin
      have : ξ ∈ C := hmin.1
      rw [hC_ne] at this
      exact this
    rw [hempty]
    exact Bornology.isBounded_empty

end MinimizerAndProjection

section UniformPGDConvergence

variable {n d : ℕ}

/-- Nonnegativity of `pgdContractRate m L cAlpha CAlpha`. -/
theorem pgdContractRate_nonneg {m L cAlpha CAlpha : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    (hcα : 0 ≤ cAlpha) (hcC : cAlpha ≤ CAlpha) : 0 ≤ pgdContractRate m L cAlpha CAlpha := by
  rw [pgdContractRate_def, le_max_iff]
  by_cases h : cAlpha * m ≤ 1
  · exact Or.inl (sub_nonneg.2 h)
  · right
    have hlt : 1 < cAlpha * m := lt_of_not_ge h
    have hle : cAlpha * m ≤ CAlpha * L :=
      mul_le_mul hcC hmL hm.le (hcα.trans hcC)
    linarith

/-- Strict contraction `pgdContractRate m L cAlpha CAlpha < 1` for
$0 < c_\alpha \le C_\alpha < 2 / L$. -/
theorem pgdContractRate_lt_one {m L cAlpha CAlpha : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    (hcα : 0 < cAlpha) (hCα : CAlpha < 2 / L) :
    pgdContractRate m L cAlpha CAlpha < 1 := by
  have hL : 0 < L := lt_of_lt_of_le hm hmL
  have hCαL : CAlpha * L < 2 := (lt_div_iff₀ hL).1 hCα
  rw [pgdContractRate_def, max_lt_iff]
  exact ⟨by nlinarith, by linarith⟩

/-- Exact attainment characterization: `pgdContractRate m L cAlpha CAlpha` is the maximum of
$\max\{|1 - \alpha m|, |1 - \alpha L|\}$ over $\alpha \in [c_\alpha, C_\alpha]$. -/
theorem isGreatest_pgdContractRate {m L cAlpha CAlpha : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    (hcα : 0 ≤ cAlpha) (hcC : cAlpha ≤ CAlpha) :
    IsGreatest ((fun α ↦ max |1 - α * m| |1 - α * L|) '' Set.Icc cAlpha CAlpha)
      (pgdContractRate m L cAlpha CAlpha) := by
  have hub : ∀ α ∈ Set.Icc cAlpha CAlpha,
      max |1 - α * m| |1 - α * L| ≤ pgdContractRate m L cAlpha CAlpha := by
    intro α hα
    have hα0 : 0 ≤ α := hcα.trans hα.1
    rw [pgdContractRate_def, max_le_iff, abs_le, abs_le]
    have hm1 : α * m ≤ CAlpha * L := mul_le_mul hα.2 hmL hm.le (hcα.trans hcC)
    have hm2 : cAlpha * m ≤ α * m := mul_le_mul_of_nonneg_right hα.1 hm.le
    have hL : 0 ≤ L := hm.le.trans hmL
    have hl1 : α * L ≤ CAlpha * L := mul_le_mul_of_nonneg_right hα.2 hL
    have hl2 : cAlpha * m ≤ α * L := mul_le_mul hα.1 hmL hm.le hα0
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have h1 : -(CAlpha * L - 1) ≤ 1 - α * m := by linarith
      linarith [le_max_right (1 - cAlpha * m) (CAlpha * L - 1)]
    · have h1 : 1 - α * m ≤ 1 - cAlpha * m := by linarith
      exact h1.trans (le_max_left _ _)
    · have h1 : -(CAlpha * L - 1) ≤ 1 - α * L := by linarith
      linarith [le_max_right (1 - cAlpha * m) (CAlpha * L - 1)]
    · have h1 : 1 - α * L ≤ 1 - cAlpha * m := by linarith
      exact h1.trans (le_max_left _ _)
  refine ⟨?_, ?_⟩
  · by_cases hcase : CAlpha * L - 1 ≤ 1 - cAlpha * m
    · refine ⟨cAlpha, ⟨le_rfl, hcC⟩, ?_⟩
      have hmax : pgdContractRate m L cAlpha CAlpha = 1 - cAlpha * m :=
        max_eq_left hcase
      rw [hmax]
      exact le_antisymm ((hub cAlpha ⟨le_rfl, hcC⟩).trans_eq hmax)
        ((le_abs_self _).trans (le_max_left _ _))
    · refine ⟨CAlpha, ⟨hcC, le_rfl⟩, ?_⟩
      have hmax : pgdContractRate m L cAlpha CAlpha = CAlpha * L - 1 :=
        max_eq_right (le_of_not_ge hcase)
      rw [hmax]
      have hle : CAlpha * L - 1 ≤ |1 - CAlpha * L| := by
        rw [abs_sub_comm]
        exact le_abs_self (CAlpha * L - 1)
      exact le_antisymm ((hub CAlpha ⟨hcC, le_rfl⟩).trans_eq hmax)
        (hle.trans (le_max_right _ _))
  · rintro _ ⟨α, hα, rfl⟩
    exact hub α hα

/-- One-step Euclidean contraction of the unprojected gradient step
$\xi \mapsto \xi - \alpha g(\xi)$ for an $m$-strongly convex, $L$-smooth potential
with $0 < m \le L$ and any steplength $\alpha \ge 0$. -/
theorem norm_gradStep_sub_le_max_abs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m L α : ℝ} {f : E → ℝ} {g : E → E} (hm : 0 < m) (hmL : m ≤ L)
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hα : 0 ≤ α) (x y : E) :
    ‖(x - α • g x) - (y - α • g y)‖ ≤ max |1 - α * m| |1 - α * L| * ‖x - y‖ := by
  have hL : 0 < L := lt_of_lt_of_le hm hmL
  have hsum : 0 < m + L := add_pos hm hL
  by_cases hsplit : α ≤ 2 / (m + L)
  · have hmα : m * α ≤ 1 := by
      have h1 : α * (m + L) ≤ 2 := (le_div_iff₀ hsum).1 hsplit
      nlinarith
    have hstep := norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
      hm hL hf hsmooth hα hsplit hmα x y
    have hrate : 1 - m * α ≤ max |1 - α * m| |1 - α * L| := by
      have h1 : 1 - m * α ≤ |1 - α * m| := by
        rw [mul_comm m α]
        exact le_abs_self (1 - α * m)
      exact h1.trans (le_max_left _ _)
    exact hstep.trans (mul_le_mul_of_nonneg_right hrate (norm_nonneg _))
  · have hge : 2 / (m + L) ≤ α := le_of_not_ge hsplit
    have h2 : 2 ≤ α * (m + L) := (div_le_iff₀ hsum).1 hge
    have hnest := nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hm hL hf hsmooth x y
    have hnest_mul : m * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 ≤
        (m + L) * ⟪g x - g y, x - y⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hnest hsum.le
      have hlhs : (m + L) * (m * L / (m + L) * ‖x - y‖ ^ 2 +
          1 / (m + L) * ‖g x - g y‖ ^ 2) =
          m * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 := by
        have hne : m + L ≠ 0 := hsum.ne'
        field_simp
      rwa [hlhs] at hmul
    have hstep_eq : (x - α • g x) - (y - α • g y) = (x - y) - α • (g x - g y) := by
      rw [smul_sub]
      abel
    have hexp : ‖(x - α • g x) - (y - α • g y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * α * ⟪g x - g y, x - y⟫_ℝ + α ^ 2 * ‖g x - g y‖ ^ 2 := by
      rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα, real_inner_smul_right,
        real_inner_comm, mul_pow]
      ring
    have hlip_sq : ‖g x - g y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
      have hl := hsmooth.lipschitz x y
      nlinarith [norm_nonneg (g x - g y), mul_nonneg hL.le (norm_nonneg (x - y))]
    have hcoeff_nn : 0 ≤ α * (α * (m + L) - 2) := mul_nonneg hα (by linarith)
    have hsq_step : (m + L) * ‖(x - α • g x) - (y - α • g y)‖ ^ 2 ≤
        (m + L) * ((1 - α * L) ^ 2 * ‖x - y‖ ^ 2) := by
      have h1 : 2 * α * (m * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2) ≤
          2 * α * ((m + L) * ⟪g x - g y, x - y⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hnest_mul (by positivity)
      have h2_lip : α * (α * (m + L) - 2) * ‖g x - g y‖ ^ 2 ≤
          α * (α * (m + L) - 2) * (L ^ 2 * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hlip_sq hcoeff_nn
      nlinarith [hexp]
    have hsq : ‖(x - α • g x) - (y - α • g y)‖ ^ 2 ≤ (1 - α * L) ^ 2 * ‖x - y‖ ^ 2 :=
      le_of_mul_le_mul_left hsq_step hsum
    have hrate_nn : 0 ≤ max |1 - α * m| |1 - α * L| := le_trans (abs_nonneg _) (le_max_left _ _)
    have hsq2 : ‖(x - α • g x) - (y - α • g y)‖ ^ 2 ≤
        (max |1 - α * m| |1 - α * L| * ‖x - y‖) ^ 2 := by
      rw [mul_pow]
      have habs_sq : (1 - α * L) ^ 2 ≤ (max |1 - α * m| |1 - α * L|) ^ 2 := by
        rw [← sq_abs (1 - α * L)]
        have hle_max : |1 - α * L| ≤ max |1 - α * m| |1 - α * L| := le_max_right _ _
        exact sq_le_sq' (by linarith [abs_nonneg (1 - α * L)]) hle_max
      exact hsq.trans (mul_le_mul_of_nonneg_right habs_sq (sq_nonneg _))
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hrate_nn (norm_nonneg _))).1 hsq2

/-- One-step contraction of `pgdStep` in $\xi$ for any parameter $\theta \in \Theta$ and any
steplength $\alpha \in [c_\alpha, C_\alpha]$:
$\|f_{\mathrm{PGD}}(\xi_1, \theta, \alpha) - f_{\mathrm{PGD}}(\xi_2, \theta, \alpha)\|_2 \le
\gamma \|\xi_1 - \xi_2\|_2$. -/
theorem pgdStep_contraction {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {cAlpha CAlpha α : ℝ}
    (hcα : 0 ≤ cAlpha) (hα : α ∈ Set.Icc cAlpha CAlpha) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) :
    ‖pgdStep J C ξ₁ θ α - pgdStep J C ξ₂ θ α‖ ≤
      pgdContractRate m L cAlpha CAlpha * ‖ξ₁ - ξ₂‖ := by
  have hproj : ‖pgdStep J C ξ₁ θ α - pgdStep J C ξ₂ θ α‖ ≤
      ‖(ξ₁ - α • gradXi J ξ₁ θ) - (ξ₂ - α • gradXi J ξ₂ θ)‖ := by
    have h := (Optimization.lipschitzWith_one_metricProj C).dist_le_mul
      (ξ₁ - α • gradXi J ξ₁ θ) (ξ₂ - α • gradXi J ξ₂ θ)
    simpa only [pgdStep_def, dist_eq_norm, NNReal.coe_one, one_mul] using h
  have hstep := norm_gradStep_sub_le_max_abs hJ.m_pos hJ.m_le_L
    (hJ.strongConvexOn hθ) (hJ.hasLipschitzGrad hθ) (hcα.trans hα.1) ξ₁ ξ₂
  have hrate : max |1 - α * m| |1 - α * L| ≤ pgdContractRate m L cAlpha CAlpha :=
    (isGreatest_pgdContractRate hJ.m_pos hJ.m_le_L hcα (hα.1.trans hα.2)).2
      ⟨α, hα, rfl⟩
  exact hproj.trans (hstep.trans (mul_le_mul_of_nonneg_right hrate (norm_nonneg _)))

/-- Uniform exponential PGD convergence bound for arbitrary initial point $\xi_0$:
$\|\phi_k(\xi_0, \theta, \alpha_{0:k-1}) - \xi^\star(\theta)\|_2 \le
\gamma^k \|\xi_0 - \xi^\star(\theta)\|_2$. -/
theorem pgdIterate_norm_sub_xiStar_le
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C)
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    (k : ℕ) {α : Fin k → ℝ} (hα : ∀ j : Fin k, α j ∈ Set.Icc cAlpha CAlpha) :
    ‖pgdIterate J C ξ₀ θ k α - xiStar J C θ‖ ≤
      (pgdContractRate m L cAlpha CAlpha) ^ k * ‖ξ₀ - xiStar J C θ‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pgdIterate_succ]
    have hα_last := hα (Fin.last k)
    have hα_pos : 0 < α (Fin.last k) := lt_of_lt_of_le hcα hα_last.1
    have hfix : pgdStep J C (xiStar J C θ) θ (α (Fin.last k)) = xiStar J C θ :=
      pgdStep_xiStar_eq hJ hC hθ hα_pos
    have hstep : ‖pgdStep J C (pgdIterate J C ξ₀ θ k (fun j ↦ α j.castSucc)) θ (α (Fin.last k)) -
        xiStar J C θ‖ ≤
        pgdContractRate m L cAlpha CAlpha *
          ‖pgdIterate J C ξ₀ θ k (fun j ↦ α j.castSucc) - xiStar J C θ‖ := by
      calc ‖pgdStep J C (pgdIterate J C ξ₀ θ k (fun j ↦ α j.castSucc)) θ (α (Fin.last k)) -
              xiStar J C θ‖
          = ‖pgdStep J C (pgdIterate J C ξ₀ θ k (fun j ↦ α j.castSucc)) θ (α (Fin.last k)) -
              pgdStep J C (xiStar J C θ) θ (α (Fin.last k))‖ := by rw [hfix]
        _ ≤ pgdContractRate m L cAlpha CAlpha *
              ‖pgdIterate J C ξ₀ θ k (fun j ↦ α j.castSucc) - xiStar J C θ‖ :=
            pgdStep_contraction hJ hθ hcα.le hα_last _ _
    have hr_nn : 0 ≤ pgdContractRate m L cAlpha CAlpha :=
      pgdContractRate_nonneg hJ.m_pos hJ.m_le_L hcα.le hcC
    have hih := ih (fun j ↦ hα j.castSucc)
    calc ‖pgdStep J C (pgdIterate J C ξ₀ θ k (fun j ↦ α j.castSucc)) θ (α (Fin.last k)) -
            xiStar J C θ‖
        ≤ pgdContractRate m L cAlpha CAlpha *
            ‖pgdIterate J C ξ₀ θ k (fun j ↦ α j.castSucc) - xiStar J C θ‖ := hstep
      _ ≤ pgdContractRate m L cAlpha CAlpha *
            ((pgdContractRate m L cAlpha CAlpha) ^ k * ‖ξ₀ - xiStar J C θ‖) :=
          mul_le_mul_of_nonneg_left hih hr_nn
      _ = (pgdContractRate m L cAlpha CAlpha) ^ (k + 1) * ‖ξ₀ - xiStar J C θ‖ := by ring

/-- Uniform convergence of PGD dynamics for any $\xi_0 \in \mathbb{R}^n$ and
$0 < c_\alpha \le C_\alpha < 2 / L$: $\gamma < 1$ and
$\|\phi_k(\xi_0, \theta, \alpha_{0:k-1}) - \xi^\star(\theta)\|_2 \le
\gamma^k \|\xi_0 - \xi^\star(\theta)\|_2$ for all $\theta \in \Theta$ and $k \in \mathbb{N}$. -/
theorem convergence_of_pgd
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C)
    (ξ₀ : EuclideanSpace ℝ (Fin n))
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha) (hCα : CAlpha < 2 / L) :
    pgdContractRate m L cAlpha CAlpha < 1 ∧
      ∀ (k : ℕ) (α : Fin k → ℝ), (∀ j : Fin k, α j ∈ Set.Icc cAlpha CAlpha) →
        ∀ θ ∈ Θ, ‖pgdIterate J C ξ₀ θ k α - xiStar J C θ‖ ≤
          (pgdContractRate m L cAlpha CAlpha) ^ k * ‖ξ₀ - xiStar J C θ‖ :=
  ⟨pgdContractRate_lt_one hJ.m_pos hJ.m_le_L hcα hCα,
    fun k _ hα _θ hθ ↦ pgdIterate_norm_sub_xiStar_le hJ hC hcα hcC ξ₀ hθ k hα⟩

/-- PGD iterates remain in $\mathcal{S}_C$ for every $k \ge 1$ (and for $k = 0$ when
$\xi_0 \in \mathcal{S}_C$). -/
theorem pgdIterate_mem {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : ConstraintAssumptions C)
    {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ C) (θ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (α : Fin k → ℝ) : pgdIterate J C ξ₀ θ k α ∈ C := by
  cases k with
  | zero => exact hξ₀
  | succ k =>
    rw [pgdIterate_succ, pgdStep_def]
    exact Optimization.metricProj_mem hC.nonempty hC.isClosed hC.convex _

end UniformPGDConvergence

section OverApproximationAndBounds

variable {n d : ℕ}

/-- Attainment of `maxDistToMinimizerSet J C Θ ξ₀` over nonempty compact $\Theta$. -/
theorem isGreatest_maxDistToMinimizerSet
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) :
    IsGreatest ((fun θ ↦ ‖xiStar J C θ - ξ₀‖) '' Θ) (maxDistToMinimizerSet J C Θ ξ₀) := by
  have hcont : ContinuousOn (fun θ ↦ ‖xiStar J C θ - ξ₀‖) Θ :=
    ((continuousOn_xiStar hJ hC).sub continuousOn_const).norm
  have himg_comp : IsCompact ((fun θ ↦ ‖xiStar J C θ - ξ₀‖) '' Θ) :=
    hΘ.isCompact.image_of_continuousOn hcont
  have himg_ne : ((fun θ ↦ ‖xiStar J C θ - ξ₀‖) '' Θ).Nonempty := hΘ.nonempty.image _
  rw [maxDistToMinimizerSet_def]
  exact himg_comp.isGreatest_sSup himg_ne

/-- Pointwise bound `‖xiStar J C θ - ξ₀‖ ≤ maxDistToMinimizerSet J C Θ ξ₀` for all `θ ∈ Θ`. -/
theorem norm_xiStar_sub_le_maxDistToMinimizerSet
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    ‖xiStar J C θ - ξ₀‖ ≤ maxDistToMinimizerSet J C Θ ξ₀ :=
  (isGreatest_maxDistToMinimizerSet hJ hC hΘ ξ₀).2 ⟨θ, hθ, rfl⟩

/-- Nonnegativity of `maxDistToMinimizerSet J C Θ ξ₀`. -/
theorem maxDistToMinimizerSet_nonneg
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ maxDistToMinimizerSet J C Θ ξ₀ := by
  obtain ⟨θ, hθ⟩ := hΘ.nonempty
  exact (norm_nonneg _).trans (norm_xiStar_sub_le_maxDistToMinimizerSet hJ hC hΘ ξ₀ hθ)

/-- Nonnegativity of `convergenceRadius`. -/
theorem convergenceRadius_nonneg
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    {cAlpha CAlpha : ℝ} (hcα : 0 ≤ cAlpha) (hcC : cAlpha ≤ CAlpha)
    (k : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ convergenceRadius J C Θ m L cAlpha CAlpha k ξ₀ :=
  mul_nonneg (pow_nonneg (pgdContractRate_nonneg hJ.m_pos hJ.m_le_L hcα hcC) k)
    (maxDistToMinimizerSet_nonneg hJ hC hΘ ξ₀)

/-- Pointwise bound between `pgdIterate` and `xiStar` in terms of `convergenceRadius`. -/
theorem pgdIterate_norm_sub_xiStar_le_convergenceRadius
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) {α : Fin k → ℝ}
    (hα : ∀ j : Fin k, α j ∈ Set.Icc cAlpha CAlpha)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    ‖pgdIterate J C ξ₀ θ k α - xiStar J C θ‖ ≤
      convergenceRadius J C Θ m L cAlpha CAlpha k ξ₀ := by
  have hconv := pgdIterate_norm_sub_xiStar_le hJ hC hcα hcC ξ₀ hθ k hα
  have hmax := norm_xiStar_sub_le_maxDistToMinimizerSet hJ hC hΘ ξ₀ hθ
  rw [norm_sub_rev ξ₀ (xiStar J C θ)] at hconv
  have hr_pow : 0 ≤ (pgdContractRate m L cAlpha CAlpha) ^ k :=
    pow_nonneg (pgdContractRate_nonneg hJ.m_pos hJ.m_le_L hcα.le hcC) k
  rw [convergenceRadius_def]
  exact hconv.trans (mul_le_mul_of_nonneg_left hmax hr_pow)

/-- Hausdorff distance over-approximation theorem: for any $\xi_0 \in \mathbb{R}^n$,
$k \ge 0$, and $\alpha_{0:k-1} \in [c_\alpha, C_\alpha]^k$,
$\mathrm{dist}_H(\mathcal{S}_\xi^\star, \mathcal{S}_{\xi,k}(\xi_0, \alpha_{0:k-1})) \le
\beta_k(\xi_0)$. -/
theorem hausdorffDist_minimizerSet_forwardReachableSet_le
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (ξ₀ : EuclideanSpace ℝ (Fin n))
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha)
    (k : ℕ) {α : Fin k → ℝ} (hα : ∀ j : Fin k, α j ∈ Set.Icc cAlpha CAlpha) :
    Metric.hausdorffDist (minimizerSet J C Θ) (forwardReachableSet J C Θ ξ₀ k α) ≤
      convergenceRadius J C Θ m L cAlpha CAlpha k ξ₀ := by
  refine Metric.hausdorffDist_le_of_mem_dist
    (convergenceRadius_nonneg hJ hC hΘ hcα.le hcC k ξ₀) ?_ ?_
  · intro ξ hξ
    rw [minimizerSet_eq_image hJ hC] at hξ
    rcases hξ with ⟨θ, hθ, rfl⟩
    refine ⟨pgdIterate J C ξ₀ θ k α, ⟨θ, hθ, rfl⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact pgdIterate_norm_sub_xiStar_le_convergenceRadius hJ hC hΘ hcα hcC ξ₀ k hα hθ
  · rintro y ⟨θ, hθ, rfl⟩
    refine ⟨xiStar J C θ, ?_, ?_⟩
    · rw [minimizerSet_eq_image hJ hC]
      exact ⟨θ, hθ, rfl⟩
    · rw [dist_eq_norm]
      exact pgdIterate_norm_sub_xiStar_le_convergenceRadius hJ hC hΘ hcα hcC ξ₀ k hα hθ

/-- Outer-approximation inclusion: every point of $\mathcal{S}_\xi^\star$ lies within Euclidean
distance $\beta_k(\xi_0)$ of $\mathcal{S}_{\xi,k}(\xi_0, \alpha_{0:k-1})$. -/
theorem minimizerSet_subset_closedThickening_forwardReachableSet
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (ξ₀ : EuclideanSpace ℝ (Fin n))
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha)
    (k : ℕ) {α : Fin k → ℝ} (hα : ∀ j : Fin k, α j ∈ Set.Icc cAlpha CAlpha) :
    minimizerSet J C Θ ⊆
      {ξ | ∃ y ∈ forwardReachableSet J C Θ ξ₀ k α,
        ‖ξ - y‖ ≤ convergenceRadius J C Θ m L cAlpha CAlpha k ξ₀} := by
  intro ξ hξ
  rw [minimizerSet_eq_image hJ hC] at hξ
  rcases hξ with ⟨θ, hθ, rfl⟩
  refine ⟨pgdIterate J C ξ₀ θ k α, ⟨θ, hθ, rfl⟩, ?_⟩
  rw [norm_sub_rev]
  exact pgdIterate_norm_sub_xiStar_le_convergenceRadius hJ hC hΘ hcα hcC ξ₀ k hα hθ

/-- Reverse inclusion: every point of $\mathcal{S}_{\xi,k}(\xi_0, \alpha_{0:k-1})$ lies within
Euclidean distance $\beta_k(\xi_0)$ of $\mathcal{S}_\xi^\star$. -/
theorem forwardReachableSet_subset_closedThickening_minimizerSet
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (ξ₀ : EuclideanSpace ℝ (Fin n))
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha)
    (k : ℕ) {α : Fin k → ℝ} (hα : ∀ j : Fin k, α j ∈ Set.Icc cAlpha CAlpha) :
    forwardReachableSet J C Θ ξ₀ k α ⊆
      {y | ∃ ξ ∈ minimizerSet J C Θ,
        ‖y - ξ‖ ≤ convergenceRadius J C Θ m L cAlpha CAlpha k ξ₀} := by
  rintro y ⟨θ, hθ, rfl⟩
  refine ⟨xiStar J C θ, ?_, ?_⟩
  · rw [minimizerSet_eq_image hJ hC]
    exact ⟨θ, hθ, rfl⟩
  · exact pgdIterate_norm_sub_xiStar_le_convergenceRadius hJ hC hΘ hcα hcC ξ₀ k hα hθ

/-- `1`-Lipschitz continuity of $\xi_0 \mapsto \max_{\theta \in \Theta}
\|\xi^\star(\theta) - \xi_0\|_2$. -/
theorem lipschitzWith_maxDistToMinimizerSet
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ) :
    LipschitzWith 1 (maxDistToMinimizerSet J C Θ) := by
  refine LipschitzWith.of_dist_le_mul fun ξ₀ ξ₁ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have hle : ∀ u v : EuclideanSpace ℝ (Fin n),
      maxDistToMinimizerSet J C Θ u - maxDistToMinimizerSet J C Θ v ≤ ‖u - v‖ := by
    intro u v
    obtain ⟨θ, hθ, hmax⟩ := (isGreatest_maxDistToMinimizerSet hJ hC hΘ u).1
    have hle_v := norm_xiStar_sub_le_maxDistToMinimizerSet hJ hC hΘ v hθ
    have htri : ‖xiStar J C θ - u‖ ≤ ‖xiStar J C θ - v‖ + ‖u - v‖ := by
      have hrew : xiStar J C θ - u = (xiStar J C θ - v) - (u - v) := by abel
      rw [hrew]
      exact norm_sub_le _ _
    linarith
  exact ⟨by have := hle ξ₁ ξ₀; rw [norm_sub_rev] at this; linarith, hle ξ₀ ξ₁⟩

/-- Continuity of $\xi_0 \mapsto \beta_k(\xi_0)$. -/
theorem continuous_convergenceRadius
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (cAlpha CAlpha : ℝ) (k : ℕ) :
    Continuous (convergenceRadius J C Θ m L cAlpha CAlpha k) :=
  continuous_const.mul (lipschitzWith_maxDistToMinimizerSet hJ hC hΘ).continuous

/-- Uniform bound on $\beta_k(\xi_0)$ across all $\xi_0 \in \mathcal{S}_\xi^0$ and all
$k \in \mathbb{N}$ when $0 < c_\alpha \le C_\alpha < 2 / L$. -/
theorem uniform_bound_convergenceRadius
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (hS₀ : InitialAssumptions C S₀)
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha) (hCα : CAlpha < 2 / L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin n)), ξ₀ ∈ S₀ →
      convergenceRadius J C Θ m L cAlpha CAlpha k ξ₀ ≤ B := by
  obtain ⟨Rstar, hRstar⟩ := (isBounded_minimizerSet hJ hΘ).subset_closedBall 0
  obtain ⟨R₀, hR₀⟩ := hS₀.isBounded.subset_closedBall 0
  let B : ℝ := max Rstar 0 + max R₀ 0
  have hB : 0 ≤ B := by positivity
  refine ⟨B, hB, fun k ξ₀ hξ₀ ↦ ?_⟩
  have hr_nn : 0 ≤ pgdContractRate m L cAlpha CAlpha :=
    pgdContractRate_nonneg hJ.m_pos hJ.m_le_L hcα.le hcC
  have hr_lt : pgdContractRate m L cAlpha CAlpha < 1 :=
    pgdContractRate_lt_one hJ.m_pos hJ.m_le_L hcα hCα
  have hpow_le : (pgdContractRate m L cAlpha CAlpha) ^ k ≤ 1 :=
    pow_le_one₀ hr_nn hr_lt.le
  obtain ⟨θ, hθ, hmax⟩ := (isGreatest_maxDistToMinimizerSet hJ hC hΘ ξ₀).1
  have hstar_bd : ‖xiStar J C θ‖ ≤ max Rstar 0 := by
    have hmem : xiStar J C θ ∈ minimizerSet J C Θ := by
      rw [minimizerSet_eq_image hJ hC]
      exact ⟨θ, hθ, rfl⟩
    have hle : ‖xiStar J C θ‖ ≤ Rstar := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRstar hmem
    exact hle.trans (le_max_left _ _)
  have h0_bd : ‖ξ₀‖ ≤ max R₀ 0 := by
    have hle : ‖ξ₀‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hξ₀
    exact hle.trans (le_max_left _ _)
  have hmax_le : maxDistToMinimizerSet J C Θ ξ₀ ≤ B := by
    rw [← hmax]
    exact (norm_sub_le _ _).trans (add_le_add hstar_bd h0_bd)
  rw [convergenceRadius_def]
  calc (pgdContractRate m L cAlpha CAlpha) ^ k * maxDistToMinimizerSet J C Θ ξ₀
      ≤ 1 * B := mul_le_mul hpow_le hmax_le (maxDistToMinimizerSet_nonneg hJ hC hΘ ξ₀) zero_le_one
    _ = B := one_mul B

/-- Uniform boundedness of all PGD forward reachable sets across $k \ge 0$, $\xi_0 \in
\mathcal{S}_\xi^0$, and $\alpha_{0:k-1} \in [c_\alpha, C_\alpha]^k$ (hence of their convex hull).
-/
theorem uniform_bound_forwardReachableSet
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (hS₀ : InitialAssumptions C S₀)
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha) (hCα : CAlpha < 2 / L) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (k : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin n)), ξ₀ ∈ S₀ →
      ∀ (α : Fin k → ℝ), (∀ j : Fin k, α j ∈ Set.Icc cAlpha CAlpha) →
        ∀ y ∈ forwardReachableSet J C Θ ξ₀ k α, ‖y‖ ≤ R := by
  obtain ⟨Rstar, hRstar⟩ := (isBounded_minimizerSet hJ hΘ).subset_closedBall 0
  obtain ⟨B, hB, hB_bound⟩ := uniform_bound_convergenceRadius hJ hC hΘ hS₀ hcα hcC hCα
  refine ⟨max Rstar 0 + B, by positivity, fun k ξ₀ hξ₀ α hα y hy ↦ ?_⟩
  rcases forwardReachableSet_subset_closedThickening_minimizerSet
      hJ hC hΘ ξ₀ hcα hcC k hα hy with ⟨ξ, hξ, hdist⟩
  have hξ_bd : ‖ξ‖ ≤ max Rstar 0 := by
    have hle : ‖ξ‖ ≤ Rstar := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRstar hξ
    exact hle.trans (le_max_left _ _)
  have hβ_bd : ‖y - ξ‖ ≤ B := hdist.trans (hB_bound k ξ₀ hξ₀)
  have htri : ‖y‖ ≤ ‖y - ξ‖ + ‖ξ‖ := by
    simpa [sub_add_cancel] using norm_add_le (y - ξ) ξ
  linarith

end OverApproximationAndBounds

section NonVacuityWitness

/-- Objective for the 2-dimensional orthant-constrained quadratic witness:
$J(\xi, \theta) = \|\xi\|_2^2 + \theta_0 \xi_0$. -/
def orthantWitnessJ (ξ : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖ξ‖ ^ 2 + θ 0 * ξ 0

/-- Nonnegative orthant constraint set $\mathcal{S}_C = \{\xi \in \mathbb{R}^2 :
\xi_0 \ge 0,\; \xi_1 \ge 0\}$ for `orthantQuadratic_witness`. -/
def orthantWitnessC : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | 0 ≤ ξ 0 ∧ 0 ≤ ξ 1}

/-- Parameter interval $\Theta = \{\theta \in \mathbb{R}^1 : \theta_0 \in [-1, 1]\}$ for
`orthantQuadratic_witness`. -/
def orthantWitnessTheta : Set (EuclideanSpace ℝ (Fin 1)) :=
  {θ | θ 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Initial set $\mathcal{S}_\xi^0 = \{\xi \in \mathcal{S}_C : \|\xi\|_2 \le 1\}$ for
`orthantQuadratic_witness`. -/
def orthantWitnessS₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | ξ ∈ orthantWitnessC ∧ ‖ξ‖ ≤ 1}

private lemma witness_hasGradientAt (ξ : EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z ↦ orthantWitnessJ z θ)
      ((2 : ℝ) • ξ + (θ 0) • EuclideanSpace.single 0 1) ξ := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • ξ)) ξ := by
    convert (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt using 1; ext v; simp [smul_eq_mul]
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ θ 0 * z 0)
      (innerSL ℝ ((θ 0) • EuclideanSpace.single 0 (1 : ℝ))) ξ := by
    have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) ξ := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
    convert hcoord.const_mul (θ 0) using 1; ext v; simp [PiLp.inner_apply]
  refine (h1.add h2).congr_fderiv ?_; ext1 v; simp

private lemma witness_contDiff : ContDiff ℝ 2 (Function.uncurry orthantWitnessJ) :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp contDiff_fst))

private lemma witness_lipschitz_hessian :
    ∃ L₂ : ℝ≥0, LipschitzWith L₂ (fderiv ℝ (fderiv ℝ (Function.uncurry orthantWitnessJ))) := by
  let E₂ := EuclideanSpace ℝ (Fin 2); let E₁ := EuclideanSpace ℝ (Fin 1)
  let fst := ContinuousLinearMap.fst ℝ E₂ E₁; let snd := ContinuousLinearMap.snd ℝ E₂ E₁
  let p20 : (E₂ × E₁) →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).comp fst
  let p10 : (E₂ × E₁) →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp snd
  let f1 : (E₂ × E₁) →L[ℝ] ((E₂ × E₁) →L[ℝ] ℝ) :=
    (2 : ℝ) • (((ContinuousLinearMap.compL ℝ (E₂ × E₁) E₂ ℝ).flip fst).comp
      ((InnerProductSpace.toDual ℝ E₂).toContinuousLinearMap.comp fst))
  let L_lin : (E₂ × E₁) →L[ℝ] ((E₂ × E₁) →L[ℝ] ℝ) :=
    f1 + ContinuousLinearMap.smulRight p10 p20 + ContinuousLinearMap.smulRight p20 p10
  have hfd : ∀ p : E₂ × E₁, HasFDerivAt (Function.uncurry orthantWitnessJ) (L_lin p) p := fun p ↦ by
    have hnorm : HasFDerivAt (fun q : E₂ × E₁ ↦ ‖q.1‖ ^ 2)
        ((2 : ℝ) • ((innerSL ℝ p.1).comp fst)) p := by
      have hn : HasFDerivAt ((fun x : E₂ ↦ ‖x‖ ^ 2) ∘ Prod.fst) ((2 • innerSL ℝ p.1).comp fst) p :=
        (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p fst.hasFDerivAt
      exact hn.congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp)
    have hprod : HasFDerivAt (fun q : E₂ × E₁ ↦ q.2 0 * q.1 0) (p.2 0 • p20 + p.1 0 • p10) p :=
      (p10.hasFDerivAt.mul p20.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [p10, p20, fst, snd, add_comm])
    refine (hnorm.add hprod).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
    simp [L_lin, f1, fst, snd, p20, p10]; ring
  have hf_eq : fderiv ℝ (Function.uncurry orthantWitnessJ) = fun p ↦ L_lin p :=
    funext fun p ↦ (hfd p).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (Function.uncurry orthantWitnessJ)) = fun _ ↦ L_lin := by
    ext1 p; rw [hf_eq]; exact L_lin.hasFDerivAt.fderiv
  rw [hf2]; exact ⟨0, LipschitzWith.const _⟩

/-- Genuine 2-dimensional constrained non-vacuity witness: `orthantWitnessJ ξ θ = ‖ξ‖² + θ₀ ξ₀`
over the nonnegative orthant `orthantWitnessC = {ξ | 0 ≤ ξ₀ ∧ 0 ≤ ξ₁}` and
`orthantWitnessTheta = [-1, 1]` satisfies `ObjAssumptions` ($m = L = 2$), `ConstraintAssumptions`,
`ParamAssumptions`, `InitialAssumptions`, has closed-form minimizer `(!₂[max 0 (-θ₀/2), 0])`
exhibiting boundary clamping, and contracts with `pgdContractRate 2 2 (1/4) (1/2) = 1/2`. -/
theorem orthantQuadratic_witness :
    ObjAssumptions orthantWitnessJ orthantWitnessTheta 2 2 ∧
    ConstraintAssumptions orthantWitnessC ∧
    ParamAssumptions orthantWitnessTheta ∧
    InitialAssumptions orthantWitnessC orthantWitnessS₀ ∧
    pgdContractRate 2 2 (1 / 4) (1 / 2) = 1 / 2 ∧
    xiStar orthantWitnessJ orthantWitnessC (WithLp.toLp 2 ![1]) = 0 ∧
    xiStar orthantWitnessJ orthantWitnessC (WithLp.toLp 2 ![-1]) =
      WithLp.toLp 2 ![1 / 2, 0] := by
  have hObj : ObjAssumptions orthantWitnessJ orthantWitnessTheta 2 2 := by
    refine ObjAssumptions.of_strongConvexOn_hasLipschitzGrad
      (by norm_num) (le_rfl) witness_contDiff witness_lipschitz_hessian ?_ ?_
    · intro θ _
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [orthantWitnessJ, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      have hid : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb, mul_pow, mul_pow, real_inner_smul_left, inner_smul_right,
          norm_sub_sq_real]
        obtain rfl : a = 1 - b := eq_sub_of_add_eq hab; ring
      rw [hid]; nlinarith
    · intro θ _
      have heq : ∀ z, gradXi orthantWitnessJ z θ =
          (2 : ℝ) • z + (θ 0) • EuclideanSpace.single 0 1 := fun z ↦ by
        rw [gradXi_def]; exact (witness_hasGradientAt z θ).gradient
      refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · have hg := witness_hasGradientAt x θ
        change HasFDerivAt (fun z ↦ orthantWitnessJ z θ) (innerSL ℝ (gradXi orthantWitnessJ x θ)) x
        rw [heq x]; simpa [← toDual_eq_innerSL] using hg.hasFDerivAt
      · change ‖gradXi orthantWitnessJ x θ - gradXi orthantWitnessJ y θ‖ ≤ 2 * ‖x - y‖
        rw [heq x, heq y, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
  have hC : ConstraintAssumptions orthantWitnessC :=
    ⟨⟨0, by simp [orthantWitnessC]⟩,
      fun _ hx _ hy _ _ ha hb _ ↦
        ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
         add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩,
      (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
        (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)⟩
  have hΘ : ParamAssumptions orthantWitnessTheta := by
    have hclosed : IsClosed orthantWitnessTheta :=
      isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous
    have hbdd : Bornology.IsBounded orthantWitnessTheta := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, fun θ hθ ↦ ?_⟩
      have hsq : ‖θ‖ ^ 2 = (θ 0) ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
      have h1 : (θ 0) ^ 2 ≤ 1 ^ 2 := by simpa using (sq_le_one_iff_abs_le_one (θ 0)).2 (abs_le.2 hθ)
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)
    exact ⟨⟨0, by simp [orthantWitnessTheta]⟩,
      fun _ hx _ hy _ _ ha hb hab ↦ convex_Icc (-1 : ℝ) 1 hx hy ha hb hab,
      Metric.isCompact_of_isClosed_isBounded hclosed hbdd⟩
  have hS₀ : InitialAssumptions orthantWitnessC orthantWitnessS₀ :=
    ⟨⟨0, by simp [orthantWitnessS₀, orthantWitnessC]⟩, fun _ h ↦ h.1,
      isBounded_iff_forall_norm_le.mpr ⟨1, fun _ h ↦ h.2⟩⟩
  have hrate : pgdContractRate 2 2 (1 / 4 : ℝ) (1 / 2) = 1 / 2 := by norm_num [pgdContractRate]
  have hmin1 : xiStar orthantWitnessJ orthantWitnessC (WithLp.toLp 2 ![1]) = 0 := by
    refine (xiStar_eq_iff hObj hC (by simp [orthantWitnessTheta]) 0).2
      ⟨by simp [orthantWitnessC], fun z hz ↦ ?_⟩
    have h0 : 0 ≤ z 0 := hz.1; have hnorm : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    change orthantWitnessJ 0 (WithLp.toLp 2 ![1]) ≤ orthantWitnessJ z (WithLp.toLp 2 ![1])
    simp only [orthantWitnessJ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      PiLp.zero_apply, mul_zero, add_zero, Matrix.cons_val_fin_one]
    nlinarith
  have hmin2 : xiStar orthantWitnessJ orthantWitnessC (WithLp.toLp 2 ![-1]) =
      WithLp.toLp 2 ![1 / 2, 0] := by
    refine (xiStar_eq_iff hObj hC (by simp [orthantWitnessTheta]) (WithLp.toLp 2 ![1 / 2, 0])).2
      ⟨by norm_num [orthantWitnessC], fun z _ ↦ ?_⟩
    change orthantWitnessJ (WithLp.toLp 2 ![1 / 2, 0]) (WithLp.toLp 2 ![-1]) ≤
      orthantWitnessJ z (WithLp.toLp 2 ![-1])
    have hz1 : 0 ≤ (z 1) ^ 2 := sq_nonneg _
    have hsqz : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsq0 : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 4 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    simp only [orthantWitnessJ, hsqz, hsq0, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (z 0 - 1 / 2)]
  exact ⟨hObj, hC, hΘ, hS₀, hrate, hmin1, hmin2⟩

/-- Direct non-vacuity instantiation of Proposition 1 (`isBounded_minimizerSet`) and Theorem 1
(`hausdorffDist_minimizerSet_forwardReachableSet_le`) on the 2-dimensional orthant-constrained
witness. -/
theorem orthantQuadratic_reachability_witness (k : ℕ) :
    Bornology.IsBounded (minimizerSet orthantWitnessJ orthantWitnessC orthantWitnessTheta) ∧
    Metric.hausdorffDist
      (minimizerSet orthantWitnessJ orthantWitnessC orthantWitnessTheta)
      (forwardReachableSet orthantWitnessJ orthantWitnessC orthantWitnessTheta 0 k
        (fun _ ↦ (1 / 2 : ℝ))) ≤
      convergenceRadius orthantWitnessJ orthantWitnessC orthantWitnessTheta 2 2 (1 / 4) (1 / 2)
        k 0 := by
  obtain ⟨hObj, hC, hΘ, _, _, _, _⟩ := orthantQuadratic_witness
  exact ⟨isBounded_minimizerSet hObj hΘ,
    hausdorffDist_minimizerSet_forwardReachableSet_le hObj hC hΘ 0
      (by norm_num) (by norm_num) k (fun _ ↦ ⟨by norm_num, le_rfl⟩)⟩

end NonVacuityWitness

end Papers.arxiv_2604_27355

end
