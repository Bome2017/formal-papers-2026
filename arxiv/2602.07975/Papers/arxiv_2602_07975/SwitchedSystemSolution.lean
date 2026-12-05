module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Papers.arxiv_2602_07975.Defs
public import Papers.arxiv_2602_07975.SwitchingNetwork

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Closed-Loop Multi-Agent ODEs, Problem Formulation, and Switched Error Trajectories

This module formalizes the continuous-time leader-follower multi-agent ODE dynamics, Problem 1
(`IsSolvableConsensusProblem`), the compact Kronecker switched error ODE, global existence and
uniqueness of piecewise-exponential trajectories, and Remark 1's leaderless consensus nullspace
attractivity equivalence under standard Lean axioms:

1. **Euclidean $\ell^2$ norm bounds on stacked multi-agent state vectors**: `norm_toLp_mulVec_le`,
   `norm_toLp_prod_sq`, `norm_toLp_slice_le`, `norm_toLp_prod_le_sum`, `abs_apply_le_norm_toLp`.
2. **Leader and follower closed-loop trajectories**: `IsLeaderTrajectory`, `fullAgentState`,
   `distributedControlLaw`, `consensusErrorSlice`, `consensusError`,
   `IsFollowerClosedLoopSolution`, and `IsSolvableConsensusProblem`.
3. **Compact Kronecker switched error ODE**: `switchedModeMatrix`, `IsSwitchedErrorSolution`,
   `closedLoop_iff_switchedError`, global existence and uniqueness via `switchedErrorTrajectory`,
   right-differentiability on $[0, \infty)$, and
   `isSolvableConsensusProblem_iff_uniform_switchedError`.
4. **Leaderless switched consensus and nullspace stability (Remark 1)**:
   `IsLeaderlessSwitchedSolution`, `consensusAvgProj`, and
   `leaderless_consensus_iff_nullspace_exp_attracting`.

## Main declarations (`Papers.arxiv_2602_07975`)

- `norm_toLp_mulVec_le`, `norm_toLp_prod_sq`, `norm_toLp_slice_le`, `norm_toLp_prod_le_sum`,
  `abs_apply_le_norm_toLp`.
- `IsLeaderTrajectory`, `isLeaderTrajectory_exp`, `IsLeaderTrajectory.eq_exp_smul_mulVec`,
  `IsLeaderTrajectory.hasDerivWithinAt_Ici`, `fullAgentState`, `distributedControlLaw`,
  `consensusErrorSlice`, `consensusError`, `IsFollowerClosedLoopSolution`,
  `IsSolvableConsensusProblem`.
- `switchedModeMatrix`, `IsSwitchedErrorSolution`, `closedLoop_iff_switchedError`,
  `switchedErrorTrajectory`, `switchedErrorTrajectory_eq_piece`,
  `switchedErrorTrajectory_isSwitchedErrorSolution`,
  `IsSwitchedErrorSolution.eq_switchedErrorTrajectory`,
  `IsSwitchedErrorSolution.hasDerivWithinAt_Ici`, `exists_unique_closedLoop_solution`,
  `isSolvableConsensusProblem_iff_uniform_switchedError`.
- `IsLeaderlessSwitchedSolution`, `consensusAvgProj`,
  `leaderless_consensus_iff_nullspace_exp_attracting`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`), Section II and Section IV-A.
-/

public section

open Filter Finset Function MeasureTheory Matrix Topology
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2602_07975

/-! ### 1. Euclidean Vector Norm Helpers on Finite Index Types -/

section EuclideanHelpers

/-- Euclidean $\ell^2$ norm bound for matrix-vector multiplication:
`‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖`. -/
theorem norm_toLp_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (v : κ → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
  change ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖
  simpa only [Matrix.toLpLin_apply] using M.l2_opNorm_mulVec (WithLp.toLp 2 v)

/-- Entrywise absolute value bound `|v p| ≤ ‖WithLp.toLp 2 v‖` on finite Euclidean spaces. -/
theorem abs_apply_le_norm_toLp {ι : Type*} [Fintype ι] (v : ι → ℝ) (p : ι) :
    |v p| ≤ ‖WithLp.toLp 2 v‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : |v p| ^ 2 = ‖(WithLp.toLp 2 v).ofLp p‖ ^ 2 := by simp [Real.norm_eq_abs]
  rw [hterm]
  exact Finset.single_le_sum (f := fun q ↦ ‖(WithLp.toLp 2 v).ofLp q‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ p)

/-- Squared Euclidean norm of a stacked vector on `Fin N × Fin n` equals the sum of squared
Euclidean norms of its `N` agent slices. -/
theorem norm_toLp_prod_sq {N n : ℕ} (z : Fin N × Fin n → ℝ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = ∑ i : Fin N, ‖WithLp.toLp 2 (fun c : Fin n ↦ z (i, c))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]

/-- Each agent slice has Euclidean norm at most the Euclidean norm of the stacked vector. -/
theorem norm_toLp_slice_le {N n : ℕ} (z : Fin N × Fin n → ℝ) (i : Fin N) :
    ‖WithLp.toLp 2 (fun c : Fin n ↦ z (i, c))‖ ≤ ‖WithLp.toLp 2 z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_prod_sq]
  exact Finset.single_le_sum (f := fun j : Fin N ↦ ‖WithLp.toLp 2 (fun c : Fin n ↦ z (j, c))‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ i)

/-- The Euclidean norm of a stacked vector is bounded by the sum of Euclidean norms of its
slices. -/
theorem norm_toLp_prod_le_sum {N n : ℕ} (z : Fin N × Fin n → ℝ) :
    ‖WithLp.toLp 2 z‖ ≤ ∑ i : Fin N, ‖WithLp.toLp 2 (fun c : Fin n ↦ z (i, c))‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp ?_
  rw [norm_toLp_prod_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

private lemma hasDerivAt_pi_iff_coord {ι : Type*} [Finite ι]
    {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : ι, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro hf i
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hf
  · intro hcoord
    let ei : ι → ι → ℝ := fun i ↦ Pi.single i 1
    have hf_eq : f = fun s ↦ ∑ i : ι, f s i • ei i := by
      ext s j; simp [ei, Pi.single_apply]
    have hf'_eq : f' = ∑ i : ι, f' i • ei i := by
      ext j; simp [ei, Pi.single_apply]
    rw [hf_eq, hf'_eq]
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.smul_const (hcoord i) (ei i)

end EuclideanHelpers

/-! ### 2. Leader-Follower Closed-Loop ODEs and Consensus Problem -/

section ProblemFormulation

/-- Continuous-time trajectory of the autonomous leader system $\dot{x}_0(t) = A x_0(t)$ on
$[0, \infty)$. -/
def IsLeaderTrajectory {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x₀ (Set.Ici 0) ∧ ∀ t : ℝ, 0 < t → HasDerivAt x₀ (A *ᵥ x₀ t) t

/-- Definitional unfolding of `IsLeaderTrajectory`. -/
theorem isLeaderTrajectory_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : ℝ → Fin n → ℝ) :
    IsLeaderTrajectory A x₀ =
      (ContinuousOn x₀ (Set.Ici 0) ∧ ∀ t : ℝ, 0 < t → HasDerivAt x₀ (A *ᵥ x₀ t) t) := by rfl

/-- Characterization of `IsLeaderTrajectory`. -/
@[simp, grind =] theorem isLeaderTrajectory_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : ℝ → Fin n → ℝ} :
    IsLeaderTrajectory A x₀ ↔
      ContinuousOn x₀ (Set.Ici 0) ∧ ∀ t : ℝ, 0 < t → HasDerivAt x₀ (A *ᵥ x₀ t) t := by rfl

/-- The matrix-exponential flow $t \mapsto \mathrm{e}^{t A} v_0$ is a global solution of the leader
system on $[0, \infty)$. -/
theorem isLeaderTrajectory_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v₀ : Fin n → ℝ) :
    IsLeaderTrajectory A (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ v₀) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v₀)) t := fun t ↦
    (Matrix.hasDerivAt_exp_smul_mulVec A v₀ t).congr_deriv (Matrix.mulVec_mulVec _ _ _).symm
  rw [isLeaderTrajectory_iff]
  exact ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn,
    fun t _ ↦ hderiv t⟩

/-- Every solution of the leader ODE on $[0, \infty)$ is uniquely given by
$x_0(t) = \mathrm{e}^{t A} x_0(0)$. -/
theorem IsLeaderTrajectory.eq_exp_smul_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : ℝ → Fin n → ℝ} (hx₀ : IsLeaderTrajectory A x₀) {t : ℝ} (ht : 0 ≤ t) :
    x₀ t = NormedSpace.exp (t • A) *ᵥ x₀ 0 := by
  rw [isLeaderTrajectory_iff] at hx₀
  have h := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero ht
    (hx₀.1.mono (Set.Icc_subset_Ici_self)) (fun s hs ↦ hx₀.2 s hs.1) t ⟨ht, le_rfl⟩
  simpa only [sub_zero] using h

/-- Every leader trajectory has right derivative $A x_0(t)$ at every $t \ge 0$
(including $t = 0$). -/
theorem IsLeaderTrajectory.hasDerivWithinAt_Ici {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : ℝ → Fin n → ℝ} (hx₀ : IsLeaderTrajectory A x₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x₀ (A *ᵥ x₀ t) (Set.Ici t) t := by
  have hflow : HasDerivWithinAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ x₀ 0)
      (A *ᵥ x₀ t) (Set.Ici t) t := by
    rw [hx₀.eq_exp_smul_mulVec ht]
    exact ((Matrix.hasDerivAt_exp_smul_mulVec A (x₀ 0) t).congr_deriv
      (Matrix.mulVec_mulVec _ _ _).symm).hasDerivWithinAt
  exact hflow.congr (fun s hs ↦ hx₀.eq_exp_smul_mulVec (ht.trans hs)) (hx₀.eq_exp_smul_mulVec ht)

/-- Combined $(N + 1)$-agent state indexing node $0$ by `x₀` and follower `i.succ` by `x i`. -/
def fullAgentState {N n : ℕ} (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ) :
    Fin (N + 1) → ℝ → Fin n → ℝ :=
  Fin.cases x₀ x

/-- Definitional unfolding of `fullAgentState`. -/
theorem fullAgentState_def {N n : ℕ} (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ) :
    fullAgentState x₀ x = Fin.cases x₀ x := by rfl

@[simp] theorem fullAgentState_zero {N n : ℕ} (x₀ : ℝ → Fin n → ℝ)
    (x : Fin N → ℝ → Fin n → ℝ) : fullAgentState x₀ x 0 = x₀ := by rfl

@[simp] theorem fullAgentState_succ {N n : ℕ} (x₀ : ℝ → Fin n → ℝ)
    (x : Fin N → ℝ → Fin n → ℝ) (i : Fin N) : fullAgentState x₀ x i.succ = x i := by rfl

/-- Distributed static state-feedback control law
$u_i(t) = K \sum_{j=0}^N a_{ij}(t)(x_j(t) - x_i(t))$. -/
noncomputable def distributedControlLaw {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : ℝ → Fin n → ℝ)
    (x : Fin N → ℝ → Fin n → ℝ) (i : Fin N) (t : ℝ) : Fin m → ℝ :=
  K *ᵥ ∑ v : Fin (N + 1),
    adjEntry (net.graph (S.mode t)) i.succ v • (fullAgentState x₀ x v t - x i t)

/-- Definitional unfolding of `distributedControlLaw`. -/
theorem distributedControlLaw_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : ℝ → Fin n → ℝ)
    (x : Fin N → ℝ → Fin n → ℝ) (i : Fin N) (t : ℝ) :
    distributedControlLaw net S K x₀ x i t =
      K *ᵥ ∑ v : Fin (N + 1),
        adjEntry (net.graph (S.mode t)) i.succ v • (fullAgentState x₀ x v t - x i t) := by rfl

/-- Consensus error $\bar{x}_i(t) = x_i(t) - x_0(t)$ of the $i$-th follower. -/
def consensusErrorSlice {N n : ℕ} (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ)
    (i : Fin N) (t : ℝ) : Fin n → ℝ :=
  x i t - x₀ t

/-- Definitional unfolding of `consensusErrorSlice`. -/
theorem consensusErrorSlice_def {N n : ℕ} (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ)
    (i : Fin N) (t : ℝ) : consensusErrorSlice x₀ x i t = x i t - x₀ t := by rfl

@[simp] theorem consensusErrorSlice_apply {N n : ℕ} (x₀ : ℝ → Fin n → ℝ)
    (x : Fin N → ℝ → Fin n → ℝ) (i : Fin N) (t : ℝ) (c : Fin n) :
    consensusErrorSlice x₀ x i t c = x i t c - x₀ t c := by rfl

/-- Stacked consensus error $\bar{x}(t) = \mathrm{col}(\bar{x}_1(t), \dots, \bar{x}_N(t))
\in \mathbb{R}^{N n}$ indexed on `Fin N × Fin n`. -/
def consensusError {N n : ℕ} (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ)
    (t : ℝ) : Fin N × Fin n → ℝ :=
  fun p ↦ x p.1 t p.2 - x₀ t p.2

/-- Definitional unfolding of `consensusError`. -/
theorem consensusError_def {N n : ℕ} (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ) (t : ℝ) :
    consensusError x₀ x t = fun p ↦ x p.1 t p.2 - x₀ t p.2 := by rfl

@[simp] theorem consensusError_apply {N n : ℕ} (x₀ : ℝ → Fin n → ℝ)
    (x : Fin N → ℝ → Fin n → ℝ) (t : ℝ) (p : Fin N × Fin n) :
    consensusError x₀ x t p = x p.1 t p.2 - x₀ t p.2 := by rfl

/-- Continuous piecewise-differentiable global solution of the closed-loop follower system
$\dot{x}_i(t) = A x_i(t) + B u_i(t)$ under `distributedControlLaw` over $[0, \infty)$. -/
def IsFollowerClosedLoopSolution {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ) : Prop :=
  (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
    ∀ (i : Fin N) (j : ℕ), ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
      HasDerivAt (x i) (A *ᵥ x i t + B *ᵥ distributedControlLaw net S K x₀ x i t) t

/-- Definitional unfolding of `IsFollowerClosedLoopSolution`. -/
theorem isFollowerClosedLoopSolution_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ) :
    IsFollowerClosedLoopSolution net S A B K x₀ x =
      ((∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
        ∀ (i : Fin N) (j : ℕ), ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
          HasDerivAt (x i) (A *ᵥ x i t + B *ᵥ distributedControlLaw net S K x₀ x i t) t) := by rfl

@[simp, grind =] theorem isFollowerClosedLoopSolution_iff {N n₀ n m : ℕ}
    {net : SwitchingNetwork N n₀} {S : SwitchingSignal n₀} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {x₀ : ℝ → Fin n → ℝ} {x : Fin N → ℝ → Fin n → ℝ} :
    IsFollowerClosedLoopSolution net S A B K x₀ x ↔
      (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
        ∀ (i : Fin N) (j : ℕ), ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
          HasDerivAt (x i) (A *ᵥ x i t + B *ᵥ distributedControlLaw net S K x₀ x i t) t := by rfl

/-- Solvability of the leader-following exponential consensus problem (Problem 1): there exists a
feedback gain matrix $K \in \mathbb{R}^{m \times n}$ such that for all initial conditions
$x_0(0), x_1(0), \dots, x_N(0) \in \mathbb{R}^n$, a global closed-loop solution exists on
$[0, \infty)$ and every closed-loop solution satisfies $\lim_{t \to \infty}(x_i(t) - x_0(t)) = 0$
exponentially in Euclidean norm. -/
def IsSolvableConsensusProblem {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ K : Matrix (Fin m) (Fin n) ℝ,
    ∀ (x₀_init : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ),
      (∃ (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ),
        x₀ 0 = x₀_init ∧ (∀ i : Fin N, x i 0 = x_init i) ∧
        IsLeaderTrajectory A x₀ ∧ IsFollowerClosedLoopSolution net S A B K x₀ x) ∧
      ∀ (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ),
        x₀ 0 = x₀_init → (∀ i : Fin N, x i 0 = x_init i) →
        IsLeaderTrajectory A x₀ → IsFollowerClosedLoopSolution net S A B K x₀ x →
        ∃ C ≥ (0 : ℝ), ∃ ϱ > (0 : ℝ), ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
          ‖WithLp.toLp 2 (x i t - x₀ t)‖ ≤ C * Real.exp (-ϱ * t)

/-- Definitional unfolding of `IsSolvableConsensusProblem`. -/
theorem isSolvableConsensusProblem_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    IsSolvableConsensusProblem net S A B =
      (∃ K : Matrix (Fin m) (Fin n) ℝ,
        ∀ (x₀_init : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ),
          (∃ (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ),
            x₀ 0 = x₀_init ∧ (∀ i : Fin N, x i 0 = x_init i) ∧
            IsLeaderTrajectory A x₀ ∧ IsFollowerClosedLoopSolution net S A B K x₀ x) ∧
          ∀ (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ),
            x₀ 0 = x₀_init → (∀ i : Fin N, x i 0 = x_init i) →
            IsLeaderTrajectory A x₀ → IsFollowerClosedLoopSolution net S A B K x₀ x →
            ∃ C ≥ (0 : ℝ), ∃ ϱ > (0 : ℝ), ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
              ‖WithLp.toLp 2 (x i t - x₀ t)‖ ≤ C * Real.exp (-ϱ * t)) := by rfl

end ProblemFormulation

/-! ### 3. Compact Kronecker Switched Error System and Global Trajectories -/

section SwitchedErrorSystem

/-- Switched system matrix $I_N \otimes A - \mathcal{H}_{\sigma(t_j)} \otimes G_{\mathrm{cpl}}$ on
interval $[t_j, t_{j+1})$ for a general $n \times n$ coupling matrix $G_{\mathrm{cpl}}$. -/
noncomputable def switchedModeMatrix {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A -
    leaderFollowerMatrix (net.graph (S.mode (S.instants j))) ⊗ₖ Gcpl

/-- Definitional unfolding of `switchedModeMatrix`. -/
theorem switchedModeMatrix_def {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    switchedModeMatrix net S A Gcpl j =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A -
        leaderFollowerMatrix (net.graph (S.mode (S.instants j))) ⊗ₖ Gcpl := by rfl

/-- Continuous piecewise-differentiable global solution of the linear switched system
$\dot{z}(t) = (I_N \otimes A - \mathcal{H}_{\sigma(t)} \otimes G_{\mathrm{cpl}}) z(t)$ on
$[0, \infty)$. -/
def IsSwitchedErrorSolution {N n₀ n : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (z : ℝ → Fin N × Fin n → ℝ) : Prop :=
  ContinuousOn z (Set.Ici 0) ∧
    ∀ j : ℕ, ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
      HasDerivAt z (switchedModeMatrix net S A Gcpl j *ᵥ z t) t

/-- Definitional unfolding of `IsSwitchedErrorSolution`. -/
theorem isSwitchedErrorSolution_def {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A Gcpl : Matrix (Fin n) (Fin n) ℝ)
    (z : ℝ → Fin N × Fin n → ℝ) :
    IsSwitchedErrorSolution net S A Gcpl z =
      (ContinuousOn z (Set.Ici 0) ∧
        ∀ j : ℕ, ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
          HasDerivAt z (switchedModeMatrix net S A Gcpl j *ᵥ z t) t) := by rfl

@[simp, grind =] theorem isSwitchedErrorSolution_iff {N n₀ n : ℕ} {net : SwitchingNetwork N n₀}
    {S : SwitchingSignal n₀} {A Gcpl : Matrix (Fin n) (Fin n) ℝ}
    {z : ℝ → Fin N × Fin n → ℝ} :
    IsSwitchedErrorSolution net S A Gcpl z ↔
      ContinuousOn z (Set.Ici 0) ∧
        ∀ j : ℕ, ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
          HasDerivAt z (switchedModeMatrix net S A Gcpl j *ᵥ z t) t := by rfl

/-- Agent-slice action of a Kronecker product `(H ⊗ₖ M) *ᵥ z`. -/
theorem kronecker_mulVec_slice {N n : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin N × Fin n → ℝ) (i : Fin N) :
    (fun c : Fin n ↦ ((H ⊗ₖ M) *ᵥ z) (i, c)) =
      ∑ j : Fin N, H i j • (M *ᵥ fun c : Fin n ↦ z (j, c)) := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, ← Finset.univ_product_univ,
    Finset.sum_product, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma distributedControlLaw_eq_neg_leaderFollower {N n₀ n m : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ)
    (i : Fin N) (t : ℝ) :
    B *ᵥ distributedControlLaw net S K x₀ x i t =
      -(∑ j : Fin N, leaderFollowerMatrix (net.graph (S.mode t)) i j •
        ((B * K) *ᵥ fun c : Fin n ↦ consensusError x₀ x t (j, c))) := by
  let G := net.graph (S.mode t)
  let e : Fin N → Fin n → ℝ := fun j c ↦ x j t c - x₀ t c
  have hsum : (∑ v : Fin (N + 1), adjEntry G i.succ v • (fullAgentState x₀ x v t - x i t)) =
      -∑ j : Fin N, leaderFollowerMatrix G i j • e j := by
    ext c
    simp only [Fin.sum_univ_succ, fullAgentState_zero, fullAgentState_succ, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, e]
    have hH : ∑ j : Fin N, leaderFollowerMatrix G i j * (x j t c - x₀ t c) =
        (leaderFollowerMatrix G *ᵥ fun j ↦ x j t c - x₀ t c) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hH, leaderFollowerMatrix_mulVec_apply]
    have hlap : (∑ j : Fin N, adjEntry G i.succ j.succ *
          ((x i t c - x₀ t c) - (x j t c - x₀ t c))) =
        -∑ j : Fin N, adjEntry G i.succ j.succ * (x j t c - x i t c) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlap]; ring
  rw [distributedControlLaw_def, hsum, Matrix.mulVec_neg, Matrix.mulVec_neg, neg_inj,
    Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]; rfl

/-- Slice-wise action of `switchedModeMatrix net S A (B * K) j` on `consensusError x₀ x t` when
`t ∈ [t_j, t_{j+1})`. -/
theorem switchedModeMatrix_consensusError_slice {N n₀ n m : ℕ}
    (net : SwitchingNetwork N n₀) {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (S.instants j) (S.instants (j + 1))) (i : Fin N) :
    (fun c : Fin n ↦
      (switchedModeMatrix net S A (B * K) j *ᵥ consensusError x₀ x t) (i, c)) =
      (A *ᵥ x i t + B *ᵥ distributedControlLaw net S K x₀ x i t) - A *ᵥ x₀ t := by
  have hmode : S.mode t = S.mode (S.instants j) := hS.mode_const j ht
  have h1 : (fun c : Fin n ↦ (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A) *ᵥ
      consensusError x₀ x t) (i, c)) = A *ᵥ x i t - A *ᵥ x₀ t := by
    rw [kronecker_mulVec_slice, Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, one_smul, consensusError_apply]
      rw [← Matrix.mulVec_sub]; rfl
    · intro l _ hli; simp [Matrix.one_apply_ne (Ne.symm hli)]
    · exact fun h ↦ absurd (mem_univ i) h
  have h2 : (fun c : Fin n ↦
      ((leaderFollowerMatrix (net.graph (S.mode (S.instants j))) ⊗ₖ (B * K)) *ᵥ
        consensusError x₀ x t) (i, c)) = -(B *ᵥ distributedControlLaw net S K x₀ x i t) := by
    rw [kronecker_mulVec_slice, ← hmode, distributedControlLaw_eq_neg_leaderFollower, neg_neg]
  ext c
  have hsub := congrFun h1 c
  have hcoupl := congrFun h2 c
  simp only [switchedModeMatrix_def, Matrix.sub_mulVec, Pi.sub_apply] at hsub hcoupl ⊢
  rw [hsub, hcoupl]
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

/-- Equivalence between the closed-loop follower ODE system `\eqref{eq-system}` and the compact
switched error ODE `\eqref{eq-der-L0-otimes-x}` given a leader trajectory `x₀`. -/
theorem closedLoop_iff_switchedError {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) {x₀ : ℝ → Fin n → ℝ} (hx₀ : IsLeaderTrajectory A x₀)
    (x : Fin N → ℝ → Fin n → ℝ) :
    IsFollowerClosedLoopSolution net S A B K x₀ x ↔
      IsSwitchedErrorSolution net S A (B * K) (consensusError x₀ x) := by
  rw [isFollowerClosedLoopSolution_iff, isSwitchedErrorSolution_iff]
  rw [isLeaderTrajectory_iff] at hx₀
  constructor
  · rintro ⟨hx_cont, hx_deriv⟩
    refine ⟨continuousOn_pi.mpr fun ⟨i, c⟩ ↦
      ((continuous_apply c).comp_continuousOn (hx_cont i)).sub
        ((continuous_apply c).comp_continuousOn hx₀.1), fun j t ht ↦ ?_⟩
    have ht_pos : 0 < t := (hS.instants_nonneg j).trans_lt ht.1
    rw [hasDerivAt_pi_iff_coord]
    rintro ⟨i, c⟩
    have hxi : HasDerivAt (fun s ↦ x i s c)
        ((A *ᵥ x i t + B *ᵥ distributedControlLaw net S K x₀ x i t) c) t :=
      (hasDerivAt_pi_iff_coord.mp (hx_deriv i j t ht)) c
    have hx0c : HasDerivAt (fun s ↦ x₀ s c) ((A *ᵥ x₀ t) c) t :=
      (hasDerivAt_pi_iff_coord.mp (hx₀.2 t ht_pos)) c
    have hdiff : HasDerivAt (fun s ↦ consensusError x₀ x s (i, c))
        ((A *ᵥ x i t + B *ᵥ distributedControlLaw net S K x₀ x i t) c - (A *ᵥ x₀ t) c) t :=
      hxi.sub hx0c
    have hval := congrFun
      (switchedModeMatrix_consensusError_slice net hS A B K x₀ x j ⟨ht.1.le, ht.2⟩ i) c
    simp only [Pi.sub_apply] at hval
    exact hdiff.congr_deriv hval.symm
  · rintro ⟨hz_cont, hz_deriv⟩
    have hx_eq : ∀ i : Fin N, x i = fun t c ↦ x₀ t c + consensusError x₀ x t (i, c) := by
      intro i; ext t c; simp [consensusError_apply]
    refine ⟨fun i ↦ ?_, fun i j t ht ↦ ?_⟩
    · rw [hx_eq i]
      exact continuousOn_pi.mpr fun c ↦ ((continuous_apply c).comp_continuousOn hx₀.1).add
        ((continuous_apply (i, c)).comp_continuousOn hz_cont)
    · have ht_pos : 0 < t := (hS.instants_nonneg j).trans_lt ht.1
      rw [hasDerivAt_pi_iff_coord]
      intro c
      have hc0 : HasDerivAt (fun s ↦ x₀ s c) ((A *ᵥ x₀ t) c) t :=
        (hasDerivAt_pi_iff_coord.mp (hx₀.2 t ht_pos)) c
      have hzc : HasDerivAt (fun s ↦ consensusError x₀ x s (i, c))
          ((switchedModeMatrix net S A (B * K) j *ᵥ consensusError x₀ x t) (i, c)) t :=
        (hasDerivAt_pi_iff_coord.mp (hz_deriv j t ht)) (i, c)
      have hsum : HasDerivAt (fun s ↦ x₀ s c + consensusError x₀ x s (i, c))
          ((A *ᵥ x₀ t) c +
            (switchedModeMatrix net S A (B * K) j *ᵥ consensusError x₀ x t) (i, c)) t :=
        hc0.add hzc
      have hfun : (fun s ↦ x₀ s c + consensusError x₀ x s (i, c)) = fun s ↦ x i s c := by
        ext s; simp [consensusError_apply]
      have hslice := congrFun
        (switchedModeMatrix_consensusError_slice net hS A B K x₀ x j ⟨ht.1.le, ht.2⟩ i) c
      have hval : (A *ᵥ x₀ t) c +
          (switchedModeMatrix net S A (B * K) j *ᵥ consensusError x₀ x t) (i, c) =
          (A *ᵥ x i t + B *ᵥ distributedControlLaw net S K x₀ x i t) c := by
        rw [hslice]; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [← hfun]
      exact hsum.congr_deriv hval

/-- Global piecewise-exponential trajectory of the switched error system starting from `z₀` at
$t = 0$. -/
noncomputable def switchedErrorTrajectory {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) (A Gcpl : Matrix (Fin n) (Fin n) ℝ)
    (z₀ : Fin N × Fin n → ℝ) (t : ℝ) : Fin N × Fin n → ℝ :=
  if ht : 0 ≤ t then
    let j := Classical.choose (hS.exists_interval ht)
    NormedSpace.exp ((t - S.instants j) • switchedModeMatrix net S A Gcpl j) *ᵥ
      (leftProd (fun r ↦ NormedSpace.exp
        ((S.instants (r + 1) - S.instants r) • switchedModeMatrix net S A Gcpl r)) 0 j *ᵥ z₀)
  else z₀

/-- Definitional unfolding of `switchedErrorTrajectory`. -/
theorem switchedErrorTrajectory_def {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) (A Gcpl : Matrix (Fin n) (Fin n) ℝ)
    (z₀ : Fin N × Fin n → ℝ) (t : ℝ) :
    switchedErrorTrajectory net hS A Gcpl z₀ t =
      if ht : 0 ≤ t then
        let j := Classical.choose (hS.exists_interval ht)
        NormedSpace.exp ((t - S.instants j) • switchedModeMatrix net S A Gcpl j) *ᵥ
          (leftProd (fun r ↦ NormedSpace.exp
            ((S.instants (r + 1) - S.instants r) • switchedModeMatrix net S A Gcpl r)) 0 j *ᵥ z₀)
      else z₀ := by rfl

/-- Evaluation of `switchedErrorTrajectory` on any closed switching interval `[t_j, t_{j+1}]`. -/
theorem switchedErrorTrajectory_eq_piece {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) (A Gcpl : Matrix (Fin n) (Fin n) ℝ)
    (z₀ : Fin N × Fin n → ℝ) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (S.instants j) (S.instants (j + 1))) :
    switchedErrorTrajectory net hS A Gcpl z₀ t =
      NormedSpace.exp ((t - S.instants j) • switchedModeMatrix net S A Gcpl j) *ᵥ
        (leftProd (fun r ↦ NormedSpace.exp
          ((S.instants (r + 1) - S.instants r) • switchedModeMatrix net S A Gcpl r)) 0 j *ᵥ
            z₀) := by
  have ht0 : 0 ≤ t := (hS.instants_nonneg j).trans ht.1
  rw [switchedErrorTrajectory_def, dite_eq_left_of_eq_true (eq_true ht0)]
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hj_eq : Classical.choose (hS.exists_interval ht0) = j :=
      hS.interval_unique (Classical.choose_spec (hS.exists_interval ht0)) ⟨ht.1, hlt⟩
    dsimp only; rw [hj_eq]
  · have hj1 : S.instants (j + 1) ∈ Set.Ico (S.instants (j + 1)) (S.instants (j + 2)) :=
      ⟨le_rfl, hS.instants_strictMono (Nat.lt_succ_self (j + 1))⟩
    have hj_eq : Classical.choose (hS.exists_interval ht0) = j + 1 :=
      hS.interval_unique (Classical.choose_spec (hS.exists_interval ht0)) hj1
    dsimp only
    rw [hj_eq, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
      leftProd_succ_right _ (Nat.zero_le j), Matrix.mulVec_mulVec]

/-- Initial-condition evaluation `switchedErrorTrajectory net hS A Gcpl z₀ 0 = z₀`. -/
@[simp] theorem switchedErrorTrajectory_zero {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) (A Gcpl : Matrix (Fin n) (Fin n) ℝ)
    (z₀ : Fin N × Fin n → ℝ) :
    switchedErrorTrajectory net hS A Gcpl z₀ 0 = z₀ := by
  have h := switchedErrorTrajectory_eq_piece net hS A Gcpl z₀ 0
    ⟨hS.instants_zero.le, (hS.instants_zero ▸ hS.instants_strictMono Nat.one_pos).le⟩
  rw [h, hS.instants_zero, sub_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
    leftProd_of_le _ le_rfl, Matrix.one_mulVec]

private lemma hasDerivAt_exp_shift_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (v : ι → ℝ) (t₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - t₀) • F) *ᵥ v)
      (F *ᵥ (NormedSpace.exp ((t - t₀) • F) *ᵥ v)) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • F) *ᵥ v)
      ((F * NormedSpace.exp ((t - t₀) • F)) *ᵥ v) (t - t₀) :=
    Matrix.hasDerivAt_exp_smul_mulVec F v (t - t₀)
  have hcomp := hexp.scomp t hsub
  simpa only [Function.comp_def, one_smul, Matrix.mulVec_mulVec] using hcomp

/-- `switchedErrorTrajectory` is a valid global solution of `IsSwitchedErrorSolution` on
$[0, \infty)$. -/
theorem switchedErrorTrajectory_isSwitchedErrorSolution {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (z₀ : Fin N × Fin n → ℝ) :
    IsSwitchedErrorSolution net S A Gcpl (switchedErrorTrajectory net hS A Gcpl z₀) := by
  rw [isSwitchedErrorSolution_iff]
  let piece : ℕ → ℝ → Fin N × Fin n → ℝ := fun j t ↦
    NormedSpace.exp ((t - S.instants j) • switchedModeMatrix net S A Gcpl j) *ᵥ
      (leftProd (fun r ↦ NormedSpace.exp
        ((S.instants (r + 1) - S.instants r) • switchedModeMatrix net S A Gcpl r)) 0 j *ᵥ z₀)
  have hpiece_deriv : ∀ j : ℕ, ∀ t : ℝ,
      HasDerivAt (piece j) (switchedModeMatrix net S A Gcpl j *ᵥ piece j t) t :=
    fun j t ↦ hasDerivAt_exp_shift_mulVec (switchedModeMatrix net S A Gcpl j) _ (S.instants j) t
  have hpiece_cont : ∀ j : ℕ, Continuous (piece j) := fun j ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hpiece_deriv j t).continuousAt
  refine ⟨?_, fun j t ht ↦ ?_⟩
  · intro t ht
    obtain ⟨j, hj⟩ := hS.exists_interval ht
    rcases lt_or_eq_of_le hj.1 with hgt | heq
    · refine ContinuousAt.continuousWithinAt ?_
      exact (hpiece_cont j).continuousAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt hj.2) fun s hs ↦
          switchedErrorTrajectory_eq_piece net hS A Gcpl z₀ j ⟨hs.1.le, hs.2.le⟩)
    · subst heq
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rw [hS.instants_zero]
        have h01 : (0 : ℝ) < S.instants 1 :=
          hS.instants_zero ▸ hS.instants_strictMono Nat.one_pos
        refine (hpiece_cont 0).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ico_mem_nhdsGE h01) fun s hs ↦
            switchedErrorTrajectory_eq_piece net hS A Gcpl z₀ 0
              ⟨hS.instants_zero.le.trans hs.1, hs.2.le⟩) ?_
        exact switchedErrorTrajectory_eq_piece net hS A Gcpl z₀ 0
          ⟨hS.instants_zero.le, h01.le⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
        refine ContinuousAt.continuousWithinAt (continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩)
        · refine (hpiece_cont m).continuousWithinAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem
              (Ioc_mem_nhdsLE (hS.instants_strictMono (Nat.lt_succ_self m)))
              fun s hs ↦ switchedErrorTrajectory_eq_piece net hS A Gcpl z₀ m
                ⟨hs.1.le, hs.2⟩) ?_
          exact switchedErrorTrajectory_eq_piece net hS A Gcpl z₀ m
            ⟨(hS.instants_strictMono (Nat.lt_succ_self m)).le, le_rfl⟩
        · refine (hpiece_cont (m + 1)).continuousWithinAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem
              (Ico_mem_nhdsGE (hS.instants_strictMono (Nat.lt_succ_self (m + 1))))
              fun s hs ↦ switchedErrorTrajectory_eq_piece net hS A Gcpl z₀ (m + 1)
                ⟨hs.1, hs.2.le⟩) ?_
          exact switchedErrorTrajectory_eq_piece net hS A Gcpl z₀ (m + 1)
            ⟨le_rfl, (hS.instants_strictMono (Nat.lt_succ_self (m + 1))).le⟩
  · have hev : switchedErrorTrajectory net hS A Gcpl z₀ =ᶠ[𝓝 t] piece j :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        switchedErrorTrajectory_eq_piece net hS A Gcpl z₀ j ⟨hs.1.le, hs.2.le⟩
    have hpt := switchedErrorTrajectory_eq_piece net hS A Gcpl z₀ j ⟨ht.1.le, ht.2.le⟩
    exact ((hpiece_deriv j t).congr_of_eventuallyEq hev).congr_deriv (by rw [hpt])

/-- Uniqueness of solutions of `IsSwitchedErrorSolution` on $[0, \infty)$. -/
theorem IsSwitchedErrorSolution.eq_switchedErrorTrajectory {N n₀ n : ℕ}
    {net : SwitchingNetwork N n₀} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    {A Gcpl : Matrix (Fin n) (Fin n) ℝ} {z : ℝ → Fin N × Fin n → ℝ}
    (hz : IsSwitchedErrorSolution net S A Gcpl z) {t : ℝ} (ht : 0 ≤ t) :
    z t = switchedErrorTrajectory net hS A Gcpl (z 0) t := by
  rw [isSwitchedErrorSolution_iff] at hz
  let stepExp : ℕ → Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := fun r ↦
    NormedSpace.exp ((S.instants (r + 1) - S.instants r) • switchedModeMatrix net S A Gcpl r)
  have hinst : ∀ j : ℕ, z (S.instants j) = leftProd stepExp 0 j *ᵥ z 0 := by
    intro j
    induction j with
    | zero => rw [hS.instants_zero, leftProd_of_le _ le_rfl, Matrix.one_mulVec]
    | succ j ih =>
      have hj_le : S.instants j ≤ S.instants (j + 1) :=
        (hS.instants_strictMono (Nat.lt_succ_self j)).le
      have hstep := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero hj_le
        (hz.1.mono fun s hs ↦ (hS.instants_nonneg j).trans hs.1)
        (fun s hs ↦ hz.2 j s hs) (S.instants (j + 1)) ⟨hj_le, le_rfl⟩
      rw [hstep, ih, leftProd_succ_right stepExp (Nat.zero_le j), ← Matrix.mulVec_mulVec]
  obtain ⟨j, hj⟩ := hS.exists_interval ht
  have hj_le : S.instants j ≤ S.instants (j + 1) :=
    (hS.instants_strictMono (Nat.lt_succ_self j)).le
  have hcur := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero hj_le
    (hz.1.mono fun s hs ↦ (hS.instants_nonneg j).trans hs.1)
    (fun s hs ↦ hz.2 j s hs) t ⟨hj.1, hj.2.le⟩
  rw [hcur, hinst j, switchedErrorTrajectory_eq_piece net hS A Gcpl (z 0) j ⟨hj.1, hj.2.le⟩]

/-- Every solution of `IsSwitchedErrorSolution` has right derivative
`switchedModeMatrix net S A Gcpl j *ᵥ z t` at every `t ∈ [t_j, t_{j+1})` (including `t = t_j`). -/
theorem IsSwitchedErrorSolution.hasDerivWithinAt_Ici {N n₀ n : ℕ}
    {net : SwitchingNetwork N n₀} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    {A Gcpl : Matrix (Fin n) (Fin n) ℝ} {z : ℝ → Fin N × Fin n → ℝ}
    (hz : IsSwitchedErrorSolution net S A Gcpl z) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico (S.instants j) (S.instants (j + 1))) :
    HasDerivWithinAt z (switchedModeMatrix net S A Gcpl j *ᵥ z t) (Set.Ici t) t := by
  let v := leftProd (fun r ↦ NormedSpace.exp
    ((S.instants (r + 1) - S.instants r) • switchedModeMatrix net S A Gcpl r)) 0 j *ᵥ z 0
  let piece : ℝ → Fin N × Fin n → ℝ := fun s ↦
    NormedSpace.exp ((s - S.instants j) • switchedModeMatrix net S A Gcpl j) *ᵥ v
  have hp_deriv : HasDerivAt piece (switchedModeMatrix net S A Gcpl j *ᵥ piece t) t :=
    hasDerivAt_exp_shift_mulVec (switchedModeMatrix net S A Gcpl j) v (S.instants j) t
  have hpt : z t = piece t :=
    (hz.eq_switchedErrorTrajectory hS ((hS.instants_nonneg j).trans ht.1)).trans
      (switchedErrorTrajectory_eq_piece net hS A Gcpl (z 0) j ⟨ht.1, ht.2.le⟩)
  have hev : z =ᶠ[𝓝[≥] t] piece :=
    Filter.eventually_of_mem (Ico_mem_nhdsGE ht.2) fun s hs ↦
      (hz.eq_switchedErrorTrajectory hS
        ((hS.instants_nonneg j).trans (ht.1.trans hs.1))).trans
        (switchedErrorTrajectory_eq_piece net hS A Gcpl (z 0) j ⟨ht.1.trans hs.1, hs.2.le⟩)
  exact (hp_deriv.hasDerivWithinAt.congr_of_eventuallyEq hev hpt).congr_deriv (by rw [hpt])

/-- Global existence of a closed-loop leader-follower solution on $[0, \infty)$ for every feedback
gain matrix $K$ and all initial conditions $(x_0(0), x(0))$. -/
theorem exists_unique_closedLoop_solution {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀_init : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ) :
    ∃ (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ),
      x₀ 0 = x₀_init ∧ (∀ i : Fin N, x i 0 = x_init i) ∧
      IsLeaderTrajectory A x₀ ∧ IsFollowerClosedLoopSolution net S A B K x₀ x := by
  let x₀ : ℝ → Fin n → ℝ := fun t ↦ NormedSpace.exp (t • A) *ᵥ x₀_init
  let z₀ : Fin N × Fin n → ℝ := fun p ↦ x_init p.1 p.2 - x₀_init p.2
  let z := switchedErrorTrajectory net hS A (B * K) z₀
  let x : Fin N → ℝ → Fin n → ℝ := fun i t c ↦ x₀ t c + z t (i, c)
  have hx₀ : IsLeaderTrajectory A x₀ := isLeaderTrajectory_exp A x₀_init
  have hx₀0 : x₀ 0 = x₀_init := by simp [x₀]
  have hcerr : consensusError x₀ x = z := by ext t ⟨i, c⟩; simp [consensusError_apply, x]
  refine ⟨x₀, x, hx₀0, fun i ↦ ?_, hx₀, ?_⟩
  · ext c; simp [x, z, hx₀0, z₀]
  · rw [closedLoop_iff_switchedError net hS A B K hx₀ x, hcerr]
    exact switchedErrorTrajectory_isSwitchedErrorSolution net hS A (B * K) z₀

/-- Problem 1 (`IsSolvableConsensusProblem`) is equivalent to uniform exponential stabilization of
the switched error system `\eqref{eq-der-L0-otimes-x}` via some feedback gain matrix $K$. -/
theorem isSolvableConsensusProblem_iff_uniform_switchedError {N n₀ n m : ℕ}
    (net : SwitchingNetwork N n₀) {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    IsSolvableConsensusProblem net S A B ↔
      ∃ K : Matrix (Fin m) (Fin n) ℝ, ∃ M > (0 : ℝ), ∃ ϱ > (0 : ℝ),
        ∀ (z : ℝ → Fin N × Fin n → ℝ), IsSwitchedErrorSolution net S A (B * K) z →
          ∀ t : ℝ, 0 ≤ t →
            ‖WithLp.toLp 2 (z t)‖ ≤ M * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ := by
  classical
  rw [isSolvableConsensusProblem_def]
  constructor
  · rintro ⟨K, hK⟩
    by_cases hNn : N * n = 0
    · refine ⟨K, 1, zero_lt_one, 1, zero_lt_one, fun z _ t _ ↦ ?_⟩
      have hempty : IsEmpty (Fin N × Fin n) := by
        rcases Nat.mul_eq_zero.mp hNn with rfl | rfl <;> infer_instance
      have hz0 : WithLp.toLp 2 (z t) = 0 := Subsingleton.elim _ _
      rw [hz0, norm_zero]; positivity
    · have hcard_pos : 0 < Fintype.card (Fin N × Fin n) := by
        simpa [Fintype.card_prod] using Nat.pos_of_ne_zero hNn
      have huniv_ne : (Finset.univ : Finset (Fin N × Fin n)).Nonempty :=
        Finset.card_pos.mp (by simpa using hcard_pos)
      let eInit : (Fin N × Fin n) → Fin N → Fin n → ℝ :=
        fun p i c ↦ (Pi.single p (1 : ℝ) : Fin N × Fin n → ℝ) (i, c)
      let trajP : (Fin N × Fin n) → ℝ → Fin N × Fin n → ℝ :=
        fun p ↦ switchedErrorTrajectory net hS A (B * K) (Pi.single p 1)
      have hdecayP : ∀ p : Fin N × Fin n, ∃ Cp ≥ (0 : ℝ), ∃ ϱp > (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
          ‖WithLp.toLp 2 (trajP p t)‖ ≤ Cp * Real.exp (-ϱp * t) := by
        intro p
        let x₀ : ℝ → Fin n → ℝ := fun _ ↦ 0
        let x : Fin N → ℝ → Fin n → ℝ := fun i t c ↦ trajP p t (i, c)
        have hx₀ : IsLeaderTrajectory A x₀ := by
          simpa [x₀] using isLeaderTrajectory_exp A (0 : Fin n → ℝ)
        have hcerr : consensusError x₀ x = trajP p := by
          ext t ⟨i, c⟩; simp [consensusError_apply, x, x₀]
        have hsol : IsFollowerClosedLoopSolution net S A B K x₀ x := by
          rw [closedLoop_iff_switchedError net hS A B K hx₀ x, hcerr]
          exact switchedErrorTrajectory_isSwitchedErrorSolution net hS A (B * K) _
        obtain ⟨Cp, hCp, ϱp, hϱp, hbd⟩ := (hK 0 (eInit p)).2 x₀ x rfl
          (fun i ↦ by ext c; simp [x, trajP, eInit]) hx₀ hsol
        refine ⟨(N : ℝ) * Cp, by positivity, ϱp, hϱp, fun t ht ↦ ?_⟩
        calc ‖WithLp.toLp 2 (trajP p t)‖
            ≤ ∑ i : Fin N, ‖WithLp.toLp 2 (fun c ↦ trajP p t (i, c))‖ :=
              norm_toLp_prod_le_sum _
          _ ≤ ∑ _i : Fin N, Cp * Real.exp (-ϱp * t) :=
              Finset.sum_le_sum fun i _ ↦ by simpa [x, x₀] using hbd i t ht
          _ = (N : ℝ) * Cp * Real.exp (-ϱp * t) := by simp [nsmul_eq_mul, mul_assoc]
      choose Cfn hCfn ϱfn hϱfn hbdP using hdecayP
      let ϱ : ℝ := Finset.univ.inf' huniv_ne ϱfn
      have hϱ_pos : 0 < ϱ := (Finset.lt_inf'_iff huniv_ne).mpr fun p _ ↦ hϱfn p
      let M : ℝ := 1 + ∑ p : Fin N × Fin n, Cfn p
      have hM_pos : 0 < M :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _ ↦ hCfn p)
      refine ⟨K, M, hM_pos, ϱ, hϱ_pos, fun z hz t ht ↦ ?_⟩
      have hz_decomp : z t = ∑ p : Fin N × Fin n, z 0 p • trajP p t := by
        rw [hz.eq_switchedErrorTrajectory hS ht,
          switchedErrorTrajectory_eq_piece net hS A (B * K) (z 0)
            (Classical.choose (hS.exists_interval ht))
            ⟨(Classical.choose_spec (hS.exists_interval ht)).1,
              (Classical.choose_spec (hS.exists_interval ht)).2.le⟩]
        have hz0_sum : z 0 = ∑ p : Fin N × Fin n, z 0 p • Pi.single p 1 := by
          ext q; simp [Pi.single_apply]
        conv_lhs => rw [hz0_sum]
        rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
        congr 1
        exact (switchedErrorTrajectory_eq_piece net hS A (B * K) (Pi.single p 1)
          (Classical.choose (hS.exists_interval ht))
          ⟨(Classical.choose_spec (hS.exists_interval ht)).1,
            (Classical.choose_spec (hS.exists_interval ht)).2.le⟩).symm
      have htoLp_sum : WithLp.toLp 2 (z t) =
          ∑ p : Fin N × Fin n, z 0 p • WithLp.toLp 2 (trajP p t) := by
        ext p; simp [hz_decomp]
      rw [htoLp_sum]
      calc ‖∑ p : Fin N × Fin n, z 0 p • WithLp.toLp 2 (trajP p t)‖
          ≤ ∑ p : Fin N × Fin n, ‖z 0 p • WithLp.toLp 2 (trajP p t)‖ := norm_sum_le _ _
        _ ≤ ∑ p : Fin N × Fin n, ‖WithLp.toLp 2 (z 0)‖ * (Cfn p * Real.exp (-ϱ * t)) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hcoord : |z 0 p| ≤ ‖WithLp.toLp 2 (z 0)‖ := abs_apply_le_norm_toLp (z 0) p
            have hϱ_le : ϱ ≤ ϱfn p := Finset.inf'_le ϱfn (mem_univ p)
            have hexp : Real.exp (-ϱfn p * t) ≤ Real.exp (-ϱ * t) :=
              Real.exp_le_exp.mpr (by nlinarith)
            exact mul_le_mul hcoord ((hbdP p t ht).trans
              (mul_le_mul_of_nonneg_left hexp (hCfn p))) (norm_nonneg _) (norm_nonneg _)
        _ ≤ M * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
            have hsum_le : ∑ p : Fin N × Fin n, Cfn p ≤ M := by
              dsimp only [M]; linarith
            calc ‖WithLp.toLp 2 (z 0)‖ * ((∑ p, Cfn p) * Real.exp (-ϱ * t))
                = (∑ p, Cfn p) * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ := by ring
              _ ≤ M * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le) (norm_nonneg _)
  · rintro ⟨K, M, hM, ϱ, hϱ, hdecay⟩
    refine ⟨K, fun x₀_init x_init ↦
      ⟨exists_unique_closedLoop_solution net hS A B K x₀_init x_init,
        fun x₀ x _ _ hx₀ hx ↦ ?_⟩⟩
    have hz : IsSwitchedErrorSolution net S A (B * K) (consensusError x₀ x) :=
      (closedLoop_iff_switchedError net hS A B K hx₀ x).mp hx
    refine ⟨M * ‖WithLp.toLp 2 (consensusError x₀ x 0)‖, by positivity, ϱ, hϱ,
      fun i t ht ↦ ?_⟩
    calc ‖WithLp.toLp 2 (x i t - x₀ t)‖
        = ‖WithLp.toLp 2 (fun c ↦ consensusError x₀ x t (i, c))‖ := rfl
      _ ≤ ‖WithLp.toLp 2 (consensusError x₀ x t)‖ := norm_toLp_slice_le _ i
      _ ≤ M * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (consensusError x₀ x 0)‖ := hdecay _ hz t ht
      _ = M * ‖WithLp.toLp 2 (consensusError x₀ x 0)‖ * Real.exp (-ϱ * t) := by ring

end SwitchedErrorSystem

/-! ### 4. Remark 1: Leaderless Switched Consensus and Nullspace Exponential Stability -/

section LeaderlessRemark1

/-- Continuous piecewise-differentiable trajectory of the leaderless switched system
$\dot{z}(t) = (I_N \otimes A - \mathcal{L}_{\sigma(t)} \otimes B K) z(t)$ on $[0, \infty)$. -/
def IsLeaderlessSwitchedSolution {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (z : ℝ → Fin N × Fin n → ℝ) : Prop :=
  ContinuousOn z (Set.Ici 0) ∧
    ∀ j : ℕ, ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
      HasDerivAt z ((((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A) -
        followerLaplacian (net.graph (S.mode (S.instants j))) ⊗ₖ (B * K)) *ᵥ z t) t

/-- Definitional unfolding of `IsLeaderlessSwitchedSolution`. -/
theorem isLeaderlessSwitchedSolution_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (z : ℝ → Fin N × Fin n → ℝ) :
    IsLeaderlessSwitchedSolution net S A B K z =
      (ContinuousOn z (Set.Ici 0) ∧
        ∀ j : ℕ, ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
          HasDerivAt z ((((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A) -
            followerLaplacian (net.graph (S.mode (S.instants j))) ⊗ₖ (B * K)) *ᵥ z t) t) := by
  rfl

/-- Orthogonal projection of a stacked vector $z \in \mathbb{R}^{N n}$ onto the consensus subspace
$\mathrm{span}\{\mathbf{1}_N\} \otimes \mathbb{R}^n$ via agentwise averaging. -/
noncomputable def consensusAvgProj {N n : ℕ} (z : Fin N × Fin n → ℝ) : Fin N × Fin n → ℝ :=
  fun p ↦ (∑ l : Fin N, z (l, p.2)) / (N : ℝ)

/-- Definitional unfolding of `consensusAvgProj`. -/
theorem consensusAvgProj_def {N n : ℕ} (z : Fin N × Fin n → ℝ) :
    consensusAvgProj z = fun p ↦ (∑ l : Fin N, z (l, p.2)) / (N : ℝ) := by rfl

/-- Remark 1: under undirected follower graphs and leaderless joint
connectivity (`N ≥ 1`), pairwise exponential consensus of all trajectories of the leaderless
switched system is equivalent to exponential convergence of every trajectory to the nullspace
$\ker\big(\sum_{r=j_k}^{j_{k+1}-1} (\mathcal{L}_{\sigma(t_r)} \otimes I_n)\big)$. -/
theorem leaderless_consensus_iff_nullspace_exp_attracting {N n₀ n m : ℕ} (hN : 0 < N)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedLeaderless net S subseq Tc)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    (∀ z : ℝ → Fin N × Fin n → ℝ, IsLeaderlessSwitchedSolution net S A B K z →
      ∃ C ≥ (0 : ℝ), ∃ ϱ > (0 : ℝ), ∀ (i j : Fin N) (t : ℝ), 0 ≤ t →
        ‖WithLp.toLp 2 (fun c ↦ z t (i, c) - z t (j, c))‖ ≤ C * Real.exp (-ϱ * t)) ↔
    (∀ z : ℝ → Fin N × Fin n → ℝ, IsLeaderlessSwitchedSolution net S A B K z →
      ∃ p : ℝ → Fin N × Fin n → ℝ,
        (∀ (k : ℕ) (t : ℝ),
          (∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
            followerLaplacian (net.graph (S.mode (S.instants r))) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ p t = 0) ∧
        ∃ C ≥ (0 : ℝ), ∃ ϱ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
          ‖WithLp.toLp 2 (z t - p t)‖ ≤ C * Real.exp (-ϱ * t)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · intro hpairs z hz
    obtain ⟨C, hC, ϱ, hϱ, hbd⟩ := hpairs z hz
    refine ⟨fun t ↦ consensusAvgProj (z t), fun k t ↦ ?_, (N : ℝ) * C, by positivity, ϱ, hϱ,
      fun t ht ↦ ?_⟩
    · exact (leaderless_sum_laplacian_kronecker_ker_eq net S hS hund hjconn k _).mpr
        ⟨fun c ↦ (∑ l : Fin N, z t (l, c)) / (N : ℝ), fun _ _ ↦ by simp [consensusAvgProj_def]⟩
    · calc ‖WithLp.toLp 2 (z t - consensusAvgProj (z t))‖
          ≤ ∑ i : Fin N,
              ‖WithLp.toLp 2 (fun c ↦ (z t - consensusAvgProj (z t)) (i, c))‖ :=
            norm_toLp_prod_le_sum _
        _ ≤ ∑ _i : Fin N, C * Real.exp (-ϱ * t) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hrewrite : WithLp.toLp 2 (fun c ↦ (z t - consensusAvgProj (z t)) (i, c)) =
                (N : ℝ)⁻¹ • ∑ l : Fin N, WithLp.toLp 2 (fun c ↦ z t (i, c) - z t (l, c)) := by
              ext c
              simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, Pi.sub_apply, consensusAvgProj_def]
              change z t (i, c) - (∑ l : Fin N, z t (l, c)) / (N : ℝ) =
                (N : ℝ)⁻¹ * ∑ l : Fin N, (z t (i, c) - z t (l, c))
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              field_simp [hN_pos.ne']
            rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
            calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, WithLp.toLp 2 (fun c ↦ z t (i, c) - z t (l, c))‖
                ≤ (N : ℝ)⁻¹ * ∑ l : Fin N,
                    ‖WithLp.toLp 2 (fun c ↦ z t (i, c) - z t (l, c))‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
              _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, C * Real.exp (-ϱ * t) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hbd i l t ht)
                    (inv_nonneg.mpr hN_pos.le)
              _ = C * Real.exp (-ϱ * t) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  field_simp [hN_pos.ne']
        _ = (N : ℝ) * C * Real.exp (-ϱ * t) := by simp [nsmul_eq_mul, mul_assoc]
  · intro hnull z hz
    obtain ⟨p, hp_ker, C, hC, ϱ, hϱ, hbd⟩ := hnull z hz
    refine ⟨2 * C, by positivity, ϱ, hϱ, fun i j t ht ↦ ?_⟩
    obtain ⟨v, hv⟩ :=
      (leaderless_sum_laplacian_kronecker_ker_eq net S hS hund hjconn 0 (p t)).mp (hp_ker 0 t)
    have hdiff : (fun c ↦ z t (i, c) - z t (j, c)) =
        (fun c ↦ (z t - p t) (i, c)) - fun c ↦ (z t - p t) (j, c) := by
      ext c; simp [Pi.sub_apply, hv i c, hv j c]
    rw [hdiff, show WithLp.toLp 2 ((fun c ↦ (z t - p t) (i, c)) -
        fun c ↦ (z t - p t) (j, c)) =
      WithLp.toLp 2 (fun c ↦ (z t - p t) (i, c)) -
        WithLp.toLp 2 (fun c ↦ (z t - p t) (j, c)) from rfl]
    calc ‖WithLp.toLp 2 (fun c ↦ (z t - p t) (i, c)) -
            WithLp.toLp 2 (fun c ↦ (z t - p t) (j, c))‖
        ≤ ‖WithLp.toLp 2 (fun c ↦ (z t - p t) (i, c))‖ +
            ‖WithLp.toLp 2 (fun c ↦ (z t - p t) (j, c))‖ := norm_sub_le _ _
      _ ≤ ‖WithLp.toLp 2 (z t - p t)‖ + ‖WithLp.toLp 2 (z t - p t)‖ :=
          add_le_add (norm_toLp_slice_le _ i) (norm_toLp_slice_le _ j)
      _ ≤ C * Real.exp (-ϱ * t) + C * Real.exp (-ϱ * t) := add_le_add (hbd t ht) (hbd t ht)
      _ = 2 * C * Real.exp (-ϱ * t) := by ring

end LeaderlessRemark1

end Papers.arxiv_2602_07975
