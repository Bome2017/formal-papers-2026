module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089v2 (2026-10-30), https://arxiv.org/abs/2605.19089v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Optimal Path Parameterization (OPP): Formulation, Reachable Sets, Value Functions, and DC Maps

Formalizes Section 2 (`sec:formulation_preliminaries`) and Assumption 2 (`assum:Lipschitz`,
Section 3.2) of `arXiv:2605.19089v2` (`2026-10-30`) under standard Lean axioms:

1. **Chain-of-integrators dynamics**: `chainIntegratorMatrix`, `chainIntegratorVec`, and
   `chainIntegratorCLM` from (2) (`eq:Ab`), with determinant `1`, nonvanishing input vector, and
   explicit second- and third-order update formulas.
2. **Joint trajectory space & OPP problem**: `JointTrajSpace`, `OppProgram`,
   `IsFeasibleTrajectory` (matching (1) with stage state constraints indexed over
   `k = 0, 1, ..., N - 1`), `IsTailFeasibleFrom`, `totalCost`, `tailCost`, and `optimalValue`.
3. **Assumptions & problem classes**: `HasSmoothCompactAssumptions` (Assumption 1),
   `HasLipschitzControlBounds` (Assumption 2, local Lipschitzness on `\mathcal{B}_k` including
   boundary points), `IsCOPP` (Problem 1), `DcFun`, `DcSet` (Definition 1, citing Debrouwere et
   al. 2013), `GoppProgram`, and `IsGOPP` (Problem 2).
4. **Backward reachable sets & value functions**: `backwardReachableSet` (`\mathcal{B}_k`,
   Def. 2 / (3)), `admissibleControlSet` (`\mathcal{C}_k`, (5)), backward recursion (4), and
   `valueFunction` (`V_k^\star`, Def. 3 / `eq:def_value_function`, with `V_N^\star = \Phi`).

## Main declarations

- `Papers.arxiv_2605_19089.chainIntegratorMatrix`, `chainIntegratorVec`, `chainIntegratorCLM`
- `Papers.arxiv_2605_19089.JointTrajSpace`, `OppProgram`, `IsFeasibleTrajectory`,
  `IsTailFeasibleFrom`, `totalCost`, `tailCost`, `optimalValue`, `IsGlobalOptimalTrajectory`
- `Papers.arxiv_2605_19089.HasSmoothCompactAssumptions`, `IsCOPP`, `HasLipschitzControlBounds`,
  `DcFun`, `DcSet`, `GoppProgram`, `IsGOPP`
- `Papers.arxiv_2605_19089.backwardReachableSet`, `admissibleControlSet`, `valueFunction`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`):
- Eq. (`eq:op_discretize`) with `eq:op_discretize_state_constraints` indexed over
  `k = 0, 1, ..., N - 1` directly (`isFeasibleTrajectory_iff_pos_stages` is retained as a sound
  helper equivalence when `f_0 \le 0` on `\mathcal{X}_0`), Eq. (`eq:Ab`), Assumption
  `\label{assum:feasibility_smoothness}`, and Assumption `\label{assum:Lipschitz}` (explicitly
  clarifying local Lipschitzness of `\underbar{u}_k, \bar{u}_k` on `\mathcal{B}_k` including its
  boundary points)
- Problem `\label{problem:convex}`, Definition `\label{def:DC_decomposable}` (citing Debrouwere et
  al., 2013, `debrouwere2013time`, for `C^1`-continuous convex components `f₁, f₂`), and Problem
  `\label{problem:general}`
- Definition `\label{def:reachable_set}` (`eq:backward_reachable_definition`), Eq.
  (`eq:recursion_backward`), Eq. (`eq:admissable_control_set`), and Eq. (`eq:def_value_function`)
  (`V_k^\star`, `V_N^\star = \Phi`; writing `f_j(x_j) \le 0, j > k` in `eq:def_value_function`
  agrees with `valueFunction` since `x_k \in \mathcal{B}_k` enforces `f_k(x_k) \le 0`)

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Finset
open scoped Topology

namespace Papers.arxiv_2605_19089

/-! ### 1. Chain-of-Integrators Dynamics (Eq. 2) -/

section ChainIntegrator

/-- Discrete chain-of-integrator state transition matrix `A_k` of dimension `d × d` for step
size `Δ`, with `(i, j)` entry `Δ^(j - i) / (j - i)!` for `i ≤ j` and `0` otherwise. -/
def chainIntegratorMatrix (d : ℕ) (Δ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) ≤ (j : ℕ) then Δ ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ)).factorial : ℝ)
    else 0

theorem chainIntegratorMatrix_def (d : ℕ) (Δ : ℝ) :
    chainIntegratorMatrix d Δ = Matrix.of fun (i j : Fin d) ↦
      if (i : ℕ) ≤ (j : ℕ) then Δ ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ)).factorial : ℝ)
      else 0 := by rfl

@[simp, grind =] theorem chainIntegratorMatrix_apply (d : ℕ) (Δ : ℝ) (i j : Fin d) :
    chainIntegratorMatrix d Δ i j =
      if (i : ℕ) ≤ (j : ℕ) then Δ ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ)).factorial : ℝ)
      else 0 := by rfl

/-- Discrete chain-of-integrator control input vector `b_k` of dimension `d` for step size `Δ`,
with `i`-th entry `Δ^(d - i) / (d - i)!`. -/
def chainIntegratorVec (d : ℕ) (Δ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ Δ ^ (d - (i : ℕ)) / ((d - (i : ℕ)).factorial : ℝ)

theorem chainIntegratorVec_def (d : ℕ) (Δ : ℝ) :
    chainIntegratorVec d Δ =
      WithLp.toLp 2 fun i : Fin d ↦ Δ ^ (d - (i : ℕ)) / ((d - (i : ℕ)).factorial : ℝ) := by rfl

@[simp, grind =] theorem chainIntegratorVec_apply (d : ℕ) (Δ : ℝ) (i : Fin d) :
    (chainIntegratorVec d Δ).ofLp i = Δ ^ (d - (i : ℕ)) / ((d - (i : ℕ)).factorial : ℝ) := by
  rfl

/-- The chain-of-integrator matrix `A_k` is unit upper-triangular, hence has determinant `1`. -/
theorem chainIntegratorMatrix_det_eq_one (d : ℕ) (Δ : ℝ) :
    (chainIntegratorMatrix d Δ).det = 1 := by
  have htri : (chainIntegratorMatrix d Δ).BlockTriangular id := fun i j hij ↦ by
    simp [chainIntegratorMatrix_apply, show ¬ ((i : ℕ) ≤ (j : ℕ)) from not_le.2 hij]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [chainIntegratorMatrix_apply]

/-- For `d > 0` and `Δ ≠ 0`, the control input vector `b_k` is nonzero (its last entry is `Δ`). -/
theorem chainIntegratorVec_ne_zero {d : ℕ} (hd : 0 < d) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    chainIntegratorVec d Δ ≠ 0 := by
  intro hzero
  have hlast :=
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) hzero
  have hsub : d - (d - 1) = 1 := by omega
  simp [chainIntegratorVec_apply, hsub, hΔ] at hlast

/-- Continuous linear map corresponding to `chainIntegratorMatrix d Δ` on
`EuclideanSpace ℝ (Fin d)`. -/
def chainIntegratorCLM (d : ℕ) (Δ : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 ((chainIntegratorMatrix d Δ).mulVec x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }
  L.toContinuousLinearMap

theorem chainIntegratorCLM_def (d : ℕ) (Δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    chainIntegratorCLM d Δ x = WithLp.toLp 2 ((chainIntegratorMatrix d Δ).mulVec x.ofLp) := by
  rfl

@[simp, grind =] theorem chainIntegratorCLM_apply (d : ℕ) (Δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (chainIntegratorCLM d Δ x).ofLp i =
      ∑ j : Fin d, chainIntegratorMatrix d Δ i j * x.ofLp j := by
  simp [chainIntegratorCLM_def, Matrix.mulVec, dotProduct]

/-- Second-order (`d = 1`) chain-of-integrator update equals `x + u * Δ`. -/
theorem chainIntegrator_opp2_update (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    (chainIntegratorCLM 1 Δ x + u • chainIntegratorVec 1 Δ).ofLp 0 = x.ofLp 0 + u * Δ := by
  simp

/-- Third-order (`d = 2`) chain-of-integrator update equals
`(x₀ + Δ * x₁ + (1/2) * Δ^2 * u, x₁ + Δ * u)`. -/
theorem chainIntegrator_opp3_update (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    (chainIntegratorCLM 2 Δ x + u • chainIntegratorVec 2 Δ).ofLp 0 =
        x.ofLp 0 + Δ * x.ofLp 1 + (1 / 2 : ℝ) * Δ ^ 2 * u ∧
      (chainIntegratorCLM 2 Δ x + u • chainIntegratorVec 2 Δ).ofLp 1 =
        x.ofLp 1 + Δ * u := by
  constructor
  · simp [Fin.sum_univ_two]; ring
  · simp [Fin.sum_univ_two]; ring

end ChainIntegrator

/-! ### 2. Trajectory Spaces & OPP Formulation (Eq. 1) -/

section OppFormulation

/-- Joint Euclidean trajectory space `ℝ^((N+1)d + N)` pairing states `x : Fin (N+1) → ℝ^d` and
controls `u : Fin N → ℝ`. -/
abbrev JointTrajSpace (d N : ℕ) : Type :=
  EuclideanSpace ℝ ((Fin (N + 1) × Fin d) ⊕ Fin N)

/-- Extract the state vector `x_k ∈ ℝ^d` at stage `k` from a joint trajectory vector. -/
def jointTrajState {d N : ℕ} (z : JointTrajSpace d N) (k : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ z.ofLp (Sum.inl (k, i))

theorem jointTrajState_def {d N : ℕ} (z : JointTrajSpace d N) (k : Fin (N + 1)) :
    jointTrajState z k = WithLp.toLp 2 fun i : Fin d ↦ z.ofLp (Sum.inl (k, i)) := by rfl

@[simp, grind =] theorem jointTrajState_apply {d N : ℕ} (z : JointTrajSpace d N)
    (k : Fin (N + 1)) (i : Fin d) :
    (jointTrajState z k).ofLp i = z.ofLp (Sum.inl (k, i)) := by rfl

/-- Extract the control scalar `u_k ∈ ℝ` at stage `k` from a joint trajectory vector. -/
def jointTrajControl {d N : ℕ} (z : JointTrajSpace d N) (k : Fin N) : ℝ :=
  z.ofLp (Sum.inr k)

theorem jointTrajControl_def {d N : ℕ} (z : JointTrajSpace d N) (k : Fin N) :
    jointTrajControl z k = z.ofLp (Sum.inr k) := by rfl

@[simp, grind =] theorem jointTrajControl_apply {d N : ℕ} (z : JointTrajSpace d N) (k : Fin N) :
    jointTrajControl z k = z.ofLp (Sum.inr k) := by rfl

/-- Construct a `JointTrajSpace d N` vector from state and control sequences. -/
def jointTrajMk {d N : ℕ} (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    JointTrajSpace d N :=
  WithLp.toLp 2 fun p ↦ match p with
    | Sum.inl (k, i) => (x k).ofLp i
    | Sum.inr k => u k

theorem jointTrajMk_def {d N : ℕ} (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    jointTrajMk x u = WithLp.toLp 2 fun p ↦ match p with
      | Sum.inl (k, i) => (x k).ofLp i
      | Sum.inr k => u k := by rfl

@[simp] theorem jointTrajMk_ofLp_inl {d N : ℕ}
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ)
    (k : Fin (N + 1)) (i : Fin d) :
    (jointTrajMk x u).ofLp (Sum.inl (k, i)) = (x k).ofLp i := by rfl

@[simp] theorem jointTrajMk_ofLp_inr {d N : ℕ}
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) (k : Fin N) :
    (jointTrajMk x u).ofLp (Sum.inr k) = u k := by rfl

@[simp] theorem jointTrajState_jointTrajMk {d N : ℕ}
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) (k : Fin (N + 1)) :
    jointTrajState (jointTrajMk x u) k = x k := by
  ext i; rfl

theorem jointTrajControl_jointTrajMk {d N : ℕ}
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) (k : Fin N) :
    jointTrajControl (jointTrajMk x u) k = u k := by rfl

@[simp] theorem jointTrajMk_jointTrajState_jointTrajControl {d N : ℕ} (z : JointTrajSpace d N) :
    jointTrajMk (jointTrajState z) (jointTrajControl z) = z := by
  ext p
  rcases p with ⟨k, i⟩ | k <;> rfl

/-- Continuous linear map extracting `jointTrajState z k`. -/
def jointTrajStateCLM (d N : ℕ) (k : Fin (N + 1)) :
    JointTrajSpace d N →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let L : JointTrajSpace d N →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z ↦ jointTrajState z k
      map_add' := fun _ _ ↦ by ext i; simp [jointTrajState_apply]
      map_smul' := fun _ _ ↦ by ext i; simp [jointTrajState_apply] }
  L.toContinuousLinearMap

@[simp] theorem jointTrajStateCLM_apply {d N : ℕ} (k : Fin (N + 1)) (z : JointTrajSpace d N) :
    jointTrajStateCLM d N k z = jointTrajState z k := by rfl

/-- Continuous linear map extracting `jointTrajControl z k`. -/
def jointTrajControlCLM (d N : ℕ) (k : Fin N) : JointTrajSpace d N →L[ℝ] ℝ :=
  let L : JointTrajSpace d N →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ jointTrajControl z k
      map_add' := fun _ _ ↦ by simp [jointTrajControl_apply]
      map_smul' := fun _ _ ↦ by simp [jointTrajControl_apply] }
  L.toContinuousLinearMap

@[simp] theorem jointTrajControlCLM_apply {d N : ℕ} (k : Fin N) (z : JointTrajSpace d N) :
    jointTrajControlCLM d N k z = jointTrajControl z k := by rfl

/-- Each stage state coordinate is 1-Lipschitz in the joint Euclidean trajectory vector. -/
theorem norm_jointTrajState_sub_le {d N : ℕ} (z w : JointTrajSpace d N) (k : Fin (N + 1)) :
    ‖jointTrajState z k - jointTrajState w k‖ ≤ ‖z - w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hle : ∑ i : Fin d, ‖(jointTrajState z k - jointTrajState w k).ofLp i‖ ^ 2 =
      ∑ i : Fin d, ‖(z - w).ofLp (Sum.inl (k, i))‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [jointTrajState_apply]
  rw [hle, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact Finset.single_le_sum
    (f := fun k' : Fin (N + 1) ↦ ∑ i : Fin d, ‖(z - w).ofLp (Sum.inl (k', i))‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

/-- Each stage control coordinate is 1-Lipschitz in the joint Euclidean trajectory vector. -/
theorem abs_jointTrajControl_sub_le {d N : ℕ} (z w : JointTrajSpace d N) (k : Fin N) :
    |jointTrajControl z k - jointTrajControl w k| ≤ ‖z - w‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, PiLp.norm_sq_eq_of_L2,
    Fintype.sum_sum_type]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  have hterm : (jointTrajControl z k - jointTrajControl w k) ^ 2 =
      ‖(z - w).ofLp (Sum.inr k)‖ ^ 2 := by
    simp [jointTrajControl_apply, Real.norm_eq_abs, sq_abs]
  rw [hterm]
  exact Finset.single_le_sum (f := fun j : Fin N ↦ ‖(z - w).ofLp (Sum.inr j)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

/-- Discrete-time Optimal Path Parameterization (OPP) program (1) (`eq:op_discretize`) in `ℝ^d`
over horizon `N`, with stage dynamics `A_k, b_k`, stage cost `L_k`, terminal cost `Φ`, state
constraints `f_k` (`k = 0, ..., N - 1`), mixed constraints `h_k` (`k = 0, ..., N - 1`), and
boundary sets `X_0, X_f`. -/
structure OppProgram (d N : ℕ) (ιf : Fin N → Type*) (ιh : Fin N → Type*) where
  /-- Stage linear dynamics matrix `A_k`. -/
  dynMat : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  /-- Stage control input vector `b_k`. -/
  dynVec : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Stage cost `L_k(x_k, u_k)`. -/
  stageCost : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ
  /-- Terminal cost `Φ(x_N)`. -/
  termCost : EuclideanSpace ℝ (Fin d) → ℝ
  /-- State inequality constraints `f_k(x_k) ≤ 0`. -/
  stateCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιf k → ℝ
  /-- Mixed state-control inequality constraints `h_k(x_k, u_k) ≤ 0`. -/
  mixCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ℝ → ιh k → ℝ
  /-- Initial state set `X_0`. -/
  initSet : Set (EuclideanSpace ℝ (Fin d))
  /-- Terminal state set `X_f`. -/
  termSet : Set (EuclideanSpace ℝ (Fin d))

namespace OppProgram

section Basic
variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh)

/-- Total objective cost `J_0(x, u) = ∑_{k=0}^{N-1} L_k(x_k, u_k) + Φ(x_N)`. -/
def totalCost (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, P.stageCost k (x k.castSucc) (u k)) + P.termCost (x (Fin.last N))

theorem totalCost_def (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.totalCost x u =
      (∑ k : Fin N, P.stageCost k (x k.castSucc) (u k)) + P.termCost (x (Fin.last N)) := by
  rfl

/-- Tail objective cost `J_k(x, u) = ∑_{j=k}^{N-1} L_j(x_j, u_j) + Φ(x_N)`. -/
def tailCost (k : ℕ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, if k ≤ (j : ℕ) then P.stageCost j (x j.castSucc) (u j) else 0) +
    P.termCost (x (Fin.last N))

theorem tailCost_def (k : ℕ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.tailCost k x u =
      (∑ j : Fin N, if k ≤ (j : ℕ) then P.stageCost j (x j.castSucc) (u j) else 0) +
        P.termCost (x (Fin.last N)) := by
  rfl

@[simp] theorem tailCost_zero (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.tailCost 0 x u = P.totalCost x u := by
  simp [tailCost_def, totalCost_def]

@[simp] theorem tailCost_last (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.tailCost N x u = P.termCost (x (Fin.last N)) := by
  have h0 : ∀ j : Fin N, ¬ (N ≤ (j : ℕ)) := fun j ↦ not_le.2 j.isLt
  simp [tailCost_def, h0]

theorem tailCost_succ_of_lt {k : ℕ} (hk : k < N)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.tailCost k x u =
      P.stageCost ⟨k, hk⟩ (x (Fin.castSucc ⟨k, hk⟩)) (u ⟨k, hk⟩) + P.tailCost (k + 1) x u := by
  let k' : Fin N := ⟨k, hk⟩
  have hsplit : (∑ j : Fin N, if k ≤ (j : ℕ) then P.stageCost j (x j.castSucc) (u j) else 0) =
      P.stageCost k' (x k'.castSucc) (u k') +
        ∑ j : Fin N, if k + 1 ≤ (j : ℕ) then P.stageCost j (x j.castSucc) (u j) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k')]
    simp only [k', le_rfl, ↓reduceIte]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k')]
    have hnot : ¬ (k + 1 ≤ (k' : ℕ)) := by simp [k']
    simp only [hnot, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : (j : ℕ) ≠ k := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
    have hiff : k ≤ (j : ℕ) ↔ k + 1 ≤ (j : ℕ) := by omega
    simp [hiff]
  dsimp only [k'] at hsplit
  simp only [tailCost_def, hsplit, add_assoc]

/-- Feasibility of a trajectory `(x, u)` for `P` in (1) (`eq:op_discretize`), directly indexing
dynamics, state constraints (`eq:op_discretize_state_constraints`), and mixed constraints over
`k = 0, 1, ..., N - 1`. -/
def IsFeasibleTrajectory (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) : Prop :=
  (∀ k : Fin N, x k.succ = P.dynMat k (x k.castSucc) + u k • P.dynVec k) ∧
    (∀ k : Fin N, ∀ i : ιf k, P.stateCon k (x k.castSucc) i ≤ 0) ∧
    (∀ k : Fin N, ∀ j : ιh k, P.mixCon k (x k.castSucc) (u k) j ≤ 0) ∧
    x 0 ∈ P.initSet ∧ x (Fin.last N) ∈ P.termSet

theorem isFeasibleTrajectory_def (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.IsFeasibleTrajectory x u =
      ((∀ k : Fin N, x k.succ = P.dynMat k (x k.castSucc) + u k • P.dynVec k) ∧
        (∀ k : Fin N, ∀ i : ιf k, P.stateCon k (x k.castSucc) i ≤ 0) ∧
        (∀ k : Fin N, ∀ j : ιh k, P.mixCon k (x k.castSucc) (u k) j ≤ 0) ∧
        x 0 ∈ P.initSet ∧ x (Fin.last N) ∈ P.termSet) := by
  rfl

@[simp, grind =] theorem isFeasibleTrajectory_iff
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.IsFeasibleTrajectory x u ↔
      (∀ k : Fin N, x k.succ = P.dynMat k (x k.castSucc) + u k • P.dynVec k) ∧
        (∀ k : Fin N, ∀ i : ιf k, P.stateCon k (x k.castSucc) i ≤ 0) ∧
        (∀ k : Fin N, ∀ j : ιh k, P.mixCon k (x k.castSucc) (u k) j ≤ 0) ∧
        x 0 ∈ P.initSet ∧ x (Fin.last N) ∈ P.termSet := by
  rw [isFeasibleTrajectory_def]

/-- Helper equivalence: when `stateCon 0` is nonpositive on `initSet`, stage-0 state constraints
are redundant and feasibility reduces to checking state constraints at positive stages `k > 0`. -/
theorem isFeasibleTrajectory_iff_pos_stages (hN : 0 < N)
    (h0 : ∀ x₀ ∈ P.initSet, ∀ i : ιf ⟨0, hN⟩, P.stateCon ⟨0, hN⟩ x₀ i ≤ 0)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.IsFeasibleTrajectory x u ↔
      (∀ k : Fin N, x k.succ = P.dynMat k (x k.castSucc) + u k • P.dynVec k) ∧
        (∀ k : Fin N, 0 < (k : ℕ) → ∀ i : ιf k, P.stateCon k (x k.castSucc) i ≤ 0) ∧
        (∀ k : Fin N, ∀ j : ιh k, P.mixCon k (x k.castSucc) (u k) j ≤ 0) ∧
        x 0 ∈ P.initSet ∧ x (Fin.last N) ∈ P.termSet := by
  refine ⟨fun ⟨hd, hs, hm, hi, hf⟩ ↦ ⟨hd, fun k _ ↦ hs k, hm, hi, hf⟩,
    fun ⟨hd, hs, hm, hi, hf⟩ ↦ ⟨hd, fun k ↦ ?_, hm, hi, hf⟩⟩
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
  · have hkeq : k = ⟨0, hN⟩ := Fin.ext hk
    subst hkeq
    simpa [Fin.castSucc_zero] using h0 (x 0) hi
  · exact hs k hk

/-- Tail feasibility from stage `k ≤ N` to `N` for `(x, u)`. -/
def IsTailFeasibleFrom (k : ℕ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    Prop :=
  (∀ j : Fin N, k ≤ (j : ℕ) → x j.succ = P.dynMat j (x j.castSucc) + u j • P.dynVec j) ∧
    (∀ j : Fin N, k ≤ (j : ℕ) → ∀ i : ιf j, P.stateCon j (x j.castSucc) i ≤ 0) ∧
    (∀ j : Fin N, k ≤ (j : ℕ) → ∀ i : ιh j, P.mixCon j (x j.castSucc) (u j) i ≤ 0) ∧
    x (Fin.last N) ∈ P.termSet

theorem isTailFeasibleFrom_def (k : ℕ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ) :
    P.IsTailFeasibleFrom k x u =
      ((∀ j : Fin N, k ≤ (j : ℕ) → x j.succ = P.dynMat j (x j.castSucc) + u j • P.dynVec j) ∧
        (∀ j : Fin N, k ≤ (j : ℕ) → ∀ i : ιf j, P.stateCon j (x j.castSucc) i ≤ 0) ∧
        (∀ j : Fin N, k ≤ (j : ℕ) → ∀ i : ιh j, P.mixCon j (x j.castSucc) (u j) i ≤ 0) ∧
        x (Fin.last N) ∈ P.termSet) := by
  rfl

@[simp, grind =] theorem isTailFeasibleFrom_iff (k : ℕ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.IsTailFeasibleFrom k x u ↔
      (∀ j : Fin N, k ≤ (j : ℕ) → x j.succ = P.dynMat j (x j.castSucc) + u j • P.dynVec j) ∧
        (∀ j : Fin N, k ≤ (j : ℕ) → ∀ i : ιf j, P.stateCon j (x j.castSucc) i ≤ 0) ∧
        (∀ j : Fin N, k ≤ (j : ℕ) → ∀ i : ιh j, P.mixCon j (x j.castSucc) (u j) i ≤ 0) ∧
        x (Fin.last N) ∈ P.termSet := by
  rw [isTailFeasibleFrom_def]

theorem isTailFeasibleFrom_zero_iff (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.IsFeasibleTrajectory x u ↔ P.IsTailFeasibleFrom 0 x u ∧ x 0 ∈ P.initSet := by
  simp [isFeasibleTrajectory_iff, isTailFeasibleFrom_iff]
  tauto

theorem IsTailFeasibleFrom.step_of_lt {k : ℕ}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : P.IsTailFeasibleFrom k x u) :
    P.IsTailFeasibleFrom (k + 1) x u :=
  ⟨fun j hj ↦ h.1 j (Nat.le_of_succ_le hj),
   fun j hj ↦ h.2.1 j (Nat.le_of_succ_le hj),
   fun j hj ↦ h.2.2.1 j (Nat.le_of_succ_le hj), h.2.2.2⟩

/-- Feasible trajectory set in `JointTrajSpace d N`. -/
def feasibleSetJoint : Set (JointTrajSpace d N) :=
  { z | P.IsFeasibleTrajectory (jointTrajState z) (jointTrajControl z) }

theorem feasibleSetJoint_def :
    P.feasibleSetJoint =
      { z | P.IsFeasibleTrajectory (jointTrajState z) (jointTrajControl z) } := by
  rfl

@[simp, grind =] theorem mem_feasibleSetJoint_iff {z : JointTrajSpace d N} :
    z ∈ P.feasibleSetJoint ↔
      P.IsFeasibleTrajectory (jointTrajState z) (jointTrajControl z) := by
  rw [feasibleSetJoint_def]; rfl

/-- Globally optimal objective value `J^\star` of `P` (infimum of `totalCost` over feasible
trajectories). -/
def optimalValue : ℝ :=
  sInf { c : ℝ | ∃ x u, P.IsFeasibleTrajectory x u ∧ c = P.totalCost x u }

theorem optimalValue_def :
    P.optimalValue = sInf { c : ℝ | ∃ x u, P.IsFeasibleTrajectory x u ∧ c = P.totalCost x u } := by
  rfl

/-- Predicate stating that `(x, u)` is a globally optimal trajectory for `P`. -/
def IsGlobalOptimalTrajectory (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    Prop :=
  P.IsFeasibleTrajectory x u ∧
    ∀ x' u', P.IsFeasibleTrajectory x' u' → P.totalCost x u ≤ P.totalCost x' u'

theorem isGlobalOptimalTrajectory_def (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ) :
    P.IsGlobalOptimalTrajectory x u =
      (P.IsFeasibleTrajectory x u ∧
        ∀ x' u', P.IsFeasibleTrajectory x' u' → P.totalCost x u ≤ P.totalCost x' u') := by
  rfl

@[simp, grind =] theorem isGlobalOptimalTrajectory_iff
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.IsGlobalOptimalTrajectory x u ↔
      P.IsFeasibleTrajectory x u ∧
        ∀ x' u', P.IsFeasibleTrajectory x' u' → P.totalCost x u ≤ P.totalCost x' u' := by
  rw [isGlobalOptimalTrajectory_def]

/-! ### 3. Backward Reachable Sets and Value Functions -/

/-- Backward reachable set `\mathcal{B}_k` at stage `k : Fin (N + 1)` (Definition 2,
`def:reachable_set`, Eq. `(3)` `eq:backward_reachable_definition`), consisting of states from which
a tail-feasible trajectory reaches `termSet` (`\mathcal{B}_N = \mathcal{X}_f`). -/
def backwardReachableSet (k : Fin (N + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
  { z | ∃ x u, x k = z ∧ P.IsTailFeasibleFrom (k : ℕ) x u }

theorem backwardReachableSet_def (k : Fin (N + 1)) :
    P.backwardReachableSet k = { z | ∃ x u, x k = z ∧ P.IsTailFeasibleFrom (k : ℕ) x u } := by
  rfl

@[simp, grind =] theorem mem_backwardReachableSet_iff {k : Fin (N + 1)}
    {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ P.backwardReachableSet k ↔ ∃ x u, x k = z ∧ P.IsTailFeasibleFrom (k : ℕ) x u := by
  rw [backwardReachableSet_def]; rfl

@[simp] theorem backwardReachableSet_last :
    P.backwardReachableSet (Fin.last N) = P.termSet := by
  ext z
  simp only [mem_backwardReachableSet_iff, Fin.val_last]
  refine ⟨?_, fun hz ↦ ⟨fun _ ↦ z, fun _ ↦ 0, rfl, ?_⟩⟩
  · rintro ⟨x, u, rfl, _, _, _, hterm⟩; exact hterm
  · refine ⟨fun j hj ↦ absurd hj (not_le.2 j.isLt),
      fun j hj ↦ absurd hj (not_le.2 j.isLt),
      fun j hj ↦ absurd hj (not_le.2 j.isLt), hz⟩

theorem IsTailFeasibleFrom.mem_backwardReachableSet {k : Fin (N + 1)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : P.IsTailFeasibleFrom (k : ℕ) x u) : x k ∈ P.backwardReachableSet k :=
  P.mem_backwardReachableSet_iff.2 ⟨x, u, rfl, h⟩

theorem IsFeasibleTrajectory.mem_backwardReachableSet {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    {u : Fin N → ℝ} (h : P.IsFeasibleTrajectory x u) (k : Fin (N + 1)) :
    x k ∈ P.backwardReachableSet k :=
  P.mem_backwardReachableSet_iff.2
    ⟨x, u, rfl, fun j _ ↦ h.1 j, fun j _ ↦ h.2.1 j, fun j _ ↦ h.2.2.1 j, h.2.2.2.2⟩

/-- Admissible control set `\mathcal{C}_k(z)` at stage `k : Fin N` and state `z` (Eq. `(5)`
`eq:admissable_control_set`), consisting of controls satisfying the stage mixed constraints whose
next state lies in `\mathcal{B}_{k+1}`. -/
def admissibleControlSet (k : Fin N) (z : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  { u : ℝ | (∀ j : ιh k, P.mixCon k z u j ≤ 0) ∧
    P.dynMat k z + u • P.dynVec k ∈ P.backwardReachableSet k.succ }

theorem admissibleControlSet_def (k : Fin N) (z : EuclideanSpace ℝ (Fin d)) :
    P.admissibleControlSet k z =
      { u : ℝ | (∀ j : ιh k, P.mixCon k z u j ≤ 0) ∧
        P.dynMat k z + u • P.dynVec k ∈ P.backwardReachableSet k.succ } := by
  rfl

@[simp, grind =] theorem mem_admissibleControlSet_iff {k : Fin N}
    {z : EuclideanSpace ℝ (Fin d)} {u : ℝ} :
    u ∈ P.admissibleControlSet k z ↔
      (∀ j : ιh k, P.mixCon k z u j ≤ 0) ∧
        P.dynMat k z + u • P.dynVec k ∈ P.backwardReachableSet k.succ := by
  rw [admissibleControlSet_def]; rfl

/-- Backward reachability recursion (Eq. `(4)` `eq:recursion_backward`): `z ∈ \mathcal{B}_k` iff
`f_k(z) ≤ 0` and `\mathcal{C}_k(z)` is nonempty. -/
theorem mem_backwardReachableSet_castSucc_iff (k : Fin N) (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ P.backwardReachableSet k.castSucc ↔
      (∀ i : ιf k, P.stateCon k z i ≤ 0) ∧ (P.admissibleControlSet k z).Nonempty := by
  classical
  constructor
  · rintro ⟨x, u, hxk, hd, hs, hm, hterm⟩
    have hle : (k.castSucc : ℕ) ≤ (k : ℕ) := by simp
    refine ⟨by simpa [hxk] using hs k hle, u k, by simpa [hxk] using hm k hle, ?_⟩
    have hstep : x k.succ = P.dynMat k z + u k • P.dynVec k := by simpa [hxk] using hd k hle
    rw [← hstep]
    exact P.mem_backwardReachableSet_iff.2 ⟨x, u, rfl, P.isTailFeasibleFrom_def _ _ _ ▸
      ⟨fun j hj ↦ hd j (Nat.le_of_succ_le hj),
       fun j hj ↦ hs j (Nat.le_of_succ_le hj),
       fun j hj ↦ hm j (Nat.le_of_succ_le hj), hterm⟩⟩
  · rintro ⟨hz, uk, hukm, x', u', hx's, hd', hs', hm', hterm'⟩
    let x : Fin (N + 1) → EuclideanSpace ℝ (Fin d) := fun t ↦ if t = k.castSucc then z else x' t
    let u : Fin N → ℝ := fun j ↦ if j = k then uk else u' j
    have hneq_cs_succ : k.succ ≠ k.castSucc := Fin.ne_of_gt (by simp [Fin.lt_def])
    have hxk : x k.castSucc = z := by simp [x]
    have hlast : x (Fin.last N) = x' (Fin.last N) := by
      have hne : Fin.last N ≠ k.castSucc := Fin.ne_of_gt (by simp [Fin.lt_def])
      simp [x, hne]
    refine ⟨x, u, hxk, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, by rw [hlast]; exact hterm'⟩
    · rcases eq_or_lt_of_le (show (k : ℕ) ≤ (j : ℕ) by simpa using hj) with hjk | hjk
      · have hjeq : j = k := Fin.ext hjk.symm
        rcases hjeq with rfl
        have hxs : x j.succ = x' j.succ := by simp [x, hneq_cs_succ]
        rw [hxs, hx's, hxk]
        simp [u]
      · have hjne : j ≠ k := fun h ↦ absurd (congrArg Fin.val h) hjk.ne'
        have hjcs : j.castSucc ≠ k.castSucc := fun h ↦ by
          have : (j : ℕ) = (k : ℕ) := by simpa using congrArg Fin.val h
          omega
        have hjs : j.succ ≠ k.castSucc := fun h ↦ by
          have : (j : ℕ) + 1 = (k : ℕ) := by simpa using congrArg Fin.val h
          omega
        simp only [x, u, hjcs, ↓reduceIte, hjne, hjs]
        exact hd' j hjk
    · rcases eq_or_lt_of_le (show (k : ℕ) ≤ (j : ℕ) by simpa using hj) with hjk | hjk
      · have hjeq : j = k := Fin.ext hjk.symm
        rcases hjeq with rfl
        rw [hxk]; exact hz
      · have hjcs : j.castSucc ≠ k.castSucc := fun h ↦ by
          have : (j : ℕ) = (k : ℕ) := by simpa using congrArg Fin.val h
          omega
        simp only [x, hjcs, ↓reduceIte]
        exact hs' j hjk
    · rcases eq_or_lt_of_le (show (k : ℕ) ≤ (j : ℕ) by simpa using hj) with hjk | hjk
      · have hjeq : j = k := Fin.ext hjk.symm
        rcases hjeq with rfl
        rw [hxk]; simp [u, hukm]
      · have hjne : j ≠ k := fun h ↦ absurd (congrArg Fin.val h) hjk.ne'
        have hjcs : j.castSucc ≠ k.castSucc := fun h ↦ by
          have : (j : ℕ) = (k : ℕ) := by simpa using congrArg Fin.val h
          omega
        simp only [x, u, hjcs, ↓reduceIte, hjne]
        exact hm' j hjk

/-- Optimal cost-to-go value function `V_k^\star(z)` at stage `k : Fin (N + 1)`
(`eq:def_value_function`, with terminal convention `V_N^\star = \Phi` on `\mathcal{X}_f`). On
`z ∈ \mathcal{B}_k`, enforcing `f_j(x_j) ≤ 0` for `j ≥ k` (`IsTailFeasibleFrom`) agrees with the
`j > k` condition in `eq:def_value_function`, since `z ∈ \mathcal{B}_k` already enforces
`f_k(z) ≤ 0`. -/
def valueFunction (k : Fin (N + 1)) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf { c : ℝ | ∃ x u, x k = z ∧ P.IsTailFeasibleFrom (k : ℕ) x u ∧ c = P.tailCost (k : ℕ) x u }

theorem valueFunction_def (k : Fin (N + 1)) (z : EuclideanSpace ℝ (Fin d)) :
    P.valueFunction k z =
      sInf { c : ℝ | ∃ x u, x k = z ∧ P.IsTailFeasibleFrom (k : ℕ) x u ∧
        c = P.tailCost (k : ℕ) x u } := by
  rfl

/-- Terminal value function convention `V_N^\star(z) = \Phi(z)` for `z ∈ \mathcal{X}_f`
(`eq:def_value_function`). -/
theorem valueFunction_last {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.termSet) :
    P.valueFunction (Fin.last N) z = P.termCost z := by
  have heq : { c : ℝ | ∃ x u, x (Fin.last N) = z ∧ P.IsTailFeasibleFrom (N : ℕ) x u ∧
      c = P.tailCost (N : ℕ) x u } = {P.termCost z} := by
    ext c
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨x, u, hxz, _, rfl⟩; simp [hxz]
    · rintro rfl
      refine ⟨fun _ ↦ z, fun _ ↦ 0, rfl,
        ⟨fun j hj ↦ absurd hj (not_le.2 j.isLt),
         fun j hj ↦ absurd hj (not_le.2 j.isLt),
         fun j hj ↦ absurd hj (not_le.2 j.isLt), hz⟩,
        by simp⟩
  rw [valueFunction_def, Fin.val_last, heq, csInf_singleton]

end Basic

end OppProgram

end OppFormulation

/-! ### 4. Smoothness/Compactness Assumptions and COPP -/

section AssumptionsAndProblems

/-- Standing Assumption 1 (`assum:feasibility_smoothness`) on an `OppProgram`: `L_k, Φ, f_k, h_k`
are locally Lipschitz continuous in their arguments, and `\mathcal{X}_0`, `\mathcal{X}_f`, and
stage constraint sets `{(x_k, u_k) | f_k(x_k) ≤ 0, h_k(x_k, u_k) ≤ 0}` are compact for each `k`. -/
structure HasSmoothCompactAssumptions {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) : Prop where
  stageCost_locLip : ∀ (k : Fin N) (p : EuclideanSpace ℝ (Fin d) × ℝ),
    VariationalAnalysis.IsLocallyLipschitzAt (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      P.stageCost k q.1 q.2) p
  termCost_locLip : ∀ x : EuclideanSpace ℝ (Fin d),
    VariationalAnalysis.IsLocallyLipschitzAt P.termCost x
  stateCon_locLip : ∀ (k : Fin N) (i : ιf k) (x : EuclideanSpace ℝ (Fin d)),
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ P.stateCon k z i) x
  mixCon_locLip : ∀ (k : Fin N) (j : ιh k) (p : EuclideanSpace ℝ (Fin d) × ℝ),
    VariationalAnalysis.IsLocallyLipschitzAt (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      P.mixCon k q.1 q.2 j) p
  initSet_compact : IsCompact P.initSet
  termSet_compact : IsCompact P.termSet
  stageSet_compact : ∀ k : Fin N,
    IsCompact { p : EuclideanSpace ℝ (Fin d) × ℝ |
      (∀ i : ιf k, P.stateCon k p.1 i ≤ 0) ∧ (∀ j : ιh k, P.mixCon k p.1 p.2 j ≤ 0) }

/-- Problem 1 (`problem:convex`, Convex Optimal Path Parameterization, COPP): `L_k, Φ, f_k, h_k` are
convex, `\mathcal{X}_0, \mathcal{X}_f` are convex, `HasSmoothCompactAssumptions P` holds, and `P`
admits at least one feasible trajectory. -/
structure IsCOPP {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) : Prop extends HasSmoothCompactAssumptions P where
  stageCost_convex : ∀ k : Fin N,
    ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ P.stageCost k q.1 q.2)
  termCost_convex : ConvexOn ℝ Set.univ P.termCost
  stateCon_convex : ∀ (k : Fin N) (i : ιf k),
    ConvexOn ℝ Set.univ (fun z ↦ P.stateCon k z i)
  mixCon_convex : ∀ (k : Fin N) (j : ιh k),
    ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ P.mixCon k q.1 q.2 j)
  initSet_convex : Convex ℝ P.initSet
  termSet_convex : Convex ℝ P.termSet
  feasible : ∃ x u, P.IsFeasibleTrajectory x u

/-- Assumption 2 (`assum:Lipschitz`): regularity on admissible control sets. For each stage `k`, on
`\mathcal{B}_k`, `\mathcal{C}_k(x_k) = [\underbar{u}_k(x_k), \bar{u}_k(x_k)]`, where
`\underbar{u}_k` and `-\bar{u}_k` are convex on `\mathcal{B}_k` and both bounds are locally
Lipschitz continuous on `\mathcal{B}_k`, including its boundary points (formalized relative to
`\mathcal{B}_k` via `B_k ∩ ball x ε`). -/
def HasLipschitzControlBounds {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) : Prop :=
  ∀ k : Fin N, ∃ uLow uUpp : EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ x ∈ P.backwardReachableSet k.castSucc,
      P.admissibleControlSet k x = Set.Icc (uLow x) (uUpp x)) ∧
    ConvexOn ℝ (P.backwardReachableSet k.castSucc) uLow ∧
    ConvexOn ℝ (P.backwardReachableSet k.castSucc) (fun x ↦ -uUpp x) ∧
    (∀ x ∈ P.backwardReachableSet k.castSucc, ∃ ε > 0, ∃ C > 0,
      ∀ y₁ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
      ∀ y₂ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
        |uLow y₁ - uLow y₂| ≤ C * ‖y₁ - y₂‖ ∧ |uUpp y₁ - uUpp y₂| ≤ C * ‖y₁ - y₂‖)

theorem hasLipschitzControlBounds_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) :
    HasLipschitzControlBounds P =
      (∀ k : Fin N, ∃ uLow uUpp : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x ∈ P.backwardReachableSet k.castSucc,
          P.admissibleControlSet k x = Set.Icc (uLow x) (uUpp x)) ∧
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) uLow ∧
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) (fun x ↦ -uUpp x) ∧
        (∀ x ∈ P.backwardReachableSet k.castSucc, ∃ ε > 0, ∃ C > 0,
          ∀ y₁ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
          ∀ y₂ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
            |uLow y₁ - uLow y₂| ≤ C * ‖y₁ - y₂‖ ∧ |uUpp y₁ - uUpp y₂| ≤ C * ‖y₁ - y₂‖)) := by
  rfl

@[simp, grind =] theorem hasLipschitzControlBounds_iff {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} :
    HasLipschitzControlBounds P ↔
      ∀ k : Fin N, ∃ uLow uUpp : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x ∈ P.backwardReachableSet k.castSucc,
          P.admissibleControlSet k x = Set.Icc (uLow x) (uUpp x)) ∧
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) uLow ∧
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) (fun x ↦ -uUpp x) ∧
        (∀ x ∈ P.backwardReachableSet k.castSucc, ∃ ε > 0, ∃ C > 0,
          ∀ y₁ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
          ∀ y₂ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
            |uLow y₁ - uLow y₂| ≤ C * ‖y₁ - y₂‖ ∧ |uUpp y₁ - uUpp y₂| ≤ C * ‖y₁ - y₂‖) :=
  Iff.rfl

/-! ### 5. DC-Decomposable Functions and Sets and GOPP -/

/-- Definition 1 (`def:DC_decomposable`, citing Debrouwere et al., 2013, `debrouwere2013time`):
a difference-of-convex (DC) function `f = f₁ - f₂` on a convex domain `Ω ⊆ E`, where `f₁, f₂` are
`C^1`-continuous convex functions on `Ω`. -/
structure DcFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Set E) where
  /-- First convex component `f₁`. -/
  f₁ : E → ℝ
  /-- Second convex component `f₂`. -/
  f₂ : E → ℝ
  f₁_convex : ConvexOn ℝ Ω f₁
  f₂_convex : ConvexOn ℝ Ω f₂
  f₁_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f₁ x
  f₂_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f₂ x
  f₁_fderiv_cont : ContinuousOn (fderiv ℝ f₁) Ω
  f₂_fderiv_cont : ContinuousOn (fderiv ℝ f₂) Ω

namespace DcFun

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

/-- Evaluate the DC function `f(x) = f₁(x) - f₂(x)`. -/
def val (d : DcFun Ω) (x : E) : ℝ := d.f₁ x - d.f₂ x

theorem val_def (d : DcFun Ω) : d.val = fun x ↦ d.f₁ x - d.f₂ x := by rfl

@[simp, grind =] theorem val_apply (d : DcFun Ω) (x : E) : d.val x = d.f₁ x - d.f₂ x := by rfl

/-- Convexified function
`\overline{f}(x; x^\star) = f₁(x) - (f₂(x^\star) + Df₂(x^\star)(x - x^\star))` at `x^\star`
(Definition 1, `def:DC_decomposable`). -/
def convexify (d : DcFun Ω) (xRef x : E) : ℝ :=
  d.f₁ x - (d.f₂ xRef + fderiv ℝ d.f₂ xRef (x - xRef))

theorem convexify_def (d : DcFun Ω) (xRef : E) :
    d.convexify xRef = fun x ↦ d.f₁ x - (d.f₂ xRef + fderiv ℝ d.f₂ xRef (x - xRef)) := by rfl

@[simp, grind =] theorem convexify_apply (d : DcFun Ω) (xRef x : E) :
    d.convexify xRef x = d.f₁ x - (d.f₂ xRef + fderiv ℝ d.f₂ xRef (x - xRef)) := by rfl

theorem convexify_self (d : DcFun Ω) (xRef : E) :
    d.convexify xRef xRef = d.val xRef := by
  simp [convexify_apply, val_apply]

/-- Convexification `x ↦ \overline{f}(x; x^\star)` is convex on `Ω`. -/
theorem convexOn_convexify (d : DcFun Ω) (xRef : E) :
    ConvexOn ℝ Ω (d.convexify xRef) := by
  refine ⟨d.f₁_convex.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hf1 := d.f₁_convex.2 hx hy ha hb hab
  have hlin : fderiv ℝ d.f₂ xRef ((a • x + b • y) - xRef) =
      a * fderiv ℝ d.f₂ xRef (x - xRef) + b * fderiv ℝ d.f₂ xRef (y - xRef) := by
    have hsub : (a • x + b • y) - xRef = a • (x - xRef) + b • (y - xRef) := by
      calc (a • x + b • y) - xRef = (a • x + b • y) - (a + b) • xRef := by rw [hab, one_smul]
        _ = a • (x - xRef) + b • (y - xRef) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hc : d.f₂ xRef = a * d.f₂ xRef + b * d.f₂ xRef := by
    rw [← add_mul, hab, one_mul]
  simp only [convexify_apply, smul_eq_mul] at hf1 ⊢
  linarith

/-- Majorization property: for a `C^1` convex function `f₂`,
`f₂(xRef) + Df₂(xRef)(x - xRef) ≤ f₂(x)` on `Ω`, so `f(x) ≤ \overline{f}(x; xRef)`. -/
theorem val_le_convexify (d : DcFun Ω) {xRef x : E} (hxRef : xRef ∈ Ω) (hx : x ∈ Ω) :
    d.val x ≤ d.convexify xRef x := by
  have hconv : d.f₂ xRef + fderiv ℝ d.f₂ xRef (x - xRef) ≤ d.f₂ x := by
    have hdiff : HasFDerivAt d.f₂ (fderiv ℝ d.f₂ xRef) xRef := (d.f₂_diff xRef hxRef).hasFDerivAt
    have hdir : HasDerivAt (fun t : ℝ ↦ d.f₂ (xRef + t • (x - xRef)))
        (fderiv ℝ d.f₂ xRef (x - xRef)) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ xRef + t • (x - xRef)) (x - xRef) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xRef)).const_add xRef
      have hdiff' : HasFDerivAt d.f₂ (fderiv ℝ d.f₂ xRef) (xRef + (0 : ℝ) • (x - xRef)) := by
        simpa using hdiff
      exact hdiff'.comp_hasDerivAt (0 : ℝ) hline
    have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
        (d.f₂ (xRef + t • (x - xRef)) - d.f₂ xRef) / t ≤ d.f₂ x - d.f₂ xRef := by
      intro t ⟨ht0, ht1⟩
      have hcomb : xRef + t • (x - xRef) = (1 - t) • xRef + t • x := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hcv := d.f₂_convex.2 hxRef hx (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
      rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
      rw [div_le_iff₀ ht0]
      linarith
    have htend : Tendsto (fun t : ℝ ↦ (d.f₂ (xRef + t • (x - xRef)) - d.f₂ xRef) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ d.f₂ xRef (x - xRef))) := by
      refine ((hasDerivAt_iff_tendsto_slope.1 hdir).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _; simp [slope_def_field]
    have hle := le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hslope t ht)
    linarith
  simp only [val_apply, convexify_apply]
  linarith

theorem hasFDerivAt_val (d : DcFun Ω) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt d.val (fderiv ℝ d.f₁ x - fderiv ℝ d.f₂ x) x := by
  rw [val_def]
  exact (d.f₁_diff x hx).hasFDerivAt.sub (d.f₂_diff x hx).hasFDerivAt

theorem hasFDerivAt_convexify (d : DcFun Ω) (xRef : E) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (d.convexify xRef) (fderiv ℝ d.f₁ x - fderiv ℝ d.f₂ xRef) x := by
  rw [convexify_def]
  have haff : HasFDerivAt (fun y : E ↦ d.f₂ xRef + fderiv ℝ d.f₂ xRef (y - xRef))
      (fderiv ℝ d.f₂ xRef) x := by
    have hsub : HasFDerivAt (fun y : E ↦ y - xRef) (ContinuousLinearMap.id ℝ E) x := by
      convert (hasFDerivAt_id (𝕜 := ℝ) x).sub_const xRef
      simp
    have hcomp := ((fderiv ℝ d.f₂ xRef).hasFDerivAt.comp x hsub).const_add (d.f₂ xRef)
    simpa [ContinuousLinearMap.comp_id] using hcomp
  exact (d.f₁_diff x hx).hasFDerivAt.sub haff

theorem fderiv_convexify_self (d : DcFun Ω) {xRef : E} (hxRef : xRef ∈ Ω) :
    fderiv ℝ (d.convexify xRef) xRef = fderiv ℝ d.val xRef := by
  rw [(d.hasFDerivAt_convexify xRef hxRef).fderiv, (d.hasFDerivAt_val hxRef).fderiv]

theorem continuousOn_val (d : DcFun Ω) : ContinuousOn d.val Ω :=
  fun _ hx ↦ (d.hasFDerivAt_val hx).continuousAt.continuousWithinAt

theorem continuousOn_convexify (d : DcFun Ω) (xRef : E) : ContinuousOn (d.convexify xRef) Ω :=
  fun _ hx ↦ (d.hasFDerivAt_convexify xRef hx).continuousAt.continuousWithinAt

/-- Any `DcFun Set.univ` has locally Lipschitz `val` at every point. -/
theorem isLocallyLipschitzAt_val_univ (d : DcFun (Set.univ : Set E)) (x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt d.val x := by
  have hf₁ : VariationalAnalysis.IsLocallyLipschitzAt d.f₁ x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt d.f₁_convex
      (d.f₁_diff x (mem_univ x)).continuousAt
  have hf₂ : VariationalAnalysis.IsLocallyLipschitzAt d.f₂ x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt d.f₂_convex
      (d.f₂_diff x (mem_univ x)).continuousAt
  have hsum : d.val = d.f₁ + -d.f₂ := by ext y; simp [val_apply, sub_eq_add_neg]
  rw [hsum]
  exact hf₁.add hf₂.neg

/-- Any `DcFun Set.univ` has locally Lipschitz `convexify xRef` at every point. -/
theorem isLocallyLipschitzAt_convexify_univ (d : DcFun (Set.univ : Set E)) (xRef x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt (d.convexify xRef) x :=
  VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
    (d.convexOn_convexify xRef) (d.hasFDerivAt_convexify xRef (mem_univ x)).continuousAt

end
end DcFun

/-- Local Lipschitz continuity pulls back along `WithLp.toLp 2 : E × ℝ → WithLp 2 (E × ℝ)`. -/
theorem isLocallyLipschitzAt_comp_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : WithLp 2 (E × ℝ) → ℝ} {p : E × ℝ}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f (WithLp.toLp 2 p)) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun q : E × ℝ ↦ f (WithLp.toLp 2 q)) p := by
  let L : (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap
  have hL : ∀ q : E × ℝ, L q = WithLp.toLp 2 q := fun _ ↦ rfl
  rcases VariationalAnalysis.isLocallyLipschitzAt_iff.1 hf with ⟨K, hK⟩
  rcases VariationalAnalysis.isLocallyLipschitzWithAt_iff.1 hK with ⟨hK0, U, hU, hlip⟩
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.2 ⟨K * ‖L‖,
    VariationalAnalysis.isLocallyLipschitzWithAt_iff.2 ⟨mul_nonneg hK0 (norm_nonneg L),
      L ⁻¹' U, L.continuous.continuousAt.preimage_mem_nhds (by simpa [hL] using hU),
      fun y hy z hz ↦ ?_⟩⟩
  calc |f (WithLp.toLp 2 y) - f (WithLp.toLp 2 z)|
      ≤ K * ‖L y - L z‖ := by simpa [hL] using hlip (L y) hy (L z) hz
    _ = K * ‖L (y - z)‖ := by rw [← map_sub]
    _ ≤ K * (‖L‖ * ‖y - z‖) := mul_le_mul_of_nonneg_left (L.le_opNorm (y - z)) hK0
    _ = (K * ‖L‖) * ‖y - z‖ := (mul_assoc K ‖L‖ ‖y - z‖).symm

/-- A DC-decomposable constraint set (Definition 1, `def:DC_decomposable`)
`{x | (∀ i, ineq i x ≤ 0) ∧ (∀ j, eqLin j x + eqConst j = 0)}`, where each inequality component
is a `C^1` DC function and each equality component is affine. -/
structure DcSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ιIneq ιEq : Type*) where
  /-- DC-decomposable inequality constraint functions `f(x) ≤ 0`. -/
  ineq : ιIneq → DcFun (Set.univ : Set E)
  /-- Linear part of affine equality constraints `g(x) = eqLin(x) + eqConst = 0`. -/
  eqLin : ιEq → StrongDual ℝ E
  /-- Constant part of affine equality constraints. -/
  eqConst : ιEq → ℝ

namespace DcSet

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ιIneq ιEq : Type*}

/-- Underlying set `\{x \mid f(x) \le 0,\; g(x) = 0\}`. -/
def toSet (S : DcSet (E := E) ιIneq ιEq) : Set E :=
  { x | (∀ i, (S.ineq i).val x ≤ 0) ∧ (∀ j, S.eqLin j x + S.eqConst j = 0) }

theorem toSet_def (S : DcSet (E := E) ιIneq ιEq) :
    S.toSet = { x | (∀ i, (S.ineq i).val x ≤ 0) ∧ (∀ j, S.eqLin j x + S.eqConst j = 0) } := by
  rfl

@[simp, grind =] theorem mem_toSet_iff (S : DcSet (E := E) ιIneq ιEq) {x : E} :
    x ∈ S.toSet ↔ (∀ i, (S.ineq i).val x ≤ 0) ∧ (∀ j, S.eqLin j x + S.eqConst j = 0) := by
  rw [toSet_def]; rfl

/-- Convexified constraint set `\overline{\mathcal{X}}(x^\star)` at reference point `x^\star`
(Definition 1, `def:DC_decomposable`). -/
def convexify (S : DcSet (E := E) ιIneq ιEq) (xRef : E) : Set E :=
  { x | (∀ i, (S.ineq i).convexify xRef x ≤ 0) ∧ (∀ j, S.eqLin j x + S.eqConst j = 0) }

theorem convexify_def (S : DcSet (E := E) ιIneq ιEq) (xRef : E) :
    S.convexify xRef =
      { x | (∀ i, (S.ineq i).convexify xRef x ≤ 0) ∧ (∀ j, S.eqLin j x + S.eqConst j = 0) } := by
  rfl

@[simp, grind =] theorem mem_convexify_iff (S : DcSet (E := E) ιIneq ιEq) {xRef x : E} :
    x ∈ S.convexify xRef ↔
      (∀ i, (S.ineq i).convexify xRef x ≤ 0) ∧ (∀ j, S.eqLin j x + S.eqConst j = 0) := by
  rw [convexify_def]; rfl

theorem convexify_subset (S : DcSet (E := E) ιIneq ιEq) (xRef : E) :
    S.convexify xRef ⊆ S.toSet := fun _ ⟨hineq, heq⟩ ↦
  ⟨fun i ↦ ((S.ineq i).val_le_convexify (mem_univ xRef) (mem_univ _)).trans (hineq i), heq⟩

theorem mem_convexify_self_iff (S : DcSet (E := E) ιIneq ιEq) {xRef : E} :
    xRef ∈ S.convexify xRef ↔ xRef ∈ S.toSet := by
  simp [mem_convexify_iff, mem_toSet_iff]

theorem convex_convexify (S : DcSet (E := E) ιIneq ιEq) (xRef : E) :
    Convex ℝ (S.convexify xRef) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hcv := (S.ineq i).convexOn_convexify xRef
    have hle := hcv.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hle
    exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha)
      (mul_le_mul_of_nonneg_left (hy.1 i) hb) |>.trans_eq (by rw [mul_zero, mul_zero, add_zero]))
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hx0 : S.eqLin j x = -S.eqConst j := eq_neg_of_add_eq_zero_left (hx.2 j)
    have hy0 : S.eqLin j y = -S.eqConst j := eq_neg_of_add_eq_zero_left (hy.2 j)
    rw [hx0, hy0]
    calc a * -S.eqConst j + b * -S.eqConst j + S.eqConst j
        = (1 - (a + b)) * S.eqConst j := by ring
      _ = 0 := by rw [hab, sub_self, zero_mul]

end
end DcSet

/-- General Optimal Path Parameterization (GOPP) program (`problem:general`) with `C^1`
DC-decomposable objective and constraint functions and DC-decomposable boundary sets. -/
structure GoppProgram (d N : ℕ) (ιf : Fin N → Type*) (ιh : Fin N → Type*)
    (ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*) where
  /-- Stage linear dynamics matrix `A_k`. -/
  dynMat : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  /-- Stage control input vector `b_k`. -/
  dynVec : Fin N → EuclideanSpace ℝ (Fin d)
  /-- DC-decomposable stage cost `L_k(x_k, u_k)`. -/
  stageCostDc : Fin N → DcFun (Set.univ : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
  /-- DC-decomposable terminal cost `Φ(x_N)`. -/
  termCostDc : DcFun (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
  /-- DC-decomposable stage state constraint functions `f_k(x_k)`. -/
  stateConDc : (k : Fin N) → ιf k → DcFun (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
  /-- DC-decomposable mixed state-control constraint functions `h_k(x_k, u_k)`. -/
  mixConDc : (k : Fin N) → ιh k →
    DcFun (Set.univ : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
  /-- DC-decomposable initial state set `X_0`. -/
  initDcSet : DcSet (E := EuclideanSpace ℝ (Fin d)) ιX0Ineq ιX0Eq
  /-- DC-decomposable terminal state set `X_f`. -/
  termDcSet : DcSet (E := EuclideanSpace ℝ (Fin d)) ιXfIneq ιXfEq

namespace GoppProgram

section
variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}

/-- Embed a `GoppProgram` into an `OppProgram`. -/
def toOppProgram (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) :
    OppProgram d N ιf ιh where
  dynMat := G.dynMat
  dynVec := G.dynVec
  stageCost k x u := (G.stageCostDc k).val (WithLp.toLp 2 (x, u))
  termCost x := G.termCostDc.val x
  stateCon k x i := (G.stateConDc k i).val x
  mixCon k x u j := (G.mixConDc k j).val (WithLp.toLp 2 (x, u))
  initSet := G.initDcSet.toSet
  termSet := G.termDcSet.toSet

@[simp] theorem toOppProgram_dynMat (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) :
    G.toOppProgram.dynMat = G.dynMat := by rfl

@[simp] theorem toOppProgram_dynVec (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) :
    G.toOppProgram.dynVec = G.dynVec := by rfl

@[simp] theorem toOppProgram_stageCost (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (k : Fin N) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    G.toOppProgram.stageCost k x u = (G.stageCostDc k).val (WithLp.toLp 2 (x, u)) := by rfl

@[simp] theorem toOppProgram_termCost (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (x : EuclideanSpace ℝ (Fin d)) :
    G.toOppProgram.termCost x = G.termCostDc.val x := by rfl

@[simp] theorem toOppProgram_stateCon (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (k : Fin N) (x : EuclideanSpace ℝ (Fin d)) (i : ιf k) :
    G.toOppProgram.stateCon k x i = (G.stateConDc k i).val x := by rfl

@[simp] theorem toOppProgram_mixCon (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (k : Fin N) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (j : ιh k) :
    G.toOppProgram.mixCon k x u j = (G.mixConDc k j).val (WithLp.toLp 2 (x, u)) := by rfl

@[simp] theorem toOppProgram_initSet (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) :
    G.toOppProgram.initSet = G.initDcSet.toSet := by rfl

@[simp] theorem toOppProgram_termSet (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) :
    G.toOppProgram.termSet = G.termDcSet.toSet := by rfl

end
end GoppProgram

/-- General Optimal Path Parameterization (GOPP, Problem 2 `problem:general`): a DC-decomposable
`GoppProgram` whose underlying `OppProgram` satisfies `HasSmoothCompactAssumptions`. -/
def IsGOPP {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) : Prop :=
  HasSmoothCompactAssumptions G.toOppProgram

theorem isGOPP_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) :
    IsGOPP G = HasSmoothCompactAssumptions G.toOppProgram := by rfl

@[simp, grind =] theorem isGOPP_iff {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq} :
    IsGOPP G ↔ HasSmoothCompactAssumptions G.toOppProgram := Iff.rfl

/-- Since `C^1` DC functions are automatically locally Lipschitz, `IsGOPP G` holds whenever the
boundary sets and stage constraint sets of `G` are compact. -/
theorem isGOPP_of_compact {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (hinit : IsCompact G.initDcSet.toSet)
    (hterm : IsCompact G.termDcSet.toSet)
    (hstage : ∀ k : Fin N, IsCompact { p : EuclideanSpace ℝ (Fin d) × ℝ |
      (∀ i : ιf k, (G.stateConDc k i).val p.1 ≤ 0) ∧
        (∀ j : ιh k, (G.mixConDc k j).val (WithLp.toLp 2 (p.1, p.2)) ≤ 0) }) :
    IsGOPP G :=
  { stageCost_locLip := fun k p ↦
      isLocallyLipschitzAt_comp_toLp ((G.stageCostDc k).isLocallyLipschitzAt_val_univ
        (WithLp.toLp 2 p))
    termCost_locLip := fun x ↦ G.termCostDc.isLocallyLipschitzAt_val_univ x
    stateCon_locLip := fun k i x ↦ (G.stateConDc k i).isLocallyLipschitzAt_val_univ x
    mixCon_locLip := fun k j p ↦
      isLocallyLipschitzAt_comp_toLp ((G.mixConDc k j).isLocallyLipschitzAt_val_univ
        (WithLp.toLp 2 p))
    initSet_compact := hinit
    termSet_compact := hterm
    stageSet_compact := hstage }

end AssumptionsAndProblems

end Papers.arxiv_2605_19089
