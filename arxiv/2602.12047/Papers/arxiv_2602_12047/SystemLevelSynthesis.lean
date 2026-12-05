module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anutam Srinivasan, Antoine Leeman, Glen
   Chou, "Safety Beyond the Training Data: Robust Out-of-Distribution MPC via Conformalized
   System Level Synthesis", arXiv:2602.12047 (v1), https://arxiv.org/abs/2602.12047. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2602_12047.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# System Level Synthesis Tubes, Constraint Tightening, Baselines, and Cost Functionals

Linear time-varying and linearized nonlinear System Level Synthesis (SLS) disturbance-feedback
controllers, affine feasibility recurrences, closed-loop response exactness, reachable state and
control tubes, nonlinear constraint tightenings, baseline MPC formulations, and Frobenius, LQR, and
active uncertainty reduction cost functionals for `arXiv:2602.12047v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_12047.ltvStep`, `Papers.arxiv_2602_12047.ltvAffineStep`,
  `Papers.arxiv_2602_12047.IsNominalLTVTrajectory`,
  `Papers.arxiv_2602_12047.IsNominalTrajectory`: LTV and nonlinear nominal trajectory dynamics.
- `Papers.arxiv_2602_12047.slsControlResponse`, `Papers.arxiv_2602_12047.slsStateResponse`,
  `Papers.arxiv_2602_12047.SatisfiesSLSAffine`,
  `Papers.arxiv_2602_12047.slsPropagatedStateMap`: causal SLS disturbance-feedback maps, affine
  feasibility conditions, unique strictly lower-triangular propagation, and closed-loop exactness.
- `Papers.arxiv_2602_12047.slsStateTube`, `Papers.arxiv_2602_12047.slsControlTube`,
  `Papers.arxiv_2602_12047.slsJointTube`: reachable tubes, Minkowski-sum representations, step-0
  singletons, boundedness, and explicit Euclidean diameter bounds.
- `Papers.arxiv_2602_12047.concatTighteningNorm`,
  `Papers.arxiv_2602_12047.summedTighteningNorm`,
  `Papers.arxiv_2602_12047.SatisfiesConcatTightening`,
  `Papers.arxiv_2602_12047.SatisfiesSummedTightening`: concatenated and exact dual-norm
  constraint tightenings, separable coincidence, $\sqrt{2}$ bridge, and tube constraint safety.
- `Papers.arxiv_2602_12047.SatisfiesVanillaMPC`, `Papers.arxiv_2602_12047.SatisfiesCPBallMPC`,
  `Papers.arxiv_2602_12047.slsTubeSurrogateCost`, `Papers.arxiv_2602_12047.lqrStageCost`,
  `Papers.arxiv_2602_12047.lqrTerminalCost`, `Papers.arxiv_2602_12047.activeUncertaintyCost`:
  baseline MPC constraint sets and Frobenius, LQR, and active uncertainty objective functionals.

## Source correspondence

In `l4dc2026-sample.tex` (`arXiv:2602.12047v1`):
- `\label{eq:ltv_dynamics}`, `\label{eq:sls_affine}`: `ltvStep`, `IsNominalLTVTrajectory`,
  `slsControlResponse`, `slsStateResponse`, `SatisfiesSLSAffine`,
  `slsStateResponse_succ_eq_ltvStep`.
- `\label{eq:sls_tubes}`: `slsStateTube`, `slsControlTube`, `slsJointTube`,
  `slsStateTube_eq_minkowskiSum`, `slsControlTube_eq_minkowskiSum`, `diam_slsJointTube_le`.
- `\label{eq:nonlinear_constraint}`, `\label{eq:SLC_nonlinear}`: `IsNominalTrajectory`,
  `concatTighteningNorm`, `summedTighteningNorm`, `SatisfiesNonlinearSLSMPC`,
  `slsResponse_mem_feasibleSet_of_summedTightening`.
- `\label{app:probs}`,
  `\label{eq:active_cost}`: `SatisfiesVanillaMPC`, `SatisfiesCPBallMPC`, `slsTubeSurrogateCost`,
  `lqrStageCost`, `lqrTerminalCost`, `activeUncertaintyCost`.

## Formalization notes

For coupled state-control constraints sharing a common disturbance vector
$\xi_j \in \mathcal{B}^{n_x}$, the exact dual-norm supremum of
$\langle g_x, \Phi^x_{k,j}\xi_j\rangle + \langle g_u, \Phi^u_{k,j}\xi_j\rangle$ is
`summedTighteningNorm` $\|(\Phi^x_{k,j})^\top g_x + (\Phi^u_{k,j})^\top g_u\|_2$, which agrees with
`concatTighteningNorm` on pure-state or pure-control constraints and is bounded above by $\sqrt{2}$
times `concatTighteningNorm` in general; see `Papers/arxiv_2602_12047/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Matrix Metric Real Set WithLp
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2602_12047

/-! ### 1. LTV dynamics, nominal trajectories, and causal SLS responses -/

/-- One-step uncertain linear time-varying (LTV) transition $x_{k+1} = A x + B u + E \xi$. -/
def ltvStep {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin nx) ℝ) (x : StateVec nx) (u : ControlVec nu)
    (ξ : StateVec nx) : StateVec nx :=
  A.toEuclideanLin x + B.toEuclideanLin u + E.toEuclideanLin ξ

theorem ltvStep_def {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin nx) ℝ) (x : StateVec nx) (u : ControlVec nu) (ξ : StateVec nx) :
    ltvStep A B E x u ξ = A.toEuclideanLin x + B.toEuclideanLin u + E.toEuclideanLin ξ := rfl

/-- One-step affine LTV transition $x_{k+1} = A x + B u + c + E \xi$. -/
def ltvAffineStep {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (c : StateVec nx) (E : Matrix (Fin nx) (Fin nx) ℝ) (x : StateVec nx) (u : ControlVec nu)
    (ξ : StateVec nx) : StateVec nx :=
  A.toEuclideanLin x + B.toEuclideanLin u + c + E.toEuclideanLin ξ

theorem ltvAffineStep_def {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (c : StateVec nx) (E : Matrix (Fin nx) (Fin nx) ℝ)
    (x : StateVec nx) (u : ControlVec nu) (ξ : StateVec nx) :
    ltvAffineStep A B c E x u ξ =
      A.toEuclideanLin x + B.toEuclideanLin u + c + E.toEuclideanLin ξ := rfl

@[simp, grind =]
theorem ltvAffineStep_zero {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (E : Matrix (Fin nx) (Fin nx) ℝ)
    (x : StateVec nx) (u : ControlVec nu) (ξ : StateVec nx) :
    ltvAffineStep A B 0 E x u ξ = ltvStep A B E x u ξ := by simp [ltvAffineStep_def, ltvStep_def]

/-- Centered Taylor-linearization form of `ltvAffineStep` around `(z, v)` when
$c = z^+ - A z - B v$. -/
theorem ltvAffineStep_eq_add_deviation {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (E : Matrix (Fin nx) (Fin nx) ℝ)
    (z zNext x : StateVec nx) (v u : ControlVec nu) (ξ : StateVec nx) :
    ltvAffineStep A B (zNext - A.toEuclideanLin z - B.toEuclideanLin v) E x u ξ =
      zNext + A.toEuclideanLin (x - z) + B.toEuclideanLin (u - v) + E.toEuclideanLin ξ := by
  simp only [ltvAffineStep_def, map_sub]; abel

/-- Nominal disturbance-free LTV trajectory condition $z_{k+1} = A_k z_k + B_k v_k$. -/
def IsNominalLTVTrajectory {T nx nu : ℕ} (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ) (z : Fin (T + 1) → StateVec nx)
    (v : Fin T → ControlVec nu) : Prop :=
  ∀ k : Fin T, z k.succ = (A k).toEuclideanLin (z k.castSucc) + (B k).toEuclideanLin (v k)

@[simp]
theorem isNominalLTVTrajectory_iff {T nx nu : ℕ} {A : Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    {B : Fin T → Matrix (Fin nx) (Fin nu) ℝ} {z : Fin (T + 1) → StateVec nx}
    {v : Fin T → ControlVec nu} :
    IsNominalLTVTrajectory A B z v ↔
      ∀ k : Fin T,
        z k.succ = (A k).toEuclideanLin (z k.castSucc) + (B k).toEuclideanLin (v k) := Iff.rfl

/-- Nominal trajectory feasibility $z_0 = x_0$ and $z_{k+1} = \hat f(z_k, v_k)$ over `Fin T`. -/
def IsNominalTrajectory {T nx nu : ℕ} (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu) : Prop :=
  (∀ h : 0 < T, z ⟨0, h⟩ = x₀) ∧
    ∀ k : ℕ, ∀ hk : k + 1 < T,
      z ⟨k + 1, hk⟩ = fHat (z ⟨k, Nat.lt_of_succ_lt hk⟩) (v ⟨k, Nat.lt_of_succ_lt hk⟩)

@[simp]
theorem isNominalTrajectory_iff {T nx nu : ℕ} {fHat : StateVec nx → ControlVec nu → StateVec nx}
    {x₀ : StateVec nx} {z : Fin T → StateVec nx} {v : Fin T → ControlVec nu} :
    IsNominalTrajectory fHat x₀ z v ↔
      (∀ h : 0 < T, z ⟨0, h⟩ = x₀) ∧
        ∀ k : ℕ, ∀ hk : k + 1 < T,
          z ⟨k + 1, hk⟩ = fHat (z ⟨k, Nat.lt_of_succ_lt hk⟩) (v ⟨k, Nat.lt_of_succ_lt hk⟩) :=
  Iff.rfl

/-- Strictly causal SLS disturbance-feedback control law
$u_k = v_k + \sum_{j < k} \Phi^u_{k, j} \xi_j$. -/
def slsControlResponse {T nx nu : ℕ} (v : Fin T → ControlVec nu)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) (ξ : Fin T → StateVec nx)
    (k : Fin T) : ControlVec nu :=
  v k + ∑ j ∈ Finset.univ.filter (· < k), (Φu k j).toEuclideanLin (ξ j)

theorem slsControlResponse_def {T nx nu : ℕ} (v : Fin T → ControlVec nu)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) (ξ : Fin T → StateVec nx) (k : Fin T) :
    slsControlResponse v Φu ξ k =
      v k + ∑ j ∈ Finset.univ.filter (· < k), (Φu k j).toEuclideanLin (ξ j) := rfl

/-- Strictly causal SLS closed-loop state response
$x_k = z_k + \sum_{j < k} \Phi^x_{k, j} \xi_j$. -/
def slsStateResponse {T nx : ℕ} (z : Fin T → StateVec nx)
    (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ) (ξ : Fin T → StateVec nx)
    (k : Fin T) : StateVec nx :=
  z k + ∑ j ∈ Finset.univ.filter (· < k), (Φx k j).toEuclideanLin (ξ j)

theorem slsStateResponse_def {T nx : ℕ} (z : Fin T → StateVec nx)
    (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ) (ξ : Fin T → StateVec nx) (k : Fin T) :
    slsStateResponse z Φx ξ k =
      z k + ∑ j ∈ Finset.univ.filter (· < k), (Φx k j).toEuclideanLin (ξ j) := rfl

/-- At initial index $k = 0$, `slsControlResponse` equals the nominal input `v ⟨0, hT⟩`. -/
@[simp, grind =]
theorem slsControlResponse_zero {T nx nu : ℕ} (v : Fin T → ControlVec nu)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) (ξ : Fin T → StateVec nx) (hT : 0 < T) :
    slsControlResponse v Φu ξ ⟨0, hT⟩ = v ⟨0, hT⟩ := by
  have hemp : Finset.univ.filter (· < (⟨0, hT⟩ : Fin T)) = ∅ := by ext j; simp [Fin.lt_def]
  simp [slsControlResponse_def, hemp]

/-- At initial index $k = 0$, `slsStateResponse` equals the nominal state `z ⟨0, hT⟩`. -/
@[simp, grind =]
theorem slsStateResponse_zero {T nx : ℕ} (z : Fin T → StateVec nx)
    (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ) (ξ : Fin T → StateVec nx) (hT : 0 < T) :
    slsStateResponse z Φx ξ ⟨0, hT⟩ = z ⟨0, hT⟩ := by
  have hemp : Finset.univ.filter (· < (⟨0, hT⟩ : Fin T)) = ∅ := by ext j; simp [Fin.lt_def]
  simp [slsStateResponse_def, hemp]

/-- Strict causality of `slsControlResponse`: `u_k` depends only on `ξ j` for `j < k`. -/
theorem slsControlResponse_congr {T nx nu : ℕ} (v : Fin T → ControlVec nu)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) {ξ₁ ξ₂ : Fin T → StateVec nx}
    {k : Fin T} (hξ : ∀ j < k, ξ₁ j = ξ₂ j) :
    slsControlResponse v Φu ξ₁ k = slsControlResponse v Φu ξ₂ k := by
  rw [slsControlResponse_def, slsControlResponse_def]
  exact congrArg (v k + ·)
    (Finset.sum_congr rfl fun j hj ↦ by rw [hξ j (Finset.mem_filter.mp hj).2])

/-- Strict causality of `slsStateResponse`: `x_k` depends only on `ξ j` for `j < k`. -/
theorem slsStateResponse_congr {T nx : ℕ} (z : Fin T → StateVec nx)
    (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ) {ξ₁ ξ₂ : Fin T → StateVec nx}
    {k : Fin T} (hξ : ∀ j < k, ξ₁ j = ξ₂ j) :
    slsStateResponse z Φx ξ₁ k = slsStateResponse z Φx ξ₂ k := by
  rw [slsStateResponse_def, slsStateResponse_def]
  exact congrArg (z k + ·)
    (Finset.sum_congr rfl fun j hj ↦ by rw [hξ j (Finset.mem_filter.mp hj).2])

/-- System Level Synthesis affine subspace conditions $\Phi^x_{j+1, j} = E_j$ and
$\Phi^x_{k+1, j} = A_k \Phi^x_{k, j} + B_k \Phi^u_{k, j}$ for $j < k < T - 1$. -/
def SatisfiesSLSAffine {T nx nu : ℕ} (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ) (E : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  (∀ j : ℕ, ∀ hj : j + 1 < T,
    Φx ⟨j + 1, hj⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ = E ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
  (∀ j k : ℕ, ∀ hjk : j < k, ∀ hk : k + 1 < T,
    Φx ⟨k + 1, hk⟩ ⟨j, lt_trans hjk (Nat.lt_of_succ_lt hk)⟩ =
      A ⟨k, Nat.lt_of_succ_lt hk⟩ *
        Φx ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨j, lt_trans hjk (Nat.lt_of_succ_lt hk)⟩ +
      B ⟨k, Nat.lt_of_succ_lt hk⟩ *
        Φu ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨j, lt_trans hjk (Nat.lt_of_succ_lt hk)⟩)

@[simp]
theorem satisfiesSLSAffine_iff {T nx nu : ℕ} {A : Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    {B : Fin T → Matrix (Fin nx) (Fin nu) ℝ} {E : Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ} :
    SatisfiesSLSAffine A B E Φx Φu ↔
      (∀ j : ℕ, ∀ hj : j + 1 < T,
        Φx ⟨j + 1, hj⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ = E ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
      (∀ j k : ℕ, ∀ hjk : j < k, ∀ hk : k + 1 < T,
        Φx ⟨k + 1, hk⟩ ⟨j, lt_trans hjk (Nat.lt_of_succ_lt hk)⟩ =
          A ⟨k, Nat.lt_of_succ_lt hk⟩ *
            Φx ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨j, lt_trans hjk (Nat.lt_of_succ_lt hk)⟩ +
          B ⟨k, Nat.lt_of_succ_lt hk⟩ *
            Φu ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨j, lt_trans hjk (Nat.lt_of_succ_lt hk)⟩) := Iff.rfl

/-- Canonical strictly lower-triangular state-response matrix family $\Phi^x$ propagated recursively
from arbitrary dynamics $(A, B, E)$ and any feedback gain family $\Phi^u$. -/
def slsPropagatedStateMap {T nx nu : ℕ} (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ) (E : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) :
    Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ
  | ⟨0, _⟩, _ => 0
  | ⟨k + 1, hk⟩, j =>
    if k = j.1 then E j
    else if j.1 < k then
      let k' : Fin T := ⟨k, Nat.lt_of_succ_lt hk⟩
      A k' * slsPropagatedStateMap A B E Φu k' j + B k' * Φu k' j
    else 0
termination_by k _ => k.1

section SLSExactness

variable {T nx nu : ℕ}
variable (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
variable (E : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
variable (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
variable (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)

/-- Strict lower-triangularity of `slsPropagatedStateMap`: $\Phi^x_{k, j} = 0$ for all $k \le j$. -/
theorem slsPropagatedStateMap_eq_zero_of_le {k j : Fin T} (hkj : k ≤ j) :
    slsPropagatedStateMap A B E Φu k j = 0 := by
  rcases k with ⟨_ | m, hk⟩
  · simp [slsPropagatedStateMap]
  · have hmj : m < j.1 := Nat.lt_of_succ_le (Fin.le_def.mp hkj)
    simp [slsPropagatedStateMap, ne_of_lt hmj, not_lt_of_gt hmj]

/-- `slsPropagatedStateMap` satisfies `SatisfiesSLSAffine` for every $(A, B, E)$ and $\Phi^u$. -/
theorem satisfiesSLSAffine_slsPropagatedStateMap :
    SatisfiesSLSAffine A B E (slsPropagatedStateMap A B E Φu) Φu := by
  refine ⟨fun j hj ↦ by simp [slsPropagatedStateMap], fun j k hjk hk ↦ ?_⟩
  rw [slsPropagatedStateMap]
  simp [ne_of_gt hjk, hjk]

/-- For every $(A, B, E)$ and every disturbance-feedback map $\Phi^u$, there exists a unique
strictly lower-triangular state-response map $\Phi^x$ satisfying `SatisfiesSLSAffine A B E Φx Φu`.
-/
theorem existsUnique_satisfiesSLSAffine :
    ∃! Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ,
      (∀ k j : Fin T, k ≤ j → Φx k j = 0) ∧ SatisfiesSLSAffine A B E Φx Φu := by
  refine ⟨slsPropagatedStateMap A B E Φu,
    ⟨fun k j hkj ↦ slsPropagatedStateMap_eq_zero_of_le A B E Φu hkj,
      satisfiesSLSAffine_slsPropagatedStateMap A B E Φu⟩, ?_⟩
  rintro Φx' ⟨hlow, hdiag, hstep⟩
  funext ⟨k, hk⟩ j
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin T) ≤ j := Fin.le_def.mpr (Nat.zero_le _)
    rw [hlow _ _ h0, slsPropagatedStateMap_eq_zero_of_le A B E Φu h0]
  | succ m ih =>
    rcases lt_trichotomy m j.1 with hlt | heq | hgt
    · have hle : (⟨m + 1, hk⟩ : Fin T) ≤ j := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
      rw [hlow _ _ hle, slsPropagatedStateMap_eq_zero_of_le A B E Φu hle]
    · subst heq
      have hj_eq : (⟨j.1, Nat.lt_of_succ_lt hk⟩ : Fin T) = j := Fin.ext rfl
      have h1 := hdiag j.1 hk
      have h2 := (satisfiesSLSAffine_slsPropagatedStateMap A B E Φu).1 j.1 hk
      rw [hj_eq] at h1 h2; rw [h1, h2]
    · have hj_eq : (⟨j.1, lt_trans hgt (Nat.lt_of_succ_lt hk)⟩ : Fin T) = j := Fin.ext rfl
      have h1 := hstep j.1 m hgt hk
      have h2 := (satisfiesSLSAffine_slsPropagatedStateMap A B E Φu).2 j.1 m hgt hk
      rw [hj_eq] at h1 h2; rw [h1, h2, ih (Nat.lt_of_succ_lt hk)]

/-- Unconditional feasibility of `SatisfiesSLSAffine` for any $(A, B, E)$ and any $\Phi^u$. -/
theorem exists_satisfiesSLSAffine :
    ∃ Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ, SatisfiesSLSAffine A B E Φx Φu :=
  ⟨slsPropagatedStateMap A B E Φu, satisfiesSLSAffine_slsPropagatedStateMap A B E Φu⟩

end SLSExactness

section ClosedLoopRollout

variable {T nx nu : ℕ}
variable {A : Fin T → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin T → Matrix (Fin nx) (Fin nu) ℝ}
variable {E : Fin T → Matrix (Fin nx) (Fin nx) ℝ}
variable {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ}
variable {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ}

/-- Fundamental SLS deviation recurrence: under `SatisfiesSLSAffine A B E Φx Φu`, the state
deviation satisfies $x_{k+1} - z_{k+1} = A_k (x_k - z_k) + B_k (u_k - v_k) + E_k \xi_k$. -/
theorem slsStateResponse_sub_nominal_succ (hSLS : SatisfiesSLSAffine A B E Φx Φu)
    (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu) (ξ : Fin T → StateVec nx)
    (k : ℕ) (hk : k + 1 < T) :
    slsStateResponse z Φx ξ ⟨k + 1, hk⟩ - z ⟨k + 1, hk⟩ =
      (A ⟨k, Nat.lt_of_succ_lt hk⟩).toEuclideanLin
        (slsStateResponse z Φx ξ ⟨k, Nat.lt_of_succ_lt hk⟩ - z ⟨k, Nat.lt_of_succ_lt hk⟩) +
      (B ⟨k, Nat.lt_of_succ_lt hk⟩).toEuclideanLin
        (slsControlResponse v Φu ξ ⟨k, Nat.lt_of_succ_lt hk⟩ - v ⟨k, Nat.lt_of_succ_lt hk⟩) +
      (E ⟨k, Nat.lt_of_succ_lt hk⟩).toEuclideanLin (ξ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  let k' : Fin T := ⟨k, Nat.lt_of_succ_lt hk⟩
  let k1 : Fin T := ⟨k + 1, hk⟩
  have hfilter : Finset.univ.filter (· < k1) = insert k' (Finset.univ.filter (· < k')) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, k', k1]
    omega
  have hnotmem : k' ∉ Finset.univ.filter (· < k') := by simp
  have hsum :
      ∑ j ∈ Finset.univ.filter (· < k'), (Φx k1 j).toEuclideanLin (ξ j) =
        (A k').toEuclideanLin (∑ j ∈ Finset.univ.filter (· < k'), (Φx k' j).toEuclideanLin (ξ j)) +
        (B k').toEuclideanLin
          (∑ j ∈ Finset.univ.filter (· < k'), (Φu k' j).toEuclideanLin (ξ j)) := by
    rw [map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j.1 < k := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
    have hstep := hSLS.2 j.1 k hjk hk
    have hj_eq : (⟨j.1, lt_trans hjk (Nat.lt_of_succ_lt hk)⟩ : Fin T) = j := Fin.ext rfl
    rw [hj_eq] at hstep
    rw [hstep, map_add, LinearMap.add_apply, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [slsStateResponse_def, slsControlResponse_def, add_sub_cancel_left]
  change ∑ j ∈ Finset.univ.filter (· < k1), (Φx k1 j).toEuclideanLin (ξ j) = _
  rw [hfilter, Finset.sum_insert hnotmem, hSLS.1 k hk, hsum]
  abel

/-- Closed-loop LTV exactness: when $z_{k+1} = A_k z_k + B_k v_k$ and `SatisfiesSLSAffine` holds,
`(slsStateResponse, slsControlResponse)` evolves under `ltvStep`. -/
theorem slsStateResponse_succ_eq_ltvStep (hSLS : SatisfiesSLSAffine A B E Φx Φu)
    {z : Fin T → StateVec nx} {v : Fin T → ControlVec nu} (ξ : Fin T → StateVec nx)
    {k : ℕ} (hk : k + 1 < T)
    (hnom : z ⟨k + 1, hk⟩ =
      (A ⟨k, Nat.lt_of_succ_lt hk⟩).toEuclideanLin (z ⟨k, Nat.lt_of_succ_lt hk⟩) +
      (B ⟨k, Nat.lt_of_succ_lt hk⟩).toEuclideanLin (v ⟨k, Nat.lt_of_succ_lt hk⟩)) :
    slsStateResponse z Φx ξ ⟨k + 1, hk⟩ =
      ltvStep (A ⟨k, Nat.lt_of_succ_lt hk⟩) (B ⟨k, Nat.lt_of_succ_lt hk⟩)
        (E ⟨k, Nat.lt_of_succ_lt hk⟩) (slsStateResponse z Φx ξ ⟨k, Nat.lt_of_succ_lt hk⟩)
        (slsControlResponse v Φu ξ ⟨k, Nat.lt_of_succ_lt hk⟩) (ξ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  have hdev := slsStateResponse_sub_nominal_succ hSLS z v ξ k hk
  rw [sub_eq_iff_eq_add.mp hdev, hnom, ltvStep_def, map_sub, map_sub]
  abel

/-- Closed-loop affine LTV exactness: when $z_{k+1} = A_k z_k + B_k v_k + c_k$ and
`SatisfiesSLSAffine` holds, `(slsStateResponse, slsControlResponse)` evolves under `ltvAffineStep`.
-/
theorem slsStateResponse_succ_eq_ltvAffineStep (hSLS : SatisfiesSLSAffine A B E Φx Φu)
    {z : Fin T → StateVec nx} {v : Fin T → ControlVec nu} {c : Fin T → StateVec nx}
    (ξ : Fin T → StateVec nx) {k : ℕ} (hk : k + 1 < T)
    (hnom : z ⟨k + 1, hk⟩ =
      (A ⟨k, Nat.lt_of_succ_lt hk⟩).toEuclideanLin (z ⟨k, Nat.lt_of_succ_lt hk⟩) +
      (B ⟨k, Nat.lt_of_succ_lt hk⟩).toEuclideanLin (v ⟨k, Nat.lt_of_succ_lt hk⟩) +
      c ⟨k, Nat.lt_of_succ_lt hk⟩) :
    slsStateResponse z Φx ξ ⟨k + 1, hk⟩ =
      ltvAffineStep (A ⟨k, Nat.lt_of_succ_lt hk⟩) (B ⟨k, Nat.lt_of_succ_lt hk⟩)
        (c ⟨k, Nat.lt_of_succ_lt hk⟩) (E ⟨k, Nat.lt_of_succ_lt hk⟩)
        (slsStateResponse z Φx ξ ⟨k, Nat.lt_of_succ_lt hk⟩)
        (slsControlResponse v Φu ξ ⟨k, Nat.lt_of_succ_lt hk⟩) (ξ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  have hdev := slsStateResponse_sub_nominal_succ hSLS z v ξ k hk
  rw [sub_eq_iff_eq_add.mp hdev, hnom, ltvAffineStep_def, map_sub, map_sub]
  abel

/-- Converse closed-loop realization theorem: any trajectory `x` initialized at `x_0 = z_0` and
driven by $x_{k+1} = z_{k+1} + A_k (x_k - z_k) + B_k (u_k - v_k) + E_k \xi_k$ under causal feedback
`u_k = slsControlResponse v Φu ξ k` equals `slsStateResponse z Φx ξ k` for all `k : Fin T`. -/
theorem eq_slsStateResponse_of_affine_rollout (hSLS : SatisfiesSLSAffine A B E Φx Φu)
    {x z : Fin T → StateVec nx} {v : Fin T → ControlVec nu} {ξ : Fin T → StateVec nx}
    (h0 : ∀ hT : 0 < T, x ⟨0, hT⟩ = z ⟨0, hT⟩)
    (hstep : ∀ k : ℕ, ∀ hk : k + 1 < T,
      x ⟨k + 1, hk⟩ = z ⟨k + 1, hk⟩ +
        (A ⟨k, Nat.lt_of_succ_lt hk⟩).toEuclideanLin
          (x ⟨k, Nat.lt_of_succ_lt hk⟩ - z ⟨k, Nat.lt_of_succ_lt hk⟩) +
        (B ⟨k, Nat.lt_of_succ_lt hk⟩).toEuclideanLin
          (slsControlResponse v Φu ξ ⟨k, Nat.lt_of_succ_lt hk⟩ - v ⟨k, Nat.lt_of_succ_lt hk⟩) +
        (E ⟨k, Nat.lt_of_succ_lt hk⟩).toEuclideanLin (ξ ⟨k, Nat.lt_of_succ_lt hk⟩))
    (k : Fin T) :
    x k = slsStateResponse z Φx ξ k := by
  rcases k with ⟨n, hn⟩
  induction n with
  | zero => rw [h0 hn, slsStateResponse_zero z Φx ξ hn]
  | succ m ih =>
    have hm := Nat.lt_of_succ_lt hn
    have hdev := slsStateResponse_sub_nominal_succ hSLS z v ξ m hn
    rw [hstep m hn, ih hm, sub_eq_iff_eq_add.mp hdev]
    abel

end ClosedLoopRollout

/-! ### 2. SLS reachable tubes, Minkowski sums, and diameter bounds -/

/-- Closed-loop reachable state tube $\mathcal{R}^x_k$ at step $k$ under unit-ball disturbances. -/
def slsStateTube {T nx : ℕ} (z : Fin T → StateVec nx)
    (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ) (k : Fin T) : Set (StateVec nx) :=
  {x | ∃ ξ : Fin T → StateVec nx, (∀ j < k, ξ j ∈ unitBall nx) ∧ x = slsStateResponse z Φx ξ k}

@[simp]
theorem mem_slsStateTube_iff {T nx : ℕ} {z : Fin T → StateVec nx}
    {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ} {k : Fin T} {x : StateVec nx} :
    x ∈ slsStateTube z Φx k ↔
      ∃ ξ : Fin T → StateVec nx, (∀ j < k, ξ j ∈ unitBall nx) ∧ x = slsStateResponse z Φx ξ k :=
  Iff.rfl

/-- Closed-loop reachable control tube $\mathcal{R}^u_k$ at step $k$ under unit-ball disturbances.
-/
def slsControlTube {T nx nu : ℕ} (v : Fin T → ControlVec nu)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) (k : Fin T) : Set (ControlVec nu) :=
  {u | ∃ ξ : Fin T → StateVec nx, (∀ j < k, ξ j ∈ unitBall nx) ∧ u = slsControlResponse v Φu ξ k}

@[simp]
theorem mem_slsControlTube_iff {T nx nu : ℕ} {v : Fin T → ControlVec nu}
    {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ} {k : Fin T} {u : ControlVec nu} :
    u ∈ slsControlTube v Φu k ↔
      ∃ ξ : Fin T → StateVec nx, (∀ j < k, ξ j ∈ unitBall nx) ∧ u = slsControlResponse v Φu ξ k :=
  Iff.rfl

/-- Joint state-control reachable tube $\mathcal{R}_k = \mathcal{R}^x_k \times \mathcal{R}^u_k$ in
`JointVec nx nu`. -/
def slsJointTube {T nx nu : ℕ} (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) (k : Fin T) : Set (JointVec nx nu) :=
  {p | (ofLp p).1 ∈ slsStateTube z Φx k ∧ (ofLp p).2 ∈ slsControlTube v Φu k}

@[simp]
theorem mem_slsJointTube_iff {T nx nu : ℕ} {z : Fin T → StateVec nx} {v : Fin T → ControlVec nu}
    {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ} {k : Fin T} {p : JointVec nx nu} :
    p ∈ slsJointTube z v Φx Φu k ↔
      (ofLp p).1 ∈ slsStateTube z Φx k ∧ (ofLp p).2 ∈ slsControlTube v Φu k := Iff.rfl

@[grind =]
theorem toJointVec_mem_slsJointTube_iff {T nx nu : ℕ} {z : Fin T → StateVec nx}
    {v : Fin T → ControlVec nu} {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ} {k : Fin T}
    {x : StateVec nx} {u : ControlVec nu} :
    toJointVec x u ∈ slsJointTube z v Φx Φu k ↔
      x ∈ slsStateTube z Φx k ∧ u ∈ slsControlTube v Φu k := Iff.rfl

private lemma mem_finset_sum_set {ι E : Type*} [AddCommMonoid E] (s : Finset ι) (S : ι → Set E)
    (y : E) :
    y ∈ ∑ j ∈ s, S j ↔ ∃ w : ι → E, (∀ j ∈ s, w j ∈ S j) ∧ ∑ j ∈ s, w j = y := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and]
    exact ⟨fun hy ↦ ⟨fun _ ↦ 0, hy.symm⟩, fun ⟨_, hw⟩ ↦ hw.symm⟩
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨w', hw', rfl⟩ := (ih v).mp hv
      refine ⟨Function.update w' a u, fun j hj ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjt
        · simpa using hu
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hjt ha)]; exact hw' j hjt
      · rw [Finset.sum_insert ha, Function.update_self]
        exact congrArg (u + ·) (Finset.sum_congr rfl fun j hj ↦
          Function.update_of_ne (ne_of_mem_of_not_mem hj ha) _ _)
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w a, hw a (Finset.mem_insert_self a t), ∑ j ∈ t, w j, ?_, (Finset.sum_insert ha).symm⟩
      exact (ih _).mpr ⟨w, fun j hj ↦ hw j (Finset.mem_insert_of_mem hj), rfl⟩

private lemma causal_tube_eq_minkowskiSum {T nx : ℕ} {E : Type*} [AddCommMonoid E] (c : E)
    (L : Fin T → StateVec nx → E) (k : Fin T) :
    {y | ∃ ξ : Fin T → StateVec nx,
      (∀ j < k, ξ j ∈ unitBall nx) ∧ y = c + ∑ j ∈ Finset.univ.filter (· < k), L j (ξ j)} =
      (∑ j ∈ Finset.univ.filter (· < k), L j '' unitBall nx) + {c} := by
  ext y
  rw [Set.mem_ofPred_eq, Set.mem_add]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨∑ j ∈ Finset.univ.filter (· < k), L j (ξ j), ?_, c, rfl, add_comm _ _⟩
    rw [mem_finset_sum_set]
    exact ⟨fun j ↦ L j (ξ j), fun j hj ↦ ⟨ξ j, hξ j (Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩
  · rintro ⟨s, hs, c', hc', rfl⟩
    rw [Set.mem_singleton_iff.mp hc']
    obtain ⟨w, hw, rfl⟩ := (mem_finset_sum_set _ _ s).mp hs
    classical
    let ξ : Fin T → StateVec nx := fun j ↦
      if hj : j < k then (hw j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).choose else 0
    refine ⟨ξ, fun j hj ↦ ?_, ?_⟩
    · simp only [ξ, hj, ↓reduceDIte]
      exact (hw j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).choose_spec.1
    · rw [add_comm]
      refine congrArg (c + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hjk : j < k := (Finset.mem_filter.mp hj).2
      simp only [ξ, hjk, ↓reduceDIte]
      exact (hw j hj).choose_spec.2.symm

section Tubes

variable {T nx nu : ℕ}
variable (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
variable (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
variable (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)

/-- Exact Minkowski-sum identity
$\mathcal{R}^x_k = (\bigoplus_{j < k} \Phi^x_{k, j} \mathcal{B}^{n_x}) \oplus \{z_k\}$. -/
theorem slsStateTube_eq_minkowskiSum (k : Fin T) :
    slsStateTube z Φx k =
      (∑ j ∈ Finset.univ.filter (· < k), (Φx k j).toEuclideanLin '' unitBall nx) + {z k} :=
  causal_tube_eq_minkowskiSum (z k) (fun j ↦ (Φx k j).toEuclideanLin) k

/-- Exact Minkowski-sum identity
$\mathcal{R}^u_k = (\bigoplus_{j < k} \Phi^u_{k, j} \mathcal{B}^{n_x}) \oplus \{v_k\}$. -/
theorem slsControlTube_eq_minkowskiSum (k : Fin T) :
    slsControlTube v Φu k =
      (∑ j ∈ Finset.univ.filter (· < k), (Φu k j).toEuclideanLin '' unitBall nx) + {v k} :=
  causal_tube_eq_minkowskiSum (v k) (fun j ↦ (Φu k j).toEuclideanLin) k

/-- Every reachable state tube $\mathcal{R}^x_k$ contains the nominal state `z k`. -/
theorem nominal_mem_slsStateTube (k : Fin T) : z k ∈ slsStateTube z Φx k :=
  ⟨0, fun _ _ ↦ zero_mem_unitBall nx, by simp [slsStateResponse_def]⟩

/-- Every reachable control tube $\mathcal{R}^u_k$ contains the nominal input `v k`. -/
theorem nominal_mem_slsControlTube (k : Fin T) : v k ∈ slsControlTube v Φu k :=
  ⟨0, fun _ _ ↦ zero_mem_unitBall nx, by simp [slsControlResponse_def]⟩

/-- Every joint reachable tube $\mathcal{R}_k$ contains `toJointVec (z k) (v k)`. -/
theorem nominal_mem_slsJointTube (k : Fin T) :
    toJointVec (z k) (v k) ∈ slsJointTube z v Φx Φu k :=
  ⟨nominal_mem_slsStateTube z Φx k, nominal_mem_slsControlTube v Φu k⟩

/-- Every reachable state tube $\mathcal{R}^x_k$ is nonempty. -/
theorem slsStateTube_nonempty (k : Fin T) : (slsStateTube z Φx k).Nonempty :=
  ⟨z k, nominal_mem_slsStateTube z Φx k⟩

/-- Every reachable control tube $\mathcal{R}^u_k$ is nonempty. -/
theorem slsControlTube_nonempty (k : Fin T) : (slsControlTube v Φu k).Nonempty :=
  ⟨v k, nominal_mem_slsControlTube v Φu k⟩

/-- Every joint reachable tube $\mathcal{R}_k$ is nonempty. -/
theorem slsJointTube_nonempty (k : Fin T) : (slsJointTube z v Φx Φu k).Nonempty :=
  ⟨toJointVec (z k) (v k), nominal_mem_slsJointTube z v Φx Φu k⟩

/-- At initial step $k = 0$, `slsStateTube` collapses to `{z ⟨0, hT⟩}`. -/
@[simp]
theorem slsStateTube_zero (hT : 0 < T) : slsStateTube z Φx ⟨0, hT⟩ = {z ⟨0, hT⟩} := by
  ext x; simp only [mem_slsStateTube_iff, slsStateResponse_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨0, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, hx⟩⟩

/-- At initial step $k = 0$, `slsControlTube` collapses to `{v ⟨0, hT⟩}`. -/
@[simp]
theorem slsControlTube_zero (hT : 0 < T) : slsControlTube v Φu ⟨0, hT⟩ = {v ⟨0, hT⟩} := by
  ext u; simp only [mem_slsControlTube_iff, slsControlResponse_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hu⟩ ↦ hu, fun hu ↦ ⟨0, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, hu⟩⟩

/-- At initial step $k = 0$, `slsJointTube` collapses to `{toJointVec (z ⟨0, hT⟩) (v ⟨0, hT⟩)}`. -/
@[simp]
theorem slsJointTube_zero (hT : 0 < T) :
    slsJointTube z v Φx Φu ⟨0, hT⟩ = {toJointVec (z ⟨0, hT⟩) (v ⟨0, hT⟩)} := by
  ext p
  simp only [mem_slsJointTube_iff, slsStateTube_zero, slsControlTube_zero, Set.mem_singleton_iff,
    toJointVec_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ WithLp.ofLp_injective 2 (Prod.ext h1 h2),
    fun hp ↦ by subst hp; exact ⟨rfl, rfl⟩⟩

/-- Any unit-ball causal disturbance sequence produces a state response inside `slsStateTube`. -/
theorem slsStateResponse_mem_slsStateTube {ξ : Fin T → StateVec nx} {k : Fin T}
    (hξ : ∀ j < k, ξ j ∈ unitBall nx) : slsStateResponse z Φx ξ k ∈ slsStateTube z Φx k :=
  ⟨ξ, hξ, rfl⟩

/-- Any unit-ball causal disturbance sequence produces a control response inside `slsControlTube`.
-/
theorem slsControlResponse_mem_slsControlTube {ξ : Fin T → StateVec nx} {k : Fin T}
    (hξ : ∀ j < k, ξ j ∈ unitBall nx) : slsControlResponse v Φu ξ k ∈ slsControlTube v Φu k :=
  ⟨ξ, hξ, rfl⟩

/-- Joint state-control tube containment under unit-ball disturbances. -/
theorem toJointVec_slsResponse_mem_slsJointTube {ξ : Fin T → StateVec nx} {k : Fin T}
    (hξ : ∀ j < k, ξ j ∈ unitBall nx) :
    toJointVec (slsStateResponse z Φx ξ k) (slsControlResponse v Φu ξ k) ∈
      slsJointTube z v Φx Φu k :=
  ⟨slsStateResponse_mem_slsStateTube z Φx hξ, slsControlResponse_mem_slsControlTube v Φu hξ⟩

private lemma norm_causal_sum_le {m : ℕ} (M : Fin T → Matrix (Fin m) (Fin nx) ℝ)
    {ξ : Fin T → StateVec nx} {k : Fin T} (hξ : ∀ j < k, ξ j ∈ unitBall nx) :
    ‖∑ j ∈ Finset.univ.filter (· < k), (M j).toEuclideanLin (ξ j)‖ ≤
      ∑ j ∈ Finset.univ.filter (· < k), ‖(M j).toEuclideanLin.toContinuousLinearMap‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_norm : ‖ξ j‖ ≤ 1 := mem_unitBall_iff.mp (hξ j (Finset.mem_filter.mp hj).2)
  let L := (M j).toEuclideanLin.toContinuousLinearMap
  exact (L.le_opNorm (ξ j)).trans ((mul_le_mul_of_nonneg_left hj_norm (norm_nonneg L)).trans
    (mul_one _).le)

/-- Operator-norm bound on the SLS state deviation `‖x_k - z_k‖` under unit-ball disturbances. -/
theorem norm_slsStateResponse_sub_le {ξ : Fin T → StateVec nx} {k : Fin T}
    (hξ : ∀ j < k, ξ j ∈ unitBall nx) :
    ‖slsStateResponse z Φx ξ k - z k‖ ≤
      ∑ j ∈ Finset.univ.filter (· < k), ‖(Φx k j).toEuclideanLin.toContinuousLinearMap‖ := by
  rw [slsStateResponse_def, add_sub_cancel_left]; exact norm_causal_sum_le (Φx k) hξ

/-- Operator-norm bound on the SLS control deviation `‖u_k - v_k‖` under unit-ball disturbances. -/
theorem norm_slsControlResponse_sub_le {ξ : Fin T → StateVec nx} {k : Fin T}
    (hξ : ∀ j < k, ξ j ∈ unitBall nx) :
    ‖slsControlResponse v Φu ξ k - v k‖ ≤
      ∑ j ∈ Finset.univ.filter (· < k), ‖(Φu k j).toEuclideanLin.toContinuousLinearMap‖ := by
  rw [slsControlResponse_def, add_sub_cancel_left]; exact norm_causal_sum_le (Φu k) hξ

private lemma dist_toJointVec_nominal_le {k : Fin T} {p : JointVec nx nu}
    (hp : p ∈ slsJointTube z v Φx Φu k) :
    dist p (toJointVec (z k) (v k)) ≤
      √((∑ j ∈ Finset.univ.filter (· < k), ‖(Φx k j).toEuclideanLin.toContinuousLinearMap‖) ^ 2 +
        (∑ j ∈ Finset.univ.filter (· < k), ‖(Φu k j).toEuclideanLin.toContinuousLinearMap‖) ^ 2) :=
  by
  obtain ⟨⟨ξx, hξx, hpx⟩, ⟨ξu, hξu, hpu⟩⟩ := hp
  have hp_eq : p = toJointVec (ofLp p).1 (ofLp p).2 := rfl
  rw [hp_eq, ← jointDist_eq_dist, jointDist_eq_sqrt]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · rw [hpx]
    exact sq_le_sq' (by linarith [norm_nonneg (slsStateResponse z Φx ξx k - z k),
      norm_slsStateResponse_sub_le z Φx hξx]) (norm_slsStateResponse_sub_le z Φx hξx)
  · rw [hpu]
    exact sq_le_sq' (by linarith [norm_nonneg (slsControlResponse v Φu ξu k - v k),
      norm_slsControlResponse_sub_le v Φu hξu]) (norm_slsControlResponse_sub_le v Φu hξu)

/-- Every reachable state tube `slsStateTube z Φx k` is bounded. -/
theorem isBounded_slsStateTube (k : Fin T) : Bornology.IsBounded (slsStateTube z Φx k) := by
  rw [Metric.isBounded_iff_subset_closedBall (z k)]
  refine ⟨∑ j ∈ Finset.univ.filter (· < k), ‖(Φx k j).toEuclideanLin.toContinuousLinearMap‖, ?_⟩
  rintro x ⟨ξ, hξ, rfl⟩
  exact Metric.mem_closedBall.mpr
    ((dist_eq_norm _ _).trans_le (norm_slsStateResponse_sub_le z Φx hξ))

/-- Every reachable control tube `slsControlTube v Φu k` is bounded. -/
theorem isBounded_slsControlTube (k : Fin T) : Bornology.IsBounded (slsControlTube v Φu k) := by
  rw [Metric.isBounded_iff_subset_closedBall (v k)]
  refine ⟨∑ j ∈ Finset.univ.filter (· < k), ‖(Φu k j).toEuclideanLin.toContinuousLinearMap‖, ?_⟩
  rintro u ⟨ξ, hξ, rfl⟩
  exact Metric.mem_closedBall.mpr
    ((dist_eq_norm _ _).trans_le (norm_slsControlResponse_sub_le v Φu hξ))

/-- Every joint reachable tube `slsJointTube z v Φx Φu k` is bounded in `JointVec nx nu`. -/
theorem isBounded_slsJointTube (k : Fin T) : Bornology.IsBounded (slsJointTube z v Φx Φu k) := by
  rw [Metric.isBounded_iff_subset_closedBall (toJointVec (z k) (v k))]
  exact ⟨_, fun _ hp ↦ Metric.mem_closedBall.mpr (dist_toJointVec_nominal_le z v Φx Φu hp)⟩

/-- Explicit operator-norm upper bound on the Euclidean diameter `Metric.diam` of `slsJointTube`. -/
theorem diam_slsJointTube_le (k : Fin T) :
    Metric.diam (slsJointTube z v Φx Φu k) ≤
      2 * √((∑ j ∈ Finset.univ.filter (· < k),
          ‖(Φx k j).toEuclideanLin.toContinuousLinearMap‖) ^ 2 +
        (∑ j ∈ Finset.univ.filter (· < k),
          ‖(Φu k j).toEuclideanLin.toContinuousLinearMap‖) ^ 2) := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun p₁ hp₁ p₂ hp₂ ↦ ?_
  linarith [dist_triangle_right p₁ p₂ (toJointVec (z k) (v k)),
    dist_toJointVec_nominal_le z v Φx Φu hp₁, dist_toJointVec_nominal_le z v Φx Φu hp₂]

end Tubes

/-! ### 3. Nonlinear constraint tightening and deterministic tube safety -/

/-- Concatenated row-vector tightening norm
$\sqrt{\|(\Phi^x_{k, j})^\top g_x\|_2^2 + \|(\Phi^u_{k, j})^\top g_u\|_2^2}$. -/
def concatTighteningNorm {nx nu : ℕ} (gx : StateVec nx) (gu : ControlVec nu)
    (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ) (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  √(‖(Φx_kjᵀ).toEuclideanLin gx‖ ^ 2 + ‖(Φu_kjᵀ).toEuclideanLin gu‖ ^ 2)

theorem concatTighteningNorm_def {nx nu : ℕ} (gx : StateVec nx) (gu : ControlVec nu)
    (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ) (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) :
    concatTighteningNorm gx gu Φx_kj Φu_kj =
      √(‖(Φx_kjᵀ).toEuclideanLin gx‖ ^ 2 + ‖(Φu_kjᵀ).toEuclideanLin gu‖ ^ 2) := rfl

theorem concatTighteningNorm_nonneg {nx nu : ℕ} (gx : StateVec nx) (gu : ControlVec nu)
    (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ) (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) :
    0 ≤ concatTighteningNorm gx gu Φx_kj Φu_kj := Real.sqrt_nonneg _

/-- Exact summed dual-norm tightening $\|(\Phi^x_{k, j})^\top g_x + (\Phi^u_{k, j})^\top g_u\|_2$.
-/
def summedTighteningNorm {nx nu : ℕ} (gx : StateVec nx) (gu : ControlVec nu)
    (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ) (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  ‖(Φx_kjᵀ).toEuclideanLin gx + (Φu_kjᵀ).toEuclideanLin gu‖

theorem summedTighteningNorm_def {nx nu : ℕ} (gx : StateVec nx) (gu : ControlVec nu)
    (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ) (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) :
    summedTighteningNorm gx gu Φx_kj Φu_kj =
      ‖(Φx_kjᵀ).toEuclideanLin gx + (Φu_kjᵀ).toEuclideanLin gu‖ := rfl

theorem summedTighteningNorm_nonneg {nx nu : ℕ} (gx : StateVec nx) (gu : ControlVec nu)
    (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ) (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) :
    0 ≤ summedTighteningNorm gx gu Φx_kj Φu_kj := norm_nonneg _

private lemma inner_transpose_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪g, M.toEuclideanLin ξ⟫_ℝ = ⟪(Mᵀ).toEuclideanLin g, ξ⟫_ℝ := by
  have hadj : (Mᵀ).toEuclideanLin = M.toEuclideanLin.adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [hadj, LinearMap.adjoint_inner_left]

/-- Exact dual-norm upper bound over $\xi \in \mathcal{B}^{n_x}$:
$\langle g_x, \Phi^x_{k, j} \xi\rangle + \langle g_u, \Phi^u_{k, j} \xi\rangle \le$
`summedTighteningNorm gx gu Φx_kj Φu_kj`. -/
theorem inner_le_summedTighteningNorm {nx nu : ℕ} (gx : StateVec nx) (gu : ControlVec nu)
    (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ) (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ)
    {ξ : StateVec nx} (hξ : ξ ∈ unitBall nx) :
    ⟪gx, Φx_kj.toEuclideanLin ξ⟫_ℝ + ⟪gu, Φu_kj.toEuclideanLin ξ⟫_ℝ ≤
      summedTighteningNorm gx gu Φx_kj Φu_kj := by
  rw [inner_transpose_toEuclideanLin, inner_transpose_toEuclideanLin, ← inner_add_left,
    summedTighteningNorm_def]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hξ) (norm_nonneg _)).trans (mul_one _).le)

/-- Exact attainment of `summedTighteningNorm` by a worst-case unit-ball disturbance
$\xi \in \mathcal{B}^{n_x}$. -/
theorem exists_mem_unitBall_eq_summedTighteningNorm {nx nu : ℕ} (gx : StateVec nx)
    (gu : ControlVec nu) (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ)
    (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) :
    ∃ ξ ∈ unitBall nx,
      ⟪gx, Φx_kj.toEuclideanLin ξ⟫_ℝ + ⟪gu, Φu_kj.toEuclideanLin ξ⟫_ℝ =
        summedTighteningNorm gx gu Φx_kj Φu_kj := by
  let w : StateVec nx := (Φx_kjᵀ).toEuclideanLin gx + (Φu_kjᵀ).toEuclideanLin gu
  by_cases hw : w = 0
  · exact ⟨0, zero_mem_unitBall nx, by simp [summedTighteningNorm_def, w, hw]⟩
  · have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [mem_unitBall_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hwnorm]
    · rw [inner_transpose_toEuclideanLin, inner_transpose_toEuclideanLin, ← inner_add_left,
        summedTighteningNorm_def]
      change ⟪w, ‖w‖⁻¹ • w⟫_ℝ = ‖w‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hwnorm, one_mul]

/-- For pure state constraints ($g_u = 0$), `summedTighteningNorm` equals `concatTighteningNorm`. -/
@[simp]
theorem summedTighteningNorm_eq_concatTighteningNorm_of_gu_eq_zero {nx nu : ℕ} (gx : StateVec nx)
    (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ) (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) :
    summedTighteningNorm gx 0 Φx_kj Φu_kj = concatTighteningNorm gx 0 Φx_kj Φu_kj := by
  simp [summedTighteningNorm_def, concatTighteningNorm_def]

/-- For pure control constraints ($g_x = 0$), `summedTighteningNorm` equals `concatTighteningNorm`.
-/
@[simp]
theorem summedTighteningNorm_eq_concatTighteningNorm_of_gx_eq_zero {nx nu : ℕ} (gu : ControlVec nu)
    (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ) (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) :
    summedTighteningNorm 0 gu Φx_kj Φu_kj = concatTighteningNorm 0 gu Φx_kj Φu_kj := by
  simp [summedTighteningNorm_def, concatTighteningNorm_def]

/-- Whenever a constraint is separable ($g_u = 0$ or $g_x = 0$), `summedTighteningNorm` equals
`concatTighteningNorm`. -/
theorem summedTighteningNorm_eq_concatTighteningNorm_of_separable {nx nu : ℕ}
    {gx : StateVec nx} {gu : ControlVec nu} (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ)
    (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) (hsep : gu = 0 ∨ gx = 0) :
    summedTighteningNorm gx gu Φx_kj Φu_kj = concatTighteningNorm gx gu Φx_kj Φu_kj := by
  rcases hsep with rfl | rfl <;> simp

/-- Cauchy–Schwarz bridge: `summedTighteningNorm` is at most $\sqrt{2}$ times
`concatTighteningNorm`. -/
theorem summedTighteningNorm_le_sqrt_two_mul_concatTighteningNorm {nx nu : ℕ}
    (gx : StateVec nx) (gu : ControlVec nu)
    (Φx_kj : Matrix (Fin nx) (Fin nx) ℝ) (Φu_kj : Matrix (Fin nu) (Fin nx) ℝ) :
    summedTighteningNorm gx gu Φx_kj Φu_kj ≤ √2 * concatTighteningNorm gx gu Φx_kj Φu_kj := by
  rw [summedTighteningNorm_def, concatTighteningNorm_def, ← Real.sqrt_mul (by positivity)]
  refine (norm_add_le _ _).trans (Real.le_sqrt_of_sq_le ?_)
  nlinarith [sq_nonneg (‖(Φx_kjᵀ).toEuclideanLin gx‖ - ‖(Φu_kjᵀ).toEuclideanLin gu‖)]

section TighteningPredicates

variable {T nx nu nc : ℕ}
variable (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
variable (gx : Fin nc → Fin T → StateVec nx) (gu : Fin nc → Fin T → ControlVec nu)
variable (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ)
variable (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
variable (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
variable (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)

/-- Literal concatenated nonlinear constraint tightening across all $i$ and horizon steps $k$. -/
def SatisfiesConcatTightening : Prop :=
  ∀ (i : Fin nc) (k : Fin T),
    (∑ j ∈ Finset.univ.filter (· < k), concatTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j)) +
      g i (z k) (v k) + b i + gLin i (z k) (v k) ≤ 0

@[simp]
theorem satisfiesConcatTightening_iff :
    SatisfiesConcatTightening g b gx gu gLin z v Φx Φu ↔
      ∀ (i : Fin nc) (k : Fin T),
        (∑ j ∈ Finset.univ.filter (· < k),
            concatTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j)) +
          g i (z k) (v k) + b i + gLin i (z k) (v k) ≤ 0 := Iff.rfl

/-- Exact summed dual-norm nonlinear constraint tightening across all $i$ and horizon steps $k$. -/
def SatisfiesSummedTightening : Prop :=
  ∀ (i : Fin nc) (k : Fin T),
    (∑ j ∈ Finset.univ.filter (· < k), summedTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j)) +
      g i (z k) (v k) + b i + gLin i (z k) (v k) ≤ 0

@[simp]
theorem satisfiesSummedTightening_iff :
    SatisfiesSummedTightening g b gx gu gLin z v Φx Φu ↔
      ∀ (i : Fin nc) (k : Fin T),
        (∑ j ∈ Finset.univ.filter (· < k),
            summedTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j)) +
          g i (z k) (v k) + b i + gLin i (z k) (v k) ≤ 0 := Iff.rfl

/-- Deterministic single-constraint tube satisfaction under `summedTighteningNorm` and valid Taylor
linearization overbound `gLin`. -/
theorem constraint_le_zero_of_summedTightening {i : Fin nc} {k : Fin T} {ξ : Fin T → StateVec nx}
    (hξ : ∀ j < k, ξ j ∈ unitBall nx)
    (hLin : ∀ x ∈ slsStateTube z Φx k, ∀ u ∈ slsControlTube v Φu k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤
        gLin i (z k) (v k))
    (hTight : (∑ j ∈ Finset.univ.filter (· < k),
        summedTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j)) +
      g i (z k) (v k) + b i + gLin i (z k) (v k) ≤ 0) :
    g i (slsStateResponse z Φx ξ k) (slsControlResponse v Φu ξ k) + b i ≤ 0 := by
  have hTaylor := hLin _ (slsStateResponse_mem_slsStateTube z Φx hξ) _
    (slsControlResponse_mem_slsControlTube v Φu hξ)
  have hinner :
      ⟪gx i k, slsStateResponse z Φx ξ k - z k⟫_ℝ +
        ⟪gu i k, slsControlResponse v Φu ξ k - v k⟫_ℝ ≤
      ∑ j ∈ Finset.univ.filter (· < k),
        summedTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j) := by
    rw [slsStateResponse_def, slsControlResponse_def, add_sub_cancel_left, add_sub_cancel_left,
      inner_sum, inner_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj ↦ inner_le_summedTighteningNorm (gx i k) (gu i k) (Φx k j)
      (Φu k j) (hξ j (Finset.mem_filter.mp hj).2)
  linarith

end TighteningPredicates

section TubeFeasibility

variable {T nx nu nc : ℕ}
variable {g : Fin nc → StateVec nx → ControlVec nu → ℝ} {b : Fin nc → ℝ}
variable {gx : Fin nc → Fin T → StateVec nx} {gu : Fin nc → Fin T → ControlVec nu}
variable {gLin : Fin nc → StateVec nx → ControlVec nu → ℝ}
variable {z : Fin T → StateVec nx} {v : Fin T → ControlVec nu}
variable {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ}
variable {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ}

/-- Deterministic joint feasible-set containment: under `SatisfiesSummedTightening` and valid tube
linearization error bounds `gLin`, `(x_k, u_k) ∈ feasibleSet g b` for all unit-ball disturbances. -/
theorem slsResponse_mem_feasibleSet_of_summedTightening
    (hTight : SatisfiesSummedTightening g b gx gu gLin z v Φx Φu)
    {k : Fin T} {ξ : Fin T → StateVec nx} (hξ : ∀ j < k, ξ j ∈ unitBall nx)
    (hLin : ∀ i : Fin nc, ∀ x ∈ slsStateTube z Φx k, ∀ u ∈ slsControlTube v Φu k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤
        gLin i (z k) (v k)) :
    (slsStateResponse z Φx ξ k, slsControlResponse v Φu ξ k) ∈ feasibleSet g b :=
  mem_feasibleSet_iff.mpr fun i ↦
    constraint_le_zero_of_summedTightening g b gx gu gLin z v Φx Φu hξ (hLin i) (hTight i k)

/-- Separable-constraint tube safety under `SatisfiesConcatTightening` whenever each constraint
gradient at step `k` has $g_u = 0$ or $g_x = 0$. -/
theorem slsResponse_mem_feasibleSet_of_concatTightening_separable
    (hTight : SatisfiesConcatTightening g b gx gu gLin z v Φx Φu)
    {k : Fin T} (hsep : ∀ i : Fin nc, gu i k = 0 ∨ gx i k = 0)
    {ξ : Fin T → StateVec nx} (hξ : ∀ j < k, ξ j ∈ unitBall nx)
    (hLin : ∀ i : Fin nc, ∀ x ∈ slsStateTube z Φx k, ∀ u ∈ slsControlTube v Φu k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤
        gLin i (z k) (v k)) :
    (slsStateResponse z Φx ξ k, slsControlResponse v Φu ξ k) ∈ feasibleSet g b := by
  refine mem_feasibleSet_iff.mpr fun i ↦
    constraint_le_zero_of_summedTightening g b gx gu gLin z v Φx Φu hξ (hLin i) ?_
  have heq := Finset.sum_congr (s₁ := Finset.univ.filter (· < k)) rfl fun j _ ↦
    summedTighteningNorm_eq_concatTighteningNorm_of_separable (Φx k j) (Φu k j) (hsep i)
  rw [heq]; exact hTight i k

end TubeFeasibility

/-! ### 4. Baseline MPC formulations and objective functionals -/

/-- Vanilla MPC (V-MPC) feasibility predicate: nominal learned-dynamics feasibility paired with
un-tightened pointwise constraint satisfaction $(z_k, v_k) \in \mathcal{F}$. -/
def SatisfiesVanillaMPC {T nx nu nc : ℕ} (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu) : Prop :=
  IsNominalTrajectory fHat x₀ z v ∧ ∀ k : Fin T, (z k, v k) ∈ feasibleSet g b

@[simp]
theorem satisfiesVanillaMPC_iff {T nx nu nc : ℕ} {fHat : StateVec nx → ControlVec nu → StateVec nx}
    {g : Fin nc → StateVec nx → ControlVec nu → ℝ} {b : Fin nc → ℝ}
    {x₀ : StateVec nx} {z : Fin T → StateVec nx} {v : Fin T → ControlVec nu} :
    SatisfiesVanillaMPC fHat g b x₀ z v ↔
      IsNominalTrajectory fHat x₀ z v ∧ ∀ k : Fin T, (z k, v k) ∈ feasibleSet g b := Iff.rfl

/-- Nonlinear CP-SLS-MPC feasibility predicate with spatially varying disturbance scaling matrix
$V(z_j, v_j)$. -/
def SatisfiesNonlinearSLSMPC {T nx nu nc : ℕ} (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (V : StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (gx : Fin nc → Fin T → StateVec nx) (gu : Fin nc → Fin T → ControlVec nu)
    (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  IsNominalTrajectory fHat x₀ z v ∧
    SatisfiesSLSAffine A B (fun j ↦ V (z j) (v j)) Φx Φu ∧
    SatisfiesConcatTightening g b gx gu gLin z v Φx Φu

@[simp]
theorem satisfiesNonlinearSLSMPC_iff {T nx nu nc : ℕ}
    {fHat : StateVec nx → ControlVec nu → StateVec nx}
    {A : Fin T → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin T → Matrix (Fin nx) (Fin nu) ℝ}
    {V : StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ}
    {g : Fin nc → StateVec nx → ControlVec nu → ℝ} {b : Fin nc → ℝ}
    {gx : Fin nc → Fin T → StateVec nx} {gu : Fin nc → Fin T → ControlVec nu}
    {gLin : Fin nc → StateVec nx → ControlVec nu → ℝ}
    {x₀ : StateVec nx} {z : Fin T → StateVec nx} {v : Fin T → ControlVec nu}
    {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ} :
    SatisfiesNonlinearSLSMPC fHat A B V g b gx gu gLin x₀ z v Φx Φu ↔
      IsNominalTrajectory fHat x₀ z v ∧
        SatisfiesSLSAffine A B (fun j ↦ V (z j) (v j)) Φx Φu ∧
        SatisfiesConcatTightening g b gx gu gLin z v Φx Φu := Iff.rfl

/-- CP-Ball baseline MPC feasibility predicate using a constant disturbance scaling matrix `V`. -/
def SatisfiesCPBallMPC {T nx nu nc : ℕ} (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (V : Matrix (Fin nx) (Fin nx) ℝ)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (gx : Fin nc → Fin T → StateVec nx) (gu : Fin nc → Fin T → ControlVec nu)
    (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  IsNominalTrajectory fHat x₀ z v ∧
    SatisfiesSLSAffine A B (fun _ ↦ V) Φx Φu ∧
    SatisfiesConcatTightening g b gx gu gLin z v Φx Φu

/-- `SatisfiesCPBallMPC` is `SatisfiesNonlinearSLSMPC` specialized to the constant map
`fun _ _ ↦ V`. -/
theorem satisfiesCPBallMPC_iff {T nx nu nc : ℕ} (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (V : Matrix (Fin nx) (Fin nx) ℝ)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (gx : Fin nc → Fin T → StateVec nx) (gu : Fin nc → Fin T → ControlVec nu)
    (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) :
    SatisfiesCPBallMPC fHat A B V g b gx gu gLin x₀ z v Φx Φu ↔
      SatisfiesNonlinearSLSMPC fHat A B (fun _ _ ↦ V) g b gx gu gLin x₀ z v Φx Φu := Iff.rfl

/-- Under nonnegative linearization error overbounds `0 ≤ gLin i (z k) (v k)`, any feasible
solution of `SatisfiesNonlinearSLSMPC` satisfies `SatisfiesVanillaMPC`. -/
theorem satisfiesVanillaMPC_of_satisfiesNonlinearSLSMPC {T nx nu nc : ℕ}
    {fHat : StateVec nx → ControlVec nu → StateVec nx}
    {A : Fin T → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin T → Matrix (Fin nx) (Fin nu) ℝ}
    {V : StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ}
    {g : Fin nc → StateVec nx → ControlVec nu → ℝ} {b : Fin nc → ℝ}
    {gx : Fin nc → Fin T → StateVec nx} {gu : Fin nc → Fin T → ControlVec nu}
    {gLin : Fin nc → StateVec nx → ControlVec nu → ℝ}
    {x₀ : StateVec nx} {z : Fin T → StateVec nx} {v : Fin T → ControlVec nu}
    {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ}
    (hMPC : SatisfiesNonlinearSLSMPC fHat A B V g b gx gu gLin x₀ z v Φx Φu)
    (hgLin : ∀ (i : Fin nc) (k : Fin T), 0 ≤ gLin i (z k) (v k)) :
    SatisfiesVanillaMPC fHat g b x₀ z v := by
  refine ⟨hMPC.1, fun k ↦ mem_feasibleSet_iff.mpr fun i ↦ ?_⟩
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.filter (· < k),
      concatTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j) :=
    Finset.sum_nonneg fun _ _ ↦ concatTighteningNorm_nonneg _ _ _ _
  linarith [hMPC.2.2 i k, hgLin i k]

section FrobeniusSurrogate

open scoped Matrix.Norms.Frobenius

variable {T nx nu : ℕ} (Psqrt Qsqrt : Matrix (Fin nx) (Fin nx) ℝ)
variable (Rsqrt : Matrix (Fin nu) (Fin nu) ℝ)
variable (Φx : Fin (T + 1) → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
variable (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)

/-- Frobenius-norm reachable-tube volume surrogate cost $\tilde H_0(\bm{\Phi}^x, \bm{\Phi}^u)$. -/
def slsTubeSurrogateCost : ℝ :=
  ∑ j : Fin T,
    (‖Psqrt * Φx (Fin.last T) j‖ ^ 2 +
      ∑ k ∈ Finset.univ.filter (j ≤ ·), (‖Qsqrt * Φx k.castSucc j‖ ^ 2 + ‖Rsqrt * Φu k j‖ ^ 2))

theorem slsTubeSurrogateCost_def :
    slsTubeSurrogateCost Psqrt Qsqrt Rsqrt Φx Φu =
      ∑ j : Fin T,
        (‖Psqrt * Φx (Fin.last T) j‖ ^ 2 +
          ∑ k ∈ Finset.univ.filter (j ≤ ·),
            (‖Qsqrt * Φx k.castSucc j‖ ^ 2 + ‖Rsqrt * Φu k j‖ ^ 2)) := rfl

/-- Nonnegativity of the Frobenius reachable-tube surrogate cost `slsTubeSurrogateCost`. -/
theorem slsTubeSurrogateCost_nonneg : 0 ≤ slsTubeSurrogateCost Psqrt Qsqrt Rsqrt Φx Φu :=
  Finset.sum_nonneg fun _ _ ↦
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Trace representation of `slsTubeSurrogateCost` via the Frobenius inner product. -/
theorem slsTubeSurrogateCost_eq_trace :
    slsTubeSurrogateCost Psqrt Qsqrt Rsqrt Φx Φu =
      ∑ j : Fin T,
        (((Psqrt * Φx (Fin.last T) j)ᵀ * (Psqrt * Φx (Fin.last T) j)).trace +
          ∑ k ∈ Finset.univ.filter (j ≤ ·),
            (((Qsqrt * Φx k.castSucc j)ᵀ * (Qsqrt * Φx k.castSucc j)).trace +
              ((Rsqrt * Φu k j)ᵀ * (Rsqrt * Φu k j)).trace)) := by
  have hsq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [slsTubeSurrogateCost_def, hsq]

end FrobeniusSurrogate

private lemma inner_posSemidef_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  have heq : ⟪x, M.toEuclideanLin x⟫_ℝ = star (ofLp x) ⬝ᵥ (M *ᵥ ofLp x) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [heq]; exact hM.dotProduct_mulVec_nonneg (ofLp x)

/-- Quadratic LQR stage cost $J(\mathbf{z}, \mathbf{v})$. -/
def lqrStageCost {S nx nu : ℕ} (Q Qs : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (z : Fin (S + 1) → StateVec nx)
    (v : Fin S → ControlVec nu) : ℝ :=
  ∑ k : Fin S,
    (⟪z k.castSucc, Q.toEuclideanLin (z k.castSucc)⟫_ℝ +
      ⟪z k.succ - z k.castSucc, Qs.toEuclideanLin (z k.succ - z k.castSucc)⟫_ℝ +
      ⟪v k, R.toEuclideanLin (v k)⟫_ℝ)

theorem lqrStageCost_def {S nx nu : ℕ} (Q Qs : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (z : Fin (S + 1) → StateVec nx)
    (v : Fin S → ControlVec nu) :
    lqrStageCost Q Qs R z v =
      ∑ k : Fin S,
        (⟪z k.castSucc, Q.toEuclideanLin (z k.castSucc)⟫_ℝ +
          ⟪z k.succ - z k.castSucc, Qs.toEuclideanLin (z k.succ - z k.castSucc)⟫_ℝ +
          ⟪v k, R.toEuclideanLin (v k)⟫_ℝ) := rfl

/-- Nonnegativity of `lqrStageCost` for positive semidefinite weights $Q, Q_s, R$. -/
theorem lqrStageCost_nonneg {S nx nu : ℕ} {Q Qs : Matrix (Fin nx) (Fin nx) ℝ}
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hQ : Q.PosSemidef) (hQs : Qs.PosSemidef)
    (hR : R.PosSemidef) (z : Fin (S + 1) → StateVec nx) (v : Fin S → ControlVec nu) :
    0 ≤ lqrStageCost Q Qs R z v :=
  Finset.sum_nonneg fun k _ ↦ add_nonneg
    (add_nonneg (inner_posSemidef_nonneg hQ (z k.castSucc))
      (inner_posSemidef_nonneg hQs (z k.succ - z k.castSucc)))
    (inner_posSemidef_nonneg hR (v k))

/-- Strict positivity of `lqrStageCost` when $Q, Q_s$ are positive semidefinite, $R$ is positive
definite, and `v k₀ ≠ 0`. -/
theorem lqrStageCost_pos_of_ne_zero {S nx nu : ℕ} {Q Qs : Matrix (Fin nx) (Fin nx) ℝ}
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hQ : Q.PosSemidef) (hQs : Qs.PosSemidef)
    (hR : R.PosDef) (z : Fin (S + 1) → StateVec nx) {v : Fin S → ControlVec nu}
    {k₀ : Fin S} (hv : v k₀ ≠ 0) :
    0 < lqrStageCost Q Qs R z v := by
  have hv_ofLp : ofLp (v k₀) ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  have hpos_k₀ : 0 < ⟪v k₀, R.toEuclideanLin (v k₀)⟫_ℝ := by
    have heq : ⟪v k₀, R.toEuclideanLin (v k₀)⟫_ℝ = star (ofLp (v k₀)) ⬝ᵥ (R *ᵥ ofLp (v k₀)) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [heq]; exact hR.dotProduct_mulVec_pos hv_ofLp
  refine Finset.sum_pos' (fun k _ ↦ add_nonneg
      (add_nonneg (inner_posSemidef_nonneg hQ _) (inner_posSemidef_nonneg hQs _))
      (inner_posSemidef_nonneg hR.posSemidef _))
    ⟨k₀, Finset.mem_univ k₀, add_pos_of_nonneg_of_pos
      (add_nonneg (inner_posSemidef_nonneg hQ _) (inner_posSemidef_nonneg hQs _)) hpos_k₀⟩

/-- Quadratic LQR terminal cost $(z_T - z_{\mathrm{goal}})^\top Q_f (z_T - z_{\mathrm{goal}})$. -/
def lqrTerminalCost {nx : ℕ} (Qf : Matrix (Fin nx) (Fin nx) ℝ) (zGoal zT : StateVec nx) : ℝ :=
  ⟪zT - zGoal, Qf.toEuclideanLin (zT - zGoal)⟫_ℝ

theorem lqrTerminalCost_def {nx : ℕ} (Qf : Matrix (Fin nx) (Fin nx) ℝ) (zGoal zT : StateVec nx) :
    lqrTerminalCost Qf zGoal zT = ⟪zT - zGoal, Qf.toEuclideanLin (zT - zGoal)⟫_ℝ := rfl

@[simp, grind =]
theorem lqrTerminalCost_self {nx : ℕ} (Qf : Matrix (Fin nx) (Fin nx) ℝ) (zGoal : StateVec nx) :
    lqrTerminalCost Qf zGoal zGoal = 0 := by simp [lqrTerminalCost_def]

/-- Nonnegativity of `lqrTerminalCost` for any positive semidefinite terminal weight `Qf`. -/
theorem lqrTerminalCost_nonneg {nx : ℕ} {Qf : Matrix (Fin nx) (Fin nx) ℝ}
    (hQf : Qf.PosSemidef) (zGoal zT : StateVec nx) :
    0 ≤ lqrTerminalCost Qf zGoal zT :=
  inner_posSemidef_nonneg hQf (zT - zGoal)

/-- Composite nonlinear SLS objective
$J(\mathbf{z}, \mathbf{v}) + \tilde H_0(\bm{\Phi}^x, \bm{\Phi}^u) +
J_{\mathcal{X}_{\mathrm{f}}}(\mathbf{z}, \mathbf{v})$. -/
def nonlinearSLSObjective {S nx nu : ℕ} (Q Qs Qf Psqrt Qsqrt : Matrix (Fin nx) (Fin nx) ℝ)
    (R Rsqrt : Matrix (Fin nu) (Fin nu) ℝ) (zGoal : StateVec nx)
    (z : Fin (S + 1) → StateVec nx) (v : Fin S → ControlVec nu)
    (Φx : Fin (S + 1) → Fin S → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Fin S → Fin S → Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  lqrStageCost Q Qs R z v + slsTubeSurrogateCost Psqrt Qsqrt Rsqrt Φx Φu +
    lqrTerminalCost Qf zGoal (z (Fin.last S))

theorem nonlinearSLSObjective_def {S nx nu : ℕ} (Q Qs Qf Psqrt Qsqrt : Matrix (Fin nx) (Fin nx) ℝ)
    (R Rsqrt : Matrix (Fin nu) (Fin nu) ℝ) (zGoal : StateVec nx)
    (z : Fin (S + 1) → StateVec nx) (v : Fin S → ControlVec nu)
    (Φx : Fin (S + 1) → Fin S → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Fin S → Fin S → Matrix (Fin nu) (Fin nx) ℝ) :
    nonlinearSLSObjective Q Qs Qf Psqrt Qsqrt R Rsqrt zGoal z v Φx Φu =
      lqrStageCost Q Qs R z v + slsTubeSurrogateCost Psqrt Qsqrt Rsqrt Φx Φu +
        lqrTerminalCost Qf zGoal (z (Fin.last S)) := rfl

/-- Nonnegativity of `nonlinearSLSObjective` under positive semidefinite LQR weights. -/
theorem nonlinearSLSObjective_nonneg {S nx nu : ℕ}
    {Q Qs Qf Psqrt Qsqrt : Matrix (Fin nx) (Fin nx) ℝ}
    {R Rsqrt : Matrix (Fin nu) (Fin nu) ℝ} (hQ : Q.PosSemidef) (hQs : Qs.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosSemidef) (zGoal : StateVec nx)
    (z : Fin (S + 1) → StateVec nx) (v : Fin S → ControlVec nu)
    (Φx : Fin (S + 1) → Fin S → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Fin S → Fin S → Matrix (Fin nu) (Fin nx) ℝ) :
    0 ≤ nonlinearSLSObjective Q Qs Qf Psqrt Qsqrt R Rsqrt zGoal z v Φx Φu :=
  add_nonneg (add_nonneg (lqrStageCost_nonneg hQ hQs hR z v)
    (slsTubeSurrogateCost_nonneg Psqrt Qsqrt Rsqrt Φx Φu))
    (lqrTerminalCost_nonneg hQf zGoal (z (Fin.last S)))

/-- Active uncertainty reduction cost $J_{\mathrm{active}}(\mathbf{z})$ on a 4D Dubins' car nominal
trajectory `z` with $L$ representative calibration positions `pts` and goal weight `G`. -/
def activeUncertaintyCost {T L : ℕ} (G β : ℝ) (zGoal : StateVec 4)
    (pts : Fin L → EuclideanSpace ℝ (Fin 2)) (z : Fin T → StateVec 4) : ℝ :=
  ∑ k : Fin T, Real.exp (-(1 / ((L : ℝ) + G)) *
    (G * Real.exp (-β * ((zGoal 0 - z k 0) ^ 2 + (zGoal 1 - z k 1) ^ 2 + (zGoal 3 - z k 3) ^ 2)) +
      ∑ j : Fin L, Real.exp (-β * ((pts j 0 - z k 0) ^ 2 + (pts j 1 - z k 1) ^ 2))))

theorem activeUncertaintyCost_def {T L : ℕ} (G β : ℝ) (zGoal : StateVec 4)
    (pts : Fin L → EuclideanSpace ℝ (Fin 2)) (z : Fin T → StateVec 4) :
    activeUncertaintyCost G β zGoal pts z =
      ∑ k : Fin T, Real.exp (-(1 / ((L : ℝ) + G)) *
        (G * Real.exp (-β *
            ((zGoal 0 - z k 0) ^ 2 + (zGoal 1 - z k 1) ^ 2 + (zGoal 3 - z k 3) ^ 2)) +
          ∑ j : Fin L, Real.exp (-β * ((pts j 0 - z k 0) ^ 2 + (pts j 1 - z k 1) ^ 2)))) := rfl

/-- Unconditional nonnegativity of `activeUncertaintyCost`. -/
theorem activeUncertaintyCost_nonneg {T L : ℕ} (G β : ℝ) (zGoal : StateVec 4)
    (pts : Fin L → EuclideanSpace ℝ (Fin 2)) (z : Fin T → StateVec 4) :
    0 ≤ activeUncertaintyCost G β zGoal pts z :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Strict positivity $0 < J_{\mathrm{active}}(\mathbf{z})$ over any nonempty horizon $0 < T$. -/
theorem activeUncertaintyCost_pos {T L : ℕ} (hT : 0 < T) (G β : ℝ) (zGoal : StateVec 4)
    (pts : Fin L → EuclideanSpace ℝ (Fin 2)) (z : Fin T → StateVec 4) :
    0 < activeUncertaintyCost G β zGoal pts z :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hT⟩, Finset.mem_univ _⟩

/-- Horizon upper bound $J_{\mathrm{active}}(\mathbf{z}) \le T$ when $0 \le G$ and $0 < L + G$. -/
theorem activeUncertaintyCost_le_horizon {T L : ℕ} {G : ℝ} (hG : 0 ≤ G)
    (hLG : 0 < (L : ℝ) + G) (β : ℝ) (zGoal : StateVec 4)
    (pts : Fin L → EuclideanSpace ℝ (Fin 2)) (z : Fin T → StateVec 4) :
    activeUncertaintyCost G β zGoal pts z ≤ T := by
  refine (Finset.sum_le_sum fun k _ ↦ Real.exp_le_one_iff.mpr ?_).trans (by simp)
  have hinner : 0 ≤ G * Real.exp (-β *
      ((zGoal 0 - z k 0) ^ 2 + (zGoal 1 - z k 1) ^ 2 + (zGoal 3 - z k 3) ^ 2)) +
      ∑ j : Fin L, Real.exp (-β * ((pts j 0 - z k 0) ^ 2 + (pts j 1 - z k 1) ^ 2)) :=
    add_nonneg (mul_nonneg hG (Real.exp_pos _).le) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hscale : 0 ≤ 1 / ((L : ℝ) + G) := div_nonneg zero_le_one hLG.le
  nlinarith

/-- Positive lower bound $T e^{-1} \le J_{\mathrm{active}}(\mathbf{z})$ when $0 \le \beta$,
$0 \le G$, and $0 < L + G$. -/
theorem mul_exp_neg_one_le_activeUncertaintyCost {T L : ℕ} {G β : ℝ} (hG : 0 ≤ G)
    (hLG : 0 < (L : ℝ) + G) (hβ : 0 ≤ β) (zGoal : StateVec 4)
    (pts : Fin L → EuclideanSpace ℝ (Fin 2)) (z : Fin T → StateVec 4) :
    (T : ℝ) * Real.exp (-1) ≤ activeUncertaintyCost G β zGoal pts z := by
  rw [show (T : ℝ) * Real.exp (-1) = ∑ _k : Fin T, Real.exp (-1) by simp]
  refine Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr ?_
  let sGoal : ℝ := (zGoal 0 - z k 0) ^ 2 + (zGoal 1 - z k 1) ^ 2 + (zGoal 3 - z k 3) ^ 2
  have hsGoal : 0 ≤ sGoal := by positivity
  have hg_le : Real.exp (-β * sGoal) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hsGoal)
  have hsum_le :
      ∑ j : Fin L, Real.exp (-β * ((pts j 0 - z k 0) ^ 2 + (pts j 1 - z k 1) ^ 2)) ≤ L := by
    refine (Finset.sum_le_sum fun j _ ↦ Real.exp_le_one_iff.mpr ?_).trans (by simp)
    have hsq : 0 ≤ (pts j 0 - z k 0) ^ 2 + (pts j 1 - z k 1) ^ 2 := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hsq
  have hdiv : (1 / ((L : ℝ) + G)) * (G * Real.exp (-β * sGoal) +
      ∑ j : Fin L, Real.exp (-β * ((pts j 0 - z k 0) ^ 2 + (pts j 1 - z k 1) ^ 2))) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hLG]; nlinarith
  linarith

/-- Composite active-uncertainty objective
$J(\mathbf{z}, \mathbf{v}) + J_{\mathcal{X}_{\mathrm{f}}}(\mathbf{z}, \mathbf{v}) +
1000 J_{\mathrm{active}}(\mathbf{z})$ on a 4D Dubins' car trajectory `(z, v)`. -/
def activeTotalCost {S L : ℕ} (Q Qs Qf : Matrix (Fin 4) (Fin 4) ℝ)
    (R : Matrix (Fin 2) (Fin 2) ℝ) (G β : ℝ) (zGoal : StateVec 4)
    (pts : Fin L → EuclideanSpace ℝ (Fin 2)) (z : Fin (S + 1) → StateVec 4)
    (v : Fin S → ControlVec 2) : ℝ :=
  lqrStageCost Q Qs R z v + lqrTerminalCost Qf zGoal (z (Fin.last S)) +
    1000 * activeUncertaintyCost G β zGoal pts (fun k ↦ z k.castSucc)

theorem activeTotalCost_def {S L : ℕ} (Q Qs Qf : Matrix (Fin 4) (Fin 4) ℝ)
    (R : Matrix (Fin 2) (Fin 2) ℝ) (G β : ℝ) (zGoal : StateVec 4)
    (pts : Fin L → EuclideanSpace ℝ (Fin 2)) (z : Fin (S + 1) → StateVec 4)
    (v : Fin S → ControlVec 2) :
    activeTotalCost Q Qs Qf R G β zGoal pts z v =
      lqrStageCost Q Qs R z v + lqrTerminalCost Qf zGoal (z (Fin.last S)) +
        1000 * activeUncertaintyCost G β zGoal pts (fun k ↦ z k.castSucc) := rfl

/-- Strict positivity of `activeTotalCost` over any nonempty horizon $0 < S$ under positive
semidefinite LQR weights. -/
theorem activeTotalCost_pos {S L : ℕ} (hS : 0 < S) {Q Qs Qf : Matrix (Fin 4) (Fin 4) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef) (hQs : Qs.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosSemidef) (G β : ℝ) (zGoal : StateVec 4)
    (pts : Fin L → EuclideanSpace ℝ (Fin 2)) (z : Fin (S + 1) → StateVec 4)
    (v : Fin S → ControlVec 2) :
    0 < activeTotalCost Q Qs Qf R G β zGoal pts z v :=
  add_pos_of_nonneg_of_pos
    (add_nonneg (lqrStageCost_nonneg hQ hQs hR z v)
      (lqrTerminalCost_nonneg hQf zGoal (z (Fin.last S))))
    (mul_pos (by norm_num) (activeUncertaintyCost_pos hS G β zGoal pts _))

end Papers.arxiv_2602_12047
