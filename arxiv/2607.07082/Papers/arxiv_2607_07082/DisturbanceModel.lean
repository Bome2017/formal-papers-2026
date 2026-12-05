module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Barak, Christian Grussler,
   "Model-Free Disturbance Observer with Online Modification: Listening to MFDOOM",
   arXiv:2607.07082 (v1), https://arxiv.org/abs/2607.07082. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_07082/README.md.
-/

public import PaperLib.Optimization.Control.Willems
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Autonomous Disturbances, Augmented Plant Dynamics, and Online DeePC (`arXiv:2607.07082v1`)

This module formalizes Section 3 (Problem Statement, Online DeePC, Mosaic DeePC, and Limitations)
of Nadav Barak and Christian Grussler, *Model-Free Disturbance Observer with Online Modification:
Listening to MFDOOM* (`arXiv:2607.07082v1`, `ifacconf_short.tex`,
lines 919–1004), under standard Lean axioms:

1. **Autonomous LTI input disturbances**: discrete-time autonomous
   state rollout `autonomousState` and output `autonomousOutput`, together with finite-horizon
   membership in `Matrix.autonomousBehavior`.
2. **Disturbed augmented LTI state-space model**: block matrices
   `disturbedA`, `disturbedB`, and `disturbedC`, with exact trajectory and output equivalence to
   the nominal plant driven by `u + v` (`controlTrajectory_disturbed_eq`,
   `ltiOutput_disturbed_eq`).
3. **Prediction-error autonomous difference system**: difference
   matrices `diffA` and `diffC`, proving exact control cancellation so that `d = y_bar - y_hat`
   evolves strictly as an autonomous LTI output independent of `u` (`autonomousState_diff_eq`,
   `autonomousOutput_diff_eq`, `predictionError_mem_autonomousBehavior`).
4. **Online DeePC sliding-window updates, discontinuity false dynamics, and PE erasure**
   (`\label{alg: ODeePC}`, Section 3.1.2 & Section 3.2): `odeepcBufferStep`, behavioral
   preservation along continuous trajectories (`odeepcBufferStep_mem_ltiBehavior`), explicit
   false-dynamics witness under state discontinuity
   (`exists_odeepcBufferStep_discontinuous_false_dynamics`), and loss of persistency of excitation
   after `T` constant-input steps (`odeepc_not_isPersistentlyExciting_after_const_steps`).
5. **Online Reduced-Order / Mosaic DeePC column updates** (`\label{subsec:mdeepc}`, Section 3.1.3 &
   Section 3.2): `mosaicAppendCol`, column-space decomposition `range_mosaicAppendCol_eq_sup_span`,
   rank monotonicity `rank_le_rank_mosaicAppendCol`, and the exact rank-enrichment characterization
   `rank_lt_rank_mosaicAppendCol_iff`.

## Main declarations

- `Papers.arxiv_2607_07082.autonomousState`, `Papers.arxiv_2607_07082.autonomousOutput`,
  `Papers.arxiv_2607_07082.stackTraj_autonomousOutput_mem_autonomousBehavior`.
- `Papers.arxiv_2607_07082.disturbedA`, `Papers.arxiv_2607_07082.disturbedB`,
  `Papers.arxiv_2607_07082.disturbedC`,
  `Papers.arxiv_2607_07082.controlTrajectory_disturbed_eq`,
  `Papers.arxiv_2607_07082.ltiOutput_disturbed_eq`.
- `Papers.arxiv_2607_07082.diffA`, `Papers.arxiv_2607_07082.diffC`,
  `Papers.arxiv_2607_07082.autonomousState_diff_eq`,
  `Papers.arxiv_2607_07082.autonomousOutput_diff_eq`,
  `Papers.arxiv_2607_07082.predictionError_mem_autonomousBehavior`.
- `Papers.arxiv_2607_07082.odeepcBufferStep`,
  `Papers.arxiv_2607_07082.odeepcBufferStep_mem_ltiBehavior`,
  `Papers.arxiv_2607_07082.exists_odeepcBufferStep_discontinuous_false_dynamics`,
  `Papers.arxiv_2607_07082.odeepc_not_isPersistentlyExciting_after_const_steps`.
- `Papers.arxiv_2607_07082.mosaicAppendCol`,
  `Papers.arxiv_2607_07082.range_mosaicAppendCol_eq_sup_span`,
  `Papers.arxiv_2607_07082.rank_le_rank_mosaicAppendCol`,
  `Papers.arxiv_2607_07082.rank_lt_rank_mosaicAppendCol_iff`.

## Source correspondence

- `ifacconf_short.tex` (`arXiv:2607.07082v1`, Section 3):
  - `\label{eq: ALTI dist SS}` (lines 920–926): `autonomousState`, `autonomousOutput`,
    `stackTraj_autonomousOutput_mem_autonomousBehavior`.
  - `\label{eqn:dist LTI}` (lines 927–941): `disturbedA`, `disturbedB`, `disturbedC`,
    `controlTrajectory_disturbed_eq`, `ltiOutput_disturbed_eq`.
  - `\label{eqn:dist LTI diff}` (lines 942–956): `diffA`, `diffC`, `autonomousState_diff_eq`,
    `autonomousOutput_diff_eq`, `predictionError_mem_autonomousBehavior`.
  - `\label{subsec:odeepc}`, Section 3.2 (lines 964–1000):
    `odeepcBufferStep`, `odeepcBufferStep_mem_ltiBehavior`,
    `exists_odeepcBufferStep_discontinuous_false_dynamics`,
    `odeepc_not_isPersistentlyExciting_after_const_steps`.
  - `\label{subsec:mdeepc}`, Section 3.2 (lines 985–987, 1002): `mosaicAppendCol`,
    `range_mosaicAppendCol_eq_sup_span`, `rank_le_rank_mosaicAppendCol`,
    `rank_lt_rank_mosaicAppendCol_iff`.

## Formalization Notes

None in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2607_07082

open PaperLib
open scoped Matrix

/-! ### 1. Autonomous LTI input disturbance -/

section AutonomousDisturbance

/-- Discrete-time autonomous LTI state `w_k = A_d^k w_0` at step `k` from initial state `w₀`. -/
def autonomousState {R n_d : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (w₀ : n_d → R) (k : ℕ) : n_d → R :=
  (A_d ^ k) *ᵥ w₀

/-- Definitional unfolding of `autonomousState`. -/
theorem autonomousState_def {R n_d : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (w₀ : n_d → R) (k : ℕ) :
    autonomousState A_d w₀ k = (A_d ^ k) *ᵥ w₀ := rfl

/-- At `k = 0`, `autonomousState` equals the initial state `w₀`. -/
@[simp, grind =]
theorem autonomousState_zero {R n_d : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (w₀ : n_d → R) :
    autonomousState A_d w₀ 0 = w₀ := by
  simp [autonomousState]

/-- One-step transition `w_{k + 1} = A_d w_k` of `autonomousState`. -/
@[simp, grind =]
theorem autonomousState_succ {R n_d : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (w₀ : n_d → R) (k : ℕ) :
    autonomousState A_d w₀ (k + 1) = A_d *ᵥ autonomousState A_d w₀ k := by
  rw [autonomousState, pow_succ', ← Matrix.mulVec_mulVec, ← autonomousState]

/-- Semigroup time-shift law `w_{k₀ + i} = A_d^i w_{k₀}` for `autonomousState`. -/
theorem autonomousState_add_time {R n_d : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (w₀ : n_d → R) (k₀ i : ℕ) :
    autonomousState A_d w₀ (k₀ + i) = autonomousState A_d (autonomousState A_d w₀ k₀) i := by
  rw [autonomousState, add_comm k₀ i, pow_add, ← Matrix.mulVec_mulVec]
  rfl

/-- Bridge identifying `autonomousState` with `Matrix.controlTrajectory` under zero control. -/
theorem autonomousState_eq_controlTrajectory_zero {R n_d m : Type*} [CommRing R] [Fintype n_d]
    [DecidableEq n_d] [Fintype m] (A_d : Matrix n_d n_d R) (B_d : Matrix n_d m R)
    (w₀ : n_d → R) (k : ℕ) :
    autonomousState A_d w₀ k = Matrix.controlTrajectory A_d B_d w₀ 0 k := by
  rw [Matrix.controlTrajectory_zero_control, autonomousState]

/-- Discrete-time autonomous LTI output `v_k = C_d w_k = C_d A_d^k w_0` at step `k`. -/
def autonomousOutput {R n_d m : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (C_d : Matrix m n_d R) (w₀ : n_d → R) (k : ℕ) : m → R :=
  C_d *ᵥ autonomousState A_d w₀ k

/-- Definitional unfolding of `autonomousOutput`. -/
theorem autonomousOutput_def {R n_d m : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (C_d : Matrix m n_d R) (w₀ : n_d → R) :
    autonomousOutput A_d C_d w₀ = fun k ↦ C_d *ᵥ autonomousState A_d w₀ k := rfl

/-- Evaluation of `autonomousOutput` at time `k` and output coordinate `i`. -/
@[simp, grind =]
theorem autonomousOutput_apply {R n_d m : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (C_d : Matrix m n_d R) (w₀ : n_d → R) (k : ℕ) (i : m) :
    autonomousOutput A_d C_d w₀ k i = (C_d *ᵥ ((A_d ^ k) *ᵥ w₀)) i := rfl

/-- Time-shift law for `autonomousOutput` from offset `k₀`. -/
theorem autonomousOutput_add_time {R n_d m : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (C_d : Matrix m n_d R) (w₀ : n_d → R) (k₀ i : ℕ) :
    autonomousOutput A_d C_d w₀ (k₀ + i) =
      autonomousOutput A_d C_d (autonomousState A_d w₀ k₀) i := by
  rw [autonomousOutput, autonomousState_add_time, ← autonomousOutput]

/-- Stacked finite-horizon rollout identity `stackTraj v = O_L(A_d, C_d) *ᵥ w₀` for
`autonomousOutput`. -/
theorem stackTraj_autonomousOutput_eq {R n_d m : Type*} [CommRing R] [Fintype n_d]
    [DecidableEq n_d] (A_d : Matrix n_d n_d R) (C_d : Matrix m n_d R) (w₀ : n_d → R) (L : ℕ) :
    Matrix.stackTraj (fun k : Fin L ↦ autonomousOutput A_d C_d w₀ k) =
      Matrix.observabilityMatrixUpTo A_d C_d L *ᵥ w₀ := by
  ext ⟨k, i⟩
  rw [Matrix.stackTraj_apply, Matrix.observabilityMatrixUpTo_mulVec_apply,
    ← Matrix.mulVec_mulVec]
  rfl

/-- Every length-`L` window of `autonomousOutput` belongs to `Matrix.autonomousBehavior A_d C_d L`.
-/
theorem stackTraj_autonomousOutput_mem_autonomousBehavior {R n_d m : Type*} [CommRing R]
    [Fintype n_d] [DecidableEq n_d] (A_d : Matrix n_d n_d R) (C_d : Matrix m n_d R)
    (w₀ : n_d → R) (L : ℕ) :
    Matrix.stackTraj (fun k : Fin L ↦ autonomousOutput A_d C_d w₀ k) ∈
      Matrix.autonomousBehavior A_d C_d L :=
  Matrix.mem_autonomousBehavior_iff.mpr ⟨w₀, (stackTraj_autonomousOutput_eq A_d C_d w₀ L).symm⟩

end AutonomousDisturbance

/-! ### 2. Disturbed LTI augmented state-space model -/

section DisturbedModel

/-- Augmented state-transition matrix `[[A, B C_d], [0, A_d]]` of a plant `(A, B)` subject to an
autonomous input disturbance `(A_d, C_d)`. -/
def disturbedA {R n m n_d : Type*} [CommRing R] [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R) :
    Matrix (n ⊕ n_d) (n ⊕ n_d) R :=
  Matrix.fromBlocks A (B * C_d) 0 A_d

/-- Definitional unfolding of `disturbedA`. -/
theorem disturbedA_def {R n m n_d : Type*} [CommRing R] [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R) :
    disturbedA A B C_d A_d = Matrix.fromBlocks A (B * C_d) 0 A_d := rfl

/-- Block matrix–vector product of `disturbedA` on `Sum.elim x w`. -/
@[simp]
theorem disturbedA_mulVec {R n m n_d : Type*} [CommRing R] [Fintype n] [Fintype m] [Fintype n_d]
    (A : Matrix n n R) (B : Matrix n m R) (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R)
    (x : n → R) (w : n_d → R) :
    disturbedA A B C_d A_d *ᵥ Sum.elim x w =
      Sum.elim (A *ᵥ x + B *ᵥ (C_d *ᵥ w)) (A_d *ᵥ w) := by
  rw [disturbedA, Matrix.fromBlocks_mulVec]
  simp [Matrix.mulVec_mulVec]

/-- Augmented input matrix `[B; 0]` of the disturbed LTI state-space model. -/
def disturbedB {R n m n_d : Type*} [Zero R] (B : Matrix n m R) : Matrix (n ⊕ n_d) m R :=
  Matrix.of (Sum.elim (fun i j ↦ B i j) (fun _ _ ↦ 0))

/-- Definitional unfolding of `disturbedB`. -/
theorem disturbedB_def {R n m n_d : Type*} [Zero R] (B : Matrix n m R) :
    (disturbedB B : Matrix (n ⊕ n_d) m R) =
      Matrix.of (Sum.elim (fun i j ↦ B i j) (fun _ _ ↦ 0)) := rfl

/-- Block matrix–vector product of `disturbedB` on an input vector `u`. -/
@[simp]
theorem disturbedB_mulVec {R n m n_d : Type*} [CommRing R] [Fintype m]
    (B : Matrix n m R) (u : m → R) :
    (disturbedB B : Matrix (n ⊕ n_d) m R) *ᵥ u = Sum.elim (B *ᵥ u) 0 := by
  ext (i | i) <;> simp [disturbedB, Matrix.mulVec, dotProduct]

/-- Augmented output matrix `[C, D C_d]` of the disturbed LTI state-space model. -/
def disturbedC {R n m p n_d : Type*} [CommRing R] [Fintype m]
    (C : Matrix p n R) (D : Matrix p m R) (C_d : Matrix m n_d R) : Matrix p (n ⊕ n_d) R :=
  Matrix.of fun i ↦ Sum.elim (fun j ↦ C i j) (fun j ↦ (D * C_d) i j)

/-- Definitional unfolding of `disturbedC`. -/
theorem disturbedC_def {R n m p n_d : Type*} [CommRing R] [Fintype m]
    (C : Matrix p n R) (D : Matrix p m R) (C_d : Matrix m n_d R) :
    disturbedC C D C_d = Matrix.of fun i ↦ Sum.elim (fun j ↦ C i j) (fun j ↦ (D * C_d) i j) :=
  rfl

/-- Block matrix–vector product of `disturbedC` on `Sum.elim x w`. -/
@[simp]
theorem disturbedC_mulVec {R n m p n_d : Type*} [CommRing R] [Fintype n] [Fintype m] [Fintype n_d]
    (C : Matrix p n R) (D : Matrix p m R) (C_d : Matrix m n_d R) (x : n → R) (w : n_d → R) :
    disturbedC C D C_d *ᵥ Sum.elim x w = C *ᵥ x + (D * C_d) *ᵥ w := by
  ext i
  simp [disturbedC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Augmented disturbed state rollout identity.** The state of the
augmented disturbed model `(disturbedA, disturbedB)` from `Sum.elim xBreve₀ w₀` under control `u`
equals the pair formed by the nominal plant trajectory driven by `u + v` (`v_t = C_d A_d^t w₀`)
and the autonomous disturbance state `w_k = A_d^k w₀`. -/
theorem controlTrajectory_disturbed_eq {R n m n_d : Type*} [CommRing R] [Fintype n] [Fintype m]
    [Fintype n_d] [DecidableEq n_d]
    (A : Matrix n n R) (B : Matrix n m R) (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R)
    (xBreve₀ : n → R) (w₀ : n_d → R) (u : ℕ → m → R) (k : ℕ) :
    Matrix.controlTrajectory (disturbedA A B C_d A_d) (disturbedB B) (Sum.elim xBreve₀ w₀) u k =
      Sum.elim
        (Matrix.controlTrajectory A B xBreve₀ (fun t ↦ u t + autonomousOutput A_d C_d w₀ t) k)
        (autonomousState A_d w₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, ih, disturbedA_mulVec, disturbedB_mulVec,
      Matrix.controlTrajectory_succ, autonomousState_succ]
    ext (i | i)
    · simp only [Pi.add_apply, Sum.elim_inl, Matrix.mulVec_add, autonomousOutput]
      abel
    · simp

/-- **Augmented disturbed output identity.** The output of the augmented
disturbed model `(disturbedA, disturbedB, disturbedC, D)` from `Sum.elim xBreve₀ w₀` under control
`u` equals the output of `(A, B, C, D)` from `xBreve₀` under `t ↦ u t + v_t`. -/
theorem ltiOutput_disturbed_eq {R n m p n_d : Type*} [CommRing R] [Fintype n] [Fintype m]
    [Fintype n_d] [DecidableEq n_d]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (D : Matrix p m R)
    (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R)
    (xBreve₀ : n → R) (w₀ : n_d → R) (u : ℕ → m → R) (k : ℕ) :
    Matrix.ltiOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
        (Sum.elim xBreve₀ w₀) u k =
      Matrix.ltiOutput A B C D xBreve₀ (fun t ↦ u t + autonomousOutput A_d C_d w₀ t) k := by
  rw [Matrix.ltiOutput_apply, controlTrajectory_disturbed_eq, disturbedC_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.ltiOutput_apply, Matrix.mulVec_add]
  dsimp [autonomousOutput]
  abel

end DisturbedModel

/-! ### 3. Prediction-error autonomous difference system -/

section PredictionErrorDifference

/-- Autonomous difference state-transition matrix `[[A, -B C_d], [0, A_d]]` governing the state
discrepancy `x_tilde = x_bar - x_breve` coupled with the disturbance state `w`. -/
def diffA {R n m n_d : Type*} [CommRing R] [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R) :
    Matrix (n ⊕ n_d) (n ⊕ n_d) R :=
  Matrix.fromBlocks A (-(B * C_d)) 0 A_d

/-- Definitional unfolding of `diffA`. -/
theorem diffA_def {R n m n_d : Type*} [CommRing R] [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R) :
    diffA A B C_d A_d = Matrix.fromBlocks A (-(B * C_d)) 0 A_d := rfl

/-- Block matrix–vector product of `diffA` on `Sum.elim x w`. -/
@[simp]
theorem diffA_mulVec {R n m n_d : Type*} [CommRing R] [Fintype n] [Fintype m] [Fintype n_d]
    (A : Matrix n n R) (B : Matrix n m R) (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R)
    (x : n → R) (w : n_d → R) :
    diffA A B C_d A_d *ᵥ Sum.elim x w =
      Sum.elim (A *ᵥ x - B *ᵥ (C_d *ᵥ w)) (A_d *ᵥ w) := by
  rw [diffA, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]

/-- Autonomous difference output matrix `[C, -D C_d]` mapping `Sum.elim x_tilde w` to the output
prediction error `d = y_bar - y_hat`. -/
def diffC {R n m p n_d : Type*} [CommRing R] [Fintype m]
    (C : Matrix p n R) (D : Matrix p m R) (C_d : Matrix m n_d R) : Matrix p (n ⊕ n_d) R :=
  Matrix.of fun i ↦ Sum.elim (fun j ↦ C i j) (fun j ↦ (-(D * C_d)) i j)

/-- Definitional unfolding of `diffC`. -/
theorem diffC_def {R n m p n_d : Type*} [CommRing R] [Fintype m]
    (C : Matrix p n R) (D : Matrix p m R) (C_d : Matrix m n_d R) :
    diffC C D C_d = Matrix.of fun i ↦ Sum.elim (fun j ↦ C i j) (fun j ↦ (-(D * C_d)) i j) :=
  rfl

/-- Block matrix–vector product of `diffC` on `Sum.elim x w`. -/
@[simp]
theorem diffC_mulVec {R n m p n_d : Type*} [CommRing R] [Fintype n] [Fintype m] [Fintype n_d]
    (C : Matrix p n R) (D : Matrix p m R) (C_d : Matrix m n_d R) (x : n → R) (w : n_d → R) :
    diffC C D C_d *ᵥ Sum.elim x w = C *ᵥ x - (D * C_d) *ᵥ w := by
  ext i
  simp [diffC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- **Autonomous state-difference identity.** Under any common
control input `u`, the autonomous rollout of `diffA` from `Sum.elim (xBar₀ - xBreve₀) w₀` tracks
`Sum.elim (xBar_k - xBreve_k) w_k` exactly, cancelling `u` at every step. -/
theorem autonomousState_diff_eq {R n m n_d : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype n_d] [DecidableEq n_d]
    (A : Matrix n n R) (B : Matrix n m R) (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R)
    (xBar₀ xBreve₀ : n → R) (w₀ : n_d → R) (u : ℕ → m → R) (k : ℕ) :
    autonomousState (diffA A B C_d A_d) (Sum.elim (xBar₀ - xBreve₀) w₀) k =
      Sum.elim
        (Matrix.controlTrajectory A B xBar₀ u k -
          Matrix.controlTrajectory A B xBreve₀ (fun t ↦ u t + autonomousOutput A_d C_d w₀ t) k)
        (autonomousState A_d w₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [autonomousState_succ, ih, diffA_mulVec, Matrix.controlTrajectory_succ,
      Matrix.controlTrajectory_succ, autonomousState_succ]
    ext (i | i)
    · simp only [Sum.elim_inl, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub, Matrix.mulVec_add,
        autonomousOutput]
      ring
    · rfl

/-- **Exact control cancellation for the output prediction error.**
For every control sequence `u`, the difference `d_k = y_bar_k - y_hat_k` between the undisturbed
plant output from `xBar₀` and the disturbed augmented output from `Sum.elim xBreve₀ w₀` equals the
autonomous output of `(diffA, diffC)` from `Sum.elim (xBar₀ - xBreve₀) w₀`, independent of `u`. -/
theorem autonomousOutput_diff_eq {R n m p n_d : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype n_d] [DecidableEq n_d]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (D : Matrix p m R)
    (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R)
    (xBar₀ xBreve₀ : n → R) (w₀ : n_d → R) (u : ℕ → m → R) (k : ℕ) :
    Matrix.ltiOutput A B C D xBar₀ u k -
        Matrix.ltiOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
          (Sum.elim xBreve₀ w₀) u k =
      autonomousOutput (diffA A B C_d A_d) (diffC C D C_d) (Sum.elim (xBar₀ - xBreve₀) w₀) k := by
  rw [ltiOutput_disturbed_eq, autonomousOutput,
    autonomousState_diff_eq A B C_d A_d xBar₀ xBreve₀ w₀ u k, diffC_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.ltiOutput_apply, Matrix.ltiOutput_apply, Matrix.mulVec_sub,
    Matrix.mulVec_add]
  dsimp [autonomousOutput]
  abel

/-- Every length-`L` window of the output prediction error `d_k = y_bar_k - y_hat_k` starting at
any offset `k₀` belongs to `Matrix.autonomousBehavior (diffA A B C_d A_d) (diffC C D C_d) L`. -/
theorem predictionError_mem_autonomousBehavior {R n m p n_d : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype n_d] [DecidableEq n_d]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (D : Matrix p m R)
    (C_d : Matrix m n_d R) (A_d : Matrix n_d n_d R)
    (xBar₀ xBreve₀ : n → R) (w₀ : n_d → R) (u : ℕ → m → R) (L k₀ : ℕ) :
    Matrix.stackTraj
        (fun i : Fin L ↦
          Matrix.ltiOutput A B C D xBar₀ u (k₀ + i) -
            Matrix.ltiOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
              (Sum.elim xBreve₀ w₀) u (k₀ + i)) ∈
      Matrix.autonomousBehavior (diffA A B C_d A_d) (diffC C D C_d) L := by
  have hfun :
      (fun i : Fin L ↦
        Matrix.ltiOutput A B C D xBar₀ u (k₀ + i) -
          Matrix.ltiOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
            (Sum.elim xBreve₀ w₀) u (k₀ + i)) =
        fun i : Fin L ↦
          autonomousOutput (diffA A B C_d A_d) (diffC C D C_d)
            (autonomousState (diffA A B C_d A_d) (Sum.elim (xBar₀ - xBreve₀) w₀) k₀) i := by
    ext i j
    rw [autonomousOutput_diff_eq, autonomousOutput_add_time]
  rw [hfun]
  exact stackTraj_autonomousOutput_mem_autonomousBehavior _ _ _ L

end PredictionErrorDifference

/-! ### 4. ODeePC sliding-window dynamics, discontinuity false dynamics, and PE erasure -/

section ODeePCBuffer

/-- One-step sliding-window data update `(shift(u_d, u_new), shift(y_d, y_new))` performed at step
4 of Online DeePC. -/
def odeepcBufferStep {T : ℕ} {m p R : Type*} (u_d : Fin T → m → R) (y_d : Fin T → p → R)
    (u_new : m → R) (y_new : p → R) : (Fin T → m → R) × (Fin T → p → R) :=
  (Matrix.signalShift u_d u_new, Matrix.signalShift y_d y_new)

/-- Definitional unfolding of `odeepcBufferStep`. -/
theorem odeepcBufferStep_def {T : ℕ} {m p R : Type*} (u_d : Fin T → m → R) (y_d : Fin T → p → R)
    (u_new : m → R) (y_new : p → R) :
    odeepcBufferStep u_d y_d u_new y_new =
      (Matrix.signalShift u_d u_new, Matrix.signalShift y_d y_new) := rfl

/-- Input component of `odeepcBufferStep`. -/
@[simp, grind =]
theorem odeepcBufferStep_fst {T : ℕ} {m p R : Type*} (u_d : Fin T → m → R) (y_d : Fin T → p → R)
    (u_new : m → R) (y_new : p → R) :
    (odeepcBufferStep u_d y_d u_new y_new).1 = Matrix.signalShift u_d u_new := rfl

/-- Output component of `odeepcBufferStep`. -/
@[simp, grind =]
theorem odeepcBufferStep_snd {T : ℕ} {m p R : Type*} (u_d : Fin T → m → R) (y_d : Fin T → p → R)
    (u_new : m → R) (y_new : p → R) :
    (odeepcBufferStep u_d y_d u_new y_new).2 = Matrix.signalShift y_d y_new := rfl

private lemma signalShift_prefix_eq_succ {T : ℕ} {α : Type*} (z : Fin (T + 1) → α) :
    Matrix.signalShift (fun k : Fin T ↦ z k.castSucc) (z (Fin.last T)) =
      fun k : Fin T ↦ z k.succ := by
  ext k
  by_cases hk : (k : ℕ) + 1 < T
  · rw [Matrix.signalShift_apply_lt _ _ hk]
    exact congrArg z (Fin.ext rfl)
  · have hlast : (k : ℕ) + 1 = T := by omega
    simp only [Matrix.signalShift_def, hk, ↓reduceDIte]
    exact congrArg z (Fin.ext hlast.symm)

/-- **Trajectory continuity preservation under `odeepcBufferStep` (Section 3.2(2)).** If
`(u_ext, y_ext)` is a valid `(T + 1)`-step trajectory in `Matrix.ltiBehavior A B C D (T + 1)`, then
shifting `(u_ext ∘ castSucc, y_ext ∘ castSucc)` by `(u_ext (Fin.last T), y_ext (Fin.last T))`
yields `(u_ext ∘ succ, y_ext ∘ succ)` and preserves membership in `Matrix.ltiBehavior A B C D T`.
-/
theorem odeepcBufferStep_mem_ltiBehavior {R n m p : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype m]
    {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R} {D : Matrix p m R} {T : ℕ}
    {u_ext : Fin (T + 1) → m → R} {y_ext : Fin (T + 1) → p → R}
    (hmem : (Matrix.stackTraj u_ext, Matrix.stackTraj y_ext) ∈
      Matrix.ltiBehavior A B C D (T + 1)) :
    let buf := odeepcBufferStep (fun k : Fin T ↦ u_ext k.castSucc)
      (fun k : Fin T ↦ y_ext k.castSucc) (u_ext (Fin.last T)) (y_ext (Fin.last T))
    buf = (fun k : Fin T ↦ u_ext k.succ, fun k : Fin T ↦ y_ext k.succ) ∧
      (Matrix.stackTraj buf.1, Matrix.stackTraj buf.2) ∈ Matrix.ltiBehavior A B C D T := by
  intro buf
  have hbuf : buf = (fun k : Fin T ↦ u_ext k.succ, fun k : Fin T ↦ y_ext k.succ) :=
    Prod.ext (signalShift_prefix_eq_succ u_ext) (signalShift_prefix_eq_succ y_ext)
  refine ⟨hbuf, ?_⟩
  rw [hbuf]
  obtain ⟨x₀, hx₀⟩ := Matrix.stackTraj_mem_ltiBehavior_iff.mp hmem
  let u_nat : ℕ → m → R := fun t ↦ if ht : t < T + 1 then u_ext ⟨t, ht⟩ else 0
  rw [Matrix.stackTraj_mem_ltiBehavior_iff]
  refine ⟨Matrix.controlTrajectory A B x₀ u_nat 1, fun k ↦ ?_⟩
  dsimp only
  have hk_succ : y_ext k.succ = Matrix.ltiOutput A B C D x₀ u_nat (1 + (k : ℕ)) := by
    have hraw := hx₀ k.succ
    rwa [Fin.val_succ, Nat.add_comm (k : ℕ) 1] at hraw
  rw [hk_succ, Matrix.ltiOutput_add_time]
  refine Matrix.ltiOutput_congr fun t ht ↦ ?_
  have htT : t < T := lt_of_le_of_lt ht k.isLt
  have ht1 : 1 + t < T + 1 := by omega
  simp only [u_nat, ht1, htT, ↓reduceDIte]
  exact congrArg u_ext (Fin.ext (Nat.add_comm 1 t))

/-- **Discontinuity false-dynamics theorem (Section 3.2(2), line 992).** There exist an LTI system
`(A, B, C, D)` over `ℝ`, a valid offline trajectory `(u_d, y_d) ∈ ltiBehavior A B C D 2`, and a
valid one-step measurement `(u_new, y_new)` from a discontinuous state such that the shifted buffer
`buf := odeepcBufferStep u_d y_d (u_new 0) (y_new 0)` violates `ltiBehavior A B C D 2` and its
order-`2` Hankel span contains false trajectories outside `ltiBehavior A B C D 2`. -/
theorem exists_odeepcBufferStep_discontinuous_false_dynamics :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (u_d : Fin 2 → Fin 1 → ℝ) (y_d : Fin 2 → Fin 1 → ℝ)
      (u_new : Fin 1 → Fin 1 → ℝ) (y_new : Fin 1 → Fin 1 → ℝ),
      (Matrix.stackTraj u_d, Matrix.stackTraj y_d) ∈ Matrix.ltiBehavior A B C D 2 ∧
      (Matrix.stackTraj u_new, Matrix.stackTraj y_new) ∈ Matrix.ltiBehavior A B C D 1 ∧
      let buf := odeepcBufferStep u_d y_d (u_new 0) (y_new 0)
      (Matrix.stackTraj buf.1, Matrix.stackTraj buf.2) ∉ Matrix.ltiBehavior A B C D 2 ∧
        ¬ (Matrix.ioHankelSpan 2 (le_refl 2) buf.1 buf.2 ≤ Matrix.ltiBehavior A B C D 2) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  let u_d : Fin 2 → Fin 1 → ℝ := 0
  let y_d : Fin 2 → Fin 1 → ℝ := 0
  let u_new : Fin 1 → Fin 1 → ℝ := 0
  let y_new : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hd : (Matrix.stackTraj u_d, Matrix.stackTraj y_d) ∈ Matrix.ltiBehavior A B C D 2 := by
    rw [Matrix.mem_ltiBehavior_iff]
    refine ⟨0, ?_⟩
    ext ⟨k, i⟩; simp [u_d, y_d, D, Matrix.impulseToeplitz_def, Matrix.mulVec, dotProduct]
  have hnew : (Matrix.stackTraj u_new, Matrix.stackTraj y_new) ∈ Matrix.ltiBehavior A B C D 1 := by
    rw [Matrix.mem_ltiBehavior_iff]
    refine ⟨fun _ ↦ 1, ?_⟩
    ext ⟨k, i⟩
    fin_cases k; fin_cases i
    simp [A, C, D, u_new, y_new, Matrix.impulseToeplitz_def, Matrix.mulVec, dotProduct]
  let buf := odeepcBufferStep u_d y_d (u_new 0) (y_new 0)
  have hnotmem :
      (Matrix.stackTraj buf.1, Matrix.stackTraj buf.2) ∉ Matrix.ltiBehavior A B C D 2 := by
    rw [Matrix.mem_ltiBehavior_iff]
    rintro ⟨x₀, hx₀⟩
    have h0 := congrFun hx₀ (0, 0)
    have h1 := congrFun hx₀ (1, 0)
    have htoep : Matrix.impulseToeplitz A B C D 2 *ᵥ Matrix.stackTraj buf.1 = 0 := by
      ext ⟨k, i⟩
      simp [B, D, Matrix.impulseToeplitz_def, Matrix.mulVec, dotProduct]
    rw [htoep, Pi.add_apply, Pi.zero_apply, add_zero,
      Matrix.observabilityMatrixUpTo_mulVec_apply] at h0 h1
    have hb0 : Matrix.stackTraj buf.2 (0, 0) = 0 := by simp [buf, odeepcBufferStep, y_d]
    have hb1 : Matrix.stackTraj buf.2 (1, 0) = 1 := by
      simpa [buf, odeepcBufferStep, y_new] using
        congrFun (Matrix.signalShift_apply_last y_d (y_new 0)) 0
    rw [hb0] at h0
    rw [hb1] at h1
    simp [A, C, Matrix.mulVec, dotProduct] at h0 h1
    linarith
  have hspan_mem :
      (Matrix.stackTraj buf.1, Matrix.stackTraj buf.2) ∈
        Matrix.ioHankelSpan 2 (le_refl 2) buf.1 buf.2 := by
    rw [Matrix.mem_ioHankelSpan_iff]
    refine ⟨fun _ ↦ 1, ?_, ?_⟩
    · ext ⟨k, i⟩; simp [Matrix.mulVec, dotProduct]
    · ext ⟨k, i⟩; simp [Matrix.mulVec, dotProduct]
  exact ⟨A, B, C, D, u_d, y_d, u_new, y_new, hd, hnew, hnotmem,
    fun hle ↦ hnotmem (hle hspan_mem)⟩

/-- **ODeePC model erasure under constant unperturbed input (Section 3.2(ii)).** Over a field `K`,
if ODeePC updates its length-`T` buffer for `T` consecutive steps with a constant unperturbed
control `c : m → K` and measurement sequence `y_seq : ℕ → p → K`, the resulting input buffer fails
`Matrix.IsPersistentlyExciting L` whenever `2 ≤ L * Fintype.card m`. -/
theorem odeepc_not_isPersistentlyExciting_after_const_steps {K m p : Type*} [Field K] [Fintype m]
    {L T : ℕ} (hL : 2 ≤ L * Fintype.card m) (u_d : Fin T → m → K) (y_d : Fin T → p → K)
    (c : m → K) (y_seq : ℕ → p → K) :
    ¬ Matrix.IsPersistentlyExciting L
      ((Nat.rec (motive := fun _ ↦ (Fin T → m → K) × (Fin T → p → K)) (u_d, y_d)
        (fun k buf ↦ odeepcBufferStep buf.1 buf.2 c (y_seq k)) T).1) := by
  have hfst : ∀ k : ℕ,
      (Nat.rec (motive := fun _ ↦ (Fin T → m → K) × (Fin T → p → K)) (u_d, y_d)
        (fun j buf ↦ odeepcBufferStep buf.1 buf.2 c (y_seq j)) k).1 =
        (fun s ↦ Matrix.signalShift s c)^[k] u_d := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact congrArg (Matrix.signalShift · c) ih
  rw [hfst T]
  exact Matrix.not_isPersistentlyExciting_iterate_signalShift_const hL u_d c

end ODeePCBuffer

/-! ### 5. MDeePC mosaic column append and rank enrichment -/

section MosaicDeePC

/-- Append a new trajectory window column `c : ρ → R` to a mosaic behavior matrix
`M : Matrix ρ (Fin k) R` (`\label{subsec:mdeepc}`, Section 3.1.3). -/
def mosaicAppendCol {ρ R : Type*} {k : ℕ} (M : Matrix ρ (Fin k) R) (c : ρ → R) :
    Matrix ρ (Fin (k + 1)) R :=
  Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ R) (M i) (c i) j

/-- Definitional unfolding of `mosaicAppendCol`. -/
theorem mosaicAppendCol_def {ρ R : Type*} {k : ℕ} (M : Matrix ρ (Fin k) R) (c : ρ → R) :
    mosaicAppendCol M c = Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ R) (M i) (c i) j := rfl

/-- Evaluation of `mosaicAppendCol` on an existing column `j.castSucc`. -/
@[simp, grind =]
theorem mosaicAppendCol_apply_castSucc {ρ R : Type*} {k : ℕ} (M : Matrix ρ (Fin k) R)
    (c : ρ → R) (i : ρ) (j : Fin k) :
    mosaicAppendCol M c i j.castSucc = M i j := by
  simp [mosaicAppendCol]

/-- Evaluation of `mosaicAppendCol` on the newly appended column `Fin.last k`. -/
@[simp, grind =]
theorem mosaicAppendCol_apply_last {ρ R : Type*} {k : ℕ} (M : Matrix ρ (Fin k) R)
    (c : ρ → R) (i : ρ) :
    mosaicAppendCol M c i (Fin.last k) = c i := by
  simp [mosaicAppendCol]

/-- Matrix–vector product of `mosaicAppendCol M c` on `Fin.snoc g α`. -/
theorem mosaicAppendCol_mulVec_snoc {ρ R : Type*} [CommSemiring R] {k : ℕ}
    (M : Matrix ρ (Fin k) R) (c : ρ → R) (g : Fin k → R) (α : R) :
    mosaicAppendCol M c *ᵥ Fin.snoc (α := fun _ ↦ R) g α = M *ᵥ g + α • c := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]

/-- Column space of `mosaicAppendCol M c` equals `range M.mulVecLin ⊔ span R {c}`. -/
theorem range_mosaicAppendCol_eq_sup_span {ρ R : Type*} [CommSemiring R] {k : ℕ}
    (M : Matrix ρ (Fin k) R) (c : ρ → R) :
    LinearMap.range (mosaicAppendCol M c).mulVecLin =
      LinearMap.range M.mulVecLin ⊔ Submodule.span R {c} := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨g, rfl⟩
    have hsnoc : g = Fin.snoc (α := fun _ ↦ R) (fun j : Fin k ↦ g j.castSucc) (g (Fin.last k)) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
    rw [Matrix.mulVecLin_apply, hsnoc, mosaicAppendCol_mulVec_snoc]
    exact Submodule.add_mem_sup ⟨_, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c)))
  · rintro _ ⟨g, rfl⟩
    refine ⟨Fin.snoc (α := fun _ ↦ R) g 0, ?_⟩
    rw [Matrix.mulVecLin_apply, mosaicAppendCol_mulVec_snoc, zero_smul, add_zero]
    rfl
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨Fin.snoc (α := fun _ ↦ R) 0 1, ?_⟩
    rw [Matrix.mulVecLin_apply, mosaicAppendCol_mulVec_snoc, Matrix.mulVec_zero, zero_add,
      one_smul]

/-- Appending a column to a mosaic Hankel matrix monotonically preserves its column space. -/
theorem range_mulVecLin_le_mosaicAppendCol {ρ R : Type*} [CommSemiring R] {k : ℕ}
    (M : Matrix ρ (Fin k) R) (c : ρ → R) :
    LinearMap.range M.mulVecLin ≤ LinearMap.range (mosaicAppendCol M c).mulVecLin := by
  rw [range_mosaicAppendCol_eq_sup_span]
  exact le_sup_left

/-- Over any field, appending a column to a mosaic matrix does not decrease its rank. -/
theorem rank_le_rank_mosaicAppendCol {ρ K : Type*} [Field K] {k : ℕ}
    (M : Matrix ρ (Fin k) K) (c : ρ → K) :
    M.rank ≤ (mosaicAppendCol M c).rank := by
  have : Module.Finite K (LinearMap.range (mosaicAppendCol M c).mulVecLin) :=
    Module.Finite.range _
  exact Submodule.finrank_mono (range_mulVecLin_le_mosaicAppendCol M c)

/-- **MDeePC rank-enrichment acceptance criterion (`\label{subsec:mdeepc}`, lines 985–987).** Over
a field `K`, appending a candidate trajectory column `c` strictly increases the rank of `M` if and
only if `c` does not already lie in the column space of `M` (while increasing the optimization
decision dimension from `k` to `k + 1`). -/
theorem rank_lt_rank_mosaicAppendCol_iff {ρ K : Type*} [Field K] {k : ℕ}
    (M : Matrix ρ (Fin k) K) (c : ρ → K) :
    M.rank < (mosaicAppendCol M c).rank ↔ c ∉ LinearMap.range M.mulVecLin := by
  have : Module.Finite K (LinearMap.range (mosaicAppendCol M c).mulVecLin) :=
    Module.Finite.range _
  constructor
  · intro hlt hc
    have heq : LinearMap.range (mosaicAppendCol M c).mulVecLin = LinearMap.range M.mulVecLin := by
      rw [range_mosaicAppendCol_eq_sup_span, sup_eq_left, Submodule.span_singleton_le_iff_mem]
      exact hc
    rw [Matrix.rank, Matrix.rank, heq] at hlt
    exact lt_irrefl _ hlt
  · intro hnotmem
    rw [Matrix.rank, Matrix.rank]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (range_mulVecLin_le_mosaicAppendCol M c) fun heq ↦ hnotmem ?_)
    rw [heq, range_mosaicAppendCol_eq_sup_span]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton c))

end MosaicDeePC

end Papers.arxiv_2607_07082
