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

public import Papers.arxiv_2602_12047.EllipsoidalCalibration
public import Papers.arxiv_2602_12047.SystemLevelSynthesis

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Closed-Loop SLS Rollout Realization, Feasible-Set Safety, and Counterexamples

Deterministic closed-loop rollout dynamics under causal System Level Synthesis (SLS)
disturbance-feedback controllers, Taylor dynamics-linearization remainders, Cholesky unit-ball
disturbance extraction, reachable-tube realization, feasible-set safety under affine LTV,
separable, and remainder-inflated nonlinear models, factorized feedback-gain scale invariance,
and verified scalar counterexamples for `arXiv:2602.12047v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_12047.dynamicsLinRemainder`,
  `Papers.arxiv_2602_12047.isUnit_det_or_eq_zero_errorScaleMatrix`,
  `Papers.arxiv_2602_12047.inv_toEuclideanLin_mem_unitBall_and_apply`,
  `Papers.arxiv_2602_12047.inv_errorScaleMatrix_mem_unitBall_and_apply`: learned-dynamics Taylor
  remainder and Cholesky preimage extraction into `unitBall nx`.
- `Papers.arxiv_2602_12047.closedLoopStep`, `Papers.arxiv_2602_12047.closedLoopState`,
  `Papers.arxiv_2602_12047.closedLoopControl`, `Papers.arxiv_2602_12047.closedLoopDisturbance`:
  causal closed-loop plant rollout under the SLS disturbance-feedback controller.
- `Papers.arxiv_2602_12047.closedLoop_eq_slsResponse_of_mem_image_unitBall`,
  `Papers.arxiv_2602_12047.closedLoop_mem_feasibleSet_ltv`,
  `Papers.arxiv_2602_12047.closedLoop_mem_feasibleSet_ltv_separable`,
  `Papers.arxiv_2602_12047.closedLoop_mem_feasibleSet_nonlinear`,
  `Papers.arxiv_2602_12047.closedLoop_mem_feasibleSet_nonlinear_separable`,
  `Papers.arxiv_2602_12047.closedLoopState_scale_invariance`,
  `Papers.arxiv_2602_12047.closedLoopControl_scale_invariance`: tube realization, feasible-set
  safety, and right-scaling gain invariance.
- `Papers.arxiv_2602_12047.counterexample_concatenated_constraint_tightening`,
  `Papers.arxiv_2602_12047.counterexample_uninflated_nonlinear_dynamics_remainder`: explicit
  counterexamples on `StateVec 1` and `ControlVec 1` certifying both Section 4.2 discrepancies.

## Source correspondence

In `l4dc2026-sample.tex` (`arXiv:2602.12047v1`):
- `\label{eq:dynamics}`, `\label{eq:state_sls}`: `closedLoopStep`,
  `closedLoopState`, `closedLoopControl`, `closedLoopDisturbance`, `closedLoopState_succ`,
  `closedLoopControl_eq_slsControlResponse`.
- `\label{sec:sls_plus_cp_bound}`,
  `\label{cor:rollout_prob}`: `dynamicsLinRemainder`, `closedLoop_mem_feasibleSet_ltv`,
  `closedLoop_mem_feasibleSet_ltv_separable`, `closedLoop_mem_feasibleSet_nonlinear`,
  `closedLoop_mem_feasibleSet_nonlinear_separable`.

## Formalization notes

Two discrepancies in `\label{eq:nonlinear_sls}` and `\label{cor:rollout_prob}` of
`arXiv:2602.12047v1` are verified here on `StateVec 1` and `ControlVec 1`:
`concatTighteningNorm` under-tightens coupled state-control constraints by up to $\sqrt{2}$
(`counterexample_concatenated_constraint_tightening`), and uninflated $\Phi^x_{j+1,j} = V_j$ omits
the nonlinear Taylor remainder $r^{\hat f}_j$
(`counterexample_uninflated_nonlinear_dynamics_remainder`). See
`Papers/arxiv_2602_12047/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Metric ProbabilityTheory Real Set WithLp
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2602_12047

/-! ### 1. Dynamics linearization remainder and Cholesky disturbance extraction -/

/-- First-order Taylor linearization remainder
$r^{\hat f}(x, u; z, v) := \hat f(x, u) - \hat f(z, v) - A (x - z) - B (u - v)$ of `fHat` around
`(z, v)`. -/
def dynamicsLinRemainder {nx nu : ℕ} (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z : StateVec nx) (v : ControlVec nu) (x : StateVec nx) (u : ControlVec nu) : StateVec nx :=
  fHat x u - fHat z v - A.toEuclideanLin (x - z) - B.toEuclideanLin (u - v)

theorem dynamicsLinRemainder_def {nx nu : ℕ} (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z : StateVec nx) (v : ControlVec nu) (x : StateVec nx) (u : ControlVec nu) :
    dynamicsLinRemainder fHat A B z v x u =
      fHat x u - fHat z v - A.toEuclideanLin (x - z) - B.toEuclideanLin (u - v) := rfl

@[simp, grind =]
theorem dynamicsLinRemainder_self {nx nu : ℕ} (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z : StateVec nx) (v : ControlVec nu) :
    dynamicsLinRemainder fHat A B z v z v = 0 := by simp [dynamicsLinRemainder_def]

/-- For any affine model $\hat f(x, u) = A x + B u + c$, `dynamicsLinRemainder` vanishes. -/
theorem dynamicsLinRemainder_affine {nx nu : ℕ}
    {fHat : StateVec nx → ControlVec nu → StateVec nx} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ} {c : StateVec nx}
    (hAff : ∀ x u, fHat x u = A.toEuclideanLin x + B.toEuclideanLin u + c)
    (z : StateVec nx) (v : ControlVec nu) (x : StateVec nx) (u : ControlVec nu) :
    dynamicsLinRemainder fHat A B z v x u = 0 := by
  rw [dynamicsLinRemainder_def, hAff x u, hAff z v, map_sub, map_sub]; abel

/-- Decomposition of `f x u` around `(z, v)` into nominal prediction, linear terms, and residuals.
-/
theorem apply_eq_nominal_add_linear_add_error_remainder {nx nu : ℕ}
    (f fHat : StateVec nx → ControlVec nu → StateVec nx) (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (z : StateVec nx) (v : ControlVec nu)
    (x : StateVec nx) (u : ControlVec nu) :
    f x u = fHat z v + A.toEuclideanLin (x - z) + B.toEuclideanLin (u - v) +
      (dynamicsError f fHat x u + dynamicsLinRemainder fHat A B z v x u) := by
  rw [dynamicsError_def, dynamicsLinRemainder_def]; abel

/-- Whenever $q \ne 0$, `errorScaleMatrix hS q` has invertible determinant in $\mathbb{R}$. -/
theorem isUnit_det_errorScaleMatrix {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) {q : ℝ} (hq : q ≠ 0) : IsUnit (errorScaleMatrix hS q).det := by
  rw [errorScaleMatrix_def, Matrix.det_smul, Fintype.card_fin]
  exact isUnit_iff_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero nx hq) (det_pos_choleskyFactorOfPosDef hS).ne')

/-- Every `errorScaleMatrix hS q` either has unit determinant or equals the zero matrix. -/
theorem isUnit_det_or_eq_zero_errorScaleMatrix {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) (q : ℝ) :
    IsUnit (errorScaleMatrix hS q).det ∨ errorScaleMatrix hS q = 0 := by
  by_cases hq : q = 0
  · exact Or.inr (hq ▸ errorScaleMatrix_zero hS)
  · exact Or.inl (isUnit_det_errorScaleMatrix hS hq)

/-- **Normalized Disturbance Extraction**: for any nonsingular or zero matrix $V$, applying $V^{-1}$
to $w \in V \mathcal{B}^{n_x}$ yields $\xi = V^{-1} w \in \mathcal{B}^{n_x}$ with $V \xi = w$. -/
theorem inv_toEuclideanLin_mem_unitBall_and_apply {nx : ℕ} {V : Matrix (Fin nx) (Fin nx) ℝ}
    (hV : IsUnit V.det ∨ V = 0) {w : StateVec nx} (hw : w ∈ V.toEuclideanLin '' unitBall nx) :
    V⁻¹.toEuclideanLin w ∈ unitBall nx ∧ V.toEuclideanLin (V⁻¹.toEuclideanLin w) = w := by
  obtain ⟨ξ, hξ, rfl⟩ := hw
  rcases hV with hdet | rfl
  · have hleft : V⁻¹.toEuclideanLin (V.toEuclideanLin ξ) = ξ := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul V hdet,
        Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hleft]; exact ⟨hξ, rfl⟩
  · simp

/-- Normalized disturbance extraction specialized to `errorScaleMatrix hS q`. -/
theorem inv_errorScaleMatrix_mem_unitBall_and_apply {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) {q : ℝ} {w : StateVec nx}
    (hw : w ∈ (errorScaleMatrix hS q).toEuclideanLin '' unitBall nx) :
    (errorScaleMatrix hS q)⁻¹.toEuclideanLin w ∈ unitBall nx ∧
      (errorScaleMatrix hS q).toEuclideanLin ((errorScaleMatrix hS q)⁻¹.toEuclideanLin w) = w :=
  inv_toEuclideanLin_mem_unitBall_and_apply (isUnit_det_or_eq_zero_errorScaleMatrix hS q) hw

/-! ### 2. Causal closed-loop rollout under SLS disturbance-feedback controller -/

/-- Recursive closed-loop trajectory step `(x_k, u_k, ξ_k)` realized by executing the causal SLS
disturbance-feedback controller on the true plant `fStep` from initial state `x₀`. -/
def closedLoopStep {T nx nu : ℕ} (fStep : Fin T → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx) (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ) (V : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) :
    Fin T → StateVec nx × ControlVec nu × StateVec nx
  | ⟨0, h0⟩ =>
    let x0 := x₀; let u0 := v ⟨0, h0⟩
    let w0 := dynamicsError (fStep ⟨0, h0⟩) fHat x0 u0 +
      dynamicsLinRemainder fHat (A ⟨0, h0⟩) (B ⟨0, h0⟩) (z ⟨0, h0⟩) (v ⟨0, h0⟩) x0 u0
    (x0, u0, (V ⟨0, h0⟩)⁻¹.toEuclideanLin w0)
  | ⟨m + 1, hm⟩ =>
    let prev := closedLoopStep fStep fHat A B V x₀ z v Φu ⟨m, Nat.lt_of_succ_lt hm⟩
    let xm1 := fStep ⟨m, Nat.lt_of_succ_lt hm⟩ prev.1 prev.2.1
    let um1 := v ⟨m + 1, hm⟩ + ∑ j : Fin (m + 1),
      (Φu ⟨m + 1, hm⟩ ⟨j.1, lt_trans j.2 hm⟩).toEuclideanLin
        (closedLoopStep fStep fHat A B V x₀ z v Φu ⟨j.1, lt_trans j.2 hm⟩).2.2
    let wm1 := dynamicsError (fStep ⟨m + 1, hm⟩) fHat xm1 um1 +
      dynamicsLinRemainder fHat (A ⟨m + 1, hm⟩) (B ⟨m + 1, hm⟩) (z ⟨m + 1, hm⟩) (v ⟨m + 1, hm⟩)
        xm1 um1
    (xm1, um1, (V ⟨m + 1, hm⟩)⁻¹.toEuclideanLin wm1)
termination_by k => k.1
decreasing_by all_goals omega

section RolloutProperties

variable {T nx nu : ℕ} (fStep : Fin T → StateVec nx → ControlVec nu → StateVec nx)
variable (fHat : StateVec nx → ControlVec nu → StateVec nx)
variable (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
variable (V : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (x₀ : StateVec nx)
variable (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
variable (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)

/-- Realized closed-loop state trajectory $x_k$ along `closedLoopStep`. -/
def closedLoopState (k : Fin T) : StateVec nx := (closedLoopStep fStep fHat A B V x₀ z v Φu k).1

/-- Realized closed-loop control input sequence $u_k$ along `closedLoopStep`. -/
def closedLoopControl (k : Fin T) : ControlVec nu :=
  (closedLoopStep fStep fHat A B V x₀ z v Φu k).2.1

/-- Extracted normalized closed-loop disturbance sequence $\xi_k = V_k^{-1} (e_k + r_k^{\hat f})$.
-/
def closedLoopDisturbance (k : Fin T) : StateVec nx :=
  (closedLoopStep fStep fHat A B V x₀ z v Φu k).2.2

@[simp, grind =]
theorem closedLoopState_zero (h0 : 0 < T) :
    closedLoopState fStep fHat A B V x₀ z v Φu ⟨0, h0⟩ = x₀ := by
  rw [closedLoopState, closedLoopStep]

@[simp, grind =]
theorem closedLoopControl_zero (h0 : 0 < T) :
    closedLoopControl fStep fHat A B V x₀ z v Φu ⟨0, h0⟩ = v ⟨0, h0⟩ := by
  rw [closedLoopControl, closedLoopStep]

/-- True nonlinear plant state evolution $x_{m+1} = f_m(x_m, u_m)$ along `closedLoopState`. -/
theorem closedLoopState_succ (m : ℕ) (hm : m + 1 < T) :
    closedLoopState fStep fHat A B V x₀ z v Φu ⟨m + 1, hm⟩ = fStep ⟨m, Nat.lt_of_succ_lt hm⟩
      (closedLoopState fStep fHat A B V x₀ z v Φu ⟨m, Nat.lt_of_succ_lt hm⟩)
      (closedLoopControl fStep fHat A B V x₀ z v Φu ⟨m, Nat.lt_of_succ_lt hm⟩) := by
  rw [closedLoopState, closedLoopStep]; rfl

/-- Explicit formula for `closedLoopDisturbance` at step `k` in terms of `(x_k, u_k)`. -/
theorem closedLoopDisturbance_eq (k : Fin T) :
    closedLoopDisturbance fStep fHat A B V x₀ z v Φu k = (V k)⁻¹.toEuclideanLin
      (dynamicsError (fStep k) fHat (closedLoopState fStep fHat A B V x₀ z v Φu k)
          (closedLoopControl fStep fHat A B V x₀ z v Φu k) +
        dynamicsLinRemainder fHat (A k) (B k) (z k) (v k)
          (closedLoopState fStep fHat A B V x₀ z v Φu k)
          (closedLoopControl fStep fHat A B V x₀ z v Φu k)) := by
  rcases k with ⟨_ | m, hk⟩ <;>
    rw [closedLoopDisturbance, closedLoopState, closedLoopControl, closedLoopStep]

/-- Exact identity between `closedLoopControl` and `slsControlResponse`. -/
theorem closedLoopControl_eq_slsControlResponse (k : Fin T) :
    closedLoopControl fStep fHat A B V x₀ z v Φu k =
      slsControlResponse v Φu (closedLoopDisturbance fStep fHat A B V x₀ z v Φu) k := by
  rcases k with ⟨_ | m, hm⟩
  · rw [closedLoopControl_zero, slsControlResponse_zero]
  · rw [closedLoopControl, closedLoopStep, slsControlResponse_def]
    exact congrArg (v ⟨m + 1, hm⟩ + ·)
      (Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ (⟨j.1, lt_trans j.2 hm⟩ : Fin T))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr j.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j' hj' ↦ ⟨⟨j'.1, Fin.lt_def.mp (Finset.mem_filter.mp hj').2⟩, Finset.mem_univ _,
          Fin.ext rfl⟩) (fun _ _ ↦ rfl))

end RolloutProperties

section TubeAndSafety

variable {T nx nu nc : ℕ} {fStep : Fin T → StateVec nx → ControlVec nu → StateVec nx}
variable {fHat : StateVec nx → ControlVec nu → StateVec nx}
variable {A : Fin T → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin T → Matrix (Fin nx) (Fin nu) ℝ}
variable {V S : Fin T → Matrix (Fin nx) (Fin nx) ℝ} {x₀ : StateVec nx}
variable {z : Fin T → StateVec nx} {v : Fin T → ControlVec nu}
variable {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ}
variable {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ}
variable {g : Fin nc → StateVec nx → ControlVec nu → ℝ} {b : Fin nc → ℝ}
variable {gx : Fin nc → Fin T → StateVec nx} {gu : Fin nc → Fin T → ControlVec nu}
variable {gLin : Fin nc → StateVec nx → ControlVec nu → ℝ}

/-- **Deterministic Rollout Tube Realization**: when `(z, v)` is nominal for `fHat`,
`SatisfiesSLSAffine A B V Φx Φu` holds, and every step disturbance $e_j + r_j^{\hat f}$ ($j < k$)
lies in $V_j \mathcal{B}^{n_x}$, extracted disturbances lie in `unitBall nx`, `x_k` equals
`slsStateResponse`, and `toJointVec x_k u_k` lies in `slsJointTube`. -/
theorem closedLoop_eq_slsResponse_of_mem_image_unitBall
    (hNom : IsNominalTrajectory fHat x₀ z v) (hSLS : SatisfiesSLSAffine A B V Φx Φu) {k : Fin T}
    (hV : ∀ j < k, IsUnit (V j).det ∨ V j = 0)
    (hErr : ∀ j < k, dynamicsError (fStep j) fHat (closedLoopState fStep fHat A B V x₀ z v Φu j)
        (closedLoopControl fStep fHat A B V x₀ z v Φu j) +
      dynamicsLinRemainder fHat (A j) (B j) (z j) (v j)
        (closedLoopState fStep fHat A B V x₀ z v Φu j)
        (closedLoopControl fStep fHat A B V x₀ z v Φu j) ∈ (V j).toEuclideanLin '' unitBall nx) :
    let ξ := closedLoopDisturbance fStep fHat A B V x₀ z v Φu
    (∀ j < k, ξ j ∈ unitBall nx) ∧
      closedLoopState fStep fHat A B V x₀ z v Φu k = slsStateResponse z Φx ξ k ∧
      toJointVec (closedLoopState fStep fHat A B V x₀ z v Φu k)
        (closedLoopControl fStep fHat A B V x₀ z v Φu k) ∈ slsJointTube z v Φx Φu k := by
  let ξ := closedLoopDisturbance fStep fHat A B V x₀ z v Φu
  have hξp : ∀ j < k, ξ j ∈ unitBall nx ∧ (V j).toEuclideanLin (ξ j) =
      dynamicsError (fStep j) fHat (closedLoopState fStep fHat A B V x₀ z v Φu j)
        (closedLoopControl fStep fHat A B V x₀ z v Φu j) +
      dynamicsLinRemainder fHat (A j) (B j) (z j) (v j)
        (closedLoopState fStep fHat A B V x₀ z v Φu j)
        (closedLoopControl fStep fHat A B V x₀ z v Φu j) := fun j hj ↦ by
    simpa only [ξ, closedLoopDisturbance_eq] using
      inv_toEuclideanLin_mem_unitBall_and_apply (hV j hj) (hErr j hj)
  have hξ : ∀ j < k, ξ j ∈ unitBall nx := fun j hj ↦ (hξp j hj).1
  have hstate : ∀ (m : ℕ) (hm : m ≤ k.1),
      closedLoopState fStep fHat A B V x₀ z v Φu ⟨m, lt_of_le_of_lt hm k.2⟩ =
        slsStateResponse z Φx ξ ⟨m, lt_of_le_of_lt hm k.2⟩ := by
    intro m; induction m with
    | zero =>
      intro hm; have h0 := lt_of_le_of_lt hm k.2
      rw [closedLoopState_zero, slsStateResponse_zero, (isNominalTrajectory_iff.mp hNom).1 h0]
    | succ m ih =>
      intro hm; have hm1 := lt_of_le_of_lt hm k.2
      let j' : Fin T := ⟨m, Nat.lt_of_succ_lt hm1⟩
      rw [closedLoopState_succ, apply_eq_nominal_add_linear_add_error_remainder (fStep j') fHat
        (A j') (B j') (z j') (v j'), ← (hξp j' (Fin.lt_def.mpr (Nat.lt_of_succ_le hm))).2,
        ← (isNominalTrajectory_iff.mp hNom).2 m hm1, ih (Nat.le_of_succ_le hm),
        closedLoopControl_eq_slsControlResponse,
        sub_eq_iff_eq_add.mp (slsStateResponse_sub_nominal_succ hSLS z v ξ m hm1)]
      abel
  have hxk := hstate k.1 le_rfl
  refine ⟨hξ, hxk, ?_⟩
  rw [hxk, closedLoopControl_eq_slsControlResponse]
  exact toJointVec_slsResponse_mem_slsJointTube z v Φx Φu hξ

private lemma ltv_rollout_eq_slsResponse (hS : ∀ j, (S j).PosDef) {q : Fin T → ℝ} {k : Fin T}
    (hq : ∀ j < k, 0 ≤ q j) (hV : ∀ j < k, V j = errorScaleMatrix (hS j) (q j))
    (hRem : ∀ j < k, ∀ x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u = 0)
    (hNom : IsNominalTrajectory fHat x₀ z v) (hSLS : SatisfiesSLSAffine A B V Φx Φu)
    (hErr : ∀ j < k, dynamicsError (fStep j) fHat (closedLoopState fStep fHat A B V x₀ z v Φu j)
      (closedLoopControl fStep fHat A B V x₀ z v Φu j) ∈ errorEllipsoid (S j) (q j : EReal)) :
    (∀ j < k, closedLoopDisturbance fStep fHat A B V x₀ z v Φu j ∈ unitBall nx) ∧
      closedLoopState fStep fHat A B V x₀ z v Φu k =
        slsStateResponse z Φx (closedLoopDisturbance fStep fHat A B V x₀ z v Φu) k := by
  have hVu : ∀ j < k, IsUnit (V j).det ∨ V j = 0 := fun j hj ↦
    hV j hj ▸ isUnit_det_or_eq_zero_errorScaleMatrix (hS j) (q j)
  have hImg : ∀ j < k, dynamicsError (fStep j) fHat (closedLoopState fStep fHat A B V x₀ z v Φu j)
      (closedLoopControl fStep fHat A B V x₀ z v Φu j) +
    dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) (closedLoopState fStep fHat A B V x₀ z v Φu j)
      (closedLoopControl fStep fHat A B V x₀ z v Φu j) ∈ (V j).toEuclideanLin '' unitBall nx :=
    fun j hj ↦ by
      rw [hRem j hj, add_zero, hV j hj, ← errorEllipsoid_coe_eq_image_unitBall (hS j) (hq j hj)]
      exact hErr j hj
  obtain ⟨hξ, hxk, _⟩ := closedLoop_eq_slsResponse_of_mem_image_unitBall hNom hSLS hVu hImg
  exact ⟨hξ, hxk⟩

/-- **Deterministic Closed-Loop Feasible-Set Safety (Affine LTV)**: when `dynamicsLinRemainder = 0`,
$V_j = q_j L_j$ scales the Cholesky factor of $S_j \succ 0$, `SatisfiesSummedTightening` holds with
valid `gLin`, and step-$j$ model errors ($j < k$) lie in `errorEllipsoid (S j) (q j)`, the realized
pair satisfies `(x_k, u_k) ∈ feasibleSet g b`. -/
theorem closedLoop_mem_feasibleSet_ltv (hS : ∀ j, (S j).PosDef) {q : Fin T → ℝ} {k : Fin T}
    (hq : ∀ j < k, 0 ≤ q j) (hV : ∀ j < k, V j = errorScaleMatrix (hS j) (q j))
    (hRem : ∀ j < k, ∀ x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u = 0)
    (hNom : IsNominalTrajectory fHat x₀ z v) (hSLS : SatisfiesSLSAffine A B V Φx Φu)
    (hTight : SatisfiesSummedTightening g b gx gu gLin z v Φx Φu)
    (hLin : ∀ i : Fin nc, ∀ x ∈ slsStateTube z Φx k, ∀ u ∈ slsControlTube v Φu k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k))
    (hErr : ∀ j < k, dynamicsError (fStep j) fHat (closedLoopState fStep fHat A B V x₀ z v Φu j)
      (closedLoopControl fStep fHat A B V x₀ z v Φu j) ∈ errorEllipsoid (S j) (q j : EReal)) :
    (closedLoopState fStep fHat A B V x₀ z v Φu k,
      closedLoopControl fStep fHat A B V x₀ z v Φu k) ∈ feasibleSet g b := by
  obtain ⟨hξ, hxk⟩ := ltv_rollout_eq_slsResponse hS hq hV hRem hNom hSLS hErr
  rw [hxk, closedLoopControl_eq_slsControlResponse]
  exact slsResponse_mem_feasibleSet_of_summedTightening hTight hξ hLin

/-- **Deterministic Closed-Loop Feasible-Set Safety (Separable Constraints)**: under separable
constraint gradients (`gu i k = 0 ∨ gx i k = 0`), literal `SatisfiesConcatTightening` suffices for
`(x_k, u_k) ∈ feasibleSet g b`. -/
theorem closedLoop_mem_feasibleSet_ltv_separable (hS : ∀ j, (S j).PosDef) {q : Fin T → ℝ}
    {k : Fin T} (hq : ∀ j < k, 0 ≤ q j) (hV : ∀ j < k, V j = errorScaleMatrix (hS j) (q j))
    (hRem : ∀ j < k, ∀ x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u = 0)
    (hNom : IsNominalTrajectory fHat x₀ z v) (hSLS : SatisfiesSLSAffine A B V Φx Φu)
    (hTight : SatisfiesConcatTightening g b gx gu gLin z v Φx Φu)
    (hSep : ∀ i : Fin nc, gu i k = 0 ∨ gx i k = 0)
    (hLin : ∀ i : Fin nc, ∀ x ∈ slsStateTube z Φx k, ∀ u ∈ slsControlTube v Φu k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k))
    (hErr : ∀ j < k, dynamicsError (fStep j) fHat (closedLoopState fStep fHat A B V x₀ z v Φu j)
      (closedLoopControl fStep fHat A B V x₀ z v Φu j) ∈ errorEllipsoid (S j) (q j : EReal)) :
    (closedLoopState fStep fHat A B V x₀ z v Φu k,
      closedLoopControl fStep fHat A B V x₀ z v Φu k) ∈ feasibleSet g b := by
  obtain ⟨hξ, hxk⟩ := ltv_rollout_eq_slsResponse hS hq hV hRem hNom hSLS hErr
  rw [hxk, closedLoopControl_eq_slsControlResponse]
  exact slsResponse_mem_feasibleSet_of_concatTightening_separable hTight hSep hξ hLin

/-- **Deterministic Closed-Loop Feasible-Set Safety (General Nonlinear Dynamics)**: when each
$V_j \mathcal{B}^{n_x}$ ($j < k$) encloses $\mathcal{E}(S_j, q_j)$ plus the Taylor remainders over
`slsJointTube`, strong induction over $j \le k$ yields both `toJointVec x_k u_k ∈ slsJointTube`
and `(x_k, u_k) ∈ feasibleSet g b`. -/
theorem closedLoop_mem_feasibleSet_nonlinear {q : Fin T → EReal} {k : Fin T}
    (hInfl : ∀ j < k, errorEllipsoid (S j) (q j) +
      {r | ∃ x u, toJointVec x u ∈ slsJointTube z v Φx Φu j ∧
        r = dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u} ⊆
      (V j).toEuclideanLin '' unitBall nx)
    (hV : ∀ j < k, IsUnit (V j).det ∨ V j = 0)
    (hNom : IsNominalTrajectory fHat x₀ z v) (hSLS : SatisfiesSLSAffine A B V Φx Φu)
    (hTight : SatisfiesSummedTightening g b gx gu gLin z v Φx Φu)
    (hLin : ∀ i : Fin nc, ∀ x ∈ slsStateTube z Φx k, ∀ u ∈ slsControlTube v Φu k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k))
    (hErr : ∀ j < k, dynamicsError (fStep j) fHat (closedLoopState fStep fHat A B V x₀ z v Φu j)
      (closedLoopControl fStep fHat A B V x₀ z v Φu j) ∈ errorEllipsoid (S j) (q j)) :
    toJointVec (closedLoopState fStep fHat A B V x₀ z v Φu k)
        (closedLoopControl fStep fHat A B V x₀ z v Φu k) ∈ slsJointTube z v Φx Φu k ∧
      (closedLoopState fStep fHat A B V x₀ z v Φu k,
        closedLoopControl fStep fHat A B V x₀ z v Φu k) ∈ feasibleSet g b := by
  let ξ := closedLoopDisturbance fStep fHat A B V x₀ z v Φu
  have hind : ∀ (m : ℕ) (hm : m ≤ k.1),
      let m' : Fin T := ⟨m, lt_of_le_of_lt hm k.2⟩
      (∀ j < m', ξ j ∈ unitBall nx) ∧
        closedLoopState fStep fHat A B V x₀ z v Φu m' = slsStateResponse z Φx ξ m' ∧
        toJointVec (closedLoopState fStep fHat A B V x₀ z v Φu m')
          (closedLoopControl fStep fHat A B V x₀ z v Φu m') ∈ slsJointTube z v Φx Φu m' := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      refine closedLoop_eq_slsResponse_of_mem_image_unitBall hNom hSLS
        (fun j hj ↦ hV j (Fin.lt_def.mpr (lt_of_lt_of_le (Fin.lt_def.mp hj) hm))) fun j hj ↦ ?_
      have hjm : j.1 < m := Fin.lt_def.mp hj
      have hjk : j < k := Fin.lt_def.mpr (lt_of_lt_of_le hjm hm)
      exact hInfl j hjk (Set.add_mem_add (hErr j hjk)
        ⟨_, _, (ih j.1 hjm (le_of_lt (lt_of_lt_of_le hjm hm))).2.2, rfl⟩)
  obtain ⟨hξ, hxk, htube⟩ := hind k.1 le_rfl
  refine ⟨htube, ?_⟩
  rw [hxk, closedLoopControl_eq_slsControlResponse]
  exact slsResponse_mem_feasibleSet_of_summedTightening hTight hξ hLin

end TubeAndSafety

/-! ### 3. Factorized feedback-gain scale invariance and rollout measurability -/

section ScaleInvariance

variable {T nx nu : ℕ} (fStep : Fin T → StateVec nx → ControlVec nu → StateVec nx)
variable (fHat : StateVec nx → ControlVec nu → StateVec nx)
variable (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
variable (V : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (x₀ : StateVec nx)
variable (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
variable (Φu Lu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)

private lemma closedLoop_scale_invariance_aux {k : Fin T}
    (hLu : ∀ i ≤ k, ∀ j < i, Φu i j = Lu i j * V j)
    (hV : ∀ j < k, (V j).toEuclideanLin ((V j)⁻¹.toEuclideanLin
      (closedLoopDisturbance fStep fHat A B (fun _ ↦ 1) x₀ z v Lu j)) =
      closedLoopDisturbance fStep fHat A B (fun _ ↦ 1) x₀ z v Lu j) :
    closedLoopState fStep fHat A B V x₀ z v Φu k =
        closedLoopState fStep fHat A B (fun _ ↦ 1) x₀ z v Lu k ∧
      closedLoopControl fStep fHat A B V x₀ z v Φu k =
        closedLoopControl fStep fHat A B (fun _ ↦ 1) x₀ z v Lu k := by
  suffices ∀ (m : ℕ) (hm : m ≤ k.1),
      let m' : Fin T := ⟨m, lt_of_le_of_lt hm k.2⟩
      closedLoopState fStep fHat A B V x₀ z v Φu m' =
          closedLoopState fStep fHat A B (fun _ ↦ 1) x₀ z v Lu m' ∧
        closedLoopControl fStep fHat A B V x₀ z v Φu m' =
          closedLoopControl fStep fHat A B (fun _ ↦ 1) x₀ z v Lu m' from this k.1 le_rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; rcases m with _ | n
    · exact ⟨by rw [closedLoopState_zero, closedLoopState_zero],
        by rw [closedLoopControl_zero, closedLoopControl_zero]⟩
    · have hn1 : n + 1 < T := lt_of_le_of_lt hm k.2
      obtain ⟨hxn, hun⟩ := ih n (Nat.lt_succ_self n) (Nat.le_of_succ_le hm)
      refine ⟨by rw [closedLoopState_succ, closedLoopState_succ, hxn, hun], ?_⟩
      rw [closedLoopControl_eq_slsControlResponse, closedLoopControl_eq_slsControlResponse,
        slsControlResponse_def, slsControlResponse_def]
      refine congrArg (v ⟨n + 1, hn1⟩ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hj_lt : j < ⟨n + 1, hn1⟩ := (Finset.mem_filter.mp hj).2
      have hjm : j.1 < n + 1 := Fin.lt_def.mp hj_lt
      obtain ⟨hxj, huj⟩ := ih j.1 hjm (le_of_lt (lt_of_lt_of_le hjm hm))
      have hw_eq : closedLoopDisturbance fStep fHat A B V x₀ z v Φu j = (V j)⁻¹.toEuclideanLin
          (closedLoopDisturbance fStep fHat A B (fun _ ↦ 1) x₀ z v Lu j) := by
        rw [closedLoopDisturbance_eq, closedLoopDisturbance_eq, inv_one, Matrix.toLpLin_one,
          LinearMap.id_apply, hxj, huj]
      rw [hLu ⟨n + 1, hn1⟩ (Fin.le_def.mpr hm) j hj_lt, hw_eq, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, hV j (Fin.lt_def.mpr (lt_of_lt_of_le hjm hm))]

/-- **Factorized Gain State Invariance**: when $\Phi^u_{i, j} = L^u_{i, j} V_j$ and $V_j V_j^{-1}$
fixes each step-$j$ residual ($j < k$), `closedLoopState` coincides with the $V$-independent
residual-feedback trajectory `closedLoopState fStep fHat A B (fun _ ↦ 1) x₀ z v Lu k`. -/
theorem closedLoopState_scale_invariance {k : Fin T}
    (hLu : ∀ i ≤ k, ∀ j < i, Φu i j = Lu i j * V j)
    (hV : ∀ j < k, (V j).toEuclideanLin ((V j)⁻¹.toEuclideanLin
      (closedLoopDisturbance fStep fHat A B (fun _ ↦ 1) x₀ z v Lu j)) =
      closedLoopDisturbance fStep fHat A B (fun _ ↦ 1) x₀ z v Lu j) :
    closedLoopState fStep fHat A B V x₀ z v Φu k =
      closedLoopState fStep fHat A B (fun _ ↦ 1) x₀ z v Lu k :=
  (closedLoop_scale_invariance_aux fStep fHat A B V x₀ z v Φu Lu hLu hV).1

/-- **Factorized Gain Control Invariance**: when $\Phi^u_{i, j} = L^u_{i, j} V_j$ and $V_j V_j^{-1}$
fixes each step-$j$ residual ($j < k$), `closedLoopControl` coincides with the $V$-independent
residual-feedback trajectory `closedLoopControl fStep fHat A B (fun _ ↦ 1) x₀ z v Lu k`. -/
theorem closedLoopControl_scale_invariance {k : Fin T}
    (hLu : ∀ i ≤ k, ∀ j < i, Φu i j = Lu i j * V j)
    (hV : ∀ j < k, (V j).toEuclideanLin ((V j)⁻¹.toEuclideanLin
      (closedLoopDisturbance fStep fHat A B (fun _ ↦ 1) x₀ z v Lu j)) =
      closedLoopDisturbance fStep fHat A B (fun _ ↦ 1) x₀ z v Lu j) :
    closedLoopControl fStep fHat A B V x₀ z v Φu k =
      closedLoopControl fStep fHat A B (fun _ ↦ 1) x₀ z v Lu k :=
  (closedLoop_scale_invariance_aux fStep fHat A B V x₀ z v Φu Lu hLu hV).2

/-- Unconditional scale invariance of `(closedLoopState, closedLoopControl)` when $\det V_j \ne 0$.
-/
theorem closedLoop_scale_invariance_of_isUnit {k : Fin T}
    (hLu : ∀ i ≤ k, ∀ j < i, Φu i j = Lu i j * V j) (hV : ∀ j < k, IsUnit (V j).det) :
    closedLoopState fStep fHat A B V x₀ z v Φu k =
        closedLoopState fStep fHat A B (fun _ ↦ 1) x₀ z v Lu k ∧
      closedLoopControl fStep fHat A B V x₀ z v Φu k =
        closedLoopControl fStep fHat A B (fun _ ↦ 1) x₀ z v Lu k := by
  refine closedLoop_scale_invariance_aux fStep fHat A B V x₀ z v Φu Lu hLu fun j hj ↦ ?_
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ (hV j hj),
    Matrix.toLpLin_one, LinearMap.id_apply]

end ScaleInvariance

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {T nx nu : ℕ}
variable {fStep : Ω → Fin T → StateVec nx → ControlVec nu → StateVec nx}
variable {fHat : StateVec nx → ControlVec nu → StateVec nx}
variable (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
variable (V : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (x₀ : StateVec nx)
variable (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
variable (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)

private lemma measurable_closedLoopPair
    (hfStep : ∀ j, Measurable (fun p : Ω × StateVec nx × ControlVec nu ↦ fStep p.1 j p.2.1 p.2.2))
    (hfHat : Measurable (fun p : StateVec nx × ControlVec nu ↦ fHat p.1 p.2)) (k : Fin T) :
    Measurable (fun ω ↦ closedLoopState (fStep ω) fHat A B V x₀ z v Φu k) ∧
      Measurable (fun ω ↦ closedLoopControl (fStep ω) fHat A B V x₀ z v Φu k) := by
  rcases k with ⟨m, hm⟩; induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hx : Measurable (fun ω ↦ closedLoopState (fStep ω) fHat A B V x₀ z v Φu ⟨m, hm⟩) := by
      rcases m with _ | n
      · simp only [closedLoopState_zero]; exact measurable_const
      · simp only [closedLoopState_succ]
        have hp := ih n (Nat.lt_succ_self n) (Nat.lt_of_succ_lt hm)
        exact (hfStep _).comp (measurable_id.prodMk (hp.1.prodMk hp.2))
    refine ⟨hx, ?_⟩
    simp only [closedLoopControl_eq_slsControlResponse, slsControlResponse_def]
    refine measurable_const.add (Finset.measurable_sum _ fun j hj ↦ ?_)
    obtain ⟨hxj, huj⟩ := ih j.1 (Fin.lt_def.mp (Finset.mem_filter.mp hj).2) j.2
    have hfj : Measurable (fun ω ↦ fStep ω j _ _) :=
      (hfStep j).comp (measurable_id.prodMk (hxj.prodMk huj))
    have hfHj : Measurable (fun ω ↦ fHat _ _) := hfHat.comp (hxj.prodMk huj)
    have hAj : Measurable (fun ω ↦ (A j).toEuclideanLin (_ - z j)) :=
      (A j).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
        (hxj.sub measurable_const)
    have hBj : Measurable (fun ω ↦ (B j).toEuclideanLin (_ - v j)) :=
      (B j).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
        (huj.sub measurable_const)
    simp only [closedLoopDisturbance_eq, dynamicsError_def, dynamicsLinRemainder_def]
    exact (Φu ⟨m, hm⟩ j).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      ((V j)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
        ((hfj.sub hfHj).add (((hfHj.sub measurable_const).sub hAj).sub hBj)))

/-- Borel measurability of `closedLoopState` in `ω : Ω` for deterministic `(A, B, V, x₀, z, v, Φu)`.
-/
theorem measurable_closedLoopState
    (hfStep : ∀ j, Measurable (fun p : Ω × StateVec nx × ControlVec nu ↦ fStep p.1 j p.2.1 p.2.2))
    (hfHat : Measurable (fun p : StateVec nx × ControlVec nu ↦ fHat p.1 p.2)) (k : Fin T) :
    Measurable (fun ω ↦ closedLoopState (fStep ω) fHat A B V x₀ z v Φu k) :=
  (measurable_closedLoopPair A B V x₀ z v Φu hfStep hfHat k).1

/-- Borel measurability of `closedLoopControl` in `ω : Ω` for deterministic
`(A, B, V, x₀, z, v, Φu)`. -/
theorem measurable_closedLoopControl
    (hfStep : ∀ j, Measurable (fun p : Ω × StateVec nx × ControlVec nu ↦ fStep p.1 j p.2.1 p.2.2))
    (hfHat : Measurable (fun p : StateVec nx × ControlVec nu ↦ fHat p.1 p.2)) (k : Fin T) :
    Measurable (fun ω ↦ closedLoopControl (fStep ω) fHat A B V x₀ z v Φu k) :=
  (measurable_closedLoopPair A B V x₀ z v Φu hfStep hfHat k).2

end Measurability

/-! ### 4. Verified Section 4.2 discrepancy counterexamples on `StateVec 1` and `ControlVec 1` -/

private lemma errorScaleMatrix_one_one_fin1 :
    errorScaleMatrix (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) 1 = 1 := by
  let hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  let L := choleskyFactorOfPosDef hS
  have hmul := congrFun (congrFun (choleskyFactorOfPosDef_mul_transpose hS) 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.transpose_apply, Matrix.one_apply_eq] at hmul
  have hL00 : L 0 0 = 1 := by nlinarith [diag_pos_choleskyFactorOfPosDef hS 0]
  ext i j; fin_cases i; fin_cases j; rw [errorScaleMatrix_def, one_smul]; exact hL00

private lemma norm_unitVec1 : ‖(toLp 2 ![1] : StateVec 1)‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp
private lemma inner_unitVec1 (x : StateVec 1) : ⟪(toLp 2 ![1] : StateVec 1), x⟫_ℝ = x 0 := by
  simp [PiLp.inner_apply]

private lemma forall_fin1 {p : Fin 1 → Prop} : (∀ i, p i) ↔ p 0 :=
  ⟨fun h ↦ h 0, fun h0 i ↦ Subsingleton.elim i 0 ▸ h0⟩
private lemma forall_fin2 {p : Fin 2 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 := by
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩; fin_cases i <;> assumption
private lemma forall_fin3 {p : Fin 3 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩; fin_cases i <;> assumption

/-- **Counterexample 1 (Concatenated vs. Summed Constraint Tightening)**: on `StateVec 1` and
`ControlVec 1` ($T = 2$) with linear $\hat f(x, u) = x + u$, $f(x, u) = x + u + 1$, $S_k = I_1$,
$q_k = 1$, $\Phi^u_{1, 0} = 1$, and coupled constraint $x + u - \sqrt{2} \le 0$, all literal
conditions of nominal feasibility, `SatisfiesSLSAffine`, `SatisfiesConcatTightening`, zero Taylor
remainder, and `dynamicsError ∈ errorEllipsoid` hold, yet $(x_1, u_1) = (1, 1)$ violates
`feasibleSet g b`. -/
theorem counterexample_concatenated_constraint_tightening :
    let e1 : StateVec 1 := toLp 2 ![1]
    let fHat : StateVec 1 → ControlVec 1 → StateVec 1 := fun x u ↦ x + u
    let fStep : Fin 2 → StateVec 1 → ControlVec 1 → StateVec 1 := fun _ x u ↦ x + u + e1
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let S : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let V : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ errorScaleMatrix (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) 1
    let x₀ : StateVec 1 := 0; let z : Fin 2 → StateVec 1 := 0; let v : Fin 2 → ControlVec 1 := 0
    let Φu : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun k j ↦ if k = 1 ∧ j = 0 then 1 else 0
    let Φx : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := slsPropagatedStateMap A B V Φu
    let g : Fin 1 → StateVec 1 → ControlVec 1 → ℝ := fun _ x u ↦ x 0 + u 0
    let b : Fin 1 → ℝ := fun _ ↦ -√2; let gLin : Fin 1 → StateVec 1 → ControlVec 1 → ℝ := 0
    let gx : Fin 1 → Fin 2 → StateVec 1 := fun _ _ ↦ e1
    let gu : Fin 1 → Fin 2 → ControlVec 1 := fun _ _ ↦ e1
    IsNominalTrajectory fHat x₀ z v ∧ SatisfiesSLSAffine A B V Φx Φu ∧
      SatisfiesConcatTightening g b gx gu gLin z v Φx Φu ∧
      (∀ i k x u, g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤
        gLin i (z k) (v k)) ∧
      (∀ k : Fin 2, dynamicsError (fStep k) fHat (closedLoopState fStep fHat A B V x₀ z v Φu k)
        (closedLoopControl fStep fHat A B V x₀ z v Φu k) ∈ errorEllipsoid (S k) (1 : EReal)) ∧
      (closedLoopState fStep fHat A B V x₀ z v Φu 1,
        closedLoopControl fStep fHat A B V x₀ z v Φu 1) ∉ feasibleSet g b := by
  intro e1 fHat fStep A B S V x₀ z v Φu Φx g b gLin gx gu
  have hV1 : ∀ k : Fin 2, V k = 1 := fun _ ↦ errorScaleMatrix_one_one_fin1
  have hΦx10 : Φx 1 0 = 1 :=
    ((satisfiesSLSAffine_slsPropagatedStateMap A B V Φu).1 0 (by decide)).trans (hV1 0)
  have hflt0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext j; simp
  have hflt1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext j; fin_cases j <;> simp
  refine ⟨?_, satisfiesSLSAffine_slsPropagatedStateMap A B V Φu, ?_, ?_, ?_, ?_⟩
  · rw [isNominalTrajectory_iff]; exact ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [z, v, fHat]⟩
  · rw [satisfiesConcatTightening_iff, forall_fin1, forall_fin2]; refine ⟨?_, ?_⟩
    · rw [hflt0, Finset.sum_empty]; dsimp only [z, v, g, b, gLin, Pi.zero_apply]
      simp only [ofLp_zero, Pi.zero_apply]; linarith [Real.sqrt_nonneg 2]
    · rw [hflt1, Finset.sum_singleton, concatTighteningNorm_def, hΦx10,
        show Φu 1 0 = 1 by dsimp [Φu]]
      dsimp only [gx, gu, z, v, g, b, gLin, e1, Pi.zero_apply]
      simp only [Matrix.transpose_one, Matrix.toLpLin_one, LinearMap.id_apply, ofLp_zero,
        Pi.zero_apply]
      rw [norm_unitVec1, show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num]; linarith
  · rw [forall_fin1]; intro k x u; dsimp only [g, z, v, gx, gu, gLin, Pi.zero_apply]
    rw [sub_zero, sub_zero, inner_unitVec1, inner_unitVec1]
    simp only [ofLp_zero, Pi.zero_apply]; linarith
  · intro k; rw [mem_errorEllipsoid_iff]
    change (ProbabilityTheory.mahalanobisDist (S k) 0 _ : EReal) ≤ ((1 : ℝ) : EReal)
    have herr : dynamicsError (fStep k) fHat (closedLoopState fStep fHat A B V x₀ z v Φu k)
        (closedLoopControl fStep fHat A B V x₀ z v Φu k) = e1 := by
      simp [dynamicsError_def, fStep, fHat]
    rw [EReal.coe_le_coe_iff, herr]
    dsimp only [S, e1]; rw [ProbabilityTheory.mahalanobisDist_one, sub_zero, norm_unitVec1]
  · rw [mem_feasibleSet_iff, not_forall]; refine ⟨0, ?_⟩
    have hx0 : closedLoopState fStep fHat A B V x₀ z v Φu 0 = 0 :=
      closedLoopState_zero fStep fHat A B V x₀ z v Φu (by decide)
    have hu0 : closedLoopControl fStep fHat A B V x₀ z v Φu 0 = 0 :=
      closedLoopControl_zero fStep fHat A B V x₀ z v Φu (by decide)
    have hx1 : closedLoopState fStep fHat A B V x₀ z v Φu 1 = e1 := by
      have hs := closedLoopState_succ fStep fHat A B V x₀ z v Φu 0 (by decide)
      change closedLoopState fStep fHat A B V x₀ z v Φu 1 = fStep 0
        (closedLoopState fStep fHat A B V x₀ z v Φu 0)
        (closedLoopControl fStep fHat A B V x₀ z v Φu 0) at hs
      rw [hs, hx0, hu0]; dsimp only [fStep]; abel
    have hξ0 : closedLoopDisturbance fStep fHat A B V x₀ z v Φu 0 = e1 := by
      rw [closedLoopDisturbance_eq, hx0, hu0, hV1 0, inv_one, Matrix.toLpLin_one,
        LinearMap.id_apply]; dsimp only [z, v, Pi.zero_apply, fStep, fHat]
      rw [dynamicsLinRemainder_self, add_zero, dynamicsError_def]; abel
    have hu1 : closedLoopControl fStep fHat A B V x₀ z v Φu 1 = e1 := by
      rw [closedLoopControl_eq_slsControlResponse, slsControlResponse_def, hflt1,
        Finset.sum_singleton, show Φu 1 0 = 1 by dsimp [Φu], hξ0, Matrix.toLpLin_one,
        LinearMap.id_apply]; dsimp only [v, Pi.zero_apply]; exact zero_add e1
    rw [hx1, hu1]; dsimp only [g, b, e1]; simp only [Matrix.cons_val_zero, not_le]
    have hsq2 : √2 < 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith

/-- **Counterexample 2 (Uninflated Nonlinear Dynamics Linearization Remainder)**: on `StateVec 1`
and `ControlVec 1` ($T = 3$) with smooth quadratic $\hat f(x, u) = x^2$ (exact derivative $0$ at
$0$), $f(x, u) = x^2 + 1$, $\Phi^u = 0$, $S_k = I_1$, uninflated $V_k = I_1$, and state-only
constraint $x - 3 / 2 \le 0$ ($g_u = 0$), both `SatisfiesConcatTightening` and
`SatisfiesSummedTightening` hold with $\varepsilon_k = 1 \in \mathcal{E}_k$, yet $x_2 = 2 > 3 / 2$
violates `feasibleSet g b`. -/
theorem counterexample_uninflated_nonlinear_dynamics_remainder :
    let e1 : StateVec 1 := toLp 2 ![1]
    let fHat : StateVec 1 → ControlVec 1 → StateVec 1 := fun x _ ↦ toLp 2 ![(x 0) ^ 2]
    let fStep : Fin 3 → StateVec 1 → ControlVec 1 → StateVec 1 := fun _ x u ↦ fHat x u + e1
    let A : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let S : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let V : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ errorScaleMatrix (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) 1
    let x₀ : StateVec 1 := 0; let z : Fin 3 → StateVec 1 := 0; let v : Fin 3 → ControlVec 1 := 0
    let Φu : Fin 3 → Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := 0
    let Φx : Fin 3 → Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := slsPropagatedStateMap A B V Φu
    let g : Fin 1 → StateVec 1 → ControlVec 1 → ℝ := fun _ x _ ↦ x 0
    let b : Fin 1 → ℝ := fun _ ↦ -3 / 2; let gLin : Fin 1 → StateVec 1 → ControlVec 1 → ℝ := 0
    let gx : Fin 1 → Fin 3 → StateVec 1 := fun _ _ ↦ e1; let gu : Fin 1 → Fin 3 → ControlVec 1 := 0
    HasDerivAt (fun r : ℝ ↦ r ^ 2) 0 0 ∧ IsNominalTrajectory fHat x₀ z v ∧
      SatisfiesSLSAffine A B V Φx Φu ∧
      SatisfiesConcatTightening g b gx gu gLin z v Φx Φu ∧
      SatisfiesSummedTightening g b gx gu gLin z v Φx Φu ∧
      (∀ i k x u, g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤
        gLin i (z k) (v k)) ∧
      (∀ k : Fin 3, dynamicsError (fStep k) fHat (closedLoopState fStep fHat A B V x₀ z v Φu k)
        (closedLoopControl fStep fHat A B V x₀ z v Φu k) ∈ errorEllipsoid (S k) (1 : EReal)) ∧
      (closedLoopState fStep fHat A B V x₀ z v Φu 2,
        closedLoopControl fStep fHat A B V x₀ z v Φu 2) ∉ feasibleSet g b := by
  intro e1 fHat fStep A B S V x₀ z v Φu Φx g b gLin gx gu
  have hSLS := satisfiesSLSAffine_slsPropagatedStateMap A B V Φu
  have hΦx10 : Φx 1 0 = 1 := (hSLS.1 0 (by decide)).trans errorScaleMatrix_one_one_fin1
  have hΦx21 : Φx 2 1 = 1 := (hSLS.1 1 (by decide)).trans errorScaleMatrix_one_one_fin1
  have hΦx20 : Φx 2 0 = 0 := by
    have h := hSLS.2 0 1 (by decide) (by decide); dsimp only [A, B] at h; simpa using h
  have hSumTight : SatisfiesSummedTightening g b gx gu gLin z v Φx Φu := by
    rw [satisfiesSummedTightening_iff, forall_fin1, forall_fin3]
    have hf0 : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by ext j; simp
    have hf1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by ext j; fin_cases j <;> simp
    have hf2 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by ext j; fin_cases j <;> simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hf0, Finset.sum_empty]; dsimp only [z, v, g, b, gLin, Pi.zero_apply]
      simp only [ofLp_zero, Pi.zero_apply]; norm_num
    · rw [hf1, Finset.sum_singleton, summedTighteningNorm_def, hΦx10]
      dsimp only [gx, gu, z, v, g, b, gLin, e1, Pi.zero_apply]
      simp only [Matrix.transpose_one, Matrix.toLpLin_one, LinearMap.id_apply, map_zero, add_zero,
        ofLp_zero, Pi.zero_apply]; rw [norm_unitVec1]; norm_num
    · rw [hf2, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), summedTighteningNorm_def,
        summedTighteningNorm_def, hΦx20, hΦx21]
      dsimp only [gx, gu, z, v, g, b, gLin, e1, Pi.zero_apply]
      simp only [Matrix.transpose_zero, Matrix.transpose_one, map_zero, Matrix.toLpLin_one,
        LinearMap.zero_apply, LinearMap.id_apply, add_zero, norm_zero, ofLp_zero, Pi.zero_apply]
      rw [norm_unitVec1]; norm_num
  have hConcatTight : SatisfiesConcatTightening g b gx gu gLin z v Φx Φu := by
    rw [satisfiesConcatTightening_iff]; intro i k
    have heq : ∑ j ∈ Finset.univ.filter (· < k),
        concatTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j) =
        ∑ j ∈ Finset.univ.filter (· < k),
        summedTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j) :=
      Finset.sum_congr rfl fun j _ ↦
        (summedTighteningNorm_eq_concatTighteningNorm_of_gu_eq_zero (gx i k) (Φx k j) (Φu k j)).symm
    rw [heq]; exact hSumTight i k
  refine ⟨by simpa using hasDerivAt_pow 2 (0 : ℝ), ?_, hSLS, hConcatTight, hSumTight, ?_, ?_, ?_⟩
  · rw [isNominalTrajectory_iff]
    exact ⟨fun _ ↦ rfl, fun _ _ ↦ by ext i; fin_cases i; simp [z, fHat]⟩
  · rw [forall_fin1]; intro k x u; dsimp only [g, z, v, gx, gu, gLin, Pi.zero_apply]
    rw [sub_zero, sub_zero, inner_unitVec1, inner_zero_left]
    simp only [ofLp_zero, Pi.zero_apply]; linarith
  · intro k; rw [mem_errorEllipsoid_iff]
    change (ProbabilityTheory.mahalanobisDist (S k) 0 _ : EReal) ≤ ((1 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff, show dynamicsError (fStep k) fHat
        (closedLoopState fStep fHat A B V x₀ z v Φu k)
        (closedLoopControl fStep fHat A B V x₀ z v Φu k) = e1 by simp [dynamicsError_def, fStep]]
    dsimp only [S, e1]; rw [ProbabilityTheory.mahalanobisDist_one, sub_zero, norm_unitVec1]
  · rw [mem_feasibleSet_iff, not_forall]; refine ⟨0, ?_⟩
    have hx0 : closedLoopState fStep fHat A B V x₀ z v Φu 0 = 0 :=
      closedLoopState_zero fStep fHat A B V x₀ z v Φu (by decide)
    have hx1 : closedLoopState fStep fHat A B V x₀ z v Φu 1 = e1 := by
      have hs := closedLoopState_succ fStep fHat A B V x₀ z v Φu 0 (by decide)
      change closedLoopState fStep fHat A B V x₀ z v Φu 1 = fStep 0
        (closedLoopState fStep fHat A B V x₀ z v Φu 0)
        (closedLoopControl fStep fHat A B V x₀ z v Φu 0) at hs
      rw [hs, hx0]; ext i; fin_cases i; simp [fStep, fHat]
    have hx2 : closedLoopState fStep fHat A B V x₀ z v Φu 2 = toLp 2 ![2] := by
      have hs := closedLoopState_succ fStep fHat A B V x₀ z v Φu 1 (by decide)
      change closedLoopState fStep fHat A B V x₀ z v Φu 2 = fStep 1
        (closedLoopState fStep fHat A B V x₀ z v Φu 1)
        (closedLoopControl fStep fHat A B V x₀ z v Φu 1) at hs
      rw [hs, hx1]; ext i; fin_cases i; dsimp only [fStep, fHat, e1]
      simp only [Matrix.cons_val_zero, PiLp.add_apply]; norm_num
    rw [hx2]; dsimp only [g, b]; simp only [Matrix.cons_val_zero]; norm_num

/-- Full Fréchet derivative $\nabla_{(x, u)} \hat f(0, 0) = 0$ on `StateVec 1 × ControlVec 1` for
the quadratic counterexample dynamics $\hat f(x, u) = [x_0^2]^\top$. -/
theorem hasFDerivAt_quadSq_zero :
    HasFDerivAt
      (fun p : StateVec 1 × ControlVec 1 ↦ (toLp 2 ![(p.1 0) ^ 2] : StateVec 1))
      (0 : StateVec 1 × ControlVec 1 →L[ℝ] StateVec 1) (0, 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  refine Metric.eventually_nhds_iff.mpr ⟨c, hc, fun {h} hh ↦ ?_⟩
  have hLHS :
      (toLp 2 ![((0, 0) + h).1 0 ^ 2] : StateVec 1) -
        (toLp 2 ![((0, 0) : StateVec 1 × ControlVec 1).1 0 ^ 2] : StateVec 1) -
        (0 : StateVec 1 × ControlVec 1 →L[ℝ] StateVec 1) h =
      (toLp 2 ![(h.1 0) ^ 2] : StateVec 1) := by
    ext i; fin_cases i; simp
  have hnorm_lhs : ‖(toLp 2 ![(h.1 0) ^ 2] : StateVec 1)‖ = (h.1 0) ^ 2 := by
    rw [PiLp.norm_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp [Real.sqrt_sq (sq_nonneg _)]
  rw [hLHS, hnorm_lhs]
  have hcoord : ‖h.1 0‖ ≤ ‖h‖ := (PiLp.norm_apply_le h.1 0).trans (norm_fst_le h)
  have hnorm : ‖h‖ ≤ c := by simpa [dist_zero_right] using hh.le
  have hsq : (h.1 0) ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [← sq_abs (h.1 0), ← Real.norm_eq_abs]
    exact sq_le_sq' (by linarith [norm_nonneg (h.1 0), norm_nonneg h]) hcoord
  calc
    (h.1 0) ^ 2 ≤ ‖h‖ ^ 2 := hsq
    _ = ‖h‖ * ‖h‖ := sq ‖h‖
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg h)

/-- Fréchet-derivative representation of `dynamicsLinRemainder`: when
`HasFDerivAt (fun p : StateVec nx × ControlVec nu ↦ fHat p.1 p.2) D (z, v)`, `A` and `B` are
the exact Jacobian blocks $\nabla_x \hat f(z, v)$ and $\nabla_u \hat f(z, v)$ and
`dynamicsLinRemainder fHat A B z v x u` equals $\hat f(x, u) - \hat f(z, v) - D(x - z, u - v)$.
-/
theorem dynamicsLinRemainder_eq_fderiv_sub {nx nu : ℕ}
    {fHat : StateVec nx → ControlVec nu → StateVec nx}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ}
    {D : (StateVec nx × ControlVec nu) →L[ℝ] StateVec nx}
    (z : StateVec nx) (v : ControlVec nu)
    (hD : ∀ dx du, D (dx, du) = A.toEuclideanLin dx + B.toEuclideanLin du)
    (x : StateVec nx) (u : ControlVec nu) :
    dynamicsLinRemainder fHat A B z v x u = fHat x u - fHat z v - D (x - z, u - v) := by
  rw [dynamicsLinRemainder_def, hD (x - z) (u - v), sub_sub]

/-- **Deterministic Closed-Loop Feasible-Set Safety (Nonlinear, Separable Constraints)**:
for general remainder-inflated nonlinear dynamics under separable constraint gradients
(`gu i k = 0 ∨ gx i k = 0`), literal `SatisfiesConcatTightening` implies both
`toJointVec x_k u_k ∈ slsJointTube` and `(x_k, u_k) ∈ feasibleSet g b`. -/
theorem closedLoop_mem_feasibleSet_nonlinear_separable {T nx nu nc : ℕ}
    {fStep : Fin T → StateVec nx → ControlVec nu → StateVec nx}
    {fHat : StateVec nx → ControlVec nu → StateVec nx}
    {A : Fin T → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin T → Matrix (Fin nx) (Fin nu) ℝ}
    {V S : Fin T → Matrix (Fin nx) (Fin nx) ℝ} {x₀ : StateVec nx}
    {z : Fin T → StateVec nx} {v : Fin T → ControlVec nu}
    {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ}
    {g : Fin nc → StateVec nx → ControlVec nu → ℝ} {b : Fin nc → ℝ}
    {gx : Fin nc → Fin T → StateVec nx} {gu : Fin nc → Fin T → ControlVec nu}
    {gLin : Fin nc → StateVec nx → ControlVec nu → ℝ} {q : Fin T → EReal} {k : Fin T}
    (hInfl : ∀ j < k, errorEllipsoid (S j) (q j) +
      {r | ∃ x u, toJointVec x u ∈ slsJointTube z v Φx Φu j ∧
        r = dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u} ⊆
      (V j).toEuclideanLin '' unitBall nx)
    (hV : ∀ j < k, IsUnit (V j).det ∨ V j = 0)
    (hNom : IsNominalTrajectory fHat x₀ z v) (hSLS : SatisfiesSLSAffine A B V Φx Φu)
    (hTight : SatisfiesConcatTightening g b gx gu gLin z v Φx Φu)
    (hSep : ∀ i : Fin nc, gu i k = 0 ∨ gx i k = 0)
    (hLin : ∀ i : Fin nc, ∀ x ∈ slsStateTube z Φx k, ∀ u ∈ slsControlTube v Φu k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k))
    (hErr : ∀ j < k, dynamicsError (fStep j) fHat (closedLoopState fStep fHat A B V x₀ z v Φu j)
      (closedLoopControl fStep fHat A B V x₀ z v Φu j) ∈ errorEllipsoid (S j) (q j)) :
    toJointVec (closedLoopState fStep fHat A B V x₀ z v Φu k)
        (closedLoopControl fStep fHat A B V x₀ z v Φu k) ∈ slsJointTube z v Φx Φu k ∧
      (closedLoopState fStep fHat A B V x₀ z v Φu k,
        closedLoopControl fStep fHat A B V x₀ z v Φu k) ∈ feasibleSet g b := by
  classical
  let gx' : Fin nc → Fin T → StateVec nx := fun i k' ↦ if k' = k then gx i k else 0
  let gu' : Fin nc → Fin T → ControlVec nu := fun i k' ↦ if k' = k then gu i k else 0
  let gLin' : Fin nc → StateVec nx → ControlVec nu → ℝ :=
    fun i x u ↦ if (x, u) = (z k, v k) then gLin i (z k) (v k) else -(g i x u + b i)
  have hTight' : SatisfiesSummedTightening g b gx' gu' gLin' z v Φx Φu := by
    rw [satisfiesSummedTightening_iff]
    intro i k'
    by_cases hk' : k' = k
    · rw [hk']
      simp only [gx', gu', gLin', ↓reduceIte]
      have heq : ∑ j ∈ Finset.univ.filter (· < k),
          summedTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j) =
          ∑ j ∈ Finset.univ.filter (· < k),
          concatTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j) :=
        Finset.sum_congr rfl fun j _ ↦
          summedTighteningNorm_eq_concatTighteningNorm_of_separable (Φx k j) (Φu k j) (hSep i)
      rw [heq]
      exact hTight i k
    · simp only [gx', gu', gLin', hk', ↓reduceIte, summedTighteningNorm_def, map_zero, add_zero,
        norm_zero, Finset.sum_const_zero, zero_add]
      split_ifs with hzv
      · obtain ⟨hz, hv⟩ := Prod.mk.inj hzv
        rw [hz, hv]
        have hsum : 0 ≤ ∑ j ∈ Finset.univ.filter (· < k),
            concatTighteningNorm (gx i k) (gu i k) (Φx k j) (Φu k j) :=
          Finset.sum_nonneg fun _ _ ↦ concatTighteningNorm_nonneg _ _ _ _
        linarith [hTight i k]
      · linarith
  have hLin' : ∀ i : Fin nc, ∀ x ∈ slsStateTube z Φx k, ∀ u ∈ slsControlTube v Φu k,
      g i x u - g i (z k) (v k) - ⟪gx' i k, x - z k⟫_ℝ - ⟪gu' i k, u - v k⟫_ℝ ≤
        gLin' i (z k) (v k) := by
    intro i x hx u hu
    simpa [gx', gu', gLin'] using hLin i x hx u hu
  exact closedLoop_mem_feasibleSet_nonlinear hInfl hV hNom hSLS hTight' hLin' hErr

end Papers.arxiv_2602_12047
