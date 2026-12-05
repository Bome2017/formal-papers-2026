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
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real

/-!
# Behavioral System Theory, MPC, and Data-Enabled Predictive Control (`arXiv:2607.07082v1`)

This module formalizes Section 2 (Preliminaries) of Nadav Barak and Christian Grussler,
*Model-Free Disturbance Observer with Online Modification: Listening to MFDOOM*
(`arXiv:2607.07082v1`, `ifacconf_short.tex`, lines 813–918),
stated on canonical `Mathlib` and `PaperLib.Optimization.BehavioralControl` carriers under
standard Lean axioms:

1. **Behavioral System Theory (Section 2.2)**:
   - Driven terminal-state uniqueness for observable LTI realizations over `ℝ` when
     `Matrix.systemLag A C < T_ini` (`existsUnique_terminal_state_of_lag_lt`) and
     `Matrix.systemLag A C ≤ T_ini` (`existsUnique_terminal_state_of_lag_le`).
   - Willems' Fundamental Lemma:
     `willems_fundamental_real` and `willems_fundamental_real_of_isControllable`.
   - Persistency-of-excitation sample-length bound:
     `pe_sample_length_bound`.
   - Behavior matrices and partitioned trajectory reconstruction/prediction:
     `mem_ltiBehavior_iff_exists_g_behavior`.
2. **Predictive Control — Cost, MPC, and DeePC (Section 2.3)**:
   - Quadratic tracking stage cost $J_{QR}(y, u, r)$ (`trackingCost`) with positive semidefinite
     nonnegativity and positive definite zero-cost characterization.
   - Model Predictive Control: `IsMPCFeasible`, rollout equivalence
     `isMPCFeasible_iff_eq_rollout`, and `mpcPredictedOutput`.
   - Data-Enabled Predictive Control:
     `IsDeePCFeasible`, `deepcCost` (regularized with Mathlib's Euclidean norm
     `‖WithLp.toLp 2 ·‖`), exact feasibility and optimality equivalence between unregularized
     zero-slack DeePC and MPC (`exists_isDeePCFeasible_zero_iff_exists_isMPCFeasible`,
     `unregularized_deepc_eq_mpc`), receding-horizon extraction `recedingHorizonInput`, and
     measurement window shift `deepcWindowUpdate`.

## Main declarations

- `Papers.arxiv_2607_07082.existsUnique_terminal_state_of_lag_lt`,
  `Papers.arxiv_2607_07082.existsUnique_terminal_state_of_lag_le`,
  `Papers.arxiv_2607_07082.willems_fundamental_real`,
  `Papers.arxiv_2607_07082.willems_fundamental_real_of_isControllable`,
  `Papers.arxiv_2607_07082.pe_sample_length_bound`,
  `Papers.arxiv_2607_07082.mem_ltiBehavior_iff_exists_g_behavior`.
- `Papers.arxiv_2607_07082.trackingCost`, `Papers.arxiv_2607_07082.IsMPCFeasible`,
  `Papers.arxiv_2607_07082.isMPCFeasible_iff_eq_rollout`,
  `Papers.arxiv_2607_07082.mpcPredictedOutput`, `Papers.arxiv_2607_07082.IsDeePCFeasible`,
  `Papers.arxiv_2607_07082.deepcCost`,
  `Papers.arxiv_2607_07082.exists_isDeePCFeasible_zero_iff_exists_isMPCFeasible`,
  `Papers.arxiv_2607_07082.unregularized_deepc_eq_mpc`,
  `Papers.arxiv_2607_07082.recedingHorizonInput`,
  `Papers.arxiv_2607_07082.deepcWindowUpdate`.

## Source correspondence

- `ifacconf_short.tex` (`arXiv:2607.07082v1`, Section 2):
  - Section 2.1–2.2 (lines 814–875): canonical `Matrix.signalShift`, `Matrix.stackTraj`,
    `Matrix.hankelMatrix`, `Matrix.hankelPast`, `Matrix.hankelFuture`, `Matrix.ltiBehavior`,
    `Matrix.minimalOrder`, `Matrix.systemLag`, plus `existsUnique_terminal_state_of_lag_lt` and
    `existsUnique_terminal_state_of_lag_le`.
  - `\label{lemma: Willems}` (lines 847–849): `willems_fundamental_real`,
    `willems_fundamental_real_of_isControllable`.
  - `\label{eqn:T size}` (lines 850–852): `pe_sample_length_bound`.
  - `\label{g reconstruct and predict}` (lines 853–875): `mem_ltiBehavior_iff_exists_g_behavior`.
  - `\label{MPC original}` (lines 878–887): `trackingCost`, `IsMPCFeasible`,
    `isMPCFeasible_iff_eq_rollout`, `mpcPredictedOutput`.
  - `\label{DeePC original}` (lines 889–904): `IsDeePCFeasible`, `deepcCost`,
    `exists_isDeePCFeasible_zero_iff_exists_isMPCFeasible`, `unregularized_deepc_eq_mpc`.
  - `\label{alg: DeePC}` (lines 905–916): `recedingHorizonInput`, `deepcWindowUpdate`.
- Note: Section 2.2 states `T, t > 0` for `1`-based indexing; the formalized `0`-indexed statements
  generalize cleanly to all `T, t : ℕ`, keeping `1 ≤ T_ini + N + Matrix.minimalOrder A C` and
  `0 < N` where subtraction by `1` or `0`-index selection requires it.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2607_07082

open PaperLib
open scoped Matrix

/-! ### Section 2.2: Behavioral system theory over `ℝ` -/

section BehavioralSystemTheory

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Driven terminal-state uniqueness for observable LTI realizations over `ℝ` when
`Matrix.systemLag A C < T_ini`. -/
theorem existsUnique_terminal_state_of_lag_lt [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    (hobs : Matrix.IsObservable A C) {T_ini : ℕ} (hlag : Matrix.systemLag A C < T_ini)
    {u_ini : Fin T_ini → m → ℝ} {y_ini : Fin T_ini → p → ℝ}
    (hmem : (Matrix.stackTraj u_ini, Matrix.stackTraj y_ini) ∈
      Matrix.ltiBehavior A B C D T_ini) :
    ∃! x_f : n → ℝ, ∃ x₀ : n → ℝ,
      (∀ k : Fin T_ini,
        y_ini k =
          Matrix.ltiOutput A B C D x₀ (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) k) ∧
      x_f =
        Matrix.controlTrajectory A B x₀
          (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) T_ini :=
  Matrix.existsUnique_terminal_state_of_isObservable_of_systemLag_le hobs hlag.le hmem

/-- Driven terminal-state uniqueness for observable LTI realizations over `ℝ` when
`Matrix.systemLag A C ≤ T_ini`. -/
theorem existsUnique_terminal_state_of_lag_le [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    (hobs : Matrix.IsObservable A C) {T_ini : ℕ} (hlag : Matrix.systemLag A C ≤ T_ini)
    {u_ini : Fin T_ini → m → ℝ} {y_ini : Fin T_ini → p → ℝ}
    (hmem : (Matrix.stackTraj u_ini, Matrix.stackTraj y_ini) ∈
      Matrix.ltiBehavior A B C D T_ini) :
    ∃! x_f : n → ℝ, ∃ x₀ : n → ℝ,
      (∀ k : Fin T_ini,
        y_ini k =
          Matrix.ltiOutput A B C D x₀ (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) k) ∧
      x_f =
        Matrix.controlTrajectory A B x₀
          (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) T_ini :=
  Matrix.existsUnique_terminal_state_of_isObservable_of_systemLag_le hobs hlag hmem

/-- **Willems' Fundamental Lemma over `ℝ`.** For a behaviorally
controllable LTI system `(A, B, C, D)` and a recorded trajectory `(u, y)` of length `T` whose input
`u` is persistently exciting of order `t + Matrix.minimalOrder A C`, both the joint input–output
Hankel span and the `Sum.elim` trajectory-Hankel range coincide with
`Matrix.ltiBehavior A B C D t`. -/
theorem willems_fundamental_real [Fintype p]
    {t T : ℕ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {u : Fin T → m → ℝ} {y : Fin T → p → ℝ}
    (hbc : Matrix.IsBehaviorallyControllable A B C)
    (hmem : (Matrix.stackTraj u, Matrix.stackTraj y) ∈ Matrix.ltiBehavior A B C D T)
    (hPE : Matrix.IsPersistentlyExciting (t + Matrix.minimalOrder A C) u) :
    let ht : t ≤ T := (Nat.le_add_right t (Matrix.minimalOrder A C)).trans hPE.le
    Matrix.ioHankelSpan t ht u y = Matrix.ltiBehavior A B C D t ∧
      Submodule.map (Matrix.signalSumStackEquiv ℝ t m p).toLinearMap
          (LinearMap.range
            (Matrix.hankelMatrix t ht (fun k ↦ Sum.elim (u k) (y k))).mulVecLin) =
        Matrix.ltiBehavior A B C D t :=
  ⟨Matrix.willems_fundamental_lemma hbc hmem hPE,
    Matrix.willems_fundamental_lemma_sumElim hbc hmem hPE⟩

/-- Controllable state-space specialization of `willems_fundamental_real` at excitation order
`t + Fintype.card n`. -/
theorem willems_fundamental_real_of_isControllable
    {t T : ℕ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {u : Fin T → m → ℝ} {y : Fin T → p → ℝ}
    (hctrl : Matrix.IsControllable A B)
    (hmem : (Matrix.stackTraj u, Matrix.stackTraj y) ∈ Matrix.ltiBehavior A B C D T)
    (hPE : Matrix.IsPersistentlyExciting (t + Fintype.card n) u) :
    let ht : t ≤ T := (Nat.le_add_right t (Fintype.card n)).trans hPE.le
    Matrix.ioHankelSpan t ht u y = Matrix.ltiBehavior A B C D t ∧
      Submodule.map (Matrix.signalSumStackEquiv ℝ t m p).toLinearMap
          (LinearMap.range
            (Matrix.hankelMatrix t ht (fun k ↦ Sum.elim (u k) (y k))).mulVecLin) =
        Matrix.ltiBehavior A B C D t := by
  have h1 := Matrix.willems_fundamental_lemma_of_isControllable hctrl hmem hPE
  refine ⟨h1, ?_⟩
  rw [Matrix.map_signalSumStackEquiv_range_hankelMatrix_sumElim]
  exact h1

/-- **Sample-size lower bound.** Persistency of excitation of order
`T_ini + N + Matrix.minimalOrder A C` (at least `1`) forces
`(Fintype.card m + 1) * (T_ini + N + Matrix.minimalOrder A C) - 1 ≤ T`. -/
theorem pe_sample_length_bound [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) {T_ini N T : ℕ}
    (hpos : 1 ≤ T_ini + N + Matrix.minimalOrder A C) {u_d : Fin T → m → ℝ}
    (hPE : Matrix.IsPersistentlyExciting (T_ini + N + Matrix.minimalOrder A C) u_d) :
    (Fintype.card m + 1) * (T_ini + N + Matrix.minimalOrder A C) - 1 ≤ T :=
  hPE.sub_one_le_length hpos

/-- **Partitioned behavior-matrix representation.** Under
behavioral controllability and persistency of excitation of order `T_ini + N + Matrix.minimalOrder
A C`, a concatenated trajectory `(appendTraj u_ini u, appendTraj y_ini y)` belongs to
`Matrix.ltiBehavior A B C D (T_ini + N)` iff there exists `g` solving the four partitioned Hankel
equations `(U_p, Y_p, U_f, Y_f) g = (u_ini, y_ini, u, y)`. -/
theorem mem_ltiBehavior_iff_exists_g_behavior [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {T_ini N T : ℕ} {u_d : Fin T → m → ℝ} {y_d : Fin T → p → ℝ}
    (hbc : Matrix.IsBehaviorallyControllable A B C)
    (hd : (Matrix.stackTraj u_d, Matrix.stackTraj y_d) ∈ Matrix.ltiBehavior A B C D T)
    (hPE : Matrix.IsPersistentlyExciting (T_ini + N + Matrix.minimalOrder A C) u_d)
    (u_ini : Fin T_ini → m → ℝ) (u : Fin N → m → ℝ)
    (y_ini : Fin T_ini → p → ℝ) (y : Fin N → p → ℝ) :
    let h : T_ini + N ≤ T := (Nat.le_add_right _ _).trans hPE.le
    (Matrix.stackTraj (Matrix.appendTraj u_ini u),
      Matrix.stackTraj (Matrix.appendTraj y_ini y)) ∈ Matrix.ltiBehavior A B C D (T_ini + N) ↔
      ∃ g : Fin (T - (T_ini + N) + 1) → ℝ,
        Matrix.hankelPast T_ini N h u_d *ᵥ g = Matrix.stackTraj u_ini ∧
          Matrix.hankelPast T_ini N h y_d *ᵥ g = Matrix.stackTraj y_ini ∧
            Matrix.hankelFuture T_ini N h u_d *ᵥ g = Matrix.stackTraj u ∧
              Matrix.hankelFuture T_ini N h y_d *ᵥ g = Matrix.stackTraj y :=
  Matrix.exists_g_past_future_iff_mem_ltiBehavior hbc hd hPE _ u_ini u y_ini y

end BehavioralSystemTheory

/-! ### Section 2.3: Quadratic tracking cost, MPC, and DeePC -/

section PredictiveControl

section TrackingCost

variable {N : ℕ} {m p : Type*} [Fintype m] [Fintype p]

/-- Quadratic MPC/DeePC stage cost `J_{QR}(y, u, r) = ∑ k, ((y k - r k)ᵀ Q (y k - r k) +
(u k)ᵀ R (u k))`. -/
def trackingCost (Q : Matrix p p ℝ) (R : Matrix m m ℝ)
    (y : Fin N → p → ℝ) (u : Fin N → m → ℝ) (r : Fin N → p → ℝ) : ℝ :=
  ∑ k : Fin N, ((y k - r k) ⬝ᵥ (Q *ᵥ (y k - r k)) + u k ⬝ᵥ (R *ᵥ u k))

/-- Definitional unfolding of `trackingCost`. -/
theorem trackingCost_def (Q : Matrix p p ℝ) (R : Matrix m m ℝ)
    (y : Fin N → p → ℝ) (u : Fin N → m → ℝ) (r : Fin N → p → ℝ) :
    trackingCost Q R y u r =
      ∑ k : Fin N, ((y k - r k) ⬝ᵥ (Q *ᵥ (y k - r k)) + u k ⬝ᵥ (R *ᵥ u k)) := rfl

/-- At horizon `N = 0`, `trackingCost` vanishes. -/
@[simp]
theorem trackingCost_zero_horizon (Q : Matrix p p ℝ) (R : Matrix m m ℝ)
    (y : Fin 0 → p → ℝ) (u : Fin 0 → m → ℝ) (r : Fin 0 → p → ℝ) :
    trackingCost Q R y u r = 0 := by
  simp [trackingCost_def]

/-- Perfect tracking `y = r` with zero control `u = 0` achieves zero `trackingCost`. -/
@[simp]
theorem trackingCost_self_zero (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (r : Fin N → p → ℝ) :
    trackingCost Q R r 0 r = 0 := by
  simp [trackingCost_def]

/-- When `Q` and `R` are positive semidefinite, `trackingCost` is nonnegative. -/
theorem trackingCost_nonneg {Q : Matrix p p ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (y : Fin N → p → ℝ) (u : Fin N → m → ℝ) (r : Fin N → p → ℝ) :
    0 ≤ trackingCost Q R y u r := by
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
  · simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (y k - r k)
  · simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (u k)

/-- When `Q` and `R` are positive definite, `trackingCost Q R y u r = 0` iff `y = r` and `u = 0`. -/
theorem trackingCost_eq_zero_iff {Q : Matrix p p ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (y : Fin N → p → ℝ) (u : Fin N → m → ℝ) (r : Fin N → p → ℝ) :
    trackingCost Q R y u r = 0 ↔ y = r ∧ u = 0 := by
  constructor
  · intro h
    rw [trackingCost_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      add_nonneg
        (by simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (y k - r k))
        (by simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u k))] at h
    have hstage : ∀ k : Fin N, y k = r k ∧ u k = 0 := fun k ↦ by
      have hk := h k (Finset.mem_univ k)
      have hqnn : 0 ≤ (y k - r k) ⬝ᵥ (Q *ᵥ (y k - r k)) := by
        simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (y k - r k)
      have hrnn : 0 ≤ u k ⬝ᵥ (R *ᵥ u k) := by
        simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u k)
      have hq0 : (y k - r k) ⬝ᵥ (Q *ᵥ (y k - r k)) = 0 := by linarith
      have hr0 : u k ⬝ᵥ (R *ᵥ u k) = 0 := by linarith
      have hyk : y k - r k = 0 := by
        have hQv : Q *ᵥ (y k - r k) = 0 :=
          hQ.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hq0)
        exact hQ.mulVec_injective (by simpa using hQv)
      have huk : u k = 0 := by
        have hRv : R *ᵥ u k = 0 :=
          hR.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hr0)
        exact hR.mulVec_injective (by simpa using hRv)
      exact ⟨sub_eq_zero.mp hyk, huk⟩
    exact ⟨funext fun k ↦ (hstage k).1, funext fun k ↦ (hstage k).2⟩
  · rintro ⟨rfl, rfl⟩
    exact trackingCost_self_zero Q R y

end TrackingCost

section MPC

variable {N : ℕ} {n m p : Type*} [Fintype n] [Fintype m]

/-- Feasibility predicate for the standard MPC constraints: initial state
`x 0 = x₀`, state update `x (k + 1) = A x k + B u k`, and output readout `y k = C x k + D u k`. -/
def IsMPCFeasible (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (x₀ : n → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ) (x : Fin (N + 1) → n → ℝ) : Prop :=
  x 0 = x₀ ∧
    (∀ k : Fin N, x k.succ = A *ᵥ x k.castSucc + B *ᵥ u k) ∧
    (∀ k : Fin N, y k = C *ᵥ x k.castSucc + D *ᵥ u k)

/-- Definitional proposition for `IsMPCFeasible`. -/
theorem isMPCFeasible_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (x₀ : n → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (x : Fin (N + 1) → n → ℝ) :
    IsMPCFeasible A B C D x₀ u y x =
      (x 0 = x₀ ∧
        (∀ k : Fin N, x k.succ = A *ᵥ x k.castSucc + B *ᵥ u k) ∧
        (∀ k : Fin N, y k = C *ᵥ x k.castSucc + D *ᵥ u k)) := rfl

/-- Characterization of `IsMPCFeasible`. -/
@[simp, grind =]
theorem isMPCFeasible_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (x₀ : n → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (x : Fin (N + 1) → n → ℝ) :
    IsMPCFeasible A B C D x₀ u y x ↔
      x 0 = x₀ ∧
        (∀ k : Fin N, x k.succ = A *ᵥ x k.castSucc + B *ᵥ u k) ∧
        (∀ k : Fin N, y k = C *ᵥ x k.castSucc + D *ᵥ u k) := Iff.rfl

/-- Exact rollout characterization of `IsMPCFeasible`: `(u, y, x)` is MPC-feasible iff `x` and `y`
equal the `Matrix.controlTrajectory` and `Matrix.ltiOutput` rollouts from `x₀`. -/
theorem isMPCFeasible_iff_eq_rollout (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (x₀ : n → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (x : Fin (N + 1) → n → ℝ) :
    IsMPCFeasible A B C D x₀ u y x ↔
      (∀ k : Fin (N + 1),
        x k = Matrix.controlTrajectory A B x₀
          (fun t ↦ if ht : t < N then u ⟨t, ht⟩ else 0) k) ∧
      (∀ k : Fin N,
        y k = Matrix.ltiOutput A B C D x₀
          (fun t ↦ if ht : t < N then u ⟨t, ht⟩ else 0) k) := by
  let u_ext : ℕ → m → ℝ := fun t ↦ if ht : t < N then u ⟨t, ht⟩ else 0
  rw [isMPCFeasible_iff]
  constructor
  · rintro ⟨hx0, hstep, hout⟩
    have hx : ∀ j (hj : j < N + 1), x ⟨j, hj⟩ = Matrix.controlTrajectory A B x₀ u_ext j := by
      intro j
      induction j with
      | zero =>
        intro hj
        simpa using hx0
      | succ j ih =>
        intro hj
        have hjN : j < N := Nat.lt_of_succ_lt_succ hj
        have hsucc := hstep ⟨j, hjN⟩
        have hmk : (⟨j, hjN⟩ : Fin N).succ = ⟨j + 1, hj⟩ := rfl
        have hcast : (⟨j, hjN⟩ : Fin N).castSucc = ⟨j, Nat.lt_succ_of_lt hjN⟩ := rfl
        rw [hmk, hcast] at hsucc
        rw [hsucc, ih (Nat.lt_succ_of_lt hjN), Matrix.controlTrajectory_succ]
        simp [u_ext, hjN]
    refine ⟨fun k ↦ hx k k.isLt, fun k ↦ ?_⟩
    rw [hout k, Matrix.ltiOutput_apply]
    have hx_k := hx k.1 (Nat.lt_succ_of_lt k.isLt)
    have hcast : k.castSucc = ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ := rfl
    rw [hcast, hx_k]
    simp [u_ext, k.isLt]
  · rintro ⟨hx, hy⟩
    refine ⟨by simpa using hx 0, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hx k.succ, hx k.castSucc, Fin.val_succ, Fin.val_castSucc, Matrix.controlTrajectory_succ]
      simp [k.isLt]
    · rw [hy k, Matrix.ltiOutput_apply, hx k.castSucc, Fin.val_castSucc]
      simp [k.isLt]

/-- Predicted output trajectory `k ↦ Matrix.ltiOutput A B C D x₀ (extend u) k` of an MPC control
sequence `u : Fin N → m → ℝ` from initial state `x₀`. -/
def mpcPredictedOutput (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (x₀ : n → ℝ) (u : Fin N → m → ℝ) (k : Fin N) : p → ℝ :=
  Matrix.ltiOutput A B C D x₀ (fun t ↦ if ht : t < N then u ⟨t, ht⟩ else 0) k

/-- Definitional unfolding of `mpcPredictedOutput`. -/
theorem mpcPredictedOutput_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (x₀ : n → ℝ) (u : Fin N → m → ℝ) :
    mpcPredictedOutput A B C D x₀ u =
      fun k : Fin N ↦ Matrix.ltiOutput A B C D x₀
        (fun t ↦ if ht : t < N then u ⟨t, ht⟩ else 0) k := rfl

/-- Pointwise evaluation of `mpcPredictedOutput`. -/
@[simp, grind =]
theorem mpcPredictedOutput_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (x₀ : n → ℝ) (u : Fin N → m → ℝ) (k : Fin N) :
    mpcPredictedOutput A B C D x₀ u k =
      Matrix.ltiOutput A B C D x₀ (fun t ↦ if ht : t < N then u ⟨t, ht⟩ else 0) k := rfl

/-- Joint additivity of `mpcPredictedOutput` in `(x₀, u)`. -/
theorem mpcPredictedOutput_add (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (x₀ y₀ : n → ℝ) (u v : Fin N → m → ℝ) :
    mpcPredictedOutput A B C D (x₀ + y₀) (u + v) =
      mpcPredictedOutput A B C D x₀ u + mpcPredictedOutput A B C D y₀ v := by
  ext k
  have hext :
      (fun t ↦ if ht : t < N then (u + v) ⟨t, ht⟩ else 0) =
        (fun t ↦ if ht : t < N then u ⟨t, ht⟩ else 0) +
          (fun t ↦ if ht : t < N then v ⟨t, ht⟩ else 0) := by
    ext t a
    by_cases ht : t < N
    · simp [ht]
    · simp [ht]
  rw [Pi.add_apply, mpcPredictedOutput_apply, mpcPredictedOutput_apply, mpcPredictedOutput_apply,
    hext, Matrix.ltiOutput_add]

/-- Joint scalar homogeneity of `mpcPredictedOutput` in `(x₀, u)`. -/
theorem mpcPredictedOutput_smul (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (c : ℝ) (x₀ : n → ℝ) (u : Fin N → m → ℝ) :
    mpcPredictedOutput A B C D (c • x₀) (c • u) = c • mpcPredictedOutput A B C D x₀ u := by
  ext k
  have hext :
      (fun t ↦ if ht : t < N then (c • u) ⟨t, ht⟩ else 0) =
        c • (fun t ↦ if ht : t < N then u ⟨t, ht⟩ else 0) := by
    ext t a
    by_cases ht : t < N
    · simp [ht]
    · simp [ht]
  rw [Pi.smul_apply, mpcPredictedOutput_apply, mpcPredictedOutput_apply, hext,
    Matrix.ltiOutput_smul]

/-- Existence of a feasible MPC state trajectory `x` is equivalent to `y = mpcPredictedOutput A B
C D x₀ u`. -/
theorem isMPCFeasible_iff_eq_mpcPredictedOutput (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (x₀ : n → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ) :
    (∃ x : Fin (N + 1) → n → ℝ, IsMPCFeasible A B C D x₀ u y x) ↔
      y = mpcPredictedOutput A B C D x₀ u := by
  constructor
  · rintro ⟨x, hx⟩
    exact funext ((isMPCFeasible_iff_eq_rollout A B C D x₀ u y x).mp hx).2
  · intro hy
    refine ⟨fun k ↦ Matrix.controlTrajectory A B x₀
      (fun t ↦ if ht : t < N then u ⟨t, ht⟩ else 0) k, ?_⟩
    rw [isMPCFeasible_iff_eq_rollout]
    exact ⟨fun _ ↦ rfl, fun k ↦ congrFun hy k⟩

end MPC

section DeePC

/-- Feasibility predicate for DeePC: `[U_p; Y_p; U_f; Y_f] g =
[u_ini; y_ini + σ_y; u; y]`. -/
def IsDeePCFeasible {T_ini N T : ℕ} {m p : Type*} (h : T_ini + N ≤ T)
    (u_d : Fin T → m → ℝ) (y_d : Fin T → p → ℝ)
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) : Prop :=
  Matrix.hankelPast T_ini N h u_d *ᵥ g = Matrix.stackTraj u_ini ∧
    Matrix.hankelPast T_ini N h y_d *ᵥ g = Matrix.stackTraj y_ini + σ_y ∧
    Matrix.hankelFuture T_ini N h u_d *ᵥ g = Matrix.stackTraj u ∧
    Matrix.hankelFuture T_ini N h y_d *ᵥ g = Matrix.stackTraj y

/-- Definitional proposition for `IsDeePCFeasible`. -/
theorem isDeePCFeasible_def {T_ini N T : ℕ} {m p : Type*} (h : T_ini + N ≤ T)
    (u_d : Fin T → m → ℝ) (y_d : Fin T → p → ℝ)
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) :
    IsDeePCFeasible h u_d y_d u_ini y_ini g u y σ_y =
      (Matrix.hankelPast T_ini N h u_d *ᵥ g = Matrix.stackTraj u_ini ∧
        Matrix.hankelPast T_ini N h y_d *ᵥ g = Matrix.stackTraj y_ini + σ_y ∧
        Matrix.hankelFuture T_ini N h u_d *ᵥ g = Matrix.stackTraj u ∧
        Matrix.hankelFuture T_ini N h y_d *ᵥ g = Matrix.stackTraj y) := rfl

/-- Characterization of `IsDeePCFeasible`. -/
@[simp, grind =]
theorem isDeePCFeasible_iff {T_ini N T : ℕ} {m p : Type*} (h : T_ini + N ≤ T)
    (u_d : Fin T → m → ℝ) (y_d : Fin T → p → ℝ)
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) :
    IsDeePCFeasible h u_d y_d u_ini y_ini g u y σ_y ↔
      Matrix.hankelPast T_ini N h u_d *ᵥ g = Matrix.stackTraj u_ini ∧
        Matrix.hankelPast T_ini N h y_d *ᵥ g = Matrix.stackTraj y_ini + σ_y ∧
        Matrix.hankelFuture T_ini N h u_d *ᵥ g = Matrix.stackTraj u ∧
        Matrix.hankelFuture T_ini N h y_d *ᵥ g = Matrix.stackTraj y := Iff.rfl

/-- Regularized DeePC objective:
`J_{QR}(y, u, r) + K_g ‖g‖₂ + K_σ ‖σ_y‖₂` using Mathlib's Euclidean norm `‖WithLp.toLp 2 ·‖`. -/
noncomputable def deepcCost {T_ini N T : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (K_g K_σ : ℝ) (r : Fin N → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) : ℝ :=
  trackingCost Q R y u r + K_g * ‖WithLp.toLp 2 g‖ + K_σ * ‖WithLp.toLp 2 σ_y‖

/-- Definitional unfolding of `deepcCost`. -/
theorem deepcCost_def {T_ini N T : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (K_g K_σ : ℝ) (r : Fin N → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) :
    deepcCost Q R K_g K_σ r g u y σ_y =
      trackingCost Q R y u r + K_g * ‖WithLp.toLp 2 g‖ + K_σ * ‖WithLp.toLp 2 σ_y‖ := rfl

/-- When `K_g = 0` and `K_σ = 0`, `deepcCost` equals `trackingCost`. -/
@[simp]
theorem deepcCost_unregularized {T_ini N T : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (r : Fin N → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) :
    deepcCost Q R 0 0 r g u y σ_y = trackingCost Q R y u r := by
  simp [deepcCost_def]

/-- When `Q`, `R` are positive semidefinite and `0 ≤ K_g, K_σ`, `deepcCost` is nonnegative. -/
theorem deepcCost_nonneg {T_ini N T : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {K_g K_σ : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hKg : 0 ≤ K_g) (hKσ : 0 ≤ K_σ)
    (r : Fin N → p → ℝ) (g : Fin (T - (T_ini + N) + 1) → ℝ)
    (u : Fin N → m → ℝ) (y : Fin N → p → ℝ) (σ_y : (Fin T_ini × p) → ℝ) :
    0 ≤ deepcCost Q R K_g K_σ r g u y σ_y := by
  rw [deepcCost_def]
  exact add_nonneg
    (add_nonneg (trackingCost_nonneg hQ hR y u r) (mul_nonneg hKg (norm_nonneg _)))
    (mul_nonneg hKσ (norm_nonneg _))

section EquivalenceWithMPC

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma appendTraj_mpcPredictedOutput_mem_ltiBehavior
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {T_ini N : ℕ} {x_ini : n → ℝ} {u_ini : Fin T_ini → m → ℝ} {y_ini : Fin T_ini → p → ℝ}
    (hini : ∀ k : Fin T_ini, y_ini k = Matrix.ltiOutput A B C D x_ini
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) k)
    (u : Fin N → m → ℝ) :
    let x₀ := Matrix.controlTrajectory A B x_ini
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) T_ini
    (Matrix.stackTraj (Matrix.appendTraj u_ini u),
      Matrix.stackTraj (Matrix.appendTraj y_ini (mpcPredictedOutput A B C D x₀ u))) ∈
        Matrix.ltiBehavior A B C D (T_ini + N) := by
  intro x₀
  let u_ext_app : ℕ → m → ℝ :=
    fun t ↦ if ht : t < T_ini + N then Matrix.appendTraj u_ini u ⟨t, ht⟩ else 0
  have hu_ext : ∀ t, u_ext_app t =
      if ht : t < T_ini + N then Matrix.appendTraj u_ini u ⟨t, ht⟩ else 0 := fun _ ↦ rfl
  rw [Matrix.stackTraj_mem_ltiBehavior_iff]
  refine ⟨x_ini, fun k ↦ ?_⟩
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [Matrix.appendTraj_castAdd, hini i]
    refine Matrix.ltiOutput_congr fun t ht ↦ ?_
    have ht' : t < T_ini := Nat.lt_of_le_of_lt ht i.isLt
    have ht_app : t < T_ini + N := Nat.lt_of_lt_of_le ht' (Nat.le_add_right _ _)
    have hmk : (⟨t, ht_app⟩ : Fin (T_ini + N)) = Fin.castAdd N ⟨t, ht'⟩ := rfl
    rw [dite_eq_left_of_eq_true (eq_true ht_app), hmk, Matrix.appendTraj_castAdd,
      dite_eq_left_of_eq_true (eq_true ht')]
  · rw [Matrix.appendTraj_natAdd, mpcPredictedOutput_apply, Fin.val_natAdd,
      Matrix.ltiOutput_add_time]
    have hx_eq : Matrix.controlTrajectory A B x_ini u_ext_app T_ini = x₀ := by
      refine Matrix.controlTrajectory_congr fun t ht ↦ ?_
      have ht_app : t < T_ini + N := Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _)
      have hmk : (⟨t, ht_app⟩ : Fin (T_ini + N)) = Fin.castAdd N ⟨t, ht⟩ := rfl
      rw [hu_ext, dite_eq_left_of_eq_true (eq_true ht_app), hmk, Matrix.appendTraj_castAdd,
        dite_eq_left_of_eq_true (eq_true ht)]
    rw [hx_eq]
    refine Matrix.ltiOutput_congr fun s hs ↦ ?_
    have hs' : s < N := Nat.lt_of_le_of_lt hs j.isLt
    have hs_app : T_ini + s < T_ini + N := Nat.add_lt_add_left hs' T_ini
    have hmk : (⟨T_ini + s, hs_app⟩ : Fin (T_ini + N)) = Fin.natAdd T_ini ⟨s, hs'⟩ := rfl
    rw [dite_eq_left_of_eq_true (eq_true hs_app), hmk, Matrix.appendTraj_natAdd,
      dite_eq_left_of_eq_true (eq_true hs')]

/-- **Feasibility equivalence between unregularized zero-slack DeePC and MPC.** Under behavioral
controllability, persistency of excitation of order `T_ini + N + Matrix.minimalOrder A C`, and
`Matrix.systemLag A C ≤ T_ini`, a future trajectory `(u, y)` is zero-slack DeePC-feasible iff it
is MPC-feasible from the driven terminal state `x₀`. -/
theorem exists_isDeePCFeasible_zero_iff_exists_isMPCFeasible [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {T_ini N T : ℕ} {u_d : Fin T → m → ℝ} {y_d : Fin T → p → ℝ}
    (hbc : Matrix.IsBehaviorallyControllable A B C)
    (hd : (Matrix.stackTraj u_d, Matrix.stackTraj y_d) ∈ Matrix.ltiBehavior A B C D T)
    (hPE : Matrix.IsPersistentlyExciting (T_ini + N + Matrix.minimalOrder A C) u_d)
    (hlag : Matrix.systemLag A C ≤ T_ini)
    {x_ini : n → ℝ} {u_ini : Fin T_ini → m → ℝ} {y_ini : Fin T_ini → p → ℝ}
    (hini : ∀ k : Fin T_ini, y_ini k = Matrix.ltiOutput A B C D x_ini
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) k)
    (u : Fin N → m → ℝ) (y : Fin N → p → ℝ) :
    let h : T_ini + N ≤ T := (Nat.le_add_right _ _).trans hPE.le
    let x₀ := Matrix.controlTrajectory A B x_ini
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) T_ini
    (∃ g : Fin (T - (T_ini + N) + 1) → ℝ, IsDeePCFeasible h u_d y_d u_ini y_ini g u y 0) ↔
      (∃ x : Fin (N + 1) → n → ℝ, IsMPCFeasible A B C D x₀ u y x) := by
  intro h x₀
  rw [isMPCFeasible_iff_eq_mpcPredictedOutput]
  constructor
  · rintro ⟨g, hg⟩
    rw [isDeePCFeasible_iff, add_zero] at hg
    have hmem_y :
        (Matrix.stackTraj (Matrix.appendTraj u_ini u),
          Matrix.stackTraj (Matrix.appendTraj y_ini y)) ∈
            Matrix.ltiBehavior A B C D (T_ini + N) :=
      (mem_ltiBehavior_iff_exists_g_behavior hbc hd hPE u_ini u y_ini y).mpr ⟨g, hg⟩
    have hmem_mpc := appendTraj_mpcPredictedOutput_mem_ltiBehavior hini u
    exact Matrix.eq_future_output_of_systemLag_le hlag hmem_y hmem_mpc
  · intro hy
    subst hy
    have hmem_mpc := appendTraj_mpcPredictedOutput_mem_ltiBehavior hini u
    obtain ⟨g, h1, h2, h3, h4⟩ := (mem_ltiBehavior_iff_exists_g_behavior hbc hd hPE
      u_ini u y_ini (mpcPredictedOutput A B C D x₀ u)).mp hmem_mpc
    exact ⟨g, by rw [isDeePCFeasible_iff, add_zero]; exact ⟨h1, h2, h3, h4⟩⟩

/-- Exact objective identity along any zero-slack DeePC-feasible point `(g, u, y)`. -/
theorem deepcCost_unregularized_eq_mpc_of_isDeePCFeasible [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {T_ini N T : ℕ} {u_d : Fin T → m → ℝ} {y_d : Fin T → p → ℝ}
    (hbc : Matrix.IsBehaviorallyControllable A B C)
    (hd : (Matrix.stackTraj u_d, Matrix.stackTraj y_d) ∈ Matrix.ltiBehavior A B C D T)
    (hPE : Matrix.IsPersistentlyExciting (T_ini + N + Matrix.minimalOrder A C) u_d)
    (hlag : Matrix.systemLag A C ≤ T_ini)
    {x_ini : n → ℝ} {u_ini : Fin T_ini → m → ℝ} {y_ini : Fin T_ini → p → ℝ}
    (hini : ∀ k : Fin T_ini, y_ini k = Matrix.ltiOutput A B C D x_ini
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) k)
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (r : Fin N → p → ℝ)
    {g : Fin (T - (T_ini + N) + 1) → ℝ} {u : Fin N → m → ℝ} {y : Fin N → p → ℝ}
    (hfeas : IsDeePCFeasible ((Nat.le_add_right _ _).trans hPE.le)
      u_d y_d u_ini y_ini g u y 0) :
    let x₀ := Matrix.controlTrajectory A B x_ini
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) T_ini
    deepcCost Q R 0 0 r g u y 0 =
      trackingCost Q R (mpcPredictedOutput A B C D x₀ u) u r := by
  intro x₀
  have hy : y = mpcPredictedOutput A B C D x₀ u := by
    rw [← isMPCFeasible_iff_eq_mpcPredictedOutput]
    exact (exists_isDeePCFeasible_zero_iff_exists_isMPCFeasible
      hbc hd hPE hlag hini u y).mp ⟨g, hfeas⟩
  rw [deepcCost_unregularized, hy]

/-- **Equivalence between unregularized DeePC and MPC.** An input sequence `u_opt` is optimal
for unregularized zero-slack DeePC
iff it is optimal for finite-horizon MPC initialized at the driven terminal state `x₀`. -/
theorem unregularized_deepc_eq_mpc [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {T_ini N T : ℕ} {u_d : Fin T → m → ℝ} {y_d : Fin T → p → ℝ}
    (hbc : Matrix.IsBehaviorallyControllable A B C)
    (hd : (Matrix.stackTraj u_d, Matrix.stackTraj y_d) ∈ Matrix.ltiBehavior A B C D T)
    (hPE : Matrix.IsPersistentlyExciting (T_ini + N + Matrix.minimalOrder A C) u_d)
    (hlag : Matrix.systemLag A C ≤ T_ini)
    {x_ini : n → ℝ} {u_ini : Fin T_ini → m → ℝ} {y_ini : Fin T_ini → p → ℝ}
    (hini : ∀ k : Fin T_ini, y_ini k = Matrix.ltiOutput A B C D x_ini
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) k)
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (r : Fin N → p → ℝ)
    (u_opt : Fin N → m → ℝ) :
    let h : T_ini + N ≤ T := (Nat.le_add_right _ _).trans hPE.le
    let x₀ := Matrix.controlTrajectory A B x_ini
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) T_ini
    (∃ g_opt y_opt,
      IsDeePCFeasible h u_d y_d u_ini y_ini g_opt u_opt y_opt 0 ∧
      ∀ g u y, IsDeePCFeasible h u_d y_d u_ini y_ini g u y 0 →
        deepcCost Q R 0 0 r g_opt u_opt y_opt 0 ≤ deepcCost Q R 0 0 r g u y 0) ↔
      (∀ u : Fin N → m → ℝ,
        trackingCost Q R (mpcPredictedOutput A B C D x₀ u_opt) u_opt r ≤
          trackingCost Q R (mpcPredictedOutput A B C D x₀ u) u r) := by
  intro h x₀
  have heq_iff := exists_isDeePCFeasible_zero_iff_exists_isMPCFeasible hbc hd hPE hlag hini
  constructor
  · rintro ⟨g_opt, y_opt, hfeas_opt, hmin⟩ u
    obtain ⟨g, hg⟩ := (heq_iff u (mpcPredictedOutput A B C D x₀ u)).mpr
      ((isMPCFeasible_iff_eq_mpcPredictedOutput A B C D x₀ u _).mpr rfl)
    have hcost_opt := deepcCost_unregularized_eq_mpc_of_isDeePCFeasible
      hbc hd hPE hlag hini Q R r hfeas_opt
    have hcost := deepcCost_unregularized_eq_mpc_of_isDeePCFeasible
      hbc hd hPE hlag hini Q R r hg
    rw [← hcost_opt, ← hcost]
    exact hmin g u (mpcPredictedOutput A B C D x₀ u) hg
  · intro hmpc
    obtain ⟨g_opt, hfeas_opt⟩ := (heq_iff u_opt (mpcPredictedOutput A B C D x₀ u_opt)).mpr
      ((isMPCFeasible_iff_eq_mpcPredictedOutput A B C D x₀ u_opt _).mpr rfl)
    refine ⟨g_opt, mpcPredictedOutput A B C D x₀ u_opt, hfeas_opt, fun g u y hfeas ↦ ?_⟩
    have hcost_opt := deepcCost_unregularized_eq_mpc_of_isDeePCFeasible
      hbc hd hPE hlag hini Q R r hfeas_opt
    have hcost := deepcCost_unregularized_eq_mpc_of_isDeePCFeasible
      hbc hd hPE hlag hini Q R r hfeas
    rw [hcost_opt, hcost]
    exact hmpc u

end EquivalenceWithMPC

section AlgorithmOne

/-- Receding-horizon first control input `u*(0)` extracted from an optimal horizon-`N` control
trajectory. -/
def recedingHorizonInput {N : ℕ} {m : Type*} (hN : 0 < N) (u_opt : Fin N → m → ℝ) : m → ℝ :=
  u_opt ⟨0, hN⟩

/-- Definitional unfolding of `recedingHorizonInput`. -/
theorem recedingHorizonInput_def {N : ℕ} {m : Type*} (hN : 0 < N) (u_opt : Fin N → m → ℝ) :
    recedingHorizonInput hN u_opt = u_opt ⟨0, hN⟩ := rfl

/-- Pointwise evaluation of `recedingHorizonInput`. -/
@[simp, grind =]
theorem recedingHorizonInput_apply {N : ℕ} {m : Type*} (hN : 0 < N) (u_opt : Fin N → m → ℝ)
    (a : m) : recedingHorizonInput hN u_opt a = u_opt ⟨0, hN⟩ a := rfl

/-- One-step receding-horizon past-window update (`\label{alg: DeePC}`, step 1) via
`Matrix.signalShift`. -/
def deepcWindowUpdate {T_ini : ℕ} {m p : Type*}
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (u_applied : m → ℝ) (y_meas : p → ℝ) :
    (Fin T_ini → m → ℝ) × (Fin T_ini → p → ℝ) :=
  (Matrix.signalShift u_ini u_applied, Matrix.signalShift y_ini y_meas)

/-- Definitional unfolding of `deepcWindowUpdate`. -/
theorem deepcWindowUpdate_def {T_ini : ℕ} {m p : Type*}
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (u_applied : m → ℝ) (y_meas : p → ℝ) :
    deepcWindowUpdate u_ini y_ini u_applied y_meas =
      (Matrix.signalShift u_ini u_applied, Matrix.signalShift y_ini y_meas) := rfl

/-- First (input) component of `deepcWindowUpdate`. -/
@[simp, grind =]
theorem deepcWindowUpdate_fst {T_ini : ℕ} {m p : Type*}
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (u_applied : m → ℝ) (y_meas : p → ℝ) :
    (deepcWindowUpdate u_ini y_ini u_applied y_meas).1 = Matrix.signalShift u_ini u_applied := rfl

/-- Second (output) component of `deepcWindowUpdate`. -/
@[simp, grind =]
theorem deepcWindowUpdate_snd {T_ini : ℕ} {m p : Type*}
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (u_applied : m → ℝ) (y_meas : p → ℝ) :
    (deepcWindowUpdate u_ini y_ini u_applied y_meas).2 = Matrix.signalShift y_ini y_meas := rfl

end AlgorithmOne

end DeePC

end PredictiveControl

end Papers.arxiv_2607_07082
