module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Skifstad, Xinyue Annie Yang, Glen
   Chou, "Local Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal
   Control", arXiv:2604.19018 (v1), https://arxiv.org/abs/2604.19018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.TimeVarying

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Horizon LTV LQR, Backward Riccati Recursion, and Setpoint Tracking

Formalization of Section 3.1 (`Linear Quadratic Regulator (LQR)`, Eqs. `\eqref{eq:lqr}`–
`\eqref{eq:lqr_u}`) and Appendix D (`Q_T = q_T I`) of Julian Skifstad,
Xinyue Annie Yang, and Glen Chou, *"Local Linearity of LLMs Enables Activation Steering via
Model-Based Linear Optimal Control"* (`arXiv:2604.19018v1`), built directly on the canonical
time-varying finite-horizon Riccati and LQR library
`PaperLib.Optimization.Control.Riccati.TimeVarying`.

- **Backward Riccati recursion and feedback gains**:
  `Papers.arxiv_2604_19018.ltvRiccatiMatrix` ($S_k$),
  `Papers.arxiv_2604_19018.ltvGamma` ($\Gamma_k = (B_k^\top S_{k+1} B_k + R_k)^{-1}$),
  `Papers.arxiv_2604_19018.ltvGain` ($K_k = \Gamma_k B_k^\top S_{k+1} A_k$), exact equivalence
  with Eq. `\eqref{ricatti}` (`Papers.arxiv_2604_19018.ltvRiccatiMatrix_eq_paper_riccati`),
  positive semidefiniteness `Papers.arxiv_2604_19018.posSemidef_ltvRiccatiMatrix_of_range`, and
  positive definiteness `Papers.arxiv_2604_19018.posDef_ltvGamma`.
- **Finite-horizon LTV LQR optimality**:
  trajectory `Papers.arxiv_2604_19018.ltvTrajectory` and objective
  `Papers.arxiv_2604_19018.ltvLqrCost` parameterized by start step `k₀` (supporting both `k₀ = 0`
  and the paper's 1-indexed horizon `k₀ = 1` over $k \in \{1, \dots, T-1\}$), completion of squares
  `Papers.arxiv_2604_19018.ltvLqrCost_eq_completion_of_squares`, global optimality
  `Papers.arxiv_2604_19018.ltvLqrCost_ltvOptimalControl_le`, uniqueness
  `Papers.arxiv_2604_19018.ltvLqrCost_eq_optimal_iff`, and 1-indexed specialization
  `Papers.arxiv_2604_19018.ltvLqrCost_oneIndexed_ltvOptimalControl_le`.
- **LTV setpoint tracking**:
  tracking cost `Papers.arxiv_2604_19018.ltvTrackingCost`, reduction to standard LTV LQR on
  deviations `Papers.arxiv_2604_19018.ltvTrackingCost_eq_ltvLqrCost`, optimal affine tracking
  controller $u_k^* = \bar{u}_k - K_k (z_k^* - \bar{z}_k)$
  (`Papers.arxiv_2604_19018.ltvTrackingControl`), global optimality
  `Papers.arxiv_2604_19018.ltvTrackingCost_ltvTrackingControl_le`, uniqueness
  `Papers.arxiv_2604_19018.ltvTrackingCost_eq_optimal_iff`, and isotropic terminal weight
  `Papers.arxiv_2604_19018.terminalScalarWeight` ($Q_T = q_T I$).

## Source correspondence

- `arxiv_version.tex`, Section 3.1, and Appendix D
  (`arxiv_version.tex:1597`, $Q_T = q_T I$).

## Formalization Notes

None in Section 3.1.
-/

open Matrix

public section

namespace Papers.arxiv_2604_19018

section PaddedWeights

variable {n m : Type*}

private noncomputable def padQ (k₀ T : ℕ) (Q : ℕ → Matrix n n ℝ) (t : ℕ) : Matrix n n ℝ :=
  if k₀ ≤ t ∧ t < T then Q t else 0

private noncomputable def padR [DecidableEq m] (k₀ T : ℕ) (R : ℕ → Matrix m m ℝ) (t : ℕ) :
    Matrix m m ℝ :=
  if k₀ ≤ t ∧ t < T then R t else 1

private lemma padQ_eq_self {k₀ T t : ℕ} (hk₀ : k₀ ≤ t) (ht : t < T)
    (Q : ℕ → Matrix n n ℝ) :
    padQ k₀ T Q t = Q t := by
  simp [padQ, hk₀, ht]

private lemma padR_eq_self [DecidableEq m] {k₀ T t : ℕ} (hk₀ : k₀ ≤ t) (ht : t < T)
    (R : ℕ → Matrix m m ℝ) :
    padR k₀ T R t = R t := by
  simp [padR, hk₀, ht]

private lemma posSemidef_quad_nonneg {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosSemidef) (v : k → ℝ) :
    0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posSemidef_stageCostBlock_zero_cross [Finite n] [Finite m]
    {Cx : Matrix n n ℝ} {Cu : Matrix m m ℝ} (hCx : Cx.PosSemidef) (hCu : Cu.PosSemidef) :
    (Matrix.stageCostBlock Cx 0 Cu).PosSemidef := by
  let : Fintype n := Fintype.ofFinite n
  let : Fintype m := Fintype.ofFinite m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isSymm_stageCostBlock 0 hCx.isHermitian hCu.isHermitian, fun x ↦ ?_⟩
  let x₁ : n → ℝ := fun i ↦ x (Sum.inl i)
  let x₂ : m → ℝ := fun j ↦ x (Sum.inr j)
  have hx : Sum.elim x₁ x₂ = x := by
    ext p
    cases p <;> rfl
  have hsum := Matrix.sumElim_dotProduct_stageCostBlock_mulVec Cx 0 Cu x₁ x₂
  rw [hx, Matrix.stageQuadCost_zero_cross] at hsum
  simpa only [star_trivial] using
    hsum.symm ▸ add_nonneg (posSemidef_quad_nonneg hCx x₁) (posSemidef_quad_nonneg hCu x₂)

private lemma padQ_posSemidef (k₀ T : ℕ) {Q : ℕ → Matrix n n ℝ}
    (hQ : ∀ i, k₀ ≤ i → i < T → (Q i).PosSemidef) (t : ℕ) :
    (padQ k₀ T Q t).PosSemidef := by
  by_cases ht : k₀ ≤ t ∧ t < T
  · simp [padQ, ht, hQ t ht.1 ht.2]
  · simp [padQ, ht, Matrix.PosSemidef.zero]

private lemma padR_posDef [DecidableEq m] (k₀ T : ℕ) {R : ℕ → Matrix m m ℝ}
    (hR : ∀ i, k₀ ≤ i → i < T → (R i).PosDef) (t : ℕ) :
    (padR k₀ T R t).PosDef := by
  by_cases ht : k₀ ≤ t ∧ t < T
  · simp [padR, ht, hR t ht.1 ht.2]
  · simp [padR, ht, Matrix.PosDef.one]

private lemma padStageBlock_posSemidef [Finite n] [Finite m] [DecidableEq m] (k₀ T : ℕ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ}
    (hQ : ∀ i, k₀ ≤ i → i < T → (Q i).PosSemidef)
    (hR : ∀ i, k₀ ≤ i → i < T → (R i).PosDef) (t : ℕ) :
    (Matrix.stageCostBlock (padQ k₀ T Q t) 0 (padR k₀ T R t)).PosSemidef :=
  posSemidef_stageCostBlock_zero_cross (padQ_posSemidef k₀ T hQ t)
    (padR_posDef k₀ T hR t).posSemidef

private lemma tvRiccatiMatrix_pad_eq [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (k₀ T k : ℕ) (hk₀ : k₀ ≤ k) :
    Matrix.tvRiccatiMatrix A B (padQ k₀ T Q) (fun _ ↦ 0) (padR k₀ T R) (Q T) T k =
      Matrix.tvRiccatiMatrix A B Q (fun _ ↦ 0) R (Q T) T k := by
  by_cases hlt : k < T
  · have hm : ∀ d, ∀ k', T - k' = d → k₀ ≤ k' →
        Matrix.tvRiccatiMatrix A B (padQ k₀ T Q) (fun _ ↦ 0) (padR k₀ T R) (Q T) T k' =
          Matrix.tvRiccatiMatrix A B Q (fun _ ↦ 0) R (Q T) T k' := by
      intro d
      induction d with
      | zero =>
        intro k' hk' _
        have hTk : T ≤ k' := Nat.le_of_sub_eq_zero hk'
        rw [Matrix.tvRiccatiMatrix_of_le _ _ _ _ _ _ hTk,
          Matrix.tvRiccatiMatrix_of_le _ _ _ _ _ _ hTk]
      | succ d ih =>
        intro k' hk' hk0'
        have hlt' : k' < T := by omega
        have hksucc : T - (k' + 1) = d := by omega
        rw [Matrix.tvRiccatiMatrix_of_lt _ _ _ _ _ _ hlt',
          Matrix.tvRiccatiMatrix_of_lt _ _ _ _ _ _ hlt',
          padQ_eq_self hk0' hlt' Q, padR_eq_self hk0' hlt' R,
          ih (k' + 1) hksucc (Nat.le_trans hk0' (Nat.le_succ k'))]
    exact hm (T - k) k rfl hk₀
  · have hTk : T ≤ k := Nat.le_of_not_lt hlt
    rw [Matrix.tvRiccatiMatrix_of_le _ _ _ _ _ _ hTk,
      Matrix.tvRiccatiMatrix_of_le _ _ _ _ _ _ hTk]

end PaddedWeights

/-! ### 1. Backward Riccati recursion and feedback gains -/

section TimeVaryingRiccati

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The time-varying backward Riccati matrix $S_k \in \mathbb{R}^{n \times n}$ at layer/time $k$
for horizon $T$, satisfying $S_T = Q_T$ and Eq. `\eqref{ricatti}` for $k < T$
(`Matrix.tvRiccatiMatrix`). -/
noncomputable def ltvRiccatiMatrix (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (T k : ℕ) : Matrix n n ℝ :=
  Matrix.tvRiccatiMatrix A B Q (fun _ ↦ 0) R (Q T) T k

theorem ltvRiccatiMatrix_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (T k : ℕ) :
    ltvRiccatiMatrix A B Q R T k =
      Matrix.tvRiccatiMatrix A B Q (fun _ ↦ 0) R (Q T) T k := by rfl

@[simp, grind =]
lemma ltvRiccatiMatrix_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (T : ℕ) :
    ltvRiccatiMatrix A B Q R T T = Q T :=
  Matrix.tvRiccatiMatrix_self A B Q (fun _ ↦ 0) R (Q T) T

@[simp, grind =]
lemma ltvRiccatiMatrix_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {T k : ℕ} (hk : T ≤ k) :
    ltvRiccatiMatrix A B Q R T k = Q T :=
  Matrix.tvRiccatiMatrix_of_le A B Q (fun _ ↦ 0) R (Q T) hk

theorem ltvRiccatiMatrix_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {T k : ℕ} (hk : k < T) :
    ltvRiccatiMatrix A B Q R T k =
      Matrix.riccatiStep (A k) (B k) (Q k) (R k) (ltvRiccatiMatrix A B Q R T (k + 1)) := by
  rw [ltvRiccatiMatrix_def, Matrix.tvRiccatiMatrix_of_lt _ _ _ _ _ _ hk,
    Matrix.tvRiccatiStep_zero_cross, ← ltvRiccatiMatrix_def]

/-- The inverse control-Hessian matrix
$\Gamma_k := (B_k^\top S_{k+1} B_k + R_k)^{-1} \in \mathbb{R}^{m \times m}$ from Eq.
`\eqref{ricatti}`. -/
noncomputable def ltvGamma (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (T k : ℕ) : Matrix m m ℝ :=
  (Matrix.tvLqrControlHessian (B k) (R k) (ltvRiccatiMatrix A B Q R T (k + 1)))⁻¹

theorem ltvGamma_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (T k : ℕ) :
    ltvGamma A B Q R T k =
      ((B k)ᵀ * ltvRiccatiMatrix A B Q R T (k + 1) * B k + R k)⁻¹ := by
  rw [ltvGamma, Matrix.tvLqrControlHessian_def, add_comm]

theorem ltvGamma_eq_inv_lqrControlHessian (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (T k : ℕ) :
    ltvGamma A B Q R T k =
      (Matrix.lqrControlHessian (B k) (R k) (ltvRiccatiMatrix A B Q R T (k + 1)))⁻¹ := by
  rw [ltvGamma_def, Matrix.lqrControlHessian_def, add_comm]

/-- The time-varying LQR feedback gain matrix
$K_k := \Gamma_k B_k^\top S_{k+1} A_k \in \mathbb{R}^{m \times n}$ from Eq. `\eqref{ricatti}`. -/
noncomputable def ltvGain (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (T k : ℕ) : Matrix m n ℝ :=
  -(Matrix.tvLqrGain (A k) (B k) 0 (R k) (ltvRiccatiMatrix A B Q R T (k + 1)))

theorem ltvGain_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (T k : ℕ) :
    ltvGain A B Q R T k =
      ltvGamma A B Q R T k * ((B k)ᵀ * ltvRiccatiMatrix A B Q R T (k + 1) * A k) := by
  rw [ltvGain, Matrix.tvLqrGain_zero_cross, neg_neg, Matrix.lqrGain_def,
    ← ltvGamma_eq_inv_lqrControlHessian]

theorem ltvGain_eq_neg_tvLqrGain (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (T k : ℕ) :
    ltvGain A B Q R T k =
      -(Matrix.tvLqrGain (A k) (B k) 0 (R k) (ltvRiccatiMatrix A B Q R T (k + 1))) := by rfl

theorem ltvGain_eq_lqrGain (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (T k : ℕ) :
    ltvGain A B Q R T k =
      Matrix.lqrGain (A k) (B k) (R k) (ltvRiccatiMatrix A B Q R T (k + 1)) := by
  rw [ltvGain, Matrix.tvLqrGain_zero_cross, neg_neg]

/-- **Exact equivalence with Eq. `\eqref{ricatti}`**: for every $k < T$, $S_k$ satisfies the paper's
factored backward recursion
$S_k = A_k^\top [S_{k+1} - S_{k+1} B_k \Gamma_k B_k^\top S_{k+1}] A_k + Q_k$. -/
theorem ltvRiccatiMatrix_eq_paper_riccati (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {T k : ℕ} (hk : k < T) :
    ltvRiccatiMatrix A B Q R T k =
      (A k)ᵀ *
          (ltvRiccatiMatrix A B Q R T (k + 1) -
            ltvRiccatiMatrix A B Q R T (k + 1) * B k * ltvGamma A B Q R T k *
              (B k)ᵀ * ltvRiccatiMatrix A B Q R T (k + 1)) *
          A k +
        Q k := by
  rw [ltvRiccatiMatrix_of_lt A B Q R hk, Matrix.riccatiStep_def,
    ← ltvGamma_eq_inv_lqrControlHessian]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Every Riccati matrix $S_k$ with $k_0 \le k$ is positive semidefinite when stage costs are
positive semidefinite on $[k_0, T)$, $Q_T \succeq 0$, and $R_i \succ 0$ on $[k_0, T)$. -/
theorem posSemidef_ltvRiccatiMatrix_of_range (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {k₀ T : ℕ}
    (hQ : ∀ i, k₀ ≤ i → i < T → (Q i).PosSemidef) (hQT : (Q T).PosSemidef)
    (hR : ∀ i, k₀ ≤ i → i < T → (R i).PosDef) {k : ℕ} (hk₀ : k₀ ≤ k) :
    (ltvRiccatiMatrix A B Q R T k).PosSemidef := by
  rw [ltvRiccatiMatrix_def, ← tvRiccatiMatrix_pad_eq A B Q R k₀ T k hk₀]
  exact Matrix.posSemidef_tvRiccatiMatrix A B (padQ k₀ T Q) (fun _ ↦ 0) (padR k₀ T R) (Q T)
    (padStageBlock_posSemidef k₀ T hQ hR) (padR_posDef k₀ T hR) hQT T k

/-- Every Riccati matrix $S_k$ is positive semidefinite when $Q_i \succeq 0$ for all $i \le T$
and $R_i \succ 0$ for all $i < T$. -/
theorem posSemidef_ltvRiccatiMatrix (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {T : ℕ}
    (hQ : ∀ i ≤ T, (Q i).PosSemidef) (hR : ∀ i < T, (R i).PosDef) (k : ℕ) :
    (ltvRiccatiMatrix A B Q R T k).PosSemidef :=
  posSemidef_ltvRiccatiMatrix_of_range A B (fun i _ hi ↦ hQ i (Nat.le_of_lt hi))
    (hQ T le_rfl) (fun i _ hi ↦ hR i hi) (Nat.zero_le k)

/-- For every $k \in [k_0, T)$, the inverse control Hessian
$\Gamma_k = (B_k^\top S_{k+1} B_k + R_k)^{-1}$ is positive definite. -/
theorem posDef_ltvGamma (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {k₀ T : ℕ}
    (hQ : ∀ i, k₀ ≤ i → i < T → (Q i).PosSemidef) (hQT : (Q T).PosSemidef)
    (hR : ∀ i, k₀ ≤ i → i < T → (R i).PosDef) {k : ℕ} (hk₀ : k₀ ≤ k) (hkT : k < T) :
    (ltvGamma A B Q R T k).PosDef := by
  rw [ltvGamma_eq_inv_lqrControlHessian]
  exact Matrix.posDef_inv_lqrControlHessian (B k) (hR k hk₀ hkT)
    (posSemidef_ltvRiccatiMatrix_of_range A B hQ hQT hR (Nat.le_succ_of_le hk₀))

end TimeVaryingRiccati

/-! ### 2. Finite-horizon LTV LQR optimality -/

section TimeVaryingLQR

variable {n m : Type*} [Fintype n] [Fintype m]

/-- State trajectory $z_k \in \mathbb{R}^n$ of the discrete-time LTV system
$z_{k+1} = A_k z_k + B_k u_k$ initialized at $z_{k_0} = z_0$ (`Matrix.ltvControlTrajectory`,
Eq. `\eqref{eq:ltv}`). -/
def ltvTrajectory (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (k₀ : ℕ) (z₀ : n → ℝ)
    (u : ℕ → m → ℝ) : ℕ → n → ℝ :=
  Matrix.ltvControlTrajectory A B k₀ z₀ u

theorem ltvTrajectory_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (k₀ : ℕ) (z₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    ltvTrajectory A B k₀ z₀ u = Matrix.ltvControlTrajectory A B k₀ z₀ u := by rfl

@[simp, grind =]
lemma ltvTrajectory_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) {k₀ k : ℕ}
    (hk : k ≤ k₀) (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvTrajectory A B k₀ z₀ u k = z₀ :=
  Matrix.ltvControlTrajectory_of_le A B hk z₀ u

@[simp, grind =]
lemma ltvTrajectory_succ_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) {k₀ k : ℕ}
    (hk : k₀ ≤ k) (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvTrajectory A B k₀ z₀ u (k + 1) =
      A k *ᵥ ltvTrajectory A B k₀ z₀ u k + B k *ᵥ u k :=
  Matrix.ltvControlTrajectory_succ_of_le A B hk z₀ u

/-- Superposition principle for LTV trajectories: the difference of two LTV trajectories starting at
`k₀` with the same $(A_k, B_k)$ is the LTV trajectory of the state and control differences. -/
theorem ltvTrajectory_sub (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (k₀ : ℕ)
    (z₀ zBar₀ : n → ℝ) (u uBar : ℕ → m → ℝ) (k : ℕ) :
    ltvTrajectory A B k₀ z₀ u k - ltvTrajectory A B k₀ zBar₀ uBar k =
      ltvTrajectory A B k₀ (z₀ - zBar₀) (fun j ↦ u j - uBar j) k := by
  induction k with
  | zero => simp [ltvTrajectory]
  | succ k ih =>
    by_cases hk : k < k₀
    · rw [ltvTrajectory_of_le A B hk, ltvTrajectory_of_le A B hk, ltvTrajectory_of_le A B hk]
    · have hk₀ : k₀ ≤ k := Nat.le_of_not_lt hk
      rw [ltvTrajectory_succ_of_le A B hk₀, ltvTrajectory_succ_of_le A B hk₀,
        ltvTrajectory_succ_of_le A B hk₀, ← ih, Matrix.mulVec_sub, Matrix.mulVec_sub]
      abel

/-- Finite-horizon LTV LQR quadratic cost objective
$J_{k_0, T}(z_0, u) := z_T^\top Q_T z_T + \sum_{k=k_0}^{T-1} (z_k^\top Q_k z_k + u_k^\top R_k u_k)$
(`Matrix.tvLqrFiniteCost`, Eq. `\eqref{eq:lqr_objective}`). Setting `k₀ = 1` gives Eq.
`\eqref{eq:lqr_objective}` verbatim over $k = 1, \dots, T-1$. -/
def ltvLqrCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (k₀ T : ℕ) (z₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  Matrix.tvLqrFiniteCost A B Q (fun _ ↦ 0) R (Q T) k₀ T z₀ u

theorem ltvLqrCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (k₀ T : ℕ) (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R k₀ T z₀ u =
      (∑ k ∈ Finset.Ico k₀ T,
          (ltvTrajectory A B k₀ z₀ u k ⬝ᵥ (Q k *ᵥ ltvTrajectory A B k₀ z₀ u k) +
            u k ⬝ᵥ (R k *ᵥ u k))) +
        ltvTrajectory A B k₀ z₀ u T ⬝ᵥ (Q T *ᵥ ltvTrajectory A B k₀ z₀ u T) := by
  rw [ltvLqrCost, Matrix.tvLqrFiniteCost_def]
  simp only [Matrix.stageQuadCost_zero_cross, ltvTrajectory_def]

variable [DecidableEq m]

private lemma ltvLqrCost_pad_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k₀ T : ℕ) (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    Matrix.tvLqrFiniteCost A B (padQ k₀ T Q) (fun _ ↦ 0) (padR k₀ T R) (Q T) k₀ T z₀ u =
      ltvLqrCost A B Q R k₀ T z₀ u := by
  rw [Matrix.tvLqrFiniteCost_def, ltvLqrCost, Matrix.tvLqrFiniteCost_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk₀, hkT⟩ := Finset.mem_Ico.mp hk
  rw [padQ_eq_self hk₀ hkT Q, padR_eq_self hk₀ hkT R]

/-- Optimal closed-loop LTV LQR trajectory (`Matrix.tvLqrOptimalTrajectory`). -/
noncomputable def ltvOptimalTrajectory (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k₀ T : ℕ) (z₀ : n → ℝ) : ℕ → n → ℝ :=
  Matrix.tvLqrOptimalTrajectory A B Q (fun _ ↦ 0) R (Q T) k₀ T z₀

/-- Closed-form optimal LTV LQR control sequence $u_k^* = -K_k z_k^*$ for $k_0 \le k < T$
(`Matrix.tvLqrOptimalControl`, Section 3.1, Eq. `\eqref{eq:lqr}`). -/
noncomputable def ltvOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k₀ T : ℕ) (z₀ : n → ℝ) (k : ℕ) : m → ℝ :=
  Matrix.tvLqrOptimalControl A B Q (fun _ ↦ 0) R (Q T) k₀ T z₀ k

theorem ltvOptimalControl_of_mem (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {k₀ T k : ℕ} (hk₀ : k₀ ≤ k) (hkT : k < T)
    (z₀ : n → ℝ) :
    ltvOptimalControl A B Q R k₀ T z₀ k =
      -(ltvGain A B Q R T k *ᵥ ltvOptimalTrajectory A B Q R k₀ T z₀ k) := by
  rw [ltvOptimalControl, Matrix.tvLqrOptimalControl_of_mem _ _ _ _ _ _ hk₀ hkT,
    ltvGain_eq_neg_tvLqrGain, Matrix.neg_mulVec, neg_neg, ltvRiccatiMatrix_def,
    ltvOptimalTrajectory]

private lemma tvLqrOptimalTrajectory_pad_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k₀ T : ℕ) (z₀ : n → ℝ) (k : ℕ) :
    Matrix.tvLqrOptimalTrajectory A B (padQ k₀ T Q) (fun _ ↦ 0) (padR k₀ T R) (Q T) k₀ T z₀ k =
      ltvOptimalTrajectory A B Q R k₀ T z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Matrix.tvLqrOptimalTrajectory_succ, ltvOptimalTrajectory,
      Matrix.tvLqrOptimalTrajectory_succ]
    dsimp only [ltvOptimalTrajectory] at ih ⊢
    by_cases hk0 : k < k₀
    · simp [hk0]
    · have hk₀ : k₀ ≤ k := Nat.le_of_not_lt hk0
      by_cases hkT : k < T
      · simp only [hk0, ↓reduceIte, hkT]
        rw [ih, padR_eq_self hk₀ hkT R,
          tvRiccatiMatrix_pad_eq A B Q R k₀ T (k + 1) (Nat.le_succ_of_le hk₀)]
      · simp [hk0, hkT, ih]

private lemma tvLqrOptimalControl_pad_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k₀ T : ℕ) (z₀ : n → ℝ) (k : ℕ) :
    Matrix.tvLqrOptimalControl A B (padQ k₀ T Q) (fun _ ↦ 0) (padR k₀ T R) (Q T) k₀ T z₀ k =
      ltvOptimalControl A B Q R k₀ T z₀ k := by
  rw [Matrix.tvLqrOptimalControl_def, ltvOptimalControl, Matrix.tvLqrOptimalControl_def]
  by_cases hk : k₀ ≤ k ∧ k < T
  · simp only [hk, ↓reduceIte, and_self]
    rw [padR_eq_self hk.1 hk.2 R,
      tvRiccatiMatrix_pad_eq A B Q R k₀ T (k + 1) (Nat.le_succ_of_le hk.1),
      tvLqrOptimalTrajectory_pad_eq]
    simp only [ltvOptimalTrajectory]
  · simp [hk]

theorem ltvTrajectory_ltvOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k₀ T : ℕ) (z₀ : n → ℝ) (k : ℕ) :
    ltvTrajectory A B k₀ z₀ (ltvOptimalControl A B Q R k₀ T z₀) k =
      ltvOptimalTrajectory A B Q R k₀ T z₀ k :=
  Matrix.ltvControlTrajectory_tvLqrOptimalControl A B Q (fun _ ↦ 0) R (Q T) k₀ T z₀ k

/-- **Time-varying LQR completion-of-squares identity**: decomposes `ltvLqrCost` into
$z_0^\top S_{k_0} z_0$ plus positive-definite control-deviation quadratic terms. -/
theorem ltvLqrCost_eq_completion_of_squares (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {k₀ T : ℕ}
    (hQ : ∀ i, k₀ ≤ i → i < T → (Q i).PosSemidef) (hQT : (Q T).PosSemidef)
    (hR : ∀ i, k₀ ≤ i → i < T → (R i).PosDef) (hk₀T : k₀ ≤ T)
    (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R k₀ T z₀ u =
      z₀ ⬝ᵥ (ltvRiccatiMatrix A B Q R T k₀ *ᵥ z₀) +
        ∑ k ∈ Finset.Ico k₀ T,
          (u k + ltvGain A B Q R T k *ᵥ ltvTrajectory A B k₀ z₀ u k) ⬝ᵥ
            (Matrix.lqrControlHessian (B k) (R k) (ltvRiccatiMatrix A B Q R T (k + 1)) *ᵥ
              (u k + ltvGain A B Q R T k *ᵥ ltvTrajectory A B k₀ z₀ u k)) := by
  have hcomp := Matrix.tvLqrFiniteCost_eq_completion_of_squares A B (padQ k₀ T Q) (fun _ ↦ 0)
    (padR k₀ T R) (Q T) (padStageBlock_posSemidef k₀ T hQ hR) (padR_posDef k₀ T hR) hQT hk₀T z₀ u
  rw [ltvLqrCost_pad_eq, tvRiccatiMatrix_pad_eq A B Q R k₀ T k₀ le_rfl,
    ← ltvRiccatiMatrix_def] at hcomp
  rw [hcomp]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk₀, hkT⟩ := Finset.mem_Ico.mp hk
  rw [padR_eq_self hk₀ hkT R, tvRiccatiMatrix_pad_eq A B Q R k₀ T (k + 1) (Nat.le_succ_of_le hk₀),
    ← ltvRiccatiMatrix_def, ltvGain_eq_neg_tvLqrGain, Matrix.neg_mulVec, ← sub_eq_add_neg,
    Matrix.tvLqrControlHessian_def, Matrix.lqrControlHessian_def, add_comm (R k), ltvTrajectory_def]

theorem ltvLqrCost_ltvOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {k₀ T : ℕ}
    (hQ : ∀ i, k₀ ≤ i → i < T → (Q i).PosSemidef) (hQT : (Q T).PosSemidef)
    (hR : ∀ i, k₀ ≤ i → i < T → (R i).PosDef) (hk₀T : k₀ ≤ T) (z₀ : n → ℝ) :
    ltvLqrCost A B Q R k₀ T z₀ (ltvOptimalControl A B Q R k₀ T z₀) =
      z₀ ⬝ᵥ (ltvRiccatiMatrix A B Q R T k₀ *ᵥ z₀) := by
  have hopt := Matrix.tvLqrFiniteCost_lqrOptimalControl A B (padQ k₀ T Q) (fun _ ↦ 0)
    (padR k₀ T R) (Q T) (padStageBlock_posSemidef k₀ T hQ hR) (padR_posDef k₀ T hR) hQT hk₀T z₀
  have hctrl : Matrix.tvLqrOptimalControl A B (padQ k₀ T Q) (fun _ ↦ 0) (padR k₀ T R) (Q T)
      k₀ T z₀ = ltvOptimalControl A B Q R k₀ T z₀ :=
    funext (tvLqrOptimalControl_pad_eq A B Q R k₀ T z₀)
  rw [hctrl, ltvLqrCost_pad_eq, tvRiccatiMatrix_pad_eq A B Q R k₀ T k₀ le_rfl,
    ← ltvRiccatiMatrix_def] at hopt
  exact hopt

/-- **Global optimality of LTV LQR feedback**: for every control sequence $u$,
$J_{k_0, T}(z_0, u^*) \le J_{k_0, T}(z_0, u)$. -/
theorem ltvLqrCost_ltvOptimalControl_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {k₀ T : ℕ}
    (hQ : ∀ i, k₀ ≤ i → i < T → (Q i).PosSemidef) (hQT : (Q T).PosSemidef)
    (hR : ∀ i, k₀ ≤ i → i < T → (R i).PosDef) (hk₀T : k₀ ≤ T)
    (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R k₀ T z₀ (ltvOptimalControl A B Q R k₀ T z₀) ≤
      ltvLqrCost A B Q R k₀ T z₀ u := by
  have hle := Matrix.tvLqrFiniteCost_lqrOptimalControl_le A B (padQ k₀ T Q) (fun _ ↦ 0)
    (padR k₀ T R) (Q T) (padStageBlock_posSemidef k₀ T hQ hR) (padR_posDef k₀ T hR) hQT hk₀T z₀ u
  have hctrl : Matrix.tvLqrOptimalControl A B (padQ k₀ T Q) (fun _ ↦ 0) (padR k₀ T R) (Q T)
      k₀ T z₀ = ltvOptimalControl A B Q R k₀ T z₀ :=
    funext (tvLqrOptimalControl_pad_eq A B Q R k₀ T z₀)
  rwa [hctrl, ltvLqrCost_pad_eq, ltvLqrCost_pad_eq] at hle

/-- **Uniqueness of optimal LTV LQR control**: `ltvLqrCost` achieves its minimum on $[k_0, T)$ iff
$u_k = -K_k z_k^*$ for all $k_0 \le k < T$. -/
theorem ltvLqrCost_eq_optimal_iff (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {k₀ T : ℕ}
    (hQ : ∀ i, k₀ ≤ i → i < T → (Q i).PosSemidef) (hQT : (Q T).PosSemidef)
    (hR : ∀ i, k₀ ≤ i → i < T → (R i).PosDef) (hk₀T : k₀ ≤ T)
    (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R k₀ T z₀ u =
        ltvLqrCost A B Q R k₀ T z₀ (ltvOptimalControl A B Q R k₀ T z₀) ↔
      ∀ k, k₀ ≤ k → k < T → u k = ltvOptimalControl A B Q R k₀ T z₀ k := by
  have hiff := Matrix.tvLqrFiniteCost_eq_optimal_iff A B (padQ k₀ T Q) (fun _ ↦ 0)
    (padR k₀ T R) (Q T) (padStageBlock_posSemidef k₀ T hQ hR) (padR_posDef k₀ T hR) hQT hk₀T z₀ u
  have hctrl : Matrix.tvLqrOptimalControl A B (padQ k₀ T Q) (fun _ ↦ 0) (padR k₀ T R) (Q T)
      k₀ T z₀ = ltvOptimalControl A B Q R k₀ T z₀ :=
    funext (tvLqrOptimalControl_pad_eq A B Q R k₀ T z₀)
  simp_rw [tvLqrOptimalControl_pad_eq] at hiff
  rwa [hctrl, ltvLqrCost_pad_eq, ltvLqrCost_pad_eq] at hiff

/-- **1-indexed Eq. `\eqref{eq:lqr}` optimality** over $k \in \{1, \dots, T-1\}$ with terminal cost
at layer $T$ ($1 \le T$, $Q_k \succeq 0$ for $1 \le k \le T$, $R_k \succ 0$ for $1 \le k < T$). -/
theorem ltvLqrCost_oneIndexed_ltvOptimalControl_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hQ : ∀ i, 1 ≤ i → i ≤ T → (Q i).PosSemidef)
    (hR : ∀ i, 1 ≤ i → i < T → (R i).PosDef) (z₁ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R 1 T z₁ (ltvOptimalControl A B Q R 1 T z₁) ≤
      ltvLqrCost A B Q R 1 T z₁ u :=
  ltvLqrCost_ltvOptimalControl_le A B (fun i hi1 hiT ↦ hQ i hi1 (Nat.le_of_lt hiT))
    (hQ T hT le_rfl) hR hT z₁ u

end TimeVaryingLQR

/-! ### 3. LTV setpoint tracking -/

section SetpointTracking

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The LTV setpoint tracking quadratic cost functional
$\delta z_T^\top Q_T \delta z_T + \sum_{k=k_0}^{T-1} (\delta z_k^\top Q_k \delta z_k +
\delta u_k^\top R_k \delta u_k)$ for $\delta z_k = z_k - \bar{z}_k$ and
$\delta u_k = u_k - \bar{u}_k$ (Eqs. `\eqref{eq:lqr_tracking}` and `\eqref{eq:err_lqr_objective}`).
Setting `k₀ = 1` matches Eq. `\eqref{eq:err_lqr_objective}` verbatim. -/
def ltvTrackingCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (k₀ T : ℕ)
    (z₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ k ∈ Finset.Ico k₀ T,
      ((ltvTrajectory A B k₀ z₀ u k - zBar k) ⬝ᵥ
          (Q k *ᵥ (ltvTrajectory A B k₀ z₀ u k - zBar k)) +
        (u k - uBar k) ⬝ᵥ (R k *ᵥ (u k - uBar k)))) +
    (ltvTrajectory A B k₀ z₀ u T - zBar T) ⬝ᵥ
      (Q T *ᵥ (ltvTrajectory A B k₀ z₀ u T - zBar T))

theorem ltvTrackingCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    (k₀ T : ℕ) (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvTrackingCost A B Q R zBar uBar k₀ T z₀ u =
      (∑ k ∈ Finset.Ico k₀ T,
          ((ltvTrajectory A B k₀ z₀ u k - zBar k) ⬝ᵥ
              (Q k *ᵥ (ltvTrajectory A B k₀ z₀ u k - zBar k)) +
            (u k - uBar k) ⬝ᵥ (R k *ᵥ (u k - uBar k)))) +
        (ltvTrajectory A B k₀ z₀ u T - zBar T) ⬝ᵥ
          (Q T *ᵥ (ltvTrajectory A B k₀ z₀ u T - zBar T)) := by rfl

/-- When $(\bar{z}_k, \bar{u}_k)$ satisfies $\bar{z}_{k+1} = A_k \bar{z}_k + B_k \bar{u}_k$ on
$[k_0, T)$, `ltvTrackingCost` equals `ltvLqrCost` on the deviations $\delta z_{k_0} = z_0 -
\bar{z}_{k_0}$ and $\delta u_k = u_k - \bar{u}_k$ (Eq. `\eqref{eq:lqr_tracking}`). -/
theorem ltvTrackingCost_eq_ltvLqrCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    {k₀ T : ℕ} (hk₀T : k₀ ≤ T)
    (hnom : ∀ k, k₀ ≤ k → k < T → zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k)
    (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvTrackingCost A B Q R zBar uBar k₀ T z₀ u =
      ltvLqrCost A B Q R k₀ T (z₀ - zBar k₀) (fun k ↦ u k - uBar k) := by
  have hBar : ∀ k, k₀ ≤ k → k ≤ T → zBar k = ltvTrajectory A B k₀ (zBar k₀) uBar k := by
    intro k hk₀ hkT
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk₀
    induction m with
    | zero =>
      simp [ltvTrajectory_of_le]
    | succ m ih =>
      have hk_lt : k₀ + m < T := Nat.lt_of_succ_le hkT
      rw [← add_assoc, hnom (k₀ + m) (Nat.le_add_right k₀ m) hk_lt,
        ih (Nat.le_add_right k₀ m) (Nat.le_of_lt hk_lt),
        ltvTrajectory_succ_of_le A B (Nat.le_add_right k₀ m)]
  have hdiff : ∀ k, k₀ ≤ k → k ≤ T →
      ltvTrajectory A B k₀ z₀ u k - zBar k =
        ltvTrajectory A B k₀ (z₀ - zBar k₀) (fun j ↦ u j - uBar j) k := fun k hk₀ hkT ↦ by
    rw [hBar k hk₀ hkT, ltvTrajectory_sub]
  rw [ltvTrackingCost_def, ltvLqrCost_def, hdiff T hk₀T le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk₀, hkT⟩ := Finset.mem_Ico.mp hk
  rw [hdiff k hk₀ (Nat.le_of_lt hkT)]

variable [DecidableEq m]

/-- Closed-loop state trajectory under the optimal affine tracking controller
$u_k^* = \bar{u}_k - K_k (z_k^* - \bar{z}_k)$ (Eq. `\eqref{eq:lqr_u}`). -/
noncomputable def ltvTrackingTrajectory (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    (k₀ T : ℕ) (z₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => z₀
  | k + 1 =>
      let zk := ltvTrackingTrajectory A B Q R zBar uBar k₀ T z₀ k
      if k < k₀ then z₀
      else if k < T then
        A k *ᵥ zk + B k *ᵥ (uBar k - ltvGain A B Q R T k *ᵥ (zk - zBar k))
      else A k *ᵥ zk + B k *ᵥ uBar k

@[simp, grind =]
lemma ltvTrackingTrajectory_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    {k₀ k : ℕ} (hk : k ≤ k₀) (T : ℕ) (z₀ : n → ℝ) :
    ltvTrackingTrajectory A B Q R zBar uBar k₀ T z₀ k = z₀ := by
  cases k with
  | zero => rfl
  | succ k => simp [ltvTrackingTrajectory, Nat.lt_of_succ_le hk]

@[simp, grind =]
lemma ltvTrackingTrajectory_succ_of_mem (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    {k₀ T k : ℕ} (hk₀ : k₀ ≤ k) (hkT : k < T) (z₀ : n → ℝ) :
    ltvTrackingTrajectory A B Q R zBar uBar k₀ T z₀ (k + 1) =
      A k *ᵥ ltvTrackingTrajectory A B Q R zBar uBar k₀ T z₀ k +
        B k *ᵥ (uBar k - ltvGain A B Q R T k *ᵥ
          (ltvTrackingTrajectory A B Q R zBar uBar k₀ T z₀ k - zBar k)) := by
  rw [ltvTrackingTrajectory]
  simp [not_lt_of_ge hk₀, hkT]

/-- The optimal affine LQR tracking control sequence
$u_k^* := \bar{u}_k + \delta u_k^* = \bar{u}_k - K_k \delta z_k$ (Eq. `\eqref{eq:lqr_u}`). -/
noncomputable def ltvTrackingControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    (k₀ T : ℕ) (z₀ : n → ℝ) (k : ℕ) : m → ℝ :=
  if k₀ ≤ k ∧ k < T then
    uBar k - ltvGain A B Q R T k *ᵥ (ltvTrackingTrajectory A B Q R zBar uBar k₀ T z₀ k - zBar k)
  else uBar k

theorem ltvTrackingControl_of_mem (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    {k₀ T k : ℕ} (hk₀ : k₀ ≤ k) (hkT : k < T) (z₀ : n → ℝ) :
    ltvTrackingControl A B Q R zBar uBar k₀ T z₀ k =
      uBar k -
        ltvGain A B Q R T k *ᵥ (ltvTrackingTrajectory A B Q R zBar uBar k₀ T z₀ k - zBar k) := by
  simp [ltvTrackingControl, hk₀, hkT]

/-- Along a nominal LTV trajectory $(\bar{z}_k, \bar{u}_k)$ on $[k_0, T)$, the tracking deviation
satisfies $z_k^* - \bar{z}_k = \delta z_k^*$ and $u_k^* - \bar{u}_k = \delta u_k^*$ (Eq.
`\eqref{eq:lqr_u}`). -/
theorem ltvTrackingControl_sub_uBar (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    {k₀ T : ℕ} (hnom : ∀ k, k₀ ≤ k → k < T → zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k)
    (z₀ : n → ℝ) {k : ℕ} (hk₀ : k₀ ≤ k) (hkT : k < T) :
    ltvTrackingControl A B Q R zBar uBar k₀ T z₀ k - uBar k =
      ltvOptimalControl A B Q R k₀ T (z₀ - zBar k₀) k := by
  have hdev : ∀ j, k₀ ≤ j → j ≤ T →
      ltvTrackingTrajectory A B Q R zBar uBar k₀ T z₀ j - zBar j =
        ltvOptimalTrajectory A B Q R k₀ T (z₀ - zBar k₀) j := by
    intro j hj₀ hjT
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj₀
    induction m with
    | zero =>
      simp [ltvTrackingTrajectory_of_le, ltvOptimalTrajectory,
        Matrix.tvLqrOptimalTrajectory_of_le]
    | succ m ih =>
      have hj_lt : k₀ + m < T := Nat.lt_of_succ_le hjT
      have hj_le : k₀ ≤ k₀ + m := Nat.le_add_right k₀ m
      have ihj := ih hj_le (Nat.le_of_lt hj_lt)
      rw [← add_assoc, ltvTrackingTrajectory_succ_of_mem A B Q R zBar uBar hj_le hj_lt,
        hnom (k₀ + m) hj_le hj_lt, ltvOptimalTrajectory, Matrix.tvLqrOptimalTrajectory_succ]
      simp only [not_lt_of_ge hj_le, ↓reduceIte, hj_lt]
      have hopt :
          Matrix.tvLqrOptimalTrajectory A B Q (fun _ ↦ 0) R (Q T) k₀ T (z₀ - zBar k₀)
            (k₀ + m) = ltvOptimalTrajectory A B Q R k₀ T (z₀ - zBar k₀) (k₀ + m) := rfl
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← ltvRiccatiMatrix_def, hopt, ← ihj,
        ltvGain_eq_neg_tvLqrGain, Matrix.neg_mulVec, sub_neg_eq_add]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
      abel
  rw [ltvTrackingControl_of_mem A B Q R zBar uBar hk₀ hkT z₀,
    ltvOptimalControl_of_mem A B Q R hk₀ hkT (z₀ - zBar k₀),
    hdev k hk₀ (Nat.le_of_lt hkT), sub_sub_cancel_left]

/-- **Global optimality of the LQR tracking controller `\eqref{eq:lqr_u}`**: for any control
sequence $u$, `ltvTrackingControl` minimizes `ltvTrackingCost`. -/
theorem ltvTrackingCost_ltvTrackingControl_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    {k₀ T : ℕ} (hk₀T : k₀ ≤ T) (hQ : ∀ i, k₀ ≤ i → i < T → (Q i).PosSemidef)
    (hQT : (Q T).PosSemidef) (hR : ∀ i, k₀ ≤ i → i < T → (R i).PosDef)
    (hnom : ∀ k, k₀ ≤ k → k < T → zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k)
    (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvTrackingCost A B Q R zBar uBar k₀ T z₀
        (ltvTrackingControl A B Q R zBar uBar k₀ T z₀) ≤
      ltvTrackingCost A B Q R zBar uBar k₀ T z₀ u := by
  rw [ltvTrackingCost_eq_ltvLqrCost A B Q R zBar uBar hk₀T hnom z₀
      (ltvTrackingControl A B Q R zBar uBar k₀ T z₀),
    ltvTrackingCost_eq_ltvLqrCost A B Q R zBar uBar hk₀T hnom z₀ u]
  have hle := ltvLqrCost_ltvOptimalControl_le A B hQ hQT hR hk₀T (z₀ - zBar k₀)
    (fun k ↦ u k - uBar k)
  have hcongr : ltvLqrCost A B Q R k₀ T (z₀ - zBar k₀)
      (fun k ↦ ltvTrackingControl A B Q R zBar uBar k₀ T z₀ k - uBar k) =
      ltvLqrCost A B Q R k₀ T (z₀ - zBar k₀) (ltvOptimalControl A B Q R k₀ T (z₀ - zBar k₀)) := by
    have htr : ∀ t ≤ T,
        ltvTrajectory A B k₀ (z₀ - zBar k₀)
            (fun k ↦ ltvTrackingControl A B Q R zBar uBar k₀ T z₀ k - uBar k) t =
          ltvTrajectory A B k₀ (z₀ - zBar k₀)
            (ltvOptimalControl A B Q R k₀ T (z₀ - zBar k₀)) t := fun t ht ↦ by
      rw [ltvTrajectory_def, ltvTrajectory_def]
      exact Matrix.ltvControlTrajectory_congr fun k hk₀ hkt ↦
        ltvTrackingControl_sub_uBar A B Q R zBar uBar hnom z₀ hk₀ (lt_of_lt_of_le hkt ht)
    rw [ltvLqrCost_def, ltvLqrCost_def, htr T le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk₀, hkT⟩ := Finset.mem_Ico.mp hk
    rw [htr k (Nat.le_of_lt hkT), ltvTrackingControl_sub_uBar A B Q R zBar uBar hnom z₀ hk₀ hkT]
  exact hcongr.symm ▸ hle

/-- **Uniqueness of the LQR tracking controller `\eqref{eq:lqr_u}`**: `ltvTrackingCost` achieves its
minimum on $[k_0, T)$ iff $u_k = \bar{u}_k - K_k (z_k^* - \bar{z}_k)$ for all $k_0 \le k < T$. -/
theorem ltvTrackingCost_eq_optimal_iff (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    {k₀ T : ℕ} (hk₀T : k₀ ≤ T) (hQ : ∀ i, k₀ ≤ i → i < T → (Q i).PosSemidef)
    (hQT : (Q T).PosSemidef) (hR : ∀ i, k₀ ≤ i → i < T → (R i).PosDef)
    (hnom : ∀ k, k₀ ≤ k → k < T → zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k)
    (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvTrackingCost A B Q R zBar uBar k₀ T z₀ u =
        ltvTrackingCost A B Q R zBar uBar k₀ T z₀
          (ltvTrackingControl A B Q R zBar uBar k₀ T z₀) ↔
      ∀ k, k₀ ≤ k → k < T → u k = ltvTrackingControl A B Q R zBar uBar k₀ T z₀ k := by
  have hcongr : ltvLqrCost A B Q R k₀ T (z₀ - zBar k₀)
      (fun k ↦ ltvTrackingControl A B Q R zBar uBar k₀ T z₀ k - uBar k) =
      ltvLqrCost A B Q R k₀ T (z₀ - zBar k₀) (ltvOptimalControl A B Q R k₀ T (z₀ - zBar k₀)) := by
    have htr : ∀ t ≤ T,
        ltvTrajectory A B k₀ (z₀ - zBar k₀)
            (fun k ↦ ltvTrackingControl A B Q R zBar uBar k₀ T z₀ k - uBar k) t =
          ltvTrajectory A B k₀ (z₀ - zBar k₀)
            (ltvOptimalControl A B Q R k₀ T (z₀ - zBar k₀)) t := fun t ht ↦ by
      rw [ltvTrajectory_def, ltvTrajectory_def]
      exact Matrix.ltvControlTrajectory_congr fun k hk₀ hkt ↦
        ltvTrackingControl_sub_uBar A B Q R zBar uBar hnom z₀ hk₀ (lt_of_lt_of_le hkt ht)
    rw [ltvLqrCost_def, ltvLqrCost_def, htr T le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk₀, hkT⟩ := Finset.mem_Ico.mp hk
    rw [htr k (Nat.le_of_lt hkT), ltvTrackingControl_sub_uBar A B Q R zBar uBar hnom z₀ hk₀ hkT]
  rw [ltvTrackingCost_eq_ltvLqrCost A B Q R zBar uBar hk₀T hnom z₀ u,
    ltvTrackingCost_eq_ltvLqrCost A B Q R zBar uBar hk₀T hnom z₀
      (ltvTrackingControl A B Q R zBar uBar k₀ T z₀),
    hcongr, ltvLqrCost_eq_optimal_iff A B hQ hQT hR hk₀T (z₀ - zBar k₀) (fun k ↦ u k - uBar k)]
  constructor
  · intro h k hk₀ hkT
    have hk := h k hk₀ hkT
    rw [← ltvTrackingControl_sub_uBar A B Q R zBar uBar hnom z₀ hk₀ hkT] at hk
    exact sub_left_inj.mp hk
  · intro h k hk₀ hkT
    rw [h k hk₀ hkT, ltvTrackingControl_sub_uBar A B Q R zBar uBar hnom z₀ hk₀ hkT]

/-- **1-indexed Eq. `\eqref{eq:lqr_tracking}` optimality** over $k \in \{1, \dots, T-1\}$
($1 \le T$). -/
theorem ltvTrackingCost_oneIndexed_ltvTrackingControl_le (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ}
    (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) {T : ℕ} (hT : 1 ≤ T)
    (hQ : ∀ i, 1 ≤ i → i ≤ T → (Q i).PosSemidef) (hR : ∀ i, 1 ≤ i → i < T → (R i).PosDef)
    (hnom : ∀ k, 1 ≤ k → k < T → zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k)
    (z₁ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvTrackingCost A B Q R zBar uBar 1 T z₁ (ltvTrackingControl A B Q R zBar uBar 1 T z₁) ≤
      ltvTrackingCost A B Q R zBar uBar 1 T z₁ u :=
  ltvTrackingCost_ltvTrackingControl_le A B zBar uBar hT
    (fun i hi1 hiT ↦ hQ i hi1 (Nat.le_of_lt hiT)) (hQ T hT le_rfl) hR hnom z₁ u

end SetpointTracking

section ScalarTerminalWeight

variable {n : Type*} [DecidableEq n]

/-- Isotropic terminal penalty $Q_T = q_T I$ from Appendix D (`arxiv_version.tex:1597`,
`ap:fig:heatmaps`). -/
def terminalScalarWeight (qT : ℝ) : Matrix n n ℝ :=
  qT • (1 : Matrix n n ℝ)

theorem terminalScalarWeight_def (qT : ℝ) :
    terminalScalarWeight (n := n) qT = qT • (1 : Matrix n n ℝ) := by rfl

theorem posSemidef_terminalScalarWeight {qT : ℝ} (hq : 0 ≤ qT) :
    (terminalScalarWeight (n := n) qT).PosSemidef :=
  Matrix.PosSemidef.one.smul hq

theorem posDef_terminalScalarWeight {qT : ℝ} (hq : 0 < qT) :
    (terminalScalarWeight (n := n) qT).PosDef :=
  Matrix.PosDef.one.smul hq

end ScalarTerminalWeight

end Papers.arxiv_2604_19018
