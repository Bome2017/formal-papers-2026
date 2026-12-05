module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxfield Parson-Scherban, Kasra Fallah,
   Navid Rahbariasr, Bernard Steyaert, James Anderson, Matthias Preindl, "On the Unification of
   Optimal Current Reference Theory for Wound Rotor Synchronous Machines", arXiv:2604.17165
   (v1), https://arxiv.org/abs/2604.17165. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17165.Defs
public import PaperLib.Optimization.BurerMonteiro.FactorizedSDP

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Voltage-Constrained Regime: Fast Driving, SDP Relaxation, and Rank-1 Exactness

Formalization of Section 3.3 of Parson-Scherban et al., *On the Unification of Optimal Current
Reference Theory for Wound Rotor Synchronous Machines* (`arXiv:2604.17165v1`), connecting the
nonconvex 3-DOF fast-driving QCQP to its $4 \times 4$ semidefinite relaxation in
`PaperLib.Optimization.BurerMonteiro.FactorizedSDP`.

## Main declarations

- `IsFastDrivingFeasible`: equality-constrained QCQP feasibility in the voltage-constrained regime.
- `homogVec`, `liftMatrix`, `homogSymm`, `R_eff_homog`, `Q_τ_homog`, `Q_v_homog`: homogenization
  $\tilde{i} = [i^\top, 1]^\top$, rank-1 lifting $X = \tilde{i}\tilde{i}^\top$, and $4 \times 4$
  symmetric lifted matrices.
- `fastConstraintMatrices`, `fastConstraintRhs`: SDP equality constraints
  $\mathrm{tr}(\tilde{Q}_\tau X) = T_p$, $\mathrm{tr}(\tilde{Q}_v X) = 0$, $X_{3,3} = 1$.
- `liftMatrix_mem_sdpFeasible`: exact primal embedding of feasible fast-driving currents.
- `fastSDP_strict_dual_feasible`, `fastSDP_weak_duality`: Slater-type strict dual feasibility
  when $R_{\mathrm{eff}} \succ 0$ and primal-dual weak duality.
- `fastSDP_barvinok_pataki_rank`: Barvinok–Pataki extreme-point rank bound $\mathrm{rank}(X) \le 2$
  for $m = 3$ constraints.
- `fastSDP_rankOne_exactness`: rank-1 SDP optimality certification recovering a unique global
  minimizer $i^\star$ of the nonconvex fast-driving QCQP.
-/

@[expose] public section

noncomputable section

open Matrix

namespace Papers.arxiv_2604_17165

/-! ### 3.3 Fast-Driving QCQP Formulation -/

/-- Feasibility of a current vector $i \in \mathbb{R}^3$ in the voltage-constrained (fast-driving)
regime where (C4) binds ($\|\lambda_{dq}(i)\|^2 = \bar{v}^2$, i.e. $i^\top Q_v i + q_v^\top i + c_v
= 0$) and torque equals $T_p$ (Section 3.3). -/
def IsFastDrivingFeasible (P : WRSMParameters) (i : Fin 3 → ℝ) : Prop :=
  torqueQuad P.toWRSMInductanceModel i = P.T_p ∧ voltageQuad P i = 0

theorem isFastDrivingFeasible_def (P : WRSMParameters) (i : Fin 3 → ℝ) :
    IsFastDrivingFeasible P i ↔
      torqueQuad P.toWRSMInductanceModel i = P.T_p ∧ voltageQuad P i = 0 := Iff.rfl

@[simp]
theorem isFastDrivingFeasible_iff (P : WRSMParameters) (i : Fin 3 → ℝ) :
    IsFastDrivingFeasible P i ↔
      torqueQuad P.toWRSMInductanceModel i = P.T_p ∧ voltageQuad P i = 0 := Iff.rfl

/-- When rotor and stator current bounds hold and $\omega \neq 0$, `IsFastDrivingFeasible P i` is
equivalent to current-space feasibility `IsCurrentFeasible P i` with binding voltage limit (C4)
(Section 3.3). -/
theorem isFastDrivingFeasible_iff_currentFeasible_voltage_eq (P : WRSMParameters)
    (his : 0 ≤ P.i_s_rated) (hv : 0 ≤ P.v_max) (hω : P.ω ≠ 0) {i : Fin 3 → ℝ}
    (hir0 : 0 ≤ i 0) (hir_max : |i 0| ≤ P.i_r_rated)
    (his_max : (i 1) ^ 2 + (i 2) ^ 2 ≤ P.i_s_rated ^ 2) :
    IsFastDrivingFeasible P i ↔
      IsCurrentFeasible P i ∧
        P.ω ^ 2 * ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
          (P.toWRSMInductanceModel.fluxMap i 2) ^ 2) = P.v_max ^ 2 := by
  rw [isCurrentFeasible_iff_sq P his hv]
  have hω2_pos : 0 < P.ω ^ 2 := sq_pos_of_ne_zero hω
  have hvbar_sq : P.ω ^ 2 * (v_bar P) ^ 2 = P.v_max ^ 2 := by
    rw [v_bar_def, div_pow, sq_abs, mul_div_cancel₀ _ hω2_pos.ne']
  constructor
  · rintro ⟨ht, hv⟩
    have hv_le : P.ω ^ 2 * ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
        (P.toWRSMInductanceModel.fluxMap i 2) ^ 2) ≤ P.v_max ^ 2 :=
      (voltage_constraint_iff_quad P hω i).mpr (le_of_eq hv)
    have hnorm : (P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
        (P.toWRSMInductanceModel.fluxMap i 2) ^ 2 = (v_bar P) ^ 2 := by
      have hsub := norm_sq_flux_dq_sub_v_bar_sq P i
      linarith
    refine ⟨⟨hir0, hir_max, his_max, hv_le, ht⟩, ?_⟩
    rw [hnorm, hvbar_sq]
  · rintro ⟨⟨_, _, _, _, ht⟩, hv_eq⟩
    refine ⟨ht, ?_⟩
    rw [← norm_sq_flux_dq_sub_v_bar_sq]
    have hnorm : (P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
        (P.toWRSMInductanceModel.fluxMap i 2) ^ 2 = (v_bar P) ^ 2 := by
      apply mul_left_cancel₀ hω2_pos.ne'
      linarith
    linarith

/-! ### Homogenization, Rank-1 Lifting, and Homogenized Matrices -/

/-- Homogenized current vector $\tilde{i} = [i_r, i_d, i_q, 1]^\top \in \mathbb{R}^4$
(Section 3.3). -/
def homogVec (i : Fin 3 → ℝ) : Fin 4 → ℝ := ![i 0, i 1, i 2, 1]

theorem homogVec_def (i : Fin 3 → ℝ) : homogVec i = ![i 0, i 1, i 2, 1] := rfl

@[simp]
theorem homogVec_apply (i : Fin 3 → ℝ) (a : Fin 4) :
    homogVec i a = (![i 0, i 1, i 2, 1] : Fin 4 → ℝ) a := rfl

/-- Injectivity of the homogenization map $i \mapsto [i^\top, 1]^\top$. -/
theorem homogVec_injective : Function.Injective homogVec := by
  intro i₁ i₂ h; ext a
  fin_cases a
  · exact congr_fun h 0
  · exact congr_fun h 1
  · exact congr_fun h 2

/-- Rank-1 symmetric lift $X = \tilde{i}\tilde{i}^\top \in \mathbb{S}^4_+$ (Section 3.3). -/
def liftMatrix (i : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b ↦ homogVec i a * homogVec i b

theorem liftMatrix_def (i : Fin 3 → ℝ) :
    liftMatrix i = Matrix.of fun a b ↦ homogVec i a * homogVec i b := rfl

@[simp]
theorem liftMatrix_apply (i : Fin 3 → ℝ) (a b : Fin 4) :
    liftMatrix i a b = homogVec i a * homogVec i b := rfl

/-- Symmetry of the lifted matrix $\tilde{i}\tilde{i}^\top$. -/
theorem liftMatrix_isSymm (i : Fin 3 → ℝ) : (liftMatrix i).IsSymm := by
  ext a b; simp [mul_comm]

/-- Positive semidefiniteness $\tilde{i}\tilde{i}^\top \succeq 0$ of the rank-1 lift
(Section 3.3). -/
theorem liftMatrix_posSemidef (i : Fin 3 → ℝ) : (liftMatrix i).PosSemidef := by
  let colVec : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun a _ ↦ homogVec i a
  have hfac : liftMatrix i = colVec * colVecᵀ := by ext a b; simp [colVec, Matrix.mul_apply]
  rw [hfac]
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose colVec

/-- Injectivity of the rank-1 lift $i \mapsto \tilde{i}\tilde{i}^\top$. -/
theorem liftMatrix_injective : Function.Injective liftMatrix := by
  intro i₁ i₂ h; apply homogVec_injective; ext a
  have ha3 : liftMatrix i₁ a 3 = liftMatrix i₂ a 3 := congr_fun (congr_fun h a) 3
  simpa [liftMatrix_apply, homogVec_apply] using ha3

/-- Homogenized $4 \times 4$ matrix
$\tilde{Q} = \begin{bmatrix} Q & \frac{1}{2}q \\ \frac{1}{2}q^\top & c \end{bmatrix}$ representing
the inhomogeneous quadratic form $i^\top Q i + q^\top i + c$ via $\mathrm{tr}(\tilde{Q} X)$
(Section 3.3). -/
def homogSymm (Q : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) (c : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![Q 0 0, Q 0 1, Q 0 2, q 0 / 2; Q 1 0, Q 1 1, Q 1 2, q 1 / 2;
     Q 2 0, Q 2 1, Q 2 2, q 2 / 2; q 0 / 2, q 1 / 2, q 2 / 2, c]

theorem homogSymm_def (Q : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) (c : ℝ) :
    homogSymm Q q c =
      !![Q 0 0, Q 0 1, Q 0 2, q 0 / 2; Q 1 0, Q 1 1, Q 1 2, q 1 / 2;
         Q 2 0, Q 2 1, Q 2 2, q 2 / 2; q 0 / 2, q 1 / 2, q 2 / 2, c] := rfl

@[simp]
theorem homogSymm_apply (Q : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) (c : ℝ)
    (a b : Fin 4) :
    homogSymm Q q c a b =
      (!![Q 0 0, Q 0 1, Q 0 2, q 0 / 2; Q 1 0, Q 1 1, Q 1 2, q 1 / 2;
          Q 2 0, Q 2 1, Q 2 2, q 2 / 2; q 0 / 2, q 1 / 2, q 2 / 2, c] :
        Matrix (Fin 4) (Fin 4) ℝ) a b := rfl

/-- Symmetry of `homogSymm Q q c` whenever $Q$ is symmetric. -/
theorem homogSymm_isSymm {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (q : Fin 3 → ℝ) (c : ℝ) :
    (homogSymm Q q c).IsSymm := by
  have h01 : Q 0 1 = Q 1 0 := hQ.apply 1 0
  have h02 : Q 0 2 = Q 2 0 := hQ.apply 2 0
  have h12 : Q 1 2 = Q 2 1 := hQ.apply 2 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h01, h02, h12]

/-- Exact trace identity
$\mathrm{tr}(\tilde{Q}(\tilde{i}\tilde{i}^\top)) = i^\top Q i + q^\top i + c$ for any
$3 \times 3$ matrix $Q$, vector $q$, scalar $c$, and $i \in \mathbb{R}^3$ (Section 3.3). -/
theorem trace_homogSymm_mul_liftMatrix (Q : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) (c : ℝ)
    (i : Fin 3 → ℝ) :
    (homogSymm Q q c * liftMatrix i).trace =
      dotProduct i (Q *ᵥ i) + dotProduct q i + c := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
    homogSymm_apply, liftMatrix_apply, homogVec_apply, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Transposed trace identity
$\mathrm{tr}(\tilde{Q}^\top(\tilde{i}\tilde{i}^\top)) = i^\top Q i + q^\top i + c$ holding even
without assuming $Q$ is symmetric. -/
theorem trace_homogSymm_transpose_mul_liftMatrix (Q : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ)
    (c : ℝ) (i : Fin 3 → ℝ) :
    ((homogSymm Q q c)ᵀ * liftMatrix i).trace =
      dotProduct i (Q *ᵥ i) + dotProduct q i + c := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, homogSymm_apply, liftMatrix_apply, homogVec_apply, dotProduct,
    Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Homogenized effective loss matrix $\tilde{R}_{\mathrm{eff}} \in \mathbb{S}^4$ including the
constant core-loss offset $c$ so $\mathrm{tr}(\tilde{R}_{\mathrm{eff}} X) = \pi(i)$ on rank-1
lifts (Section 3.3). -/
def R_eff_homog (P : WRSMParameters) : Matrix (Fin 4) (Fin 4) ℝ :=
  homogSymm (R_eff P) (r_eff P) (c_loss P)

theorem R_eff_homog_def (P : WRSMParameters) :
    R_eff_homog P = homogSymm (R_eff P) (r_eff P) (c_loss P) := rfl

theorem R_eff_homog_isSymm (P : WRSMParameters) (hR : P.R.IsSymm) (hG : P.G.IsSymm) :
    (R_eff_homog P).IsSymm :=
  homogSymm_isSymm (R_eff_isSymm P hR hG) (r_eff P) (c_loss P)

/-- Homogenized quadratic torque matrix $\tilde{Q}_\tau \in \mathbb{S}^4$ (Section 3.3). -/
def Q_τ_homog (M : WRSMInductanceModel) : Matrix (Fin 4) (Fin 4) ℝ := homogSymm (Q_τ M) (q_τ M) 0

theorem Q_τ_homog_def (M : WRSMInductanceModel) : Q_τ_homog M = homogSymm (Q_τ M) (q_τ M) 0 := rfl

theorem Q_τ_homog_isSymm (M : WRSMInductanceModel) : (Q_τ_homog M).IsSymm :=
  homogSymm_isSymm (Q_τ_isSymm M) (q_τ M) 0

/-- Homogenized quadratic voltage matrix $\tilde{Q}_v \in \mathbb{S}^4$ (Section 3.3). -/
def Q_v_homog (P : WRSMParameters) : Matrix (Fin 4) (Fin 4) ℝ :=
  homogSymm (Q_v P.toWRSMInductanceModel) (q_v P.toWRSMInductanceModel) (c_v P)

theorem Q_v_homog_def (P : WRSMParameters) :
    Q_v_homog P = homogSymm (Q_v P.toWRSMInductanceModel) (q_v P.toWRSMInductanceModel) (c_v P) :=
  rfl

theorem Q_v_homog_isSymm (P : WRSMParameters) : (Q_v_homog P).IsSymm :=
  homogSymm_isSymm (Q_v_isSymm P.toWRSMInductanceModel) (q_v P.toWRSMInductanceModel) (c_v P)

/-- Basis matrix $E_{3,3} = e_4 e_4^\top$ enforcing the homogenization constraint $X_{3,3} = 1$
(Section 3.3). -/
def homogUnitMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

theorem homogUnitMatrix_def :
    homogUnitMatrix = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] := rfl

@[simp]
theorem homogUnitMatrix_apply (a b : Fin 4) :
    homogUnitMatrix a b =
      (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ) a b := rfl

theorem homogUnitMatrix_isSymm : homogUnitMatrix.IsSymm := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Trace identity $\mathrm{tr}(E_{3,3} X) = X_{3,3}$. -/
@[simp]
theorem trace_homogUnitMatrix_mul (X : Matrix (Fin 4) (Fin 4) ℝ) :
    (homogUnitMatrix * X).trace = X 3 3 := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four]

/-- The $m = 3$ symmetric constraint matrices $(\tilde{Q}_\tau, \tilde{Q}_v, E_{3,3})$ of the
fast-driving SDP relaxation (Eq. (SDR), Section 3.3). -/
def fastConstraintMatrices (P : WRSMParameters) : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![Q_τ_homog P.toWRSMInductanceModel, Q_v_homog P, homogUnitMatrix]

theorem fastConstraintMatrices_def (P : WRSMParameters) :
    fastConstraintMatrices P =
      ![Q_τ_homog P.toWRSMInductanceModel, Q_v_homog P, homogUnitMatrix] := rfl

@[simp]
theorem fastConstraintMatrices_apply (P : WRSMParameters) (k : Fin 3) :
    fastConstraintMatrices P k =
      (![Q_τ_homog P.toWRSMInductanceModel, Q_v_homog P, homogUnitMatrix] :
        Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) k := rfl

theorem fastConstraintMatrices_isSymm (P : WRSMParameters) (k : Fin 3) :
    (fastConstraintMatrices P k).IsSymm := by
  fin_cases k
  · exact Q_τ_homog_isSymm P.toWRSMInductanceModel
  · exact Q_v_homog_isSymm P
  · exact homogUnitMatrix_isSymm

/-- Right-hand-side vector $[T_p, 0, 1]^\top$ of the fast-driving SDP relaxation (Section 3.3). -/
def fastConstraintRhs (P : WRSMParameters) : Fin 3 → ℝ := ![P.T_p, 0, 1]

theorem fastConstraintRhs_def (P : WRSMParameters) : fastConstraintRhs P = ![P.T_p, 0, 1] := rfl

@[simp]
theorem fastConstraintRhs_apply (P : WRSMParameters) (k : Fin 3) :
    fastConstraintRhs P k = (![P.T_p, 0, 1] : Fin 3 → ℝ) k := rfl

/-! ### Primal SDP Lifting, Strict Dual Feasibility, Weak Duality, and Rank Bounds -/

/-- **Primal SDP lifting**: every feasible fast-driving current $i \in \mathbb{R}^3$ lifts via
$X = \tilde{i}\tilde{i}^\top$ to an SDP-feasible matrix in `Optimization.sdpFeasible` with
identical objective value `reducedLoss P i = Optimization.sdpObj (R_eff_homog P) (liftMatrix i)`
(Section 3.3). -/
theorem liftMatrix_mem_sdpFeasible (P : WRSMParameters) {i : Fin 3 → ℝ}
    (hi : IsFastDrivingFeasible P i) :
    liftMatrix i ∈ Optimization.sdpFeasible (fastConstraintMatrices P) (fastConstraintRhs P) ∧
      reducedLoss P i = Optimization.sdpObj (R_eff_homog P) (liftMatrix i) := by
  refine ⟨⟨liftMatrix_posSemidef i, ?_⟩, ?_⟩
  · ext k; fin_cases k
    · change (Q_τ_homog P.toWRSMInductanceModel * liftMatrix i).trace = P.T_p
      rw [Q_τ_homog_def, trace_homogSymm_mul_liftMatrix, add_zero]; exact hi.1
    · change (Q_v_homog P * liftMatrix i).trace = 0
      rw [Q_v_homog_def, trace_homogSymm_mul_liftMatrix]; exact hi.2
    · change (homogUnitMatrix * liftMatrix i).trace = 1
      simp [liftMatrix_apply, homogVec_apply]
  · rw [Optimization.sdpObj_def, R_eff_homog_def, trace_homogSymm_transpose_mul_liftMatrix,
      reducedLoss_def]

/-- Spectral Rayleigh-quotient lower bound for a positive definite $3 \times 3$ real matrix:
$x^\top A x \ge \lambda_{\min}(A) \|x\|_2^2$ with $\lambda_{\min}(A) > 0$. -/
private lemma exists_rayleigh_lower_bound {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) :
    ∃ lam_min : ℝ, 0 < lam_min ∧
      ∀ x : Fin 3 → ℝ, lam_min * dotProduct x x ≤ dotProduct x (A *ᵥ x) := by
  let hH : A.IsHermitian := hA.1
  let ev : Fin 3 → ℝ := hH.eigenvalues
  let lam_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ev
  refine ⟨lam_min, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hA.eigenvalues_pos k, ?_⟩
  let V : Matrix (Fin 3) (Fin 3) ℝ := ↑hH.eigenvectorUnitary
  have hV_VT : V * Vᵀ = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff]; exact hH.eigenvectorUnitary.prop
  have hspec : A = V * diagonal ev * Vᵀ := by
    have h := hH.spectral_theorem
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using h
  have hadj : ∀ (u w : Fin 3 → ℝ), dotProduct u (V *ᵥ w) = dotProduct (Vᵀ *ᵥ u) w := by
    intro u w
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  intro x
  let y : Fin 3 → ℝ := Vᵀ *ᵥ x
  have hquad : dotProduct x (A *ᵥ x) = ∑ k : Fin 3, ev k * (y k) ^ 2 := by
    calc dotProduct x (A *ᵥ x)
        = dotProduct x ((V * (diagonal ev * Vᵀ)) *ᵥ x) := by rw [hspec, Matrix.mul_assoc]
      _ = dotProduct x (V *ᵥ (diagonal ev *ᵥ y)) := by
          simp [y, Matrix.mulVec_mulVec]
      _ = dotProduct y (diagonal ev *ᵥ y) := hadj x (diagonal ev *ᵥ y)
      _ = ∑ k : Fin 3, ev k * (y k) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  have hnorm : dotProduct x x = ∑ k : Fin 3, (y k) ^ 2 := by
    calc dotProduct x x
        = dotProduct x ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by simp
      _ = dotProduct x ((V * Vᵀ) *ᵥ x) := by rw [hV_VT]
      _ = dotProduct x (V *ᵥ y) := by simp [y, Matrix.mulVec_mulVec]
      _ = dotProduct y y := hadj x y
      _ = ∑ k : Fin 3, (y k) ^ 2 := by
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ k)) (sq_nonneg (y k))

/-- **Strict dual feasibility (Slater condition)** for the fast-driving SDP relaxation (Section 3.3,
line 365): whenever $R_{\mathrm{eff}} \succ 0$, there exists a dual multiplier vector
$\mu = [0, 0, c - s]^\top \in \mathbb{R}^3$ such that
$\tilde{R}_{\mathrm{eff}} - \mathcal{A}^*(\mu) \succ 0$ is strictly positive definite. -/
theorem fastSDP_strict_dual_feasible (P : WRSMParameters) (hR : (R_eff P).PosDef) :
    ∃ μ : Fin 3 → ℝ,
      (R_eff_homog P - Optimization.sdpAdjoint (fastConstraintMatrices P) μ).PosDef := by
  obtain ⟨lam_min, hlam_pos, hrayleigh⟩ := exists_rayleigh_lower_bound hR
  let rnrm2 : ℝ := dotProduct (r_eff P) (r_eff P)
  let s : ℝ := 1 + rnrm2 / (2 * lam_min)
  let μ : Fin 3 → ℝ := ![0, 0, c_loss P - s]
  refine ⟨μ, ?_⟩
  let S : Matrix (Fin 4) (Fin 4) ℝ :=
    R_eff_homog P - Optimization.sdpAdjoint (fastConstraintMatrices P) μ
  have hR_symm : (R_eff P).IsSymm := isHermitian_iff_isSymm.mp hR.1
  have hS_symm : S.IsSymm :=
    (homogSymm_isSymm hR_symm (r_eff P) (c_loss P)).sub
      (Optimization.isSymm_sdpAdjoint (fastConstraintMatrices_isSymm P) μ)
  refine ⟨isHermitian_iff_isSymm.mpr hS_symm, fun z hz ↦ ?_⟩
  let zf : Fin 4 → ℝ := fun a ↦ z a
  have hzf_ne : zf ≠ 0 := by
    intro h0
    apply hz
    ext a
    exact congr_fun h0 a
  have hquad_finsupp :
      (z.sum fun a za ↦ z.sum fun b zb ↦ star za * S a b * zb) =
        dotProduct zf (S *ᵥ zf) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [dotProduct, Matrix.mulVec, zf, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  change 0 < z.sum fun a za ↦ z.sum fun b zb ↦ star za * S a b * zb
  rw [hquad_finsupp]
  let x : Fin 3 → ℝ := ![zf 0, zf 1, zf 2]
  let t : ℝ := zf 3
  have hexpand : dotProduct zf (S *ᵥ zf) =
      dotProduct x (R_eff P *ᵥ x) + t * dotProduct (r_eff P) x + s * t ^ 2 := by
    simp only [S, Optimization.sdpAdjoint_def, Fin.sum_univ_three, μ, fastConstraintMatrices_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_smul, zero_add,
      R_eff_homog_def, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec, Fin.sum_univ_four, homogSymm_apply, homogUnitMatrix_apply, x, t,
      Matrix.of_apply, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hhalf_pos : 0 < lam_min / 2 := half_pos hlam_pos
  have hcs_coord : ∀ a : Fin 3,
      -(t * (r_eff P a * x a)) ≤
        (lam_min / 2) * (x a) ^ 2 + ((r_eff P a) ^ 2 / (2 * lam_min)) * t ^ 2 := by
    intro a
    have hsq : 0 ≤ (Real.sqrt (lam_min / 2) * x a +
        t * r_eff P a / (2 * Real.sqrt (lam_min / 2))) ^ 2 := sq_nonneg _
    have hsqrt_sq : Real.sqrt (lam_min / 2) ^ 2 = lam_min / 2 :=
      Real.sq_sqrt hhalf_pos.le
    have hsqrt_ne : Real.sqrt (lam_min / 2) ≠ 0 := (Real.sqrt_pos.mpr hhalf_pos).ne'
    have hid : (Real.sqrt (lam_min / 2) * x a +
          t * r_eff P a / (2 * Real.sqrt (lam_min / 2))) ^ 2 =
        (lam_min / 2) * (x a) ^ 2 + t * (r_eff P a * x a) +
          ((r_eff P a) ^ 2 / (2 * lam_min)) * t ^ 2 := by
      calc (Real.sqrt (lam_min / 2) * x a +
              t * r_eff P a / (2 * Real.sqrt (lam_min / 2))) ^ 2
          = Real.sqrt (lam_min / 2) ^ 2 * (x a) ^ 2 +
              t * (r_eff P a * x a) *
                ((2 * Real.sqrt (lam_min / 2)) / (2 * Real.sqrt (lam_min / 2))) +
              ((r_eff P a) ^ 2 / (4 * Real.sqrt (lam_min / 2) ^ 2)) * t ^ 2 := by ring
        _ = (lam_min / 2) * (x a) ^ 2 + t * (r_eff P a * x a) +
              ((r_eff P a) ^ 2 / (2 * lam_min)) * t ^ 2 := by
            rw [hsqrt_sq, div_self (mul_ne_zero two_ne_zero hsqrt_ne)]
            ring
    linarith
  have hcs : -(t * dotProduct (r_eff P) x) ≤
      (lam_min / 2) * dotProduct x x + (rnrm2 / (2 * lam_min)) * t ^ 2 := by
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hcs_coord a
    simp only [dotProduct, rnrm2, sq, Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div] at hsum ⊢
    linarith
  have hquad_lb : (lam_min / 2) * dotProduct x x + t ^ 2 ≤ dotProduct zf (S *ᵥ zf) := by
    have hray := hrayleigh x
    have hs_eq : s * t ^ 2 = t ^ 2 + (rnrm2 / (2 * lam_min)) * t ^ 2 := by
      dsimp [s]; ring
    linarith
  have hpos_rhs : 0 < (lam_min / 2) * dotProduct x x + t ^ 2 := by
    by_cases ht : t = 0
    · have hx_ne : x ≠ 0 := by
        intro hx0
        apply hzf_ne
        ext a
        fin_cases a
        · exact congr_fun hx0 0
        · exact congr_fun hx0 1
        · exact congr_fun hx0 2
        · exact ht
      have hx_pos : 0 < dotProduct x x := by
        have hsum_pos : 0 < ∑ a : Fin 3, (x a) ^ 2 := by
          refine Finset.sum_pos' (fun a _ ↦ sq_nonneg _) ?_
          obtain ⟨a, ha⟩ := Function.ne_iff.mp hx_ne
          exact ⟨a, Finset.mem_univ a, sq_pos_of_ne_zero ha⟩
        simpa [dotProduct, sq] using hsum_pos
      have h1 : 0 < (lam_min / 2) * dotProduct x x := mul_pos hhalf_pos hx_pos
      have h2 : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    · have h1 : 0 ≤ (lam_min / 2) * dotProduct x x := by
        refine mul_nonneg hhalf_pos.le ?_
        simpa [dotProduct, sq] using Finset.sum_nonneg fun a _ ↦ sq_nonneg (x a)
      have h2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      linarith
  exact lt_of_lt_of_le hpos_rhs hquad_lb

/-- **Primal-dual weak duality** for the fast-driving SDP relaxation (Section 3.3): for symmetric
$R$ and $G$, any primal feasible $X \in \mathrm{sdpFeasible}$ and dual feasible
$\mu \in \mathrm{dualSDPFeasible}$ satisfy
$b \cdot \mu \le \mathrm{sdpObj}\;\tilde{R}_{\mathrm{eff}}\;X$ with exact complementarity gap
$\mathrm{tr}((\tilde{R}_{\mathrm{eff}} - \mathcal{A}^*(\mu)) X)$. -/
theorem fastSDP_weak_duality (P : WRSMParameters) (hR : P.R.IsSymm) (hG : P.G.IsSymm)
    {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X ∈ Optimization.sdpFeasible (fastConstraintMatrices P) (fastConstraintRhs P))
    {μ : Fin 3 → ℝ}
    (hμ : μ ∈ Optimization.dualSDPFeasible (fastConstraintMatrices P) (R_eff_homog P)) :
    dotProduct (fastConstraintRhs P) μ ≤ Optimization.sdpObj (R_eff_homog P) X ∧
      Optimization.sdpObj (R_eff_homog P) X - dotProduct (fastConstraintRhs P) μ =
        ((R_eff_homog P - Optimization.sdpAdjoint (fastConstraintMatrices P) μ) * X).trace :=
  Optimization.dual_le_primal_sdpObj (R_eff_homog_isSymm P hR hG) hX hμ

/-- **Barvinok–Pataki rank bound** for the fast-driving SDP relaxation (Section 3.3, line 368):
because Eq. (SDR) has $m = 3$ linear constraints, every extreme point $X^\star$ of its feasible
set satisfies $\mathrm{rank}(X^\star)(\mathrm{rank}(X^\star) + 1) / 2 \le 3$, and hence
$\mathrm{rank}(X^\star) \le 2$. -/
theorem fastSDP_barvinok_pataki_rank (P : WRSMParameters) {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X ∈ (Optimization.sdpFeasible (fastConstraintMatrices P)
      (fastConstraintRhs P)).extremePoints ℝ) :
    X.rank * (X.rank + 1) / 2 ≤ 3 ∧ X.rank ≤ 2 := by
  have htri : X.rank * (X.rank + 1) / 2 ≤ 3 := by
    simpa only [Fintype.card_fin] using Optimization.extremePoint_rank_triangle_le hX
  refine ⟨htri, ?_⟩
  by_contra hgt
  push Not at hgt
  have hmul : 3 * 4 ≤ X.rank * (X.rank + 1) := Nat.mul_le_mul hgt (by omega)
  omega

/-- Every $4 \times 4$ positive semidefinite matrix $X \succeq 0$ of rank $1$ with $X_{3,3} = 1$
factors uniquely as $X = \tilde{i}\tilde{i}^\top = \mathrm{liftMatrix}\;i$ for some
$i \in \mathbb{R}^3$. -/
private lemma existsUnique_liftMatrix_of_rank_one {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hpsd : X.PosSemidef) (hrank : X.rank = 1) (h33 : X 3 3 = 1) :
    ∃! i : Fin 3 → ℝ, X = liftMatrix i := by
  let hH : X.IsHermitian := hpsd.1
  let V : Matrix (Fin 4) (Fin 4) ℝ := ↑hH.eigenvectorUnitary
  have hV_VT : V * Vᵀ = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff]
    exact hH.eigenvectorUnitary.prop
  let ev : Fin 4 → ℝ := hH.eigenvalues
  have hspec : X = V * diagonal ev * Vᵀ := by
    have h := hH.spectral_theorem
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using h
  have hev_nn : ∀ k : Fin 4, 0 ≤ ev k := fun k ↦ hpsd.eigenvalues_nonneg k
  have hunitV : IsUnit V.det := by
    have hd := congr_arg Matrix.det hV_VT
    rw [det_mul, det_transpose, det_one] at hd
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hd; exact zero_ne_one hd
  have hunitVT : IsUnit Vᵀ.det := by rw [det_transpose]; exact hunitV
  have hrank_diag : (diagonal ev).rank = 1 := by
    rw [← hrank, hspec, rank_mul_eq_left_of_isUnit_det Vᵀ _ hunitVT,
      rank_mul_eq_right_of_isUnit_det V _ hunitV]
  rw [rank_diagonal, Fintype.card_eq_one_iff] at hrank_diag
  obtain ⟨⟨k₀, hk₀_ne⟩, hk₀_uniq⟩ := hrank_diag
  have hev_zero : ∀ k : Fin 4, k ≠ k₀ → ev k = 0 := fun k hk ↦ by
    by_contra hne
    exact hk (Subtype.ext_iff.mp (hk₀_uniq ⟨k, hne⟩))
  let u : Fin 4 → ℝ := fun a ↦ V a k₀ * Real.sqrt (ev k₀)
  have hX_uu : ∀ a b : Fin 4, X a b = u a * u b := fun a b ↦ by
    have hVd : V * diagonal ev = Matrix.of fun i x ↦ V i x * ev x := by ext i x; simp [mul_diagonal]
    rw [hspec, hVd]
    simp only [Matrix.mul_apply, transpose_apply, of_apply]
    rw [Finset.sum_eq_single k₀]
    · dsimp [u]
      have hsq : Real.sqrt (ev k₀) * Real.sqrt (ev k₀) = ev k₀ := Real.mul_self_sqrt (hev_nn k₀)
      calc V a k₀ * ev k₀ * V b k₀
          = V a k₀ * (Real.sqrt (ev k₀) * Real.sqrt (ev k₀)) * V b k₀ := by rw [hsq]
        _ = (V a k₀ * Real.sqrt (ev k₀)) * (V b k₀ * Real.sqrt (ev k₀)) := by ring
    · intro k _ hk; simp [hev_zero k hk]
    · intro habs; exact False.elim (habs (Finset.mem_univ k₀))
  have hu3_sq : u 3 * u 3 = 1 := by rw [← hX_uu 3 3, h33]
  let v : Fin 4 → ℝ := fun a ↦ u 3 * u a
  let istar : Fin 3 → ℝ := ![v 0, v 1, v 2]
  have hv_homog : homogVec istar = v := by
    ext a; fin_cases a <;> simp [istar, v, hu3_sq]
  have hX_eq : X = liftMatrix istar := by
    ext a b; rw [hX_uu a b, liftMatrix_apply, hv_homog]; dsimp [v]
    calc u a * u b = (u 3 * u 3) * (u a * u b) := by rw [hu3_sq, one_mul]
      _ = (u 3 * u a) * (u 3 * u b) := by ring
  exact ⟨istar, hX_eq, fun i' hi' ↦ liftMatrix_injective (hi'.symm.trans hX_eq)⟩

/-- **Rank-1 Exactness Certification Theorem** (Section 3.3, lines 366–368): if an SDP-feasible
matrix $X^\star \in \mathrm{sdpFeasible}$ globally minimizes
$\mathrm{tr}(\tilde{R}_{\mathrm{eff}} X)$ over Eq. (SDR) and satisfies $\mathrm{rank}(X^\star) = 1$,
then there exists a unique current vector $i^\star \in \mathbb{R}^3$ such that
$X^\star = \tilde{i}^\star (\tilde{i}^\star)^\top$ and $i^\star$ is a global minimizer of
`reducedLoss P` over `IsFastDrivingFeasible P`. -/
theorem fastSDP_rankOne_exactness (P : WRSMParameters) {Xstar : Matrix (Fin 4) (Fin 4) ℝ}
    (hXs_feas : Xstar ∈ Optimization.sdpFeasible (fastConstraintMatrices P) (fastConstraintRhs P))
    (hXs_min : IsMinOn (Optimization.sdpObj (R_eff_homog P))
      (Optimization.sdpFeasible (fastConstraintMatrices P) (fastConstraintRhs P)) Xstar)
    (hrank : Xstar.rank = 1) :
    ∃! istar : Fin 3 → ℝ,
      Xstar = liftMatrix istar ∧
      IsFastDrivingFeasible P istar ∧
      ∀ i : Fin 3 → ℝ, IsFastDrivingFeasible P i → reducedLoss P istar ≤ reducedLoss P i := by
  have h33 : Xstar 3 3 = 1 := by
    have h2 := congr_fun hXs_feas.2 2
    simpa [Optimization.sdpLinearMap_apply, fastConstraintMatrices_apply,
      fastConstraintRhs_apply] using h2
  obtain ⟨istar, hXs_eq, histar_uniq⟩ :=
    existsUnique_liftMatrix_of_rank_one hXs_feas.1 hrank h33
  have histar_feas : IsFastDrivingFeasible P istar := by
    refine ⟨?_, ?_⟩
    · have h0 := congr_fun hXs_feas.2 0
      change (Q_τ_homog P.toWRSMInductanceModel * Xstar).trace = P.T_p at h0
      rw [hXs_eq, Q_τ_homog_def, trace_homogSymm_mul_liftMatrix, add_zero, ← torqueQuad_def] at h0
      exact h0
    · have h1 := congr_fun hXs_feas.2 1
      change (Q_v_homog P * Xstar).trace = 0 at h1
      rw [hXs_eq, Q_v_homog_def, trace_homogSymm_mul_liftMatrix, ← voltageQuad_def] at h1
      exact h1
  refine ⟨istar, ⟨hXs_eq, histar_feas, fun i hi ↦ ?_⟩, fun i' hi' ↦ histar_uniq i' hi'.1⟩
  obtain ⟨hi_sdp, hi_obj⟩ := liftMatrix_mem_sdpFeasible P hi
  obtain ⟨_, histar_obj⟩ := liftMatrix_mem_sdpFeasible P histar_feas
  rw [histar_obj, ← hXs_eq, hi_obj]
  exact hXs_min hi_sdp

end Papers.arxiv_2604_17165
