module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Zaupa, Mikael Johansson, "An
   Adaptive Multi-Parameter ADMM Algorithm for Embedded MPC", arXiv:2609.12992 (v1),
   https://arxiv.org/abs/2609.12992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Set.ProjIcc

import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Linear MPC Formulations, Diagonal-Penalty ADMM Splitting, and Condensed/Sparse Equivalence

This module formalizes Section II.A, Section II.B, the sparse-to-condensed ADMM equivalence remark
of Section III.B, and the condensed QP subproblem factorization of Section IV from
`arXiv:2609.12992v1`:

1. **Linear Model Predictive Control (`\label{eq:mpc}`)**: Discrete-time linear state dynamics
   $x_{t+1} = A x_t + B u_t$ via `Dynamics.stateRollout`, quadratic stage and terminal costs, and
   stage-wise state/control box inequality constraints $c_x \le C_x x_t \le d_x$,
   $c_u \le C_u u_t \le d_u$.
2. **Condensed (`\label{eq:dense_qp}`) and Sparse (`\label{eq:sparse_qp}`) QP Formulations**:
   Dense positive-definite quadratic programs and sparse optimal control QPs with affine dynamics
   indicator $\mathcal{I}_{\mathcal{X}}(w)$ via `VariationalAnalysis.charIndicator`.
3. **Multi-Parameter ADMM Splitting (`\label{eq:admm_problem}`–`\label{eq:residuals}`)**:
   Connection to `ADMM.admmLagrangian` and `ADMM.IsAdmmSaddlePoint`, diagonal penalty weighted
   squared norm $\|v\|_\rho^2 = \sum_i \rho_i v_i^2$, coordinatewise box projection $\Pi_{[a,b]}$
   via `Set.projIcc`, variational optimality of the $z$-update, dual ascent update, and primal/dual
   KKT residuals $r_p^{(k)}, r_d^{(k+1)}$.
4. **Condensed QP Closed-Form $w$-Update (Section IV, Eq. `(32)`)**: Positive-definiteness of
   $H + G^\top \rho^{(k)} G$ for $H \succ 0$, $\rho^{(k)} \ge 0$, and exact global optimality of
   $w^{(k+1)} = -(H + G^\top \rho^{(k)} G)^{-1} \xi^{(k)}$ with
   $\xi^{(k)} = g + G^\top (y^{(k)} - \rho^{(k)} z^{(k)})$.
5. **Equivalence of Condensed and Sparse ADMM Iterates (Section III.B Remark)**: Under affine
   state rollout condensation $w_s = F w + e_0$ and compatible initialization
   $z_s^{(0)} = z_d^{(0)} + G_s e_0$, $y_s^{(0)} = y_d^{(0)}$, the dual iterates $y^{(k)}$,
   primal residuals $r_p^{(k)}$, $z$-increments $z^{(k+1)} - z^{(k)}$, and dual residuals
   ($r_{d,d}^{(k+1)} = F^\top r_{d,s}^{(k+1)}$) correspond identically across both formulations.

## Main declarations

- `Papers.«arxiv-2609.12992».mpcLinearStep`, `Papers.«arxiv-2609.12992».mpcStateRollout`,
  `Papers.«arxiv-2609.12992».mpcStageCost`, `Papers.«arxiv-2609.12992».mpcTerminalCost`,
  `Papers.«arxiv-2609.12992».mpcObjective`, `Papers.«arxiv-2609.12992».IsBoxConstraintSatisfied`,
  `Papers.«arxiv-2609.12992».IsMpcFeasible`.
- `Papers.«arxiv-2609.12992».condensedQpObjective`,
  `Papers.«arxiv-2609.12992».IsCondensedQpFeasible`,
  `Papers.«arxiv-2609.12992».sparseQpObjective`,
  `Papers.«arxiv-2609.12992».IsSparseQpFeasible`.
- `Papers.«arxiv-2609.12992».boxAdmmLagrangian`,
  `Papers.«arxiv-2609.12992».diagWeightedNormSq`,
  `Papers.«arxiv-2609.12992».diagSmul`, `Papers.«arxiv-2609.12992».invDiagSmul`,
  `Papers.«arxiv-2609.12992».admmWSubproblemObj`,
  `Papers.«arxiv-2609.12992».IsAdmmWUpdate`, `Papers.«arxiv-2609.12992».boxProj`,
  `Papers.«arxiv-2609.12992».admmZUpdate`, `Papers.«arxiv-2609.12992».admmYUpdate`,
  `Papers.«arxiv-2609.12992».admmPrimalResidual`, `Papers.«arxiv-2609.12992».admmDualResidual`,
  `Papers.«arxiv-2609.12992».IsAdmmTerminated`.
- `Papers.«arxiv-2609.12992».admmZUpdate_mem_box`,
  `Papers.«arxiv-2609.12992».admmZUpdate_variational_ineq`,
  `Papers.«arxiv-2609.12992».admmZUpdate_strong_convexity_le`,
  `Papers.«arxiv-2609.12992».admmZUpdate_eq_iff_isMinOn`.
- `Papers.«arxiv-2609.12992».condensedQpSystemMatrix`,
  `Papers.«arxiv-2609.12992».condensedQpRhsVec`,
  `Papers.«arxiv-2609.12992».condensedQpSystemMatrix_posDef`,
  `Papers.«arxiv-2609.12992».isAdmmWUpdate_condensedQp_iff_mulVec_eq`,
  `Papers.«arxiv-2609.12992».isAdmmWUpdate_condensedQp_iff_eq_neg_inv_mulVec`.
- `Papers.«arxiv-2609.12992».sparse_condensed_admm_step_equiv`,
  `Papers.«arxiv-2609.12992».isAdmmWUpdate_sparse_iff_condensed`,
  `Papers.«arxiv-2609.12992».admmDualResidual_condensed_eq_transpose_sparse`.

## Source correspondence

- `main.tex`, lines 85–121 (`\label{eq:mpc}`,
  `\label{eq:dense_qp}`, `\label{eq:sparse_qp}`): `mpcLinearStep`, `mpcStateRollout`,
  `mpcStageCost`, `mpcTerminalCost`, `mpcObjective`, `IsMpcFeasible`, `condensedQpObjective`,
  `IsCondensedQpFeasible`, `sparseQpObjective`, `IsSparseQpFeasible`.
- `main.tex`, lines 122–160 (`\label{eq:admm_problem}`,
  `\label{eq:admm_mpc}`, `\label{eq:admm_iters}`, `\label{eq:residuals}`): `boxAdmmLagrangian`,
  `diagWeightedNormSq`, `admmWSubproblemObj`, `IsAdmmWUpdate`, `boxProj`, `admmZUpdate`,
  `admmYUpdate`, `admmPrimalResidual`, `admmDualResidual`, `IsAdmmTerminated`.
- `main.tex`, lines 576–582 (Section III.B equivalence remark):
  `sparse_condensed_admm_step_equiv`, `isAdmmWUpdate_sparse_iff_condensed`,
  `admmDualResidual_condensed_eq_transpose_sparse`.
- `main.tex`, lines 603–610 (Section IV, Eq. `(32)`):
  `condensedQpSystemMatrix`, `condensedQpRhsVec`, `condensedQpSystemMatrix_posDef`,
  `isAdmmWUpdate_condensedQp_iff_mulVec_eq`,
  `isAdmmWUpdate_condensedQp_iff_eq_neg_inv_mulVec`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12992

open Matrix PaperLib Set
open scoped InnerProductSpace

/-! ### Section II.A: Linear Model Predictive Control (`\label{eq:mpc}`) -/

section LinearMPC

variable {nx nu mx mu : Type*} [Fintype nx] [Fintype nu]

/-- Discrete-time linear state transition map $(x_t, u_t) \mapsto A x_t + B u_t$ in
`EuclideanSpace ℝ nx` corresponding to the dynamical constraint in Eq. `(1)` (`\label{eq:mpc}`). -/
noncomputable def mpcLinearStep (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (_ : ℕ)
    (x : EuclideanSpace ℝ nx) (u : EuclideanSpace ℝ nu) : EuclideanSpace ℝ nx :=
  WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp)

theorem mpcLinearStep_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ nx) (u : EuclideanSpace ℝ nu) :
    mpcLinearStep A B t x u = WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) :=
  rfl

@[simp, grind =]
theorem mpcLinearStep_apply (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ nx) (u : EuclideanSpace ℝ nu) (i : nx) :
    mpcLinearStep A B t x u i = (A *ᵥ x.ofLp) i + (B *ᵥ u.ofLp) i :=
  rfl

/-- State trajectory $t \mapsto x_t$ rolled out from initial state $x_0$ under controls $\{u_t\}$
and linear dynamics $x_{t+1} = A x_t + B u_t$, defined via `Dynamics.stateRollout`. -/
noncomputable def mpcStateRollout (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x₀ : EuclideanSpace ℝ nx) (u : ℕ → EuclideanSpace ℝ nu) : ℕ → EuclideanSpace ℝ nx :=
  Dynamics.stateRollout (mpcLinearStep A B) x₀ u

theorem mpcStateRollout_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x₀ : EuclideanSpace ℝ nx) (u : ℕ → EuclideanSpace ℝ nu) :
    mpcStateRollout A B x₀ u = Dynamics.stateRollout (mpcLinearStep A B) x₀ u :=
  rfl

@[simp, grind =]
theorem mpcStateRollout_zero (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x₀ : EuclideanSpace ℝ nx) (u : ℕ → EuclideanSpace ℝ nu) :
    mpcStateRollout A B x₀ u 0 = x₀ :=
  rfl

@[simp, grind =]
theorem mpcStateRollout_succ (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x₀ : EuclideanSpace ℝ nx) (u : ℕ → EuclideanSpace ℝ nu) (t : ℕ) :
    mpcStateRollout A B x₀ u (t + 1) =
      WithLp.toLp 2 (A *ᵥ (mpcStateRollout A B x₀ u t).ofLp + B *ᵥ (u t).ofLp) :=
  rfl

/-- Equivalence between the stage-wise dynamical equations $x_0 = \bar{x}_0$ and
$x_{t+1} = A x_t + B u_t$ ($t = 0, \dots, N-1$) in Eq. `(1)` and `mpcStateRollout`. -/
theorem mpcState_eq_rollout_iff (N : ℕ) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x₀ : EuclideanSpace ℝ nx) (x : ℕ → EuclideanSpace ℝ nx) (u : ℕ → EuclideanSpace ℝ nu) :
    (x 0 = x₀ ∧ ∀ t < N, x (t + 1) = mpcLinearStep A B t (x t) (u t)) ↔
      ∀ t ≤ N, x t = mpcStateRollout A B x₀ u t := by
  constructor
  · rintro ⟨h0, hstep⟩ t ht
    induction t with
    | zero => exact h0
    | succ t ih =>
      rw [hstep t (Nat.lt_of_succ_le ht), ih (Nat.le_of_succ_le ht), mpcStateRollout_succ,
        mpcLinearStep_def]
  · intro h
    refine ⟨h 0 (Nat.zero_le N), fun t ht ↦ ?_⟩
    rw [h (t + 1) (Nat.succ_le_of_lt ht), h t (Nat.le_of_lt ht), mpcStateRollout_succ,
      mpcLinearStep_def]

/-- Stage quadratic cost $\frac{1}{2} x_t^\top Q x_t + q_t^\top x_t + \frac{1}{2} u_t^\top R u_t
+ r_t^\top u_t$ at step $t$ of the linear MPC problem Eq. `(1)` (`\label{eq:mpc}`). -/
noncomputable def mpcStageCost (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (qt : EuclideanSpace ℝ nx) (rt : EuclideanSpace ℝ nu)
    (xt : EuclideanSpace ℝ nx) (ut : EuclideanSpace ℝ nu) : ℝ :=
  (1 / 2) * ⟪xt, WithLp.toLp 2 (Q *ᵥ xt.ofLp)⟫_ℝ + ⟪qt, xt⟫_ℝ +
    (1 / 2) * ⟪ut, WithLp.toLp 2 (R *ᵥ ut.ofLp)⟫_ℝ + ⟪rt, ut⟫_ℝ

theorem mpcStageCost_def (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (qt : EuclideanSpace ℝ nx) (rt : EuclideanSpace ℝ nu)
    (xt : EuclideanSpace ℝ nx) (ut : EuclideanSpace ℝ nu) :
    mpcStageCost Q R qt rt xt ut =
      (1 / 2) * ⟪xt, WithLp.toLp 2 (Q *ᵥ xt.ofLp)⟫_ℝ + ⟪qt, xt⟫_ℝ +
        (1 / 2) * ⟪ut, WithLp.toLp 2 (R *ᵥ ut.ofLp)⟫_ℝ + ⟪rt, ut⟫_ℝ :=
  rfl

omit [Fintype nu] in
/-- Terminal quadratic cost $\frac{1}{2} x_N^\top Q_f x_N + q_f^\top x_N$ of Eq. `(1)`
(`\label{eq:mpc}`). -/
noncomputable def mpcTerminalCost (Qf : Matrix nx nx ℝ) (qf : EuclideanSpace ℝ nx)
    (xN : EuclideanSpace ℝ nx) : ℝ :=
  (1 / 2) * ⟪xN, WithLp.toLp 2 (Qf *ᵥ xN.ofLp)⟫_ℝ + ⟪qf, xN⟫_ℝ

omit [Fintype nu] in
theorem mpcTerminalCost_def (Qf : Matrix nx nx ℝ) (qf : EuclideanSpace ℝ nx)
    (xN : EuclideanSpace ℝ nx) :
    mpcTerminalCost Qf qf xN =
      (1 / 2) * ⟪xN, WithLp.toLp 2 (Qf *ᵥ xN.ofLp)⟫_ℝ + ⟪qf, xN⟫_ℝ :=
  rfl

/-- Total horizon-$N$ MPC objective function in Eq. `(1)` (`\label{eq:mpc}`). -/
noncomputable def mpcObjective (N : ℕ) (Q Qf : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (q : ℕ → EuclideanSpace ℝ nx) (r : ℕ → EuclideanSpace ℝ nu) (qf : EuclideanSpace ℝ nx)
    (x : ℕ → EuclideanSpace ℝ nx) (u : ℕ → EuclideanSpace ℝ nu) : ℝ :=
  (∑ t ∈ Finset.range N, mpcStageCost Q R (q t) (r t) (x t) (u t)) +
    mpcTerminalCost Qf qf (x N)

theorem mpcObjective_def (N : ℕ) (Q Qf : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (q : ℕ → EuclideanSpace ℝ nx) (r : ℕ → EuclideanSpace ℝ nu) (qf : EuclideanSpace ℝ nx)
    (x : ℕ → EuclideanSpace ℝ nx) (u : ℕ → EuclideanSpace ℝ nu) :
    mpcObjective N Q Qf R q r qf x u =
      (∑ t ∈ Finset.range N, mpcStageCost Q R (q t) (r t) (x t) (u t)) +
        mpcTerminalCost Qf qf (x N) :=
  rfl

/-- Componentwise box inequality predicate $a \le v \le b$ on `EuclideanSpace ℝ m`. -/
def IsBoxConstraintSatisfied {m : Type*} (a b v : EuclideanSpace ℝ m) : Prop :=
  ∀ i, a i ≤ v i ∧ v i ≤ b i

@[simp, grind =]
theorem isBoxConstraintSatisfied_iff {m : Type*} {a b v : EuclideanSpace ℝ m} :
    IsBoxConstraintSatisfied a b v ↔ ∀ i, a i ≤ v i ∧ v i ≤ b i :=
  Iff.rfl

/-- Full constraint feasibility predicate for the horizon-$N$ linear MPC problem Eq. `(1)`
(`\label{eq:mpc}`): initial condition $x_0$, linear dynamics $x_{t+1} = A x_t + B u_t$ for
$0 \le t < N$, state inequalities $c_x \le C_x x_t \le d_x$ for $1 \le t \le N$, and control
inequalities $c_u \le C_u u_t \le d_u$ for $0 \le t < N$. -/
def IsMpcFeasible (N : ℕ) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Cx : Matrix mx nx ℝ) (Cu : Matrix mu nu ℝ)
    (cx dx : EuclideanSpace ℝ mx) (cu du : EuclideanSpace ℝ mu)
    (x₀ : EuclideanSpace ℝ nx) (x : ℕ → EuclideanSpace ℝ nx)
    (u : ℕ → EuclideanSpace ℝ nu) : Prop :=
  x 0 = x₀ ∧
    (∀ t < N, x (t + 1) = mpcLinearStep A B t (x t) (u t)) ∧
    (∀ t, 1 ≤ t → t ≤ N → IsBoxConstraintSatisfied cx dx (WithLp.toLp 2 (Cx *ᵥ (x t).ofLp))) ∧
    (∀ t < N, IsBoxConstraintSatisfied cu du (WithLp.toLp 2 (Cu *ᵥ (u t).ofLp)))

end LinearMPC

/-! ### Section II.A: Condensed (`\label{eq:dense_qp}`) and Sparse (`\label{eq:sparse_qp}`) QPs -/

section CondensedAndSparseQP

variable {n m : Type*} [Fintype n]

/-- Quadratic objective $\frac{1}{2} w^\top H w + g^\top w$ of the condensed QP Eq. `(2)`
(`\label{eq:dense_qp}`). -/
noncomputable def condensedQpObjective (H : Matrix n n ℝ) (g w : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2) * ⟪w, WithLp.toLp 2 (H *ᵥ w.ofLp)⟫_ℝ + ⟪g, w⟫_ℝ

theorem condensedQpObjective_def (H : Matrix n n ℝ) (g w : EuclideanSpace ℝ n) :
    condensedQpObjective H g w =
      (1 / 2) * ⟪w, WithLp.toLp 2 (H *ᵥ w.ofLp)⟫_ℝ + ⟪g, w⟫_ℝ :=
  rfl

@[simp, grind =]
theorem condensedQpObjective_zero (H : Matrix n n ℝ) (g : EuclideanSpace ℝ n) :
    condensedQpObjective H g 0 = 0 := by
  simp [condensedQpObjective_def]

/-- Feasibility predicate $a \le G w \le b$ for the condensed and sparse QPs Eqs. `(2)`–`(3)`. -/
def IsCondensedQpFeasible (G : Matrix m n ℝ) (a b : EuclideanSpace ℝ m)
    (w : EuclideanSpace ℝ n) : Prop :=
  IsBoxConstraintSatisfied a b (WithLp.toLp 2 (G *ᵥ w.ofLp))

@[simp, grind =]
theorem isCondensedQpFeasible_iff {G : Matrix m n ℝ} {a b : EuclideanSpace ℝ m}
    {w : EuclideanSpace ℝ n} :
    IsCondensedQpFeasible G a b w ↔
      ∀ i, a i ≤ (G *ᵥ w.ofLp) i ∧ (G *ᵥ w.ofLp) i ≤ b i :=
  Iff.rfl

/-- Objective $\frac{1}{2} w^\top H w + g^\top w + \mathcal{I}_{\mathcal{X}}(w)$ of the sparse OCP
QP formulation Eq. `(3)` (`\label{eq:sparse_qp}`), using the canonical
`VariationalAnalysis.charIndicator`. -/
noncomputable def sparseQpObjective (H : Matrix n n ℝ) (g : EuclideanSpace ℝ n)
    (X : Set (EuclideanSpace ℝ n)) (w : EuclideanSpace ℝ n) : EReal :=
  (condensedQpObjective H g w : EReal) + VariationalAnalysis.charIndicator X w

theorem sparseQpObjective_def (H : Matrix n n ℝ) (g : EuclideanSpace ℝ n)
    (X : Set (EuclideanSpace ℝ n)) (w : EuclideanSpace ℝ n) :
    sparseQpObjective H g X w =
      (condensedQpObjective H g w : EReal) + VariationalAnalysis.charIndicator X w :=
  rfl

@[simp, grind =]
theorem sparseQpObjective_of_mem (H : Matrix n n ℝ) (g : EuclideanSpace ℝ n)
    {X : Set (EuclideanSpace ℝ n)} {w : EuclideanSpace ℝ n} (hw : w ∈ X) :
    sparseQpObjective H g X w = (condensedQpObjective H g w : EReal) := by
  simp [sparseQpObjective_def, VariationalAnalysis.charIndicator_of_mem hw]

@[simp, grind =]
theorem sparseQpObjective_of_notMem (H : Matrix n n ℝ) (g : EuclideanSpace ℝ n)
    {X : Set (EuclideanSpace ℝ n)} {w : EuclideanSpace ℝ n} (hw : w ∉ X) :
    sparseQpObjective H g X w = ⊤ := by
  simp [sparseQpObjective_def, VariationalAnalysis.charIndicator_of_notMem hw]

/-- Full feasibility predicate for the sparse QP Eq. `(3)` (`\label{eq:sparse_qp}`): membership in
the dynamical affine space $w \in \mathcal{X}$ together with $a \le G w \le b$. -/
def IsSparseQpFeasible (G : Matrix m n ℝ) (a b : EuclideanSpace ℝ m)
    (X : Set (EuclideanSpace ℝ n)) (w : EuclideanSpace ℝ n) : Prop :=
  w ∈ X ∧ IsCondensedQpFeasible G a b w

@[simp, grind =]
theorem isSparseQpFeasible_iff {G : Matrix m n ℝ} {a b : EuclideanSpace ℝ m}
    {X : Set (EuclideanSpace ℝ n)} {w : EuclideanSpace ℝ n} :
    IsSparseQpFeasible G a b X w ↔ w ∈ X ∧ IsCondensedQpFeasible G a b w :=
  Iff.rfl

end CondensedAndSparseQP

/-! ### Section II.B: Multi-Parameter ADMM Splitting and Iterates -/

section MultiparameterADMM

variable {n m : Type*}

/-- Coordinatewise diagonal multiplication $(\rho v)_i = \rho_i v_i$ on `EuclideanSpace ℝ m`. -/
noncomputable def diagSmul (ρ : m → ℝ) (v : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ ρ i * v i)

theorem diagSmul_def (ρ : m → ℝ) (v : EuclideanSpace ℝ m) :
    diagSmul ρ v = WithLp.toLp 2 (fun i ↦ ρ i * v i) :=
  rfl

@[simp, grind =]
theorem diagSmul_apply (ρ : m → ℝ) (v : EuclideanSpace ℝ m) (i : m) :
    diagSmul ρ v i = ρ i * v i :=
  rfl

@[simp, grind =]
theorem diagSmul_zero (ρ : m → ℝ) :
    diagSmul ρ (0 : EuclideanSpace ℝ m) = 0 := by
  ext i; simp

theorem diagSmul_sub (ρ : m → ℝ) (u v : EuclideanSpace ℝ m) :
    diagSmul ρ (u - v) = diagSmul ρ u - diagSmul ρ v := by
  ext i; simp [mul_sub]

/-- Coordinatewise inverse-diagonal multiplication $(\rho^{-1} y)_i = \rho_i⁻¹ y_i$ on
`EuclideanSpace ℝ m`. -/
noncomputable def invDiagSmul (ρ : m → ℝ) (y : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ (ρ i)⁻¹ * y i)

theorem invDiagSmul_def (ρ : m → ℝ) (y : EuclideanSpace ℝ m) :
    invDiagSmul ρ y = WithLp.toLp 2 (fun i ↦ (ρ i)⁻¹ * y i) :=
  rfl

@[simp, grind =]
theorem invDiagSmul_apply (ρ : m → ℝ) (y : EuclideanSpace ℝ m) (i : m) :
    invDiagSmul ρ y i = (ρ i)⁻¹ * y i :=
  rfl

/-- Coordinatewise Euclidean box projection $\Pi_{[a, b]}(u)$ onto $[a, b] \subseteq \mathbb{R}^m$,
defined using `Set.projIcc`. -/
noncomputable def boxProj (a b : EuclideanSpace ℝ m) (hab : ∀ i, a i ≤ b i)
    (u : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ (Set.projIcc (a i) (b i) (hab i) (u i) : ℝ))

theorem boxProj_def (a b : EuclideanSpace ℝ m) (hab : ∀ i, a i ≤ b i)
    (u : EuclideanSpace ℝ m) :
    boxProj a b hab u =
      WithLp.toLp 2 (fun i ↦ (Set.projIcc (a i) (b i) (hab i) (u i) : ℝ)) :=
  rfl

@[simp, grind =]
theorem boxProj_apply (a b : EuclideanSpace ℝ m) (hab : ∀ i, a i ≤ b i)
    (u : EuclideanSpace ℝ m) (i : m) :
    boxProj a b hab u i = (Set.projIcc (a i) (b i) (hab i) (u i) : ℝ) :=
  rfl

theorem boxProj_apply_eq_max_min (a b : EuclideanSpace ℝ m) (hab : ∀ i, a i ≤ b i)
    (u : EuclideanSpace ℝ m) (i : m) :
    boxProj a b hab u i = max (a i) (min (b i) (u i)) := by
  rw [boxProj_apply, Set.coe_projIcc]

/-- The projection $\Pi_{[a, b]}(u)$ always satisfies the box constraints
$a \le \Pi_{[a, b]}(u) \le b$. -/
theorem isBoxConstraintSatisfied_boxProj (a b : EuclideanSpace ℝ m) (hab : ∀ i, a i ≤ b i)
    (u : EuclideanSpace ℝ m) :
    IsBoxConstraintSatisfied a b (boxProj a b hab u) :=
  fun i ↦ (Set.projIcc (a i) (b i) (hab i) (u i)).2

/-- Any feasible point $z \in [a, b]$ is a fixed point of $\Pi_{[a, b]}$. -/
theorem boxProj_eq_self_of_mem (a b : EuclideanSpace ℝ m) (hab : ∀ i, a i ≤ b i)
    {z : EuclideanSpace ℝ m} (hz : IsBoxConstraintSatisfied a b z) :
    boxProj a b hab z = z := by
  ext i
  rw [boxProj_apply, Set.projIcc_of_mem (hab i) (hz i)]

/-- Coordinatewise variational inequality for 1D interval projection `Set.projIcc`: for any
$z_i \in [a_i, b_i]$, $(u_i - \Pi_{[a_i, b_i]}(u_i)) (z_i - \Pi_{[a_i, b_i]}(u_i)) \le 0$. -/
theorem projIcc_variational_le {ai bi ui zi : ℝ} (hab : ai ≤ bi) (hzi : zi ∈ Icc ai bi) :
    (ui - (Set.projIcc ai bi hab ui : ℝ)) * (zi - (Set.projIcc ai bi hab ui : ℝ)) ≤ 0 := by
  rw [Set.coe_projIcc]
  rcases le_total bi ui with hbu | hub
  · rw [min_eq_left hbu, max_eq_right hab]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbu) (sub_nonpos.mpr hzi.2)
  · rw [min_eq_right hub]
    rcases le_total ai ui with hau | hua
    · rw [max_eq_right hau]; ring_nf; exact le_rfl
    · rw [max_eq_left hua]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hua) (sub_nonneg.mpr hzi.1)

/-- ADMM $z$-update $z^{(k+1)} = \Pi_{[a, b]}(G w^{(k+1)} + \rho^{-1} y^{(k)})$ in Eq. `(6)`
(`\label{eq:admm_iters}`). -/
noncomputable def admmZUpdate [Fintype n] (G : Matrix m n ℝ) (a b : EuclideanSpace ℝ m)
    (hab : ∀ i, a i ≤ b i) (ρ : m → ℝ) (wNext : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  boxProj a b hab (WithLp.toLp 2 (G *ᵥ wNext.ofLp) + invDiagSmul ρ y)

theorem admmZUpdate_def [Fintype n] (G : Matrix m n ℝ) (a b : EuclideanSpace ℝ m)
    (hab : ∀ i, a i ≤ b i) (ρ : m → ℝ) (wNext : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) :
    admmZUpdate G a b hab ρ wNext y =
      boxProj a b hab (WithLp.toLp 2 (G *ᵥ wNext.ofLp) + invDiagSmul ρ y) :=
  rfl

@[simp, grind =]
theorem admmZUpdate_apply [Fintype n] (G : Matrix m n ℝ) (a b : EuclideanSpace ℝ m)
    (hab : ∀ i, a i ≤ b i) (ρ : m → ℝ) (wNext : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) (i : m) :
    admmZUpdate G a b hab ρ wNext y i =
      (Set.projIcc (a i) (b i) (hab i) ((G *ᵥ wNext.ofLp) i + (ρ i)⁻¹ * y i) : ℝ) :=
  rfl

/-- Feasibility of the ADMM $z$-update: $a \le z^{(k+1)} \le b$. -/
theorem admmZUpdate_mem_box [Fintype n] (G : Matrix m n ℝ) (a b : EuclideanSpace ℝ m)
    (hab : ∀ i, a i ≤ b i) (ρ : m → ℝ) (wNext : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) :
    IsBoxConstraintSatisfied a b (admmZUpdate G a b hab ρ wNext y) :=
  isBoxConstraintSatisfied_boxProj a b hab _

/-- ADMM dual multiplier update $y^{(k+1)} = y^{(k)} + \rho (G w^{(k+1)} - z^{(k+1)})$ in Eq. `(6)`
(`\label{eq:admm_iters}`). -/
noncomputable def admmYUpdate [Fintype n] (G : Matrix m n ℝ) (ρ : m → ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext y : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  y + diagSmul ρ (WithLp.toLp 2 (G *ᵥ wNext.ofLp) - zNext)

theorem admmYUpdate_def [Fintype n] (G : Matrix m n ℝ) (ρ : m → ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext y : EuclideanSpace ℝ m) :
    admmYUpdate G ρ wNext zNext y =
      y + diagSmul ρ (WithLp.toLp 2 (G *ᵥ wNext.ofLp) - zNext) :=
  rfl

@[simp, grind =]
theorem admmYUpdate_apply [Fintype n] (G : Matrix m n ℝ) (ρ : m → ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext y : EuclideanSpace ℝ m) (i : m) :
    admmYUpdate G ρ wNext zNext y i =
      y i + ρ i * ((G *ᵥ wNext.ofLp) i - zNext i) :=
  rfl

/-- Primal KKT residual $r_p^{(k)} = G w^{(k)} - z^{(k)}$ in Eq. `(7)` (`\label{eq:residuals}`). -/
noncomputable def admmPrimalResidual [Fintype n] (G : Matrix m n ℝ)
    (w : EuclideanSpace ℝ n) (z : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (G *ᵥ w.ofLp) - z

theorem admmPrimalResidual_def [Fintype n] (G : Matrix m n ℝ)
    (w : EuclideanSpace ℝ n) (z : EuclideanSpace ℝ m) :
    admmPrimalResidual G w z = WithLp.toLp 2 (G *ᵥ w.ofLp) - z :=
  rfl

@[simp, grind =]
theorem admmPrimalResidual_apply [Fintype n] (G : Matrix m n ℝ)
    (w : EuclideanSpace ℝ n) (z : EuclideanSpace ℝ m) (i : m) :
    admmPrimalResidual G w z i = (G *ᵥ w.ofLp) i - z i :=
  rfl

/-- Dual update increment equals $\rho^{(k)} r_p^{(k+1)}$:
$y^{(k+1)} - y^{(k)} = \rho^{(k)} (G w^{(k+1)} - z^{(k+1)})$. -/
theorem admmYUpdate_sub_self [Fintype n] (G : Matrix m n ℝ) (ρ : m → ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext y : EuclideanSpace ℝ m) :
    admmYUpdate G ρ wNext zNext y - y =
      diagSmul ρ (admmPrimalResidual G wNext zNext) :=
  add_sub_cancel_left y _

/-- Dual KKT residual $r_d^{(k+1)} = G^\top \rho^{(k)} (z^{(k+1)} - z^{(k)})$ in Eq. `(7)`
(`\label{eq:residuals}`) and Section II.C (line 179). -/
noncomputable def admmDualResidual [Fintype m] (G : Matrix m n ℝ) (ρ : m → ℝ)
    (zNext z : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (Gᵀ *ᵥ (diagSmul ρ (zNext - z)).ofLp)

theorem admmDualResidual_def [Fintype m] (G : Matrix m n ℝ) (ρ : m → ℝ)
    (zNext z : EuclideanSpace ℝ m) :
    admmDualResidual G ρ zNext z =
      WithLp.toLp 2 (Gᵀ *ᵥ (diagSmul ρ (zNext - z)).ofLp) :=
  rfl

@[simp, grind =]
theorem admmDualResidual_id [Fintype m] [DecidableEq m] (ρ : m → ℝ)
    (zNext z : EuclideanSpace ℝ m) :
    admmDualResidual (1 : Matrix m m ℝ) ρ zNext z = diagSmul ρ (zNext - z) := by
  ext i
  simp [admmDualResidual_def]

/-- ADMM $\ell_\infty$ termination criterion $\|r_p\|_\infty < \varepsilon$ and
$\|r_d\|_\infty < \varepsilon$ (Section II.B, line 157), using the canonical `Pi` sup-norm on
`.ofLp`. -/
def IsAdmmTerminated [Fintype n] [Fintype m] (ε : ℝ)
    (rp : EuclideanSpace ℝ m) (rd : EuclideanSpace ℝ n) : Prop :=
  ‖rp.ofLp‖ < ε ∧ ‖rd.ofLp‖ < ε

@[simp, grind =]
theorem isAdmmTerminated_iff [Fintype n] [Fintype m] {ε : ℝ}
    {rp : EuclideanSpace ℝ m} {rd : EuclideanSpace ℝ n} :
    IsAdmmTerminated ε rp rd ↔ ‖rp.ofLp‖ < ε ∧ ‖rd.ofLp‖ < ε :=
  Iff.rfl

end MultiparameterADMM

section MultiparameterADMMFintype

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The ADMM Lagrangian for Problem `(5)` (`\label{eq:admm_mpc}`),
$\min_{w, z} f(w) + \mathcal{I}_{[a, b]}(z)$ subject to $G w - z = 0$, expressed directly via the
canonical `ADMM.admmLagrangian` and `VariationalAnalysis.charIndicator` carriers. -/
noncomputable def boxAdmmLagrangian (f : EuclideanSpace ℝ n → EReal)
    (G : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) (a b : EuclideanSpace ℝ m)
    (w : EuclideanSpace ℝ n) (z y : EuclideanSpace ℝ m) : EReal :=
  ADMM.admmLagrangian f (VariationalAnalysis.charIndicator {z | IsBoxConstraintSatisfied a b z})
    G (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m)) 0 w z y

theorem boxAdmmLagrangian_def (f : EuclideanSpace ℝ n → EReal)
    (G : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) (a b : EuclideanSpace ℝ m)
    (w : EuclideanSpace ℝ n) (z y : EuclideanSpace ℝ m) :
    boxAdmmLagrangian f G a b w z y =
      ADMM.admmLagrangian f
        (VariationalAnalysis.charIndicator {z | IsBoxConstraintSatisfied a b z})
        G (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m)) 0 w z y :=
  rfl

/-- For $z \in [a, b]$, `boxAdmmLagrangian` evaluates to $f(w) + \langle y, G w - z \rangle$. -/
theorem boxAdmmLagrangian_of_mem_box (f : EuclideanSpace ℝ n → EReal)
    (G : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) {a b : EuclideanSpace ℝ m}
    (w : EuclideanSpace ℝ n) {z : EuclideanSpace ℝ m} (hz : IsBoxConstraintSatisfied a b z)
    (y : EuclideanSpace ℝ m) :
    boxAdmmLagrangian f G a b w z y = f w + (⟪y, G w - z⟫_ℝ : EReal) := by
  rw [boxAdmmLagrangian_def, ADMM.admmLagrangian_def]
  have hchar : VariationalAnalysis.charIndicator {z | IsBoxConstraintSatisfied a b z} z = 0 :=
    VariationalAnalysis.charIndicator_of_mem hz
  rw [hchar, add_zero]
  congr 2
  simp [sub_eq_add_neg]

omit [Fintype n] in
/-- Diagonal-penalty weighted squared norm $\|v\|_\rho^2 = \sum_{i} \rho_i v_i^2$ used in the
multi-parameter ADMM $w$-update Eq. `(6)` (`\label{eq:admm_iters}`). -/
noncomputable def diagWeightedNormSq (ρ : m → ℝ) (v : EuclideanSpace ℝ m) : ℝ :=
  ∑ i, ρ i * (v i) ^ 2

omit [Fintype n] in
theorem diagWeightedNormSq_def (ρ : m → ℝ) (v : EuclideanSpace ℝ m) :
    diagWeightedNormSq ρ v = ∑ i, ρ i * (v i) ^ 2 :=
  rfl

omit [Fintype n] in
@[simp, grind =]
theorem diagWeightedNormSq_zero (ρ : m → ℝ) :
    diagWeightedNormSq ρ (0 : EuclideanSpace ℝ m) = 0 := by
  simp [diagWeightedNormSq_def]

omit [Fintype n] in
@[simp, grind =]
theorem diagWeightedNormSq_neg (ρ : m → ℝ) (v : EuclideanSpace ℝ m) :
    diagWeightedNormSq ρ (-v) = diagWeightedNormSq ρ v := by
  simp [diagWeightedNormSq_def]

omit [Fintype n] in
theorem diagWeightedNormSq_nonneg {ρ : m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (v : EuclideanSpace ℝ m) :
    0 ≤ diagWeightedNormSq ρ v :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hρ i) (sq_nonneg (v i))

omit [Fintype n] in
/-- Representation of `diagWeightedNormSq ρ v` as the Euclidean inner product
$\langle v, \rho v \rangle$. -/
theorem diagWeightedNormSq_eq_inner (ρ : m → ℝ) (v : EuclideanSpace ℝ m) :
    diagWeightedNormSq ρ v = ⟪v, diagSmul ρ v⟫_ℝ := by
  rw [diagWeightedNormSq_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq, mul_comm, mul_left_comm]

/-- Objective function $f(w) + \frac{1}{2} \| G w - z^{(k)} + \rho^{-1} y^{(k)} \|_\rho^2$ of the
multi-parameter ADMM $w$-update in Eq. `(6)` (`\label{eq:admm_iters}`). -/
noncomputable def admmWSubproblemObj (f : EuclideanSpace ℝ n → ℝ) (G : Matrix m n ℝ)
    (ρ : m → ℝ) (z y : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) : ℝ :=
  f w + (1 / 2) * diagWeightedNormSq ρ (WithLp.toLp 2 (G *ᵥ w.ofLp) - z + invDiagSmul ρ y)

theorem admmWSubproblemObj_def (f : EuclideanSpace ℝ n → ℝ) (G : Matrix m n ℝ)
    (ρ : m → ℝ) (z y : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    admmWSubproblemObj f G ρ z y w =
      f w + (1 / 2) * diagWeightedNormSq ρ (WithLp.toLp 2 (G *ᵥ w.ofLp) - z + invDiagSmul ρ y) :=
  rfl

/-- Completing the square equates `admmWSubproblemObj` to the multi-parameter augmented Lagrangian
$f(w) + \langle y, G w - z \rangle + \frac{1}{2} \|G w - z\|_\rho^2$ plus the $w$-independent
constant $\frac{1}{2} \|\rho^{-1} y\|_\rho^2$. -/
theorem admmWSubproblemObj_eq_augLagrangian_add (f : EuclideanSpace ℝ n → ℝ) (G : Matrix m n ℝ)
    {ρ : m → ℝ} (hρ : ∀ i, ρ i ≠ 0) (z y : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    admmWSubproblemObj f G ρ z y w =
      f w + ⟪y, WithLp.toLp 2 (G *ᵥ w.ofLp) - z⟫_ℝ +
        (1 / 2) * diagWeightedNormSq ρ (WithLp.toLp 2 (G *ᵥ w.ofLp) - z) +
        (1 / 2) * diagWeightedNormSq ρ (invDiagSmul ρ y) := by
  rw [admmWSubproblemObj_def, diagWeightedNormSq_def, diagWeightedNormSq_def,
    diagWeightedNormSq_def, PiLp.inner_apply]
  have hsum :
      (1 / 2) * ∑ i, ρ i * ((G *ᵥ w.ofLp) i - z i + (ρ i)⁻¹ * y i) ^ 2 =
        (∑ i, ((G *ᵥ w.ofLp) i - z i) * y i) +
          (1 / 2) * (∑ i, ρ i * ((G *ᵥ w.ofLp) i - z i) ^ 2) +
          (1 / 2) * ∑ i, ρ i * ((ρ i)⁻¹ * y i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hρ i
    field_simp [hi]
    ring
  change f w + (1 / 2) * ∑ i, ρ i * ((G *ᵥ w.ofLp) i - z i + (ρ i)⁻¹ * y i) ^ 2 =
    f w + (∑ i, ((G *ᵥ w.ofLp) i - z i) * y i) +
      (1 / 2) * (∑ i, ρ i * ((G *ᵥ w.ofLp) i - z i) ^ 2) +
      (1 / 2) * ∑ i, ρ i * ((ρ i)⁻¹ * y i) ^ 2
  linarith

/-- Global optimality predicate for the ADMM $w$-update in Eq. `(6)` (`\label{eq:admm_iters}`):
$w^{(k+1)}$ minimizes $f(w) + \frac{1}{2} \|G w - z^{(k)} + \rho^{-1} y^{(k)}\|_\rho^2$. -/
def IsAdmmWUpdate (f : EuclideanSpace ℝ n → ℝ) (G : Matrix m n ℝ) (ρ : m → ℝ)
    (z y : EuclideanSpace ℝ m) (wNext : EuclideanSpace ℝ n) : Prop :=
  ∀ w, admmWSubproblemObj f G ρ z y wNext ≤ admmWSubproblemObj f G ρ z y w

@[simp, grind =]
theorem isAdmmWUpdate_iff {f : EuclideanSpace ℝ n → ℝ} {G : Matrix m n ℝ} {ρ : m → ℝ}
    {z y : EuclideanSpace ℝ m} {wNext : EuclideanSpace ℝ n} :
    IsAdmmWUpdate f G ρ z y wNext ↔
      ∀ w, admmWSubproblemObj f G ρ z y wNext ≤ admmWSubproblemObj f G ρ z y w :=
  Iff.rfl

/-- Variational inequality for the $\rho$-weighted ADMM $z$-update: for every $z \in [a, b]$ and
$\rho \ge 0$, $\sum_i \rho_i (u_i - z_i^{(k+1)}) (z_i - z_i^{(k+1)}) \le 0$ where
$u = G w^{(k+1)} + \rho^{-1} y^{(k)}$. -/
theorem admmZUpdate_variational_ineq (G : Matrix m n ℝ) (a b : EuclideanSpace ℝ m)
    (hab : ∀ i, a i ≤ b i) {ρ : m → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (wNext : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m)
    {z : EuclideanSpace ℝ m} (hz : IsBoxConstraintSatisfied a b z) :
    ∑ i, ρ i * (((G *ᵥ wNext.ofLp) i + (ρ i)⁻¹ * y i) - admmZUpdate G a b hab ρ wNext y i) *
      (z i - admmZUpdate G a b hab ρ wNext y i) ≤ 0 := by
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (hρ i) (projIcc_variational_le (hab i) (hz i))

/-- Strong-convexity quadratic gap for the ADMM $z$-update: `admmZUpdate` minimizes
$\|G w^{(k+1)} - z + \rho^{-1} y^{(k)}\|_\rho^2$ over all $z \in [a, b]$. -/
theorem admmZUpdate_strong_convexity_le (G : Matrix m n ℝ) (a b : EuclideanSpace ℝ m)
    (hab : ∀ i, a i ≤ b i) {ρ : m → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (wNext : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m)
    {z : EuclideanSpace ℝ m} (hz : IsBoxConstraintSatisfied a b z) :
    diagWeightedNormSq ρ
        (WithLp.toLp 2 (G *ᵥ wNext.ofLp) - admmZUpdate G a b hab ρ wNext y + invDiagSmul ρ y) +
      diagWeightedNormSq ρ (admmZUpdate G a b hab ρ wNext y - z) ≤
      diagWeightedNormSq ρ (WithLp.toLp 2 (G *ᵥ wNext.ofLp) - z + invDiagSmul ρ y) := by
  set zNext : EuclideanSpace ℝ m := admmZUpdate G a b hab ρ wNext y
  have hvar := admmZUpdate_variational_ineq G a b hab hρ wNext y hz
  change (∑ i, ρ i * ((G *ᵥ wNext.ofLp) i - zNext i + (ρ i)⁻¹ * y i) ^ 2) +
      (∑ i, ρ i * (zNext i - z i) ^ 2) ≤
      ∑ i, ρ i * ((G *ᵥ wNext.ofLp) i - z i + (ρ i)⁻¹ * y i) ^ 2
  have hident :
      (∑ i, ρ i * ((G *ᵥ wNext.ofLp) i - zNext i + (ρ i)⁻¹ * y i) ^ 2) +
        (∑ i, ρ i * (zNext i - z i) ^ 2) -
        ∑ i, ρ i * ((G *ᵥ wNext.ofLp) i - z i + (ρ i)⁻¹ * y i) ^ 2 =
        2 * ∑ i, ρ i * (((G *ᵥ wNext.ofLp) i + (ρ i)⁻¹ * y i) - zNext i) * (z i - zNext i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- For $\rho_i > 0$, $z^{(k+1)} = \Pi_{[a, b]}(G w^{(k+1)} + \rho^{-1} y^{(k)})$ is the unique
minimizer of the ADMM $z$-subproblem over $[a, b]$. -/
theorem admmZUpdate_eq_iff_isMinOn (G : Matrix m n ℝ) (a b : EuclideanSpace ℝ m)
    (hab : ∀ i, a i ≤ b i) {ρ : m → ℝ} (hρ : ∀ i, 0 < ρ i)
    (wNext : EuclideanSpace ℝ n) (y zStar : EuclideanSpace ℝ m) :
    (IsBoxConstraintSatisfied a b zStar ∧
      ∀ z, IsBoxConstraintSatisfied a b z →
        diagWeightedNormSq ρ (WithLp.toLp 2 (G *ᵥ wNext.ofLp) - zStar + invDiagSmul ρ y) ≤
          diagWeightedNormSq ρ (WithLp.toLp 2 (G *ᵥ wNext.ofLp) - z + invDiagSmul ρ y)) ↔
      zStar = admmZUpdate G a b hab ρ wNext y := by
  have hρ_nn : ∀ i, 0 ≤ ρ i := fun i ↦ (hρ i).le
  constructor
  · rintro ⟨hzStar, hmin⟩
    have h1 := hmin (admmZUpdate G a b hab ρ wNext y) (admmZUpdate_mem_box G a b hab ρ wNext y)
    have h2 := admmZUpdate_strong_convexity_le G a b hab hρ_nn wNext y hzStar
    have h3 : diagWeightedNormSq ρ (admmZUpdate G a b hab ρ wNext y - zStar) ≤ 0 := by linarith
    have h4 : diagWeightedNormSq ρ (admmZUpdate G a b hab ρ wNext y - zStar) = 0 :=
      le_antisymm h3 (diagWeightedNormSq_nonneg hρ_nn _)
    rw [diagWeightedNormSq_def] at h4
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hρ_nn i) (sq_nonneg _)).mp h4
    ext i
    have hi := hall i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hρ0 | hsq0
    · exact absurd hρ0 (hρ i).ne'
    · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm
  · rintro rfl
    refine ⟨admmZUpdate_mem_box G a b hab ρ wNext y, fun z hz ↦ ?_⟩
    have hgap := admmZUpdate_strong_convexity_le G a b hab hρ_nn wNext y hz
    have hnn := diagWeightedNormSq_nonneg hρ_nn (admmZUpdate G a b hab ρ wNext y - z)
    linarith

end MultiparameterADMMFintype

/-! ### Section IV: Closed-Form Condensed QP $w$-Update (Eq. `(32)`) -/

section CondensedQpWUpdate

variable {n m : Type*} [Fintype m]

/-- The system matrix $H + G^\top \rho^{(k)} G$ for the condensed QP $w$-update in Section IV,
Eq. `(32)` (lines 606–610). -/
noncomputable def condensedQpSystemMatrix [DecidableEq m] (H : Matrix n n ℝ) (G : Matrix m n ℝ)
    (ρ : m → ℝ) : Matrix n n ℝ :=
  H + Gᵀ * Matrix.diagonal ρ * G

theorem condensedQpSystemMatrix_def [DecidableEq m] (H : Matrix n n ℝ) (G : Matrix m n ℝ)
    (ρ : m → ℝ) :
    condensedQpSystemMatrix H G ρ = H + Gᵀ * Matrix.diagonal ρ * G :=
  rfl

/-- Right-hand side vector $\xi^{(k)} = g + G^\top (y^{(k)} - \rho^{(k)} z^{(k)})$ in Section IV,
Eq. `(32)` (line 607). -/
noncomputable def condensedQpRhsVec (G : Matrix m n ℝ) (g : EuclideanSpace ℝ n)
    (ρ : m → ℝ) (z y : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  g + WithLp.toLp 2 (Gᵀ *ᵥ (y - diagSmul ρ z).ofLp)

theorem condensedQpRhsVec_def (G : Matrix m n ℝ) (g : EuclideanSpace ℝ n)
    (ρ : m → ℝ) (z y : EuclideanSpace ℝ m) :
    condensedQpRhsVec G g ρ z y =
      g + WithLp.toLp 2 (Gᵀ *ᵥ (y - diagSmul ρ z).ofLp) :=
  rfl

/-- Symmetry of $G^\top \mathrm{diag}(\rho) G$. -/
theorem isSymm_transpose_mul_diagonal_mul [DecidableEq m] (G : Matrix m n ℝ) (ρ : m → ℝ) :
    (Gᵀ * Matrix.diagonal ρ * G).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Quadratic form identity $v^\top (G^\top \mathrm{diag}(\rho) G) v = \|G v\|_\rho^2$. -/
theorem dotProduct_transpose_mul_diagonal_mul_mulVec [Fintype n] [DecidableEq m]
    (G : Matrix m n ℝ) (ρ : m → ℝ) (v : n → ℝ) :
    dotProduct v ((Gᵀ * Matrix.diagonal ρ * G) *ᵥ v) =
      diagWeightedNormSq ρ (WithLp.toLp 2 (G *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec,
    diagWeightedNormSq_def]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For $H \succ 0$ and $\rho_i \ge 0$, the condensed QP system matrix
$H + G^\top \mathrm{diag}(\rho) G$ is symmetric positive definite (`Matrix.PosDef`). -/
theorem condensedQpSystemMatrix_posDef [Finite n] [DecidableEq m] {H : Matrix n n ℝ}
    (hH : H.PosDef) (G : Matrix m n ℝ) {ρ : m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    (condensedQpSystemMatrix H G ρ).PosDef := by
  cases nonempty_fintype n
  rw [condensedQpSystemMatrix_def, Matrix.posDef_iff_dotProduct_mulVec]
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hH
  refine ⟨hH.1.add (isSymm_transpose_mul_diagonal_mul G ρ), fun x hx ↦ ?_⟩
  rw [add_mulVec, dotProduct_add]
  have h1 : 0 < star x ⬝ᵥ (H *ᵥ x) := hH.2 hx
  have h2 : 0 ≤ star x ⬝ᵥ ((Gᵀ * Matrix.diagonal ρ * G) *ᵥ x) := by
    change 0 ≤ dotProduct x ((Gᵀ * Matrix.diagonal ρ * G) *ᵥ x)
    rw [dotProduct_transpose_mul_diagonal_mul_mulVec]
    exact diagWeightedNormSq_nonneg hρ _
  linarith

/-- Second-order Taylor expansion of the condensed QP ADMM $w$-subproblem objective around any
point $w^\star$ solving $(H + G^\top \mathrm{diag}(\rho) G) w^\star = -\xi^{(k)}$. -/
theorem admmWSubproblemObj_condensedQp_sub_eq [Fintype n] [DecidableEq m]
    {H : Matrix n n ℝ} (hH : H.IsSymm)
    (G : Matrix m n ℝ) {ρ : m → ℝ} (hρ : ∀ i, ρ i ≠ 0)
    (g : EuclideanSpace ℝ n) (z y : EuclideanSpace ℝ m)
    {wNext : EuclideanSpace ℝ n}
    (hsol : WithLp.toLp 2 (condensedQpSystemMatrix H G ρ *ᵥ wNext.ofLp) =
      -condensedQpRhsVec G g ρ z y)
    (w : EuclideanSpace ℝ n) :
    admmWSubproblemObj (condensedQpObjective H g) G ρ z y w -
      admmWSubproblemObj (condensedQpObjective H g) G ρ z y wNext =
      (1 / 2) * dotProduct (w - wNext).ofLp
        (condensedQpSystemMatrix H G ρ *ᵥ (w - wNext).ofLp) := by
  set M := condensedQpSystemMatrix H G ρ
  set ξ := condensedQpRhsVec G g ρ z y
  have hM_symm : M.IsSymm := hH.add (isSymm_transpose_mul_diagonal_mul G ρ)
  have hsymm_dot : ∀ u v : n → ℝ, dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := fun u v ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM_symm.eq, dotProduct_comm]
  have hquad : ∀ v : EuclideanSpace ℝ n,
      admmWSubproblemObj (condensedQpObjective H g) G ρ z y v =
        (1 / 2) * dotProduct v.ofLp (M *ᵥ v.ofLp) + dotProduct ξ.ofLp v.ofLp +
          ((1 / 2) * diagWeightedNormSq ρ z - ⟪y, z⟫_ℝ +
            (1 / 2) * diagWeightedNormSq ρ (invDiagSmul ρ y)) := fun v ↦ by
    rw [admmWSubproblemObj_eq_augLagrangian_add _ _ hρ, condensedQpObjective_def]
    have hM_quad :
        dotProduct v.ofLp (M *ᵥ v.ofLp) =
          ⟪v, WithLp.toLp 2 (H *ᵥ v.ofLp)⟫_ℝ +
            diagWeightedNormSq ρ (WithLp.toLp 2 (G *ᵥ v.ofLp)) := by
      dsimp only [M, condensedQpSystemMatrix_def]
      rw [add_mulVec, dotProduct_add, dotProduct_transpose_mul_diagonal_mul_mulVec,
        PiLp.inner_apply]
      congr 1
      change (∑ i, v.ofLp i * (H *ᵥ v.ofLp) i) = ∑ i, (H *ᵥ v.ofLp) i * v.ofLp i
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hξ_lin :
        dotProduct ξ.ofLp v.ofLp =
          ⟪g, v⟫_ℝ + ⟪y, WithLp.toLp 2 (G *ᵥ v.ofLp)⟫_ℝ -
            ∑ i, ρ i * (G *ᵥ v.ofLp) i * z i := by
      dsimp only [ξ, condensedQpRhsVec_def]
      have hG_adj :
          dotProduct (Gᵀ *ᵥ (y - diagSmul ρ z).ofLp) v.ofLp =
            dotProduct (y - diagSmul ρ z).ofLp (G *ᵥ v.ofLp) := by
        rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      change dotProduct (g.ofLp + Gᵀ *ᵥ (y - diagSmul ρ z).ofLp) v.ofLp = _
      rw [add_dotProduct, hG_adj, PiLp.inner_apply, PiLp.inner_apply]
      change (∑ i, g.ofLp i * v.ofLp i) +
          (∑ i, (y.ofLp i - ρ i * z.ofLp i) * (G *ᵥ v.ofLp) i) =
        ((∑ i, v.ofLp i * g.ofLp i) + (∑ i, (G *ᵥ v.ofLp) i * y.ofLp i)) -
          ∑ i, ρ i * (G *ᵥ v.ofLp) i * z.ofLp i
      rw [add_sub_assoc]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnorm_sub :
        diagWeightedNormSq ρ (WithLp.toLp 2 (G *ᵥ v.ofLp) - z) =
          diagWeightedNormSq ρ (WithLp.toLp 2 (G *ᵥ v.ofLp)) -
            2 * (∑ i, ρ i * (G *ᵥ v.ofLp) i * z i) + diagWeightedNormSq ρ z := by
      simp only [diagWeightedNormSq_def, PiLp.sub_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [inner_sub_right, hM_quad, hξ_lin, hnorm_sub]
    ring
  rw [hquad w, hquad wNext]
  have hsol_ofLp : M *ᵥ wNext.ofLp = -ξ.ofLp := congrArg WithLp.ofLp hsol
  have hdiff :
      dotProduct (w - wNext).ofLp (M *ᵥ (w - wNext).ofLp) =
        dotProduct w.ofLp (M *ᵥ w.ofLp) - 2 * dotProduct w.ofLp (M *ᵥ wNext.ofLp) +
          dotProduct wNext.ofLp (M *ᵥ wNext.ofLp) := by
    change dotProduct (w.ofLp - wNext.ofLp) (M *ᵥ (w.ofLp - wNext.ofLp)) = _
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hsymm_dot wNext.ofLp w.ofLp]
    ring
  have hlin :
      dotProduct w.ofLp (M *ᵥ wNext.ofLp) = -dotProduct ξ.ofLp w.ofLp ∧
        dotProduct wNext.ofLp (M *ᵥ wNext.ofLp) = -dotProduct ξ.ofLp wNext.ofLp := by
    rw [hsol_ofLp, dotProduct_neg, dotProduct_neg, dotProduct_comm w.ofLp ξ.ofLp,
      dotProduct_comm wNext.ofLp ξ.ofLp]
    exact ⟨rfl, rfl⟩
  rw [hdiff, hlin.1, hlin.2]
  ring

/-- **Section IV, Eq. `(32)` (`\label{sec:implementation}`)**: For $H \succ 0$ and $\rho_i > 0$,
$w^{(k+1)}$ is the unique global minimizer of the condensed QP ADMM $w$-subproblem if and only if
$w^{(k+1)} = w^\star$ where $(H + G^\top \rho^{(k)} G) w^\star = -\xi^{(k)}$. -/
theorem isAdmmWUpdate_condensedQp_iff_mulVec_eq [Fintype n] [DecidableEq m]
    {H : Matrix n n ℝ} (hH : H.PosDef) (G : Matrix m n ℝ) {ρ : m → ℝ} (hρ : ∀ i, 0 < ρ i)
    (g : EuclideanSpace ℝ n) (z y : EuclideanSpace ℝ m)
    (wSol wNext : EuclideanSpace ℝ n)
    (hsol : WithLp.toLp 2 (condensedQpSystemMatrix H G ρ *ᵥ wSol.ofLp) =
      -condensedQpRhsVec G g ρ z y) :
    IsAdmmWUpdate (condensedQpObjective H g) G ρ z y wNext ↔ wNext = wSol := by
  have hM_pos : (condensedQpSystemMatrix H G ρ).PosDef :=
    condensedQpSystemMatrix_posDef hH G (fun i ↦ (hρ i).le)
  have hH_symm : H.IsSymm := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).1
  have hρ_ne : ∀ i, ρ i ≠ 0 := fun i ↦ (hρ i).ne'
  constructor
  · intro hmin
    have hle := hmin wSol
    have hsub := admmWSubproblemObj_condensedQp_sub_eq hH_symm G hρ_ne g z y hsol wNext
    have hdot_nonpos :
        dotProduct (wNext - wSol).ofLp
          (condensedQpSystemMatrix H G ρ *ᵥ (wNext - wSol).ofLp) ≤ 0 := by
      linarith
    by_contra hne
    have hne_ofLp : (wNext - wSol).ofLp ≠ 0 :=
      fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pos).2 hne_ofLp
    change 0 < dotProduct (wNext - wSol).ofLp
      (condensedQpSystemMatrix H G ρ *ᵥ (wNext - wSol).ofLp) at hpos
    linarith
  · intro hEq w
    rw [hEq]
    have hsub := admmWSubproblemObj_condensedQp_sub_eq hH_symm G hρ_ne g z y hsol w
    have hnn :
        0 ≤ dotProduct (w - wSol).ofLp
          (condensedQpSystemMatrix H G ρ *ᵥ (w - wSol).ofLp) := by
      by_cases hw : (w - wSol).ofLp = 0
      · simp [hw]
      · exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hM_pos).2 hw).le
    linarith

/-- **Section IV, Eq. `(32)` explicit inverse form (lines 606–607)**:
For $H \succ 0$ and $\rho_i > 0$, the unique global minimizer of the condensed QP ADMM
$w$-subproblem is $w^{(k+1)} = -(H + G^\top \rho^{(k)} G)^{-1} \xi^{(k)}$. -/
theorem isAdmmWUpdate_condensedQp_iff_eq_neg_inv_mulVec [Fintype n] [DecidableEq n]
    [DecidableEq m] {H : Matrix n n ℝ} (hH : H.PosDef) (G : Matrix m n ℝ)
    {ρ : m → ℝ} (hρ : ∀ i, 0 < ρ i) (g : EuclideanSpace ℝ n) (z y : EuclideanSpace ℝ m)
    (wNext : EuclideanSpace ℝ n) :
    IsAdmmWUpdate (condensedQpObjective H g) G ρ z y wNext ↔
      wNext = -WithLp.toLp 2
        ((condensedQpSystemMatrix H G ρ)⁻¹ *ᵥ (condensedQpRhsVec G g ρ z y).ofLp) := by
  have hM_pos : (condensedQpSystemMatrix H G ρ).PosDef :=
    condensedQpSystemMatrix_posDef hH G (fun i ↦ (hρ i).le)
  have hdet : IsUnit (condensedQpSystemMatrix H G ρ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM_pos.isUnit
  refine isAdmmWUpdate_condensedQp_iff_mulVec_eq hH G hρ g z y _ wNext ?_
  ext i
  change (condensedQpSystemMatrix H G ρ *ᵥ
      -((condensedQpSystemMatrix H G ρ)⁻¹ *ᵥ (condensedQpRhsVec G g ρ z y).ofLp)) i =
    -(condensedQpRhsVec G g ρ z y).ofLp i
  rw [mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, Pi.neg_apply]

end CondensedQpWUpdate

/-! ### Section III.B Remark: Equivalence of Condensed and Sparse ADMM Iterates -/

section SparseCondensedEquivalence

variable {n ns m : Type*} [Fintype n]

/-- Affine rollout embedding $\Phi(w) = F w + e_0$ mapping condensed control vectors
$w \in \mathbb{R}^n$ into the stacked state-control space $\mathcal{X} \subseteq \mathbb{R}^{n_s}$
of the sparse formulation Eq. `(3)` (`\label{eq:sparse_qp}`). -/
noncomputable def affineRolloutMap (F : Matrix ns n ℝ) (e₀ : EuclideanSpace ℝ ns)
    (w : EuclideanSpace ℝ n) : EuclideanSpace ℝ ns :=
  WithLp.toLp 2 (F *ᵥ w.ofLp) + e₀

theorem affineRolloutMap_def (F : Matrix ns n ℝ) (e₀ : EuclideanSpace ℝ ns)
    (w : EuclideanSpace ℝ n) :
    affineRolloutMap F e₀ w = WithLp.toLp 2 (F *ᵥ w.ofLp) + e₀ :=
  rfl

/-- Under the affine rollout relation $G_s \Phi(w) = G_d w + c_0$ (with offset $c_0 = G_s e_0$),
shifted box bounds $a_s = a_d + c_0$, $b_s = b_d + c_0$, and compatible initialization
$z_s^{(k)} = z_d^{(k)} + c_0$, $y_s^{(k)} = y_d^{(k)}$ (Section III.B, lines 576–582):
1. the $w$-subproblem objectives on $\mathcal{X}$ and on the condensed space coincide
   ($\text{Obj}_s(\Phi(w)) = \text{Obj}_d(w)$),
2. the $z$-updates satisfy $z_s^{(k+1)} = z_d^{(k+1)} + c_0$,
3. the dual updates satisfy $y_s^{(k+1)} = y_d^{(k+1)}$,
4. the $z$-increments $z_s^{(k+1)} - z_s^{(k)} = z_d^{(k+1)} - z_d^{(k)}$ and primal residuals
   $r_{p, s}^{(k+1)} = r_{p, d}^{(k+1)}$ coincide identically. -/
theorem sparse_condensed_admm_step_equiv [Fintype ns] [Fintype m]
    (fd : EuclideanSpace ℝ n → ℝ) (fs : EuclideanSpace ℝ ns → ℝ)
    (F : Matrix ns n ℝ) (e₀ : EuclideanSpace ℝ ns)
    (Gd : Matrix m n ℝ) (Gs : Matrix m ns ℝ)
    (ad bd : EuclideanSpace ℝ m) (hab : ∀ i, ad i ≤ bd i)
    (ρ : m → ℝ) (zd yd : EuclideanSpace ℝ m)
    (hf_eq : ∀ w, fs (affineRolloutMap F e₀ w) = fd w)
    (hG_eq : Gs * F = Gd) :
    let c₀ : EuclideanSpace ℝ m := WithLp.toLp 2 (Gs *ᵥ e₀.ofLp)
    let as : EuclideanSpace ℝ m := ad + c₀
    let bs : EuclideanSpace ℝ m := bd + c₀
    let hab_s : ∀ i, as i ≤ bs i := fun i ↦ add_le_add_left (hab i) (c₀ i)
    let zs : EuclideanSpace ℝ m := zd + c₀
    let ys : EuclideanSpace ℝ m := yd
    (∀ w, admmWSubproblemObj fs Gs ρ zs ys (affineRolloutMap F e₀ w) =
      admmWSubproblemObj fd Gd ρ zd yd w) ∧
    (∀ wNext,
      let wsNext := affineRolloutMap F e₀ wNext
      let zdNext := admmZUpdate Gd ad bd hab ρ wNext yd
      let zsNext := admmZUpdate Gs as bs hab_s ρ wsNext ys
      zsNext = zdNext + c₀ ∧
      admmYUpdate Gs ρ wsNext zsNext ys = admmYUpdate Gd ρ wNext zdNext yd ∧
      zsNext - zs = zdNext - zd ∧
      admmPrimalResidual Gs wsNext zsNext = admmPrimalResidual Gd wNext zdNext) := by
  intro c₀ as bs hab_s zs ys
  have hGs_phi : ∀ w : EuclideanSpace ℝ n,
      WithLp.toLp 2 (Gs *ᵥ (affineRolloutMap F e₀ w).ofLp) =
        WithLp.toLp 2 (Gd *ᵥ w.ofLp) + c₀ := fun w ↦ by
    ext i
    change (Gs *ᵥ (F *ᵥ w.ofLp + e₀.ofLp)) i = (Gd *ᵥ w.ofLp) i + (Gs *ᵥ e₀.ofLp) i
    rw [mulVec_add, mulVec_mulVec, hG_eq, Pi.add_apply]
  refine ⟨fun w ↦ ?_, fun wNext ↦ ?_⟩
  · rw [admmWSubproblemObj_def, admmWSubproblemObj_def, hf_eq w, hGs_phi w]
    have hvec :
        WithLp.toLp 2 (Gd *ᵥ w.ofLp) + c₀ - zs + invDiagSmul ρ ys =
          WithLp.toLp 2 (Gd *ᵥ w.ofLp) - zd + invDiagSmul ρ yd := by
      ext i
      dsimp only [zs, ys]
      simp only [PiLp.add_apply, PiLp.sub_apply]
      ring
    rw [hvec]
  · intro wsNext zdNext zsNext
    have hzs_eq : zsNext = zdNext + c₀ := by
      ext i
      have hGi : (Gs *ᵥ (affineRolloutMap F e₀ wNext).ofLp) i = (Gd *ᵥ wNext.ofLp) i + c₀ i :=
        congrArg (fun v : EuclideanSpace ℝ m ↦ v i) (hGs_phi wNext)
      change (Set.projIcc (as i) (bs i) (hab_s i)
          ((Gs *ᵥ (affineRolloutMap F e₀ wNext).ofLp) i + (ρ i)⁻¹ * yd i) : ℝ) =
        (Set.projIcc (ad i) (bd i) (hab i)
          ((Gd *ᵥ wNext.ofLp) i + (ρ i)⁻¹ * yd i) : ℝ) + c₀ i
      rw [Set.coe_projIcc, Set.coe_projIcc, hGi]
      change max (ad i + c₀ i) (min (bd i + c₀ i)
          ((Gd *ᵥ wNext.ofLp) i + c₀ i + (ρ i)⁻¹ * yd i)) =
        max (ad i) (min (bd i) ((Gd *ᵥ wNext.ofLp) i + (ρ i)⁻¹ * yd i)) + c₀ i
      have harg : (Gd *ᵥ wNext.ofLp) i + c₀ i + (ρ i)⁻¹ * yd i =
          ((Gd *ᵥ wNext.ofLp) i + (ρ i)⁻¹ * yd i) + c₀ i := by ring
      rw [harg, min_add_add_right, max_add_add_right]
    have hres_eq :
        admmPrimalResidual Gs wsNext zsNext = admmPrimalResidual Gd wNext zdNext := by
      dsimp only [admmPrimalResidual, wsNext]
      rw [hGs_phi wNext, hzs_eq, add_sub_add_right_eq_sub]
    refine ⟨hzs_eq, ?_, ?_, hres_eq⟩
    · dsimp only [admmYUpdate, ys]
      rw [← admmPrimalResidual_def, ← admmPrimalResidual_def, hres_eq]
    · dsimp only [zs]
      rw [hzs_eq, add_sub_add_right_eq_sub]

/-- **Section III.B Remark**: Minimizing the sparse ADMM $w$-subproblem over the dynamical affine
space $\mathcal{X} = \mathrm{range}(\Phi)$ is equivalent to minimizing the condensed ADMM
$w$-subproblem over $\mathbb{R}^n$. -/
theorem isAdmmWUpdate_sparse_iff_condensed [Fintype ns] [Fintype m]
    (fd : EuclideanSpace ℝ n → ℝ) (fs : EuclideanSpace ℝ ns → ℝ)
    (F : Matrix ns n ℝ) (e₀ : EuclideanSpace ℝ ns)
    (Gd : Matrix m n ℝ) (Gs : Matrix m ns ℝ)
    (ρ : m → ℝ) (zd yd : EuclideanSpace ℝ m)
    (hf_eq : ∀ w, fs (affineRolloutMap F e₀ w) = fd w)
    (hG_eq : Gs * F = Gd) (wNext : EuclideanSpace ℝ n) :
    let c₀ : EuclideanSpace ℝ m := WithLp.toLp 2 (Gs *ᵥ e₀.ofLp)
    (∀ ws ∈ Set.range (affineRolloutMap F e₀),
      admmWSubproblemObj fs Gs ρ (zd + c₀) yd (affineRolloutMap F e₀ wNext) ≤
        admmWSubproblemObj fs Gs ρ (zd + c₀) yd ws) ↔
      IsAdmmWUpdate fd Gd ρ zd yd wNext := by
  intro c₀
  have hobj : ∀ w,
      admmWSubproblemObj fs Gs ρ (zd + c₀) yd (affineRolloutMap F e₀ w) =
        admmWSubproblemObj fd Gd ρ zd yd w :=
    (sparse_condensed_admm_step_equiv fd fs F e₀ Gd Gs 0 0 (fun _ ↦ le_rfl) ρ zd yd
      hf_eq hG_eq).1
  constructor
  · intro hmin w
    rw [← hobj wNext, ← hobj w]
    exact hmin _ ⟨w, rfl⟩
  · rintro hmin _ ⟨w, rfl⟩
    rw [hobj wNext, hobj w]
    exact hmin w

omit [Fintype n] in
/-- **Section III.B Remark**: Whenever $G_s F = G_d$ and the sparse/condensed $z$-increments
coincide, the condensed dual residual equals $F^\top$ applied to the sparse dual residual:
$r_{d,d}^{(k+1)} = F^\top r_{d,s}^{(k+1)}$. -/
theorem admmDualResidual_condensed_eq_transpose_sparse [Fintype ns] [Fintype m]
    (F : Matrix ns n ℝ) (Gd : Matrix m n ℝ) (Gs : Matrix m ns ℝ)
    (hG_eq : Gs * F = Gd) (ρ : m → ℝ)
    {zdNext zd zsNext zs : EuclideanSpace ℝ m}
    (hz_diff : zsNext - zs = zdNext - zd) :
    admmDualResidual Gd ρ zdNext zd =
      WithLp.toLp 2 (Fᵀ *ᵥ (admmDualResidual Gs ρ zsNext zs).ofLp) := by
  ext i
  rw [admmDualResidual_def, admmDualResidual_def]
  change (Gdᵀ *ᵥ (diagSmul ρ (zdNext - zd)).ofLp) i =
    (Fᵀ *ᵥ (Gsᵀ *ᵥ (diagSmul ρ (zsNext - zs)).ofLp)) i
  rw [hz_diff, mulVec_mulVec, ← Matrix.transpose_mul, hG_eq]

end SparseCondensedEquivalence

end Papers.arxiv_2609_12992
