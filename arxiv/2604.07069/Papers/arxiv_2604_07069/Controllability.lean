module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Zakwan, Vaibhav Gupta, Alireza
   Karimi, Efe C. Balta, Giancarlo Ferrari-Trecate, "Controller Design for Structured
   State-space Models via Contraction Theory", arXiv:2604.07069 (v1),
   https://arxiv.org/abs/2604.07069. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Gramian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2604_07069.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Local Controllability and Observability of Structured State-Space Models

This module formalizes the differential state-space dynamics, discrete-time linear time-varying
(LTV) controllability and observability Gramians, and sufficient structural conditions for local
controllability and local observability of discrete-time Structured State-Space Models (SSMs) in
`arXiv:2604.07069v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.07069».StructuredStateSpace.preOutputAt`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.inputJacobianAt`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.outputJacobianAt`: pre-output signal and
  scaffolding Jacobians $\mathcal{J}^u_k$ and $\mathcal{J}^y_k$, with chain-rule linearization
  identities for `stateStep` and `outputAt`.
- `Papers.«arxiv-2604.07069».StructuredStateSpace.ltvControllabilityGramian`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.ltvObservabilityGramian`: finite-horizon LTV
  controllability and observability Gramians along trajectories, reducing to
  `Matrix.controllabilityGramian` and `Matrix.observabilityGramian` when the scaffoldings are the
  identity.
- `Papers.«arxiv-2604.07069».StructuredStateSpace.IsLocallyControllableAlong`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.IsLocallyObservableAlong`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.IsLocallyControllableAt`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.IsLocallyObservableAt`: trajectory-wise and
  frozen-point local controllability and observability predicates, with non-singularity (`IsUnit`)
  characterizations.
- `Papers.«arxiv-2604.07069».liftingCounterexampleSSM`,
  `Papers.«arxiv-2604.07069».not_locallyControllable_lifting_counterexample`: concrete real
  counterexample on `Fin 2` and `Fin 1` showing that strict input lifting ($n_u < n_{\bar{u}}$)
  with controllable $(A, B)$ and smooth $(1, 1)$-bi-Lipschitz $\mathcal{S}_u$ need not be locally
  controllable.
- `Papers.«arxiv-2604.07069».StructuredStateSpace.smul_le_ltvControllabilityGramian_and_le`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.isLocallyControllableAlong_of_isControllable`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.isLocallyControllableAt_of_isControllable`:
  Loewner Gramian sandwich and local controllability under `Fintype.card ιuBar ≤ Fintype.card ιu`.
- `Papers.«arxiv-2604.07069».StructuredStateSpace.smul_le_ltvObservabilityGramian_and_le`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.isLocallyObservableAlong_of_isObservable`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.isLocallyObservableAt_of_isObservable`:
  dimension-free Loewner Gramian sandwich and local observability.

## Source correspondence

- `content/main_results.tex:9-11`: local controllability and observability definition.
- `content/main_results.tex:13-36`: differential LRU (`eq:differential_S4_RU`) and differential
  SSM (`eq:differential_S4`).
- `content/main_results.tex:38-67`: local controllability proposition and LTV controllability
  Gramian (`eq:ctrb_Gramian_S4`).
- `content/main_results.tex:69-74`: local observability proposition.
-/

public section

namespace Papers.arxiv_2604_07069

open Matrix
open scoped MatrixOrder

/-! ### Differential SSM Dynamics and Scaffolding Jacobians -/

section DifferentialSSM

section InputJacobian

variable {ιx ιu ιuBar ιyBar ιy : Type*}
variable [Fintype ιu] [Fintype ιuBar] [DecidableEq ιu]

/-- Jacobian matrix $\mathcal{J}^u(u) = D\mathcal{S}_u(u)$ of the input scaffolding
$\mathcal{S}_u$ at input $u$. -/
noncomputable def StructuredStateSpace.inputJacobianAt
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : EuclideanSpace ℝ ιu) : Matrix ιuBar ιu ℝ :=
  fderivMatrix ssm.Su u

/-- Definitional formula for `StructuredStateSpace.inputJacobianAt`. -/
theorem StructuredStateSpace.inputJacobianAt_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : EuclideanSpace ℝ ιu) :
    ssm.inputJacobianAt u = fderivMatrix ssm.Su u := by
  rfl

end InputJacobian

section PreOutputAndOutputJacobian

variable {ιx ιu ιuBar ιyBar ιy : Type*}
variable [Fintype ιx] [DecidableEq ιx] [Fintype ιuBar] [DecidableEq ιuBar]

/-- Linear recurrent unit pre-projection output $\bar{y} = C x + D \mathcal{S}_u(u)$. -/
noncomputable def StructuredStateSpace.preOutputAt
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) : EuclideanSpace ℝ ιyBar :=
  ssm.C.toEuclideanLin x + ssm.D.toEuclideanLin (ssm.Su u)

/-- Definitional formula for `StructuredStateSpace.preOutputAt`. -/
theorem StructuredStateSpace.preOutputAt_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) :
    ssm.preOutputAt x u = ssm.C.toEuclideanLin x + ssm.D.toEuclideanLin (ssm.Su u) := by
  rfl

/-- Applying $\mathcal{S}_y$ to `preOutputAt` recovers `outputAt`. -/
@[simp, grind =]
theorem StructuredStateSpace.Sy_preOutputAt
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) :
    ssm.Sy (ssm.preOutputAt x u) = ssm.outputAt x u := by
  rw [StructuredStateSpace.outputAt_def, StructuredStateSpace.preOutputAt_def]

variable [Fintype ιyBar] [DecidableEq ιyBar] [Fintype ιy]

/-- Jacobian matrix $\mathcal{J}^y(x, u) = D\mathcal{S}_y(C x + D \mathcal{S}_u(u))$ of the output
scaffolding $\mathcal{S}_y$ evaluated at the pre-projection output. -/
noncomputable def StructuredStateSpace.outputJacobianAt
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) : Matrix ιy ιyBar ℝ :=
  fderivMatrix ssm.Sy (ssm.preOutputAt x u)

/-- Definitional formula for `StructuredStateSpace.outputJacobianAt`. -/
theorem StructuredStateSpace.outputJacobianAt_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) :
    ssm.outputJacobianAt x u = fderivMatrix ssm.Sy (ssm.preOutputAt x u) := by
  rfl

end PreOutputAndOutputJacobian

section DifferentialLinearization

private lemma toEuclideanLin_mul_eq_comp {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix ι₃ ι₂ ℝ) (N : Matrix ι₂ ι₁ ℝ) :
    (M * N).toEuclideanLin = M.toEuclideanLin.comp N.toEuclideanLin := by
  ext v i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-- State-transition partial Jacobian $\frac{\partial x_{k+1}}{\partial x_k} = A$. -/
theorem StructuredStateSpace.fderivMatrix_stateStep_left
    {ιx ιu ιuBar ιyBar ιy : Type*}
    [Fintype ιx] [DecidableEq ιx] [Fintype ιuBar] [DecidableEq ιuBar]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) :
    fderivMatrix (fun x' ↦ ssm.stateStep x' u) x = ssm.A := by
  let LA := ssm.A.toEuclideanLin.toContinuousLinearMap
  have hlin : HasFDerivAt (fun x' ↦ ssm.stateStep x' u) (LA + 0) x :=
    (LA.hasFDerivAt.add
      (hasFDerivAt_const (ssm.B.toEuclideanLin (ssm.Su u)) x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' ↦ by simp [LA, StructuredStateSpace.stateStep_def])
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_fderivMatrix, hlin.fderiv, add_zero]
  rfl

/-- Input partial Jacobian $\frac{\partial x_{k+1}}{\partial u_k} = B \mathcal{J}^u(u_k)$ when
$\mathcal{S}_u$ is differentiable at $u$. -/
theorem StructuredStateSpace.fderivMatrix_stateStep_right
    {ιx ιu ιuBar ιyBar ιy : Type*}
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιuBar] [DecidableEq ιuBar]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) {u : EuclideanSpace ℝ ιu}
    (hSu : DifferentiableAt ℝ ssm.Su u) :
    fderivMatrix (fun u' ↦ ssm.stateStep x u') u = ssm.B * ssm.inputJacobianAt u := by
  let LB := ssm.B.toEuclideanLin.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun u' ↦ ssm.stateStep x u')
      (0 + LB.comp (fderiv ℝ ssm.Su u)) u :=
    ((hasFDerivAt_const (ssm.A.toEuclideanLin x) u).add
      (LB.hasFDerivAt.comp u hSu.hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u' ↦ by simp [LB, StructuredStateSpace.stateStep_def])
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_fderivMatrix, hcomp.fderiv, zero_add, toEuclideanLin_mul_eq_comp,
    StructuredStateSpace.inputJacobianAt_def, toEuclideanLin_fderivMatrix]
  rfl

/-- Output-state partial Jacobian $\frac{\partial y_k}{\partial x_k} = \mathcal{J}^y(x_k, u_k) C$
when $\mathcal{S}_y$ is differentiable at the pre-output. -/
theorem StructuredStateSpace.fderivMatrix_outputAt_left
    {ιx ιu ιuBar ιyBar ιy : Type*}
    [Fintype ιx] [DecidableEq ιx] [Fintype ιuBar] [DecidableEq ιuBar]
    [Fintype ιyBar] [DecidableEq ιyBar] [Fintype ιy]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu)
    (hSy : DifferentiableAt ℝ ssm.Sy (ssm.preOutputAt x u)) :
    fderivMatrix (fun x' ↦ ssm.outputAt x' u) x = ssm.outputJacobianAt x u * ssm.C := by
  let LC := ssm.C.toEuclideanLin.toContinuousLinearMap
  have hinner : HasFDerivAt (fun x' ↦ ssm.preOutputAt x' u) (LC + 0) x :=
    (LC.hasFDerivAt.add
      (hasFDerivAt_const (ssm.D.toEuclideanLin (ssm.Su u)) x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' ↦ by simp [LC, StructuredStateSpace.preOutputAt_def])
  have hcomp : HasFDerivAt (fun x' ↦ ssm.outputAt x' u)
      ((fderiv ℝ ssm.Sy (ssm.preOutputAt x u)).comp (LC + 0)) x :=
    (hSy.hasFDerivAt.comp x hinner).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' ↦ (ssm.Sy_preOutputAt x' u).symm)
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_fderivMatrix, hcomp.fderiv, add_zero, toEuclideanLin_mul_eq_comp,
    StructuredStateSpace.outputJacobianAt_def, toEuclideanLin_fderivMatrix]
  rfl

/-- Output-input partial Jacobian
$\frac{\partial y_k}{\partial u_k} = \mathcal{J}^y(x_k, u_k) D \mathcal{J}^u(u_k)$ when
$\mathcal{S}_u$ and $\mathcal{S}_y$ are differentiable at $u$ and the pre-output. -/
theorem StructuredStateSpace.fderivMatrix_outputAt_right
    {ιx ιu ιuBar ιyBar ιy : Type*}
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιuBar] [DecidableEq ιuBar] [Fintype ιyBar] [DecidableEq ιyBar] [Fintype ιy]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) {u : EuclideanSpace ℝ ιu}
    (hSu : DifferentiableAt ℝ ssm.Su u)
    (hSy : DifferentiableAt ℝ ssm.Sy (ssm.preOutputAt x u)) :
    fderivMatrix (fun u' ↦ ssm.outputAt x u') u =
      ssm.outputJacobianAt x u * ssm.D * ssm.inputJacobianAt u := by
  let LD := ssm.D.toEuclideanLin.toContinuousLinearMap
  have hinner : HasFDerivAt (fun u' ↦ ssm.preOutputAt x u')
      (0 + LD.comp (fderiv ℝ ssm.Su u)) u :=
    ((hasFDerivAt_const (ssm.C.toEuclideanLin x) u).add
      (LD.hasFDerivAt.comp u hSu.hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u' ↦ by simp [LD, StructuredStateSpace.preOutputAt_def])
  have hcomp : HasFDerivAt (fun u' ↦ ssm.outputAt x u')
      ((fderiv ℝ ssm.Sy (ssm.preOutputAt x u)).comp (0 + LD.comp (fderiv ℝ ssm.Su u))) u :=
    (hSy.hasFDerivAt.comp u hinner).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u' ↦ (ssm.Sy_preOutputAt x u').symm)
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_fderivMatrix, hcomp.fderiv, zero_add, toEuclideanLin_mul_eq_comp,
    toEuclideanLin_mul_eq_comp, StructuredStateSpace.outputJacobianAt_def,
    StructuredStateSpace.inputJacobianAt_def, toEuclideanLin_fderivMatrix,
    toEuclideanLin_fderivMatrix]
  rfl

end DifferentialLinearization

end DifferentialSSM

/-! ### LTV Controllability and Observability Gramians and Local Predicates -/

section LTVGramians

section LTVControllability

variable {ιx ιu ιuBar ιyBar ιy : Type*}
variable [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιuBar]

/-- Discrete-time $N$-step LTV controllability Gramian along an input trajectory `u`:
$W_d(N) = \sum_{k=0}^{N-1} (A^k (B \mathcal{J}^u_k)) (A^k (B \mathcal{J}^u_k))^\top$. -/
noncomputable def StructuredStateSpace.ltvControllabilityGramian
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) : Matrix ιx ιx ℝ :=
  ∑ k ∈ Finset.range N,
    (ssm.A ^ k * (ssm.B * ssm.inputJacobianAt (u k))) *
      (ssm.A ^ k * (ssm.B * ssm.inputJacobianAt (u k)))ᵀ

/-- Definitional sum formula for `StructuredStateSpace.ltvControllabilityGramian`. -/
theorem StructuredStateSpace.ltvControllabilityGramian_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) :
    ssm.ltvControllabilityGramian u N =
      ∑ k ∈ Finset.range N,
        (ssm.A ^ k * (ssm.B * ssm.inputJacobianAt (u k))) *
          (ssm.A ^ k * (ssm.B * ssm.inputJacobianAt (u k)))ᵀ := by
  rfl

/-- Expanded transpose-power representation
$W_d(N) = \sum_{k=0}^{N-1} A^k B \mathcal{J}^u_k (\mathcal{J}^u_k)^\top B^\top (A^\top)^k$. -/
theorem StructuredStateSpace.ltvControllabilityGramian_eq_sum_mul_transpose_pow
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) :
    ssm.ltvControllabilityGramian u N =
      ∑ k ∈ Finset.range N,
        ssm.A ^ k * ssm.B * ssm.inputJacobianAt (u k) *
          (ssm.inputJacobianAt (u k))ᵀ * ssm.Bᵀ * (ssm.Aᵀ ^ k) := by
  rw [StructuredStateSpace.ltvControllabilityGramian_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc]

/-- At horizon `0`, the LTV controllability Gramian vanishes. -/
@[simp, grind =]
theorem StructuredStateSpace.ltvControllabilityGramian_zero
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) :
    ssm.ltvControllabilityGramian u 0 = 0 := by
  simp [StructuredStateSpace.ltvControllabilityGramian_def]

/-- One-step horizon recursion for `StructuredStateSpace.ltvControllabilityGramian`. -/
theorem StructuredStateSpace.ltvControllabilityGramian_succ
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) :
    ssm.ltvControllabilityGramian u (N + 1) =
      ssm.ltvControllabilityGramian u N +
        (ssm.A ^ N * (ssm.B * ssm.inputJacobianAt (u N))) *
          (ssm.A ^ N * (ssm.B * ssm.inputJacobianAt (u N)))ᵀ := by
  rw [StructuredStateSpace.ltvControllabilityGramian_def,
    StructuredStateSpace.ltvControllabilityGramian_def]
  exact Finset.sum_range_succ _ N

/-- The LTV controllability Gramian is positive semidefinite for every horizon `N`. -/
theorem StructuredStateSpace.posSemidef_ltvControllabilityGramian
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) :
    (ssm.ltvControllabilityGramian u N).PosSemidef := by
  rw [StructuredStateSpace.ltvControllabilityGramian_def]
  exact posSemidef_sum (Finset.range N) fun k _ ↦
    posSemidef_self_mul_conjTranspose (ssm.A ^ k * (ssm.B * ssm.inputJacobianAt (u k)))

/-- Quadratic-form identity for `StructuredStateSpace.ltvControllabilityGramian`. -/
theorem StructuredStateSpace.dotProduct_ltvControllabilityGramian_mulVec
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) (x : ιx → ℝ) :
    x ⬝ᵥ (ssm.ltvControllabilityGramian u N *ᵥ x) =
      ∑ k ∈ Finset.range N,
        ((ssm.inputJacobianAt (u k))ᵀ *ᵥ (ssm.Bᵀ *ᵥ ((ssm.Aᵀ ^ k) *ᵥ x))) ⬝ᵥ
          ((ssm.inputJacobianAt (u k))ᵀ *ᵥ (ssm.Bᵀ *ᵥ ((ssm.Aᵀ ^ k) *ᵥ x))) := by
  rw [StructuredStateSpace.ltvControllabilityGramian_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, dotProduct_comm,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_pow,
    ← mulVec_mulVec, ← mulVec_mulVec]

/-- Along a constant input sequence `fun _ ↦ u₀`, `ltvControllabilityGramian` coincides with the
LTI `Matrix.controllabilityGramian` of `(ssm.A, ssm.B * ssm.inputJacobianAt u₀)`. -/
theorem StructuredStateSpace.ltvControllabilityGramian_const
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u₀ : EuclideanSpace ℝ ιu) (N : ℕ) :
    ssm.ltvControllabilityGramian (fun _ ↦ u₀) N =
      Matrix.controllabilityGramian ssm.A (ssm.B * ssm.inputJacobianAt u₀) N := by
  rfl

/-- Trajectory-wise local controllability of an SSM along an input trajectory `u`: the LTV
controllability Gramian `ltvControllabilityGramian ssm u N` is positive definite for some finite
horizon `N`. -/
def StructuredStateSpace.IsLocallyControllableAlong
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) : Prop :=
  ∃ N : ℕ, (ssm.ltvControllabilityGramian u N).PosDef

/-- Definitional formula for `StructuredStateSpace.IsLocallyControllableAlong`. -/
theorem StructuredStateSpace.isLocallyControllableAlong_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) :
    ssm.IsLocallyControllableAlong u = ∃ N : ℕ, (ssm.ltvControllabilityGramian u N).PosDef := by
  rfl

/-- Characterization of `StructuredStateSpace.IsLocallyControllableAlong`. -/
@[simp, grind =]
theorem StructuredStateSpace.isLocallyControllableAlong_iff
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) :
    ssm.IsLocallyControllableAlong u ↔ ∃ N : ℕ, (ssm.ltvControllabilityGramian u N).PosDef := by
  rfl

/-- Because `ltvControllabilityGramian` is positive semidefinite, local controllability along `u`
is equivalent to non-singularity (`IsUnit`) of `ltvControllabilityGramian ssm u N` for some
finite horizon `N`. -/
theorem StructuredStateSpace.isLocallyControllableAlong_iff_exists_isUnit
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u : ℕ → EuclideanSpace ℝ ιu) :
    ssm.IsLocallyControllableAlong u ↔ ∃ N : ℕ, IsUnit (ssm.ltvControllabilityGramian u N) := by
  rw [StructuredStateSpace.isLocallyControllableAlong_iff]
  exact exists_congr fun N ↦ (ssm.posSemidef_ltvControllabilityGramian u N).posDef_iff_isUnit

/-- Frozen-point differential local controllability around an input operating point `u₀`: the
linearized pair `(ssm.A, ssm.B * ssm.inputJacobianAt u₀)` is controllable. -/
def StructuredStateSpace.IsLocallyControllableAt
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u₀ : EuclideanSpace ℝ ιu) : Prop :=
  Matrix.IsControllable ssm.A (ssm.B * ssm.inputJacobianAt u₀)

/-- Definitional formula for `StructuredStateSpace.IsLocallyControllableAt`. -/
theorem StructuredStateSpace.isLocallyControllableAt_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u₀ : EuclideanSpace ℝ ιu) :
    ssm.IsLocallyControllableAt u₀ =
      Matrix.IsControllable ssm.A (ssm.B * ssm.inputJacobianAt u₀) := by
  rfl

/-- Characterization of `StructuredStateSpace.IsLocallyControllableAt`. -/
@[simp, grind =]
theorem StructuredStateSpace.isLocallyControllableAt_iff
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u₀ : EuclideanSpace ℝ ιu) :
    ssm.IsLocallyControllableAt u₀ ↔
      Matrix.IsControllable ssm.A (ssm.B * ssm.inputJacobianAt u₀) := by
  rfl

/-- Frozen-point local controllability at `u₀` is equivalent to trajectory-wise local
controllability along the constant input `fun _ ↦ u₀`. -/
theorem StructuredStateSpace.isLocallyControllableAt_iff_isLocallyControllableAlong_const
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (u₀ : EuclideanSpace ℝ ιu) :
    ssm.IsLocallyControllableAt u₀ ↔ ssm.IsLocallyControllableAlong (fun _ ↦ u₀) := by
  rw [StructuredStateSpace.isLocallyControllableAt_iff,
    Matrix.isControllable_iff_exists_posDef_controllabilityGramian,
    StructuredStateSpace.isLocallyControllableAlong_iff]
  rfl

/-- Frozen-point local controllability at `u₀` implies trajectory-wise local controllability along
the constant input `fun _ ↦ u₀`. -/
theorem StructuredStateSpace.IsLocallyControllableAt.isLocallyControllableAlong_const
    {ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy}
    {u₀ : EuclideanSpace ℝ ιu} (h : ssm.IsLocallyControllableAt u₀) :
    ssm.IsLocallyControllableAlong (fun _ ↦ u₀) := by
  exact (ssm.isLocallyControllableAt_iff_isLocallyControllableAlong_const u₀).mp h

end LTVControllability

section LTVControllabilityIdentity

variable {ιx ιu ιyBar ιy : Type*}
variable [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]

private lemma fderivMatrix_id_eq_one (x : EuclideanSpace ℝ ιu) :
    fderivMatrix (id : EuclideanSpace ℝ ιu → EuclideanSpace ℝ ιu) x = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_fderivMatrix, fderiv_id]
  ext v i
  simp

/-- When the input scaffolding is the identity (`ssm.Su = id`), the LTV controllability Gramian
reduces to `Matrix.controllabilityGramian ssm.A ssm.B N`. -/
theorem StructuredStateSpace.ltvControllabilityGramian_eq_controllabilityGramian_of_Su_eq_id
    (ssm : StructuredStateSpace ιx ιu ιu ιyBar ιy)
    (hSu : ssm.Su = id) (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) :
    ssm.ltvControllabilityGramian u N = Matrix.controllabilityGramian ssm.A ssm.B N := by
  rw [StructuredStateSpace.ltvControllabilityGramian_def, Matrix.controllabilityGramian_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [StructuredStateSpace.inputJacobianAt_def, hSu, fderivMatrix_id_eq_one, Matrix.mul_one]

end LTVControllabilityIdentity

section LTVObservability

variable {ιx ιu ιuBar ιyBar ιy : Type*}
variable [Fintype ιx] [DecidableEq ιx] [Fintype ιuBar] [DecidableEq ιuBar]
variable [Fintype ιyBar] [DecidableEq ιyBar] [Fintype ιy]

/-- Discrete-time $N$-step LTV observability Gramian along `(x₀, u)`:
$M_d(N) = \sum_{k=0}^{N-1} ((\mathcal{J}^y_k C) A^k)^\top ((\mathcal{J}^y_k C) A^k)$. -/
noncomputable def StructuredStateSpace.ltvObservabilityGramian
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) : Matrix ιx ιx ℝ :=
  ∑ k ∈ Finset.range N,
    ((ssm.outputJacobianAt (ssm.stateTraj x₀ u k) (u k) * ssm.C) * ssm.A ^ k)ᵀ *
      ((ssm.outputJacobianAt (ssm.stateTraj x₀ u k) (u k) * ssm.C) * ssm.A ^ k)

/-- Definitional sum formula for `StructuredStateSpace.ltvObservabilityGramian`. -/
theorem StructuredStateSpace.ltvObservabilityGramian_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) :
    ssm.ltvObservabilityGramian x₀ u N =
      ∑ k ∈ Finset.range N,
        ((ssm.outputJacobianAt (ssm.stateTraj x₀ u k) (u k) * ssm.C) * ssm.A ^ k)ᵀ *
          ((ssm.outputJacobianAt (ssm.stateTraj x₀ u k) (u k) * ssm.C) * ssm.A ^ k) := by
  rfl

/-- Expanded transpose-power representation
$M_d(N) = \sum_{k=0}^{N-1} (A^\top)^k C^\top (\mathcal{J}^y_k)^\top \mathcal{J}^y_k C A^k$. -/
theorem StructuredStateSpace.ltvObservabilityGramian_eq_sum_transpose_pow_mul
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) :
    ssm.ltvObservabilityGramian x₀ u N =
      ∑ k ∈ Finset.range N,
        (ssm.Aᵀ ^ k) * ssm.Cᵀ * (ssm.outputJacobianAt (ssm.stateTraj x₀ u k) (u k))ᵀ *
          ssm.outputJacobianAt (ssm.stateTraj x₀ u k) (u k) * ssm.C * ssm.A ^ k := by
  rw [StructuredStateSpace.ltvObservabilityGramian_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc]

/-- At horizon `0`, the LTV observability Gramian vanishes. -/
@[simp, grind =]
theorem StructuredStateSpace.ltvObservabilityGramian_zero
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) :
    ssm.ltvObservabilityGramian x₀ u 0 = 0 := by
  simp [StructuredStateSpace.ltvObservabilityGramian_def]

/-- One-step horizon recursion for `StructuredStateSpace.ltvObservabilityGramian`. -/
theorem StructuredStateSpace.ltvObservabilityGramian_succ
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) :
    ssm.ltvObservabilityGramian x₀ u (N + 1) =
      ssm.ltvObservabilityGramian x₀ u N +
        ((ssm.outputJacobianAt (ssm.stateTraj x₀ u N) (u N) * ssm.C) * ssm.A ^ N)ᵀ *
          ((ssm.outputJacobianAt (ssm.stateTraj x₀ u N) (u N) * ssm.C) * ssm.A ^ N) := by
  rw [StructuredStateSpace.ltvObservabilityGramian_def,
    StructuredStateSpace.ltvObservabilityGramian_def]
  exact Finset.sum_range_succ _ N

/-- The LTV observability Gramian is positive semidefinite for every horizon `N`. -/
theorem StructuredStateSpace.posSemidef_ltvObservabilityGramian
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) :
    (ssm.ltvObservabilityGramian x₀ u N).PosSemidef := by
  rw [StructuredStateSpace.ltvObservabilityGramian_def]
  exact posSemidef_sum (Finset.range N) fun k _ ↦
    posSemidef_conjTranspose_mul_self
      ((ssm.outputJacobianAt (ssm.stateTraj x₀ u k) (u k) * ssm.C) * ssm.A ^ k)

/-- Quadratic-form identity for `StructuredStateSpace.ltvObservabilityGramian`. -/
theorem StructuredStateSpace.dotProduct_ltvObservabilityGramian_mulVec
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) (x : ιx → ℝ) :
    x ⬝ᵥ (ssm.ltvObservabilityGramian x₀ u N *ᵥ x) =
      ∑ k ∈ Finset.range N,
        (ssm.outputJacobianAt (ssm.stateTraj x₀ u k) (u k) *ᵥ ((ssm.C * ssm.A ^ k) *ᵥ x)) ⬝ᵥ
          (ssm.outputJacobianAt (ssm.stateTraj x₀ u k) (u k) *ᵥ ((ssm.C * ssm.A ^ k) *ᵥ x)) := by
  rw [StructuredStateSpace.ltvObservabilityGramian_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec, Matrix.mul_assoc, mulVec_mulVec]

/-- When `(x₀, u₀)` is a fixed point of `stateStep`, the LTV observability Gramian along the
constant input `fun _ ↦ u₀` coincides with the LTI `Matrix.observabilityGramian` of
`(ssm.A, ssm.outputJacobianAt x₀ u₀ * ssm.C)`. -/
theorem StructuredStateSpace.ltvObservabilityGramian_const_of_stateStep_eq
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    {x₀ : EuclideanSpace ℝ ιx} {u₀ : EuclideanSpace ℝ ιu}
    (heq : ssm.stateStep x₀ u₀ = x₀) (N : ℕ) :
    ssm.ltvObservabilityGramian x₀ (fun _ ↦ u₀) N =
      Matrix.observabilityGramian ssm.A (ssm.outputJacobianAt x₀ u₀ * ssm.C) N := by
  have htraj : ∀ k, ssm.stateTraj x₀ (fun _ ↦ u₀) k = x₀ := by
    intro k
    induction k with
    | zero => exact ssm.stateTraj_zero x₀ _
    | succ k ih => rw [ssm.stateTraj_succ, ih, heq]
  rw [StructuredStateSpace.ltvObservabilityGramian_def, Matrix.observabilityGramian_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [htraj k]

/-- Trajectory-wise local observability of an SSM along `(x₀, u)`: the LTV observability Gramian
`ltvObservabilityGramian ssm x₀ u N` is positive definite for some finite horizon `N`. -/
def StructuredStateSpace.IsLocallyObservableAlong
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) : Prop :=
  ∃ N : ℕ, (ssm.ltvObservabilityGramian x₀ u N).PosDef

/-- Definitional formula for `StructuredStateSpace.IsLocallyObservableAlong`. -/
theorem StructuredStateSpace.isLocallyObservableAlong_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) :
    ssm.IsLocallyObservableAlong x₀ u = ∃ N : ℕ, (ssm.ltvObservabilityGramian x₀ u N).PosDef := by
  rfl

/-- Characterization of `StructuredStateSpace.IsLocallyObservableAlong`. -/
@[simp, grind =]
theorem StructuredStateSpace.isLocallyObservableAlong_iff
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) :
    ssm.IsLocallyObservableAlong x₀ u ↔ ∃ N : ℕ, (ssm.ltvObservabilityGramian x₀ u N).PosDef := by
  rfl

/-- Because `ltvObservabilityGramian` is positive semidefinite, local observability along
`(x₀, u)` is equivalent to non-singularity (`IsUnit`) of `ltvObservabilityGramian ssm x₀ u N` for
some finite horizon `N`. -/
theorem StructuredStateSpace.isLocallyObservableAlong_iff_exists_isUnit
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) :
    ssm.IsLocallyObservableAlong x₀ u ↔ ∃ N : ℕ, IsUnit (ssm.ltvObservabilityGramian x₀ u N) := by
  rw [StructuredStateSpace.isLocallyObservableAlong_iff]
  exact exists_congr fun N ↦ (ssm.posSemidef_ltvObservabilityGramian x₀ u N).posDef_iff_isUnit

/-- Frozen-point differential local observability around an operating point `(x₀, u₀)`: the
linearized pair `(ssm.A, ssm.outputJacobianAt x₀ u₀ * ssm.C)` is observable. -/
def StructuredStateSpace.IsLocallyObservableAt
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u₀ : EuclideanSpace ℝ ιu) : Prop :=
  Matrix.IsObservable ssm.A (ssm.outputJacobianAt x₀ u₀ * ssm.C)

/-- Definitional formula for `StructuredStateSpace.IsLocallyObservableAt`. -/
theorem StructuredStateSpace.isLocallyObservableAt_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u₀ : EuclideanSpace ℝ ιu) :
    ssm.IsLocallyObservableAt x₀ u₀ =
      Matrix.IsObservable ssm.A (ssm.outputJacobianAt x₀ u₀ * ssm.C) := by
  rfl

/-- Characterization of `StructuredStateSpace.IsLocallyObservableAt`. -/
@[simp, grind =]
theorem StructuredStateSpace.isLocallyObservableAt_iff
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u₀ : EuclideanSpace ℝ ιu) :
    ssm.IsLocallyObservableAt x₀ u₀ ↔
      Matrix.IsObservable ssm.A (ssm.outputJacobianAt x₀ u₀ * ssm.C) := by
  rfl

/-- At an equilibrium `(x₀, u₀)` (`ssm.stateStep x₀ u₀ = x₀`), frozen-point local observability is
equivalent to trajectory-wise local observability along the constant input `fun _ ↦ u₀`. -/
theorem StructuredStateSpace.isLocallyObservableAt_iff_isLocallyObservableAlong_const
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    {x₀ : EuclideanSpace ℝ ιx} {u₀ : EuclideanSpace ℝ ιu}
    (heq : ssm.stateStep x₀ u₀ = x₀) :
    ssm.IsLocallyObservableAt x₀ u₀ ↔ ssm.IsLocallyObservableAlong x₀ (fun _ ↦ u₀) := by
  rw [StructuredStateSpace.isLocallyObservableAt_iff,
    Matrix.isObservable_iff_exists_posDef_observabilityGramian,
    StructuredStateSpace.isLocallyObservableAlong_iff]
  exact exists_congr fun N ↦ by
    rw [ssm.ltvObservabilityGramian_const_of_stateStep_eq heq N]

/-- Frozen-point local observability at an equilibrium `(x₀, u₀)` implies trajectory-wise local
observability along the constant input `fun _ ↦ u₀`. -/
theorem StructuredStateSpace.IsLocallyObservableAt.isLocallyObservableAlong_const
    {ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy}
    {x₀ : EuclideanSpace ℝ ιx} {u₀ : EuclideanSpace ℝ ιu}
    (h : ssm.IsLocallyObservableAt x₀ u₀) (heq : ssm.stateStep x₀ u₀ = x₀) :
    ssm.IsLocallyObservableAlong x₀ (fun _ ↦ u₀) := by
  exact (ssm.isLocallyObservableAt_iff_isLocallyObservableAlong_const heq).mp h

end LTVObservability

section LTVObservabilityIdentity

variable {ιx ιu ιuBar ιy : Type*}
variable [Fintype ιx] [DecidableEq ιx] [Fintype ιuBar] [DecidableEq ιuBar]
variable [Fintype ιy] [DecidableEq ιy]

/-- When the output scaffolding is the identity (`ssm.Sy = id`), the LTV observability Gramian
reduces to `Matrix.observabilityGramian ssm.A ssm.C N`. -/
theorem StructuredStateSpace.ltvObservabilityGramian_eq_observabilityGramian_of_Sy_eq_id
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (hSy : ssm.Sy = id) (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (N : ℕ) :
    ssm.ltvObservabilityGramian x₀ u N = Matrix.observabilityGramian ssm.A ssm.C N := by
  rw [StructuredStateSpace.ltvObservabilityGramian_def, Matrix.observabilityGramian_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [StructuredStateSpace.outputJacobianAt_def, hSy, fderivMatrix_id_eq_one, Matrix.one_mul]

end LTVObservabilityIdentity

end LTVGramians

/-! ### Strict Input-Lifting Counterexample for Local Controllability -/

section LiftingCounterexample

private noncomputable def firstCoordLiftCLM :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.of ![![(1 : ℝ)], ![(0 : ℝ)]]).toEuclideanLin.toContinuousLinearMap

private lemma firstCoordLiftCLM_apply_zero (u : EuclideanSpace ℝ (Fin 1)) :
    (firstCoordLiftCLM u).ofLp 0 = u.ofLp 0 := by
  simp [firstCoordLiftCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma firstCoordLiftCLM_apply_one (u : EuclideanSpace ℝ (Fin 1)) :
    (firstCoordLiftCLM u).ofLp 1 = 0 := by
  simp [firstCoordLiftCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Concrete SSM with strict input lifting ($n_u = 1 < n_{\bar{u}} = 2$, $n_x = 2$), controllable
recurrent unit $(A, B) = (0, I_2)$, and smooth $(1, 1)$-bi-Lipschitz input lifting
$\mathcal{S}_u(u) = (u_0, 0)$ whose differential dynamics is never controllable. -/
noncomputable def liftingCounterexampleSSM :
    StructuredStateSpace (Fin 2) (Fin 1) (Fin 2) (Fin 1) (Fin 1) where
  A := 0
  B := 1
  C := 0
  D := 0
  Su := firstCoordLiftCLM
  Sy := id

/-- State matrix of `liftingCounterexampleSSM`. -/
@[simp, grind =]
theorem liftingCounterexampleSSM_A : liftingCounterexampleSSM.A = 0 := by
  rfl

/-- Input matrix of `liftingCounterexampleSSM`. -/
@[simp, grind =]
theorem liftingCounterexampleSSM_B : liftingCounterexampleSSM.B = 1 := by
  rfl

/-- First coordinate of `liftingCounterexampleSSM.Su`. -/
@[simp, grind =]
theorem liftingCounterexampleSSM_Su_zero (u : EuclideanSpace ℝ (Fin 1)) :
    (liftingCounterexampleSSM.Su u).ofLp 0 = u.ofLp 0 := by
  exact firstCoordLiftCLM_apply_zero u

/-- Second coordinate of `liftingCounterexampleSSM.Su`. -/
@[simp, grind =]
theorem liftingCounterexampleSSM_Su_one (u : EuclideanSpace ℝ (Fin 1)) :
    (liftingCounterexampleSSM.Su u).ofLp 1 = 0 := by
  exact firstCoordLiftCLM_apply_one u

/-- Under strict input lifting ($n_u = 1 < n_{\bar{u}} = 2$), `liftingCounterexampleSSM` has a
controllable linear recurrent unit $(A, B)$ and a $C^\infty$, $(1, 1)$-bi-Lipschitz input lifting
$\mathcal{S}_u$ fixing $0$, yet fails both trajectory-wise and frozen-point local controllability
along every input. -/
theorem not_locallyControllable_lifting_counterexample :
    Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      Matrix.IsControllable liftingCounterexampleSSM.A liftingCounterexampleSSM.B ∧
      ContDiff ℝ (⊤ : ℕ∞) liftingCounterexampleSSM.Su ∧
      BiLipschitzWith 1 1 liftingCounterexampleSSM.Su ∧
      liftingCounterexampleSSM.Su 0 = 0 ∧
      (∀ u : ℕ → EuclideanSpace ℝ (Fin 1),
        ¬ liftingCounterexampleSSM.IsLocallyControllableAlong u) ∧
      (∀ u₀ : EuclideanSpace ℝ (Fin 1),
        ¬ liftingCounterexampleSSM.IsLocallyControllableAt u₀) := by
  have hnot_along : ∀ u : ℕ → EuclideanSpace ℝ (Fin 1),
      ¬ liftingCounterexampleSSM.IsLocallyControllableAlong u := by
    intro u ⟨N, hpos⟩
    let e₁ : Fin 2 → ℝ := ![0, 1]
    have he₁ : e₁ ≠ 0 := by
      intro h0
      have h10 : e₁ 1 = 0 := congrFun h0 1
      norm_num [e₁] at h10
    have hquad_pos := hpos.dotProduct_mulVec_pos he₁
    rw [star_trivial,
      StructuredStateSpace.dotProduct_ltvControllabilityGramian_mulVec] at hquad_pos
    have hzero :
        ∑ k ∈ Finset.range N,
          ((liftingCounterexampleSSM.inputJacobianAt (u k))ᵀ *ᵥ
            (liftingCounterexampleSSM.Bᵀ *ᵥ ((liftingCounterexampleSSM.Aᵀ ^ k) *ᵥ e₁))) ⬝ᵥ
          ((liftingCounterexampleSSM.inputJacobianAt (u k))ᵀ *ᵥ
            (liftingCounterexampleSSM.Bᵀ *ᵥ ((liftingCounterexampleSSM.Aᵀ ^ k) *ᵥ e₁))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hvec :
          (liftingCounterexampleSSM.inputJacobianAt (u k))ᵀ *ᵥ
            (liftingCounterexampleSSM.Bᵀ *ᵥ ((liftingCounterexampleSSM.Aᵀ ^ k) *ᵥ e₁)) = 0 := by
        ext i
        fin_cases i
        cases k with
        | zero =>
          have hJ1 : ∀ v : EuclideanSpace ℝ (Fin 1),
              (liftingCounterexampleSSM.inputJacobianAt (u 0) *ᵥ v.ofLp) 1 = 0 := by
            intro v
            rw [StructuredStateSpace.inputJacobianAt_def, fderivMatrix_mulVec]
            change (fderiv ℝ firstCoordLiftCLM (u 0) v).ofLp 1 = 0
            rw [firstCoordLiftCLM.fderiv]
            exact firstCoordLiftCLM_apply_one v
          have hcol : liftingCounterexampleSSM.inputJacobianAt (u 0) 1 0 = 0 := by
            simpa [Matrix.mulVec, dotProduct] using hJ1 (WithLp.toLp 2 ![1])
          simp [e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcol]
        | succ m =>
          simp [pow_succ]
      rw [hvec, dotProduct_zero]
    linarith
  refine ⟨by decide, ?_, firstCoordLiftCLM.contDiff, ?_, map_zero firstCoordLiftCLM,
    hnot_along, fun u₀ hctrl ↦ hnot_along _ hctrl.isLocallyControllableAlong_const⟩
  · rw [Matrix.isControllable_iff_exists_posDef_controllabilityGramian]
    refine ⟨1, ?_⟩
    have hgram :
        Matrix.controllabilityGramian liftingCounterexampleSSM.A liftingCounterexampleSSM.B 1 =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [liftingCounterexampleSSM_A, liftingCounterexampleSSM_B,
        Matrix.controllabilityGramian_succ, Matrix.controllabilityGramian_zero, zero_add,
        pow_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    rw [hgram]
    exact Matrix.PosDef.one
  · have hbl : BiLipschitzWith (Real.toNNReal (1 : ℝ)⁻¹) (Real.toNNReal (1 : ℝ))
        liftingCounterexampleSSM.Su := by
      rw [biLipschitzWith_iff_mul_norm_le zero_lt_one zero_le_one]
      intro x y
      have hnorm : ‖liftingCounterexampleSSM.Su x - liftingCounterexampleSSM.Su y‖ = ‖x - y‖ := by
        change ‖firstCoordLiftCLM x - firstCoordLiftCLM y‖ = ‖x - y‖
        rw [← map_sub]
        have hsq : ‖firstCoordLiftCLM (x - y)‖ ^ 2 = ‖x - y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Fin.sum_univ_one, firstCoordLiftCLM_apply_zero, firstCoordLiftCLM_apply_one]
          simp
        nlinarith [norm_nonneg (firstCoordLiftCLM (x - y)), norm_nonneg (x - y)]
      rw [hnorm, one_mul]
      exact ⟨le_rfl, le_rfl⟩
    simpa using hbl

end LiftingCounterexample

/-! ### Repaired Local Controllability Theorem and Gramian Sandwich -/

section LocalControllability

private lemma posDef_of_posDef_of_le {ι : Type*}
    {P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hle : P ≤ Q) : Q.PosDef := by
  simpa only [add_sub_cancel] using hP.add_posSemidef (Matrix.le_iff.mp hle)

private lemma mul_dotProduct_le_transpose_fderivMatrix_and_le
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    (hdim : Fintype.card ι₂ ≤ Fintype.card ι₁)
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν)
    {f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} {x : EuclideanSpace ℝ ι₁}
    (hf_diff : DifferentiableAt ℝ f x)
    (hf_bl : BiLipschitzWith (Real.toNNReal μ⁻¹) (Real.toNNReal ν) f)
    (w : ι₂ → ℝ) :
    μ ^ 2 * (w ⬝ᵥ w) ≤ ((fderivMatrix f x)ᵀ *ᵥ w) ⬝ᵥ ((fderivMatrix f x)ᵀ *ᵥ w) ∧
      ((fderivMatrix f x)ᵀ *ᵥ w) ⬝ᵥ ((fderivMatrix f x)ᵀ *ᵥ w) ≤ ν ^ 2 * (w ⬝ᵥ w) := by
  let L : EuclideanSpace ℝ ι₁ →ₗ[ℝ] EuclideanSpace ℝ ι₂ := (fderiv ℝ f x : _ →ₗ[ℝ] _)
  have hL_bounds : ∀ v, μ * ‖v‖ ≤ ‖L v‖ ∧ ‖L v‖ ≤ ν * ‖v‖ := fun v ↦
    mul_norm_le_fderiv_and_le_mul_norm hμ hν hf_diff hf_bl v
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ hv
    have h0 : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have hle := (hL_bounds (v₁ - v₂)).1
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hμ))
  have hL_surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank ℝ (LinearMap.range L) = Fintype.card ι₁ := by
      rw [LinearMap.finrank_range_of_inj hL_inj, finrank_euclideanSpace]
    have h2 : Module.finrank ℝ (LinearMap.range L) ≤ Fintype.card ι₂ := by
      simpa only [finrank_euclideanSpace] using Submodule.finrank_le (LinearMap.range L)
    rw [finrank_euclideanSpace]
    omega
  let wE : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 w
  let uStar : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 ((fderivMatrix f x)ᵀ *ᵥ w)
  have hadj : ∀ v : EuclideanSpace ℝ ι₁, inner ℝ wE (L v) = inner ℝ uStar v := by
    intro v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    have hLv : (L v).ofLp = fderivMatrix f x *ᵥ v.ofLp := (fderivMatrix_mulVec f x v).symm
    change (L v).ofLp ⬝ᵥ w = v.ofLp ⬝ᵥ ((fderivMatrix f x)ᵀ *ᵥ w)
    rw [hLv, dotProduct_comm, ← dotProduct_transpose_mulVec, dotProduct_comm]
  have hw_sq : w ⬝ᵥ w = ‖wE‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hu_sq : ((fderivMatrix f x)ᵀ *ᵥ w) ⬝ᵥ ((fderivMatrix f x)ᵀ *ᵥ w) = ‖uStar‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hw_sq, hu_sq]
  have hlow : μ * ‖wE‖ ≤ ‖uStar‖ := by
    obtain ⟨v, hv⟩ := hL_surj wE
    have hv_norm : μ * ‖v‖ ≤ ‖wE‖ := by simpa only [hv] using (hL_bounds v).1
    have hcs : ‖wE‖ ^ 2 ≤ ‖uStar‖ * ‖v‖ := by
      calc
        ‖wE‖ ^ 2 = inner ℝ wE wE := (real_inner_self_eq_norm_sq wE).symm
        _ = inner ℝ wE (L v) := by rw [hv]
        _ = inner ℝ uStar v := hadj v
        _ ≤ ‖uStar‖ * ‖v‖ := real_inner_le_norm uStar v
    have hmul : μ * ‖wE‖ ^ 2 ≤ ‖uStar‖ * ‖wE‖ := by
      calc
        μ * ‖wE‖ ^ 2 ≤ μ * (‖uStar‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs hμ.le
        _ = ‖uStar‖ * (μ * ‖v‖) := by ring
        _ ≤ ‖uStar‖ * ‖wE‖ := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg uStar)
    by_cases hw0 : ‖wE‖ = 0
    · simp [hw0]
    · have hw_pos : 0 < ‖wE‖ := lt_of_le_of_ne (norm_nonneg wE) (Ne.symm hw0)
      nlinarith
  have hhigh : ‖uStar‖ ≤ ν * ‖wE‖ := by
    have hcs : ‖uStar‖ ^ 2 ≤ ν * ‖wE‖ * ‖uStar‖ := by
      calc
        ‖uStar‖ ^ 2 = inner ℝ uStar uStar := (real_inner_self_eq_norm_sq uStar).symm
        _ = inner ℝ wE (L uStar) := (hadj uStar).symm
        _ ≤ ‖wE‖ * ‖L uStar‖ := real_inner_le_norm wE (L uStar)
        _ ≤ ‖wE‖ * (ν * ‖uStar‖) :=
          mul_le_mul_of_nonneg_left (hL_bounds uStar).2 (norm_nonneg wE)
        _ = ν * ‖wE‖ * ‖uStar‖ := by ring
    by_cases hu0 : ‖uStar‖ = 0
    · rw [hu0]
      exact mul_nonneg hν (norm_nonneg wE)
    · have hu_pos : 0 < ‖uStar‖ := lt_of_le_of_ne (norm_nonneg uStar) (Ne.symm hu0)
      nlinarith
  refine ⟨?_, ?_⟩
  · calc
      μ ^ 2 * ‖wE‖ ^ 2 = (μ * ‖wE‖) ^ 2 := by ring
      _ ≤ ‖uStar‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hμ.le (norm_nonneg wE)) hlow 2
  · calc
      ‖uStar‖ ^ 2 ≤ (ν * ‖wE‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg uStar) hhigh 2
      _ = ν ^ 2 * ‖wE‖ ^ 2 := by ring

section GeneralControllability

variable {ιx ιu ιuBar ιyBar ιy : Type*}
variable [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιuBar]

/-- Loewner sandwich for the $N$-step LTV controllability Gramian when
`Fintype.card ιuBar ≤ Fintype.card ιu` and $\mathcal{S}_u$ is $(\mu_u, \nu_u)$-bi-Lipschitz and
differentiable along the first $N$ steps of `u`:
$\mu_u^2 W_c(A, B, N) \preceq W_d(N) \preceq \nu_u^2 W_c(A, B, N)$. -/
theorem StructuredStateSpace.smul_le_ltvControllabilityGramian_and_le
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (hdim : Fintype.card ιuBar ≤ Fintype.card ιu)
    {μ_u ν_u : ℝ} (hμ : 0 < μ_u) (hμν : μ_u ≤ ν_u)
    (hSu_bl : BiLipschitzWith (Real.toNNReal μ_u⁻¹) (Real.toNNReal ν_u) ssm.Su)
    {u : ℕ → EuclideanSpace ℝ ιu} {N : ℕ}
    (hSu_diff : ∀ k < N, DifferentiableAt ℝ ssm.Su (u k)) :
    (μ_u ^ 2) • Matrix.controllabilityGramian ssm.A ssm.B N ≤
        ssm.ltvControllabilityGramian u N ∧
      ssm.ltvControllabilityGramian u N ≤
        (ν_u ^ 2) • Matrix.controllabilityGramian ssm.A ssm.B N := by
  have hν : 0 ≤ ν_u := hμ.le.trans hμν
  have hWc_herm : (Matrix.controllabilityGramian ssm.A ssm.B N).IsHermitian :=
    (Matrix.posSemidef_controllabilityGramian ssm.A ssm.B N).isHermitian
  have hWd_herm : (ssm.ltvControllabilityGramian u N).IsHermitian :=
    (ssm.posSemidef_ltvControllabilityGramian u N).isHermitian
  have hterm : ∀ k ∈ Finset.range N, ∀ x : ιx → ℝ,
      let w := ssm.Bᵀ *ᵥ ((ssm.Aᵀ ^ k) *ᵥ x)
      μ_u ^ 2 * (w ⬝ᵥ w) ≤
          ((ssm.inputJacobianAt (u k))ᵀ *ᵥ w) ⬝ᵥ ((ssm.inputJacobianAt (u k))ᵀ *ᵥ w) ∧
        ((ssm.inputJacobianAt (u k))ᵀ *ᵥ w) ⬝ᵥ ((ssm.inputJacobianAt (u k))ᵀ *ᵥ w) ≤
          ν_u ^ 2 * (w ⬝ᵥ w) := fun k hk x ↦
    mul_dotProduct_le_transpose_fderivMatrix_and_le hdim hμ hν
      (hSu_diff k (Finset.mem_range.mp hk)) hSu_bl _
  constructor
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hWd_herm.sub (hWc_herm.smul (IsSelfAdjoint.all _)), fun x ↦ ?_⟩
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    rw [Matrix.dotProduct_controllabilityGramian_mulVec,
      StructuredStateSpace.dotProduct_ltvControllabilityGramian_mulVec, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ (hterm k hk x).1
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hWc_herm.smul (IsSelfAdjoint.all _)).sub hWd_herm, fun x ↦ ?_⟩
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    rw [Matrix.dotProduct_controllabilityGramian_mulVec,
      StructuredStateSpace.dotProduct_ltvControllabilityGramian_mulVec, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ (hterm k hk x).2

/-- Under `Fintype.card ιuBar ≤ Fintype.card ιu`, controllability of `(ssm.A, ssm.B)` and
$(\mu_u, \nu_u)$-bi-Lipschitzness of $\mathcal{S}_u$ ensure that the $|n_x|$-step LTV
controllability Gramian is positive definite. -/
theorem StructuredStateSpace.posDef_ltvControllabilityGramian_card_of_isControllable
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (hdim : Fintype.card ιuBar ≤ Fintype.card ιu)
    (hctrl : Matrix.IsControllable ssm.A ssm.B)
    {μ_u ν_u : ℝ} (hμ : 0 < μ_u) (hμν : μ_u ≤ ν_u)
    (hSu_bl : BiLipschitzWith (Real.toNNReal μ_u⁻¹) (Real.toNNReal ν_u) ssm.Su)
    {u : ℕ → EuclideanSpace ℝ ιu}
    (hSu_diff : ∀ k < Fintype.card ιx, DifferentiableAt ℝ ssm.Su (u k)) :
    (ssm.ltvControllabilityGramian u (Fintype.card ιx)).PosDef := by
  have hWc : (Matrix.controllabilityGramian ssm.A ssm.B (Fintype.card ιx)).PosDef :=
    Matrix.isControllable_iff_posDef_controllabilityGramian_card.mp hctrl
  have hsand := ssm.smul_le_ltvControllabilityGramian_and_le hdim hμ hμν hSu_bl hSu_diff
  exact posDef_of_posDef_of_le (hWc.smul (sq_pos_of_pos hμ)) hsand.1

/-- Local controllability theorem for SSMs: if `Fintype.card ιuBar ≤ Fintype.card ιu`, the
recurrent unit `(ssm.A, ssm.B)` is controllable, and $\mathcal{S}_u$ is
$(\mu_u, \nu_u)$-bi-Lipschitz and differentiable along `u`, then `ssm` is locally controllable
along `u`. -/
theorem StructuredStateSpace.isLocallyControllableAlong_of_isControllable
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (hdim : Fintype.card ιuBar ≤ Fintype.card ιu)
    (hctrl : Matrix.IsControllable ssm.A ssm.B)
    {μ_u ν_u : ℝ} (hμ : 0 < μ_u) (hμν : μ_u ≤ ν_u)
    (hSu_bl : BiLipschitzWith (Real.toNNReal μ_u⁻¹) (Real.toNNReal ν_u) ssm.Su)
    {u : ℕ → EuclideanSpace ℝ ιu}
    (hSu_diff : ∀ k, DifferentiableAt ℝ ssm.Su (u k)) :
    ssm.IsLocallyControllableAlong u := by
  exact ⟨Fintype.card ιx, ssm.posDef_ltvControllabilityGramian_card_of_isControllable
    hdim hctrl hμ hμν hSu_bl fun k _ ↦ hSu_diff k⟩

/-- Frozen-point local controllability corollary: if `Fintype.card ιuBar ≤ Fintype.card ιu`,
`(ssm.A, ssm.B)` is controllable, and $\mathcal{S}_u$ is $(\mu_u, \nu_u)$-bi-Lipschitz and
differentiable at `u₀`, then `(ssm.A, ssm.B * ssm.inputJacobianAt u₀)` is controllable. -/
theorem StructuredStateSpace.isLocallyControllableAt_of_isControllable
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (hdim : Fintype.card ιuBar ≤ Fintype.card ιu)
    (hctrl : Matrix.IsControllable ssm.A ssm.B)
    {μ_u ν_u : ℝ} (hμ : 0 < μ_u) (hμν : μ_u ≤ ν_u)
    (hSu_bl : BiLipschitzWith (Real.toNNReal μ_u⁻¹) (Real.toNNReal ν_u) ssm.Su)
    {u₀ : EuclideanSpace ℝ ιu} (hSu_diff : DifferentiableAt ℝ ssm.Su u₀) :
    ssm.IsLocallyControllableAt u₀ := by
  exact (ssm.isLocallyControllableAt_iff_isLocallyControllableAlong_const u₀).mpr
    (ssm.isLocallyControllableAlong_of_isControllable hdim hctrl hμ hμν hSu_bl fun _ ↦ hSu_diff)

end GeneralControllability

section SquareScaffoldingControllability

variable {ιx ιu ιyBar ιy : Type*}
variable [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]

/-- Square-input-scaffolding specialization ($\iota_u = \iota_{\bar{u}}$): controllability of
`(ssm.A, ssm.B)` and $(\mu_u, \nu_u)$-bi-Lipschitzness of $\mathcal{S}_u$ imply local
controllability along every trajectory `u` at which $\mathcal{S}_u$ is differentiable. -/
theorem StructuredStateSpace.isLocallyControllableAlong_of_isControllable_sameDim
    (ssm : StructuredStateSpace ιx ιu ιu ιyBar ιy)
    (hctrl : Matrix.IsControllable ssm.A ssm.B)
    {μ_u ν_u : ℝ} (hμ : 0 < μ_u) (hμν : μ_u ≤ ν_u)
    (hSu_bl : BiLipschitzWith (Real.toNNReal μ_u⁻¹) (Real.toNNReal ν_u) ssm.Su)
    {u : ℕ → EuclideanSpace ℝ ιu}
    (hSu_diff : ∀ k, DifferentiableAt ℝ ssm.Su (u k)) :
    ssm.IsLocallyControllableAlong u := by
  exact ssm.isLocallyControllableAlong_of_isControllable le_rfl hctrl hμ hμν hSu_bl hSu_diff

end SquareScaffoldingControllability

end LocalControllability

/-! ### Local Observability Theorem and Gramian Sandwich -/

section LocalObservability

private lemma mul_dotProduct_le_fderivMatrix_and_le
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν)
    {f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} {z : EuclideanSpace ℝ ι₁}
    (hf_diff : DifferentiableAt ℝ f z)
    (hf_bl : BiLipschitzWith (Real.toNNReal μ⁻¹) (Real.toNNReal ν) f)
    (v : ι₁ → ℝ) :
    μ ^ 2 * (v ⬝ᵥ v) ≤ (fderivMatrix f z *ᵥ v) ⬝ᵥ (fderivMatrix f z *ᵥ v) ∧
      (fderivMatrix f z *ᵥ v) ⬝ᵥ (fderivMatrix f z *ᵥ v) ≤ ν ^ 2 * (v ⬝ᵥ v) := by
  let vE : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 v
  have hb := mul_norm_le_fderiv_and_le_mul_norm hμ hν hf_diff hf_bl vE
  have hv_sq : v ⬝ᵥ v = ‖vE‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hJv : fderivMatrix f z *ᵥ v = (fderiv ℝ f z vE).ofLp := fderivMatrix_mulVec f z vE
  have hJv_sq : (fderivMatrix f z *ᵥ v) ⬝ᵥ (fderivMatrix f z *ᵥ v) = ‖fderiv ℝ f z vE‖ ^ 2 := by
    rw [hJv, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hv_sq, hJv_sq]
  refine ⟨?_, ?_⟩
  · calc
      μ ^ 2 * ‖vE‖ ^ 2 = (μ * ‖vE‖) ^ 2 := by ring
      _ ≤ ‖fderiv ℝ f z vE‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hμ.le (norm_nonneg vE)) hb.1 2
  · calc
      ‖fderiv ℝ f z vE‖ ^ 2 ≤ (ν * ‖vE‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg (fderiv ℝ f z vE)) hb.2 2
      _ = ν ^ 2 * ‖vE‖ ^ 2 := by ring

variable {ιx ιu ιuBar ιyBar ιy : Type*}
variable [Fintype ιx] [DecidableEq ιx] [Fintype ιuBar] [DecidableEq ιuBar]
variable [Fintype ιyBar] [DecidableEq ιyBar] [Fintype ιy]

/-- Dimension-free Loewner sandwich for the $N$-step LTV observability Gramian when
$\mathcal{S}_y$ is $(\mu_y, \nu_y)$-bi-Lipschitz and differentiable along the pre-output
trajectory: $\mu_y^2 W_o(A, C, N) \preceq M_d(N) \preceq \nu_y^2 W_o(A, C, N)$. -/
theorem StructuredStateSpace.smul_le_ltvObservabilityGramian_and_le
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    {μ_y ν_y : ℝ} (hμ : 0 < μ_y) (hμν : μ_y ≤ ν_y)
    (hSy_bl : BiLipschitzWith (Real.toNNReal μ_y⁻¹) (Real.toNNReal ν_y) ssm.Sy)
    {x₀ : EuclideanSpace ℝ ιx} {u : ℕ → EuclideanSpace ℝ ιu} {N : ℕ}
    (hSy_diff : ∀ k < N,
      DifferentiableAt ℝ ssm.Sy (ssm.preOutputAt (ssm.stateTraj x₀ u k) (u k))) :
    (μ_y ^ 2) • Matrix.observabilityGramian ssm.A ssm.C N ≤
        ssm.ltvObservabilityGramian x₀ u N ∧
      ssm.ltvObservabilityGramian x₀ u N ≤
        (ν_y ^ 2) • Matrix.observabilityGramian ssm.A ssm.C N := by
  have hν : 0 ≤ ν_y := hμ.le.trans hμν
  have hWo_herm : (Matrix.observabilityGramian ssm.A ssm.C N).IsHermitian :=
    (Matrix.posSemidef_observabilityGramian ssm.A ssm.C N).isHermitian
  have hMd_herm : (ssm.ltvObservabilityGramian x₀ u N).IsHermitian :=
    (ssm.posSemidef_ltvObservabilityGramian x₀ u N).isHermitian
  have hterm : ∀ k ∈ Finset.range N, ∀ x : ιx → ℝ,
      let v := (ssm.C * ssm.A ^ k) *ᵥ x
      let J := ssm.outputJacobianAt (ssm.stateTraj x₀ u k) (u k)
      μ_y ^ 2 * (v ⬝ᵥ v) ≤ (J *ᵥ v) ⬝ᵥ (J *ᵥ v) ∧
        (J *ᵥ v) ⬝ᵥ (J *ᵥ v) ≤ ν_y ^ 2 * (v ⬝ᵥ v) := fun k hk x ↦
    mul_dotProduct_le_fderivMatrix_and_le hμ hν (hSy_diff k (Finset.mem_range.mp hk)) hSy_bl _
  constructor
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMd_herm.sub (hWo_herm.smul (IsSelfAdjoint.all _)), fun x ↦ ?_⟩
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    rw [Matrix.dotProduct_observabilityGramian_mulVec,
      StructuredStateSpace.dotProduct_ltvObservabilityGramian_mulVec, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ (hterm k hk x).1
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hWo_herm.smul (IsSelfAdjoint.all _)).sub hMd_herm, fun x ↦ ?_⟩
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    rw [Matrix.dotProduct_observabilityGramian_mulVec,
      StructuredStateSpace.dotProduct_ltvObservabilityGramian_mulVec, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ (hterm k hk x).2

/-- Observability of `(ssm.A, ssm.C)` and $(\mu_y, \nu_y)$-bi-Lipschitzness of $\mathcal{S}_y$
ensure that the $|n_x|$-step LTV observability Gramian is positive definite, with no dimension
restriction between $\iota_{\bar{y}}$ and $\iota_y$. -/
theorem StructuredStateSpace.posDef_ltvObservabilityGramian_card_of_isObservable
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (hobs : Matrix.IsObservable ssm.A ssm.C)
    {μ_y ν_y : ℝ} (hμ : 0 < μ_y) (hμν : μ_y ≤ ν_y)
    (hSy_bl : BiLipschitzWith (Real.toNNReal μ_y⁻¹) (Real.toNNReal ν_y) ssm.Sy)
    {x₀ : EuclideanSpace ℝ ιx} {u : ℕ → EuclideanSpace ℝ ιu}
    (hSy_diff : ∀ k < Fintype.card ιx,
      DifferentiableAt ℝ ssm.Sy (ssm.preOutputAt (ssm.stateTraj x₀ u k) (u k))) :
    (ssm.ltvObservabilityGramian x₀ u (Fintype.card ιx)).PosDef := by
  have hWo : (Matrix.observabilityGramian ssm.A ssm.C (Fintype.card ιx)).PosDef :=
    Matrix.isObservable_iff_posDef_observabilityGramian_card.mp hobs
  have hsand := ssm.smul_le_ltvObservabilityGramian_and_le hμ hμν hSy_bl hSy_diff
  exact posDef_of_posDef_of_le (hWo.smul (sq_pos_of_pos hμ)) hsand.1

/-- Local observability theorem for SSMs: if the recurrent unit `(ssm.A, ssm.C)` is observable and
$\mathcal{S}_y$ is $(\mu_y, \nu_y)$-bi-Lipschitz and differentiable along the pre-output
trajectory, then `ssm` is locally observable along `(x₀, u)`. -/
theorem StructuredStateSpace.isLocallyObservableAlong_of_isObservable
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (hobs : Matrix.IsObservable ssm.A ssm.C)
    {μ_y ν_y : ℝ} (hμ : 0 < μ_y) (hμν : μ_y ≤ ν_y)
    (hSy_bl : BiLipschitzWith (Real.toNNReal μ_y⁻¹) (Real.toNNReal ν_y) ssm.Sy)
    {x₀ : EuclideanSpace ℝ ιx} {u : ℕ → EuclideanSpace ℝ ιu}
    (hSy_diff : ∀ k, DifferentiableAt ℝ ssm.Sy (ssm.preOutputAt (ssm.stateTraj x₀ u k) (u k))) :
    ssm.IsLocallyObservableAlong x₀ u := by
  exact ⟨Fintype.card ιx, ssm.posDef_ltvObservabilityGramian_card_of_isObservable
    hobs hμ hμν hSy_bl fun k _ ↦ hSy_diff k⟩

/-- Frozen-point local observability corollary: at any operating point `(x₀, u₀)` where
$\mathcal{S}_y$ is differentiable at `ssm.preOutputAt x₀ u₀`, observability of `(ssm.A, ssm.C)`
and $(\mu_y, \nu_y)$-bi-Lipschitzness of $\mathcal{S}_y$ imply observability of
`(ssm.A, ssm.outputJacobianAt x₀ u₀ * ssm.C)`. -/
theorem StructuredStateSpace.isLocallyObservableAt_of_isObservable
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (hobs : Matrix.IsObservable ssm.A ssm.C)
    {μ_y ν_y : ℝ} (hμ : 0 < μ_y) (hμν : μ_y ≤ ν_y)
    (hSy_bl : BiLipschitzWith (Real.toNNReal μ_y⁻¹) (Real.toNNReal ν_y) ssm.Sy)
    {x₀ : EuclideanSpace ℝ ιx} {u₀ : EuclideanSpace ℝ ιu}
    (hSy_diff : DifferentiableAt ℝ ssm.Sy (ssm.preOutputAt x₀ u₀)) :
    ssm.IsLocallyObservableAt x₀ u₀ := by
  have hν : 0 ≤ ν_y := hμ.le.trans hμν
  rw [StructuredStateSpace.isLocallyObservableAt_iff,
    Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  refine Matrix.isObservable_iff_forall_eq_zero.mp hobs x fun k ↦ ?_
  have hJk := hx k
  rw [Matrix.mul_assoc, ← mulVec_mulVec] at hJk
  have hlow := (mul_dotProduct_le_fderivMatrix_and_le hμ hν hSy_diff hSy_bl
    ((ssm.C * ssm.A ^ k) *ᵥ x)).1
  rw [← StructuredStateSpace.outputJacobianAt_def, hJk, dotProduct_zero] at hlow
  have hnonpos : ((ssm.C * ssm.A ^ k) *ᵥ x) ⬝ᵥ ((ssm.C * ssm.A ^ k) *ᵥ x) ≤ 0 :=
    nonpos_of_mul_nonpos_right hlow (sq_pos_of_pos hμ)
  have hnonneg : 0 ≤ ((ssm.C * ssm.A ^ k) *ᵥ x) ⬝ᵥ ((ssm.C * ssm.A ^ k) *ᵥ x) := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg ((ssm.C * ssm.A ^ k) *ᵥ x)
  exact dotProduct_self_eq_zero.mp (le_antisymm hnonpos hnonneg)

end LocalObservability

end Papers.arxiv_2604_07069
