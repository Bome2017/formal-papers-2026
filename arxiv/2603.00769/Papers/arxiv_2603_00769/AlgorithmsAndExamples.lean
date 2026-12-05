module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiming Song, Jinda Yang, Yuran Yang,
   Jianhua Yuan, "An Inexact Alternating Direction Method of Multipliers for Constrained
   Parabolic Optimal Distributed Control Problems", arXiv:2603.00769,
   https://arxiv.org/abs/2603.00769. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2603_00769.InexactADMM

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inner CG Algorithm, Practical InADMM Implementation, Metrics, and Example 1

This module formalizes Section 4 of Song, Yang, Yang, and Yuan (`arXiv:2603.00769`):
- the linear operator $H^k = (1 + \beta_k) I + \gamma_d \bar{S}^* \bar{S}$ and right-hand side
  $d^k = \beta_k z^k + \lambda^k - \gamma_d \bar{S}^*(y_0 - y_d)$ rewriting
  $\sigma_k(u) = H^k u - d^k$ (Section 4.1);
- Algorithm 1 (`alg: inner CG`): the conjugate gradient method on Hilbert space $U$ for
  $H^k u = d^k$, its residual/search-direction conjugacy and orthogonality invariants, connection to
  `Matrix.cgIterate` / Chebyshev energy contraction on Euclidean space, and finite termination on
  finite-dimensional $U$ (delivering $u^{k+1} \in \Theta_k$);
- Algorithm 2 (`alg: InADMM`): the full InADMM loop driven by Algorithm 1 and adaptive $\beta_k$
  schedules, yielding an `IsInexactAdmmTraj` covered by Theorems 2 and 3;
- Section 4.2 performance metrics (`SRD`, `Obj`, `PR`, `DR`, and stopping criterion);
- Section 4.3 Example 1 manufactured solution PDE/adjoint/box verification (documenting the
  swapped $\min/\max$ typo in eq. (4.3)) and a concrete non-degenerate joint non-vacuity witness
  on $L^2(\mathrm{Fin}\ 2, \mathrm{count})$ satisfying all standing assumptions simultaneously.

## Main declarations

- **Linear subproblem operator $H^k$ and RHS $d^k$ (Section 4.1)**:
  `Papers.«arxiv-2603.00769».subproblemOp`, `Papers.«arxiv-2603.00769».subproblemRhs`,
  `Papers.«arxiv-2603.00769».inexactResidual_eq_subproblemOp_sub`,
  `Papers.«arxiv-2603.00769».isSelfAdjoint_subproblemOp`,
  `Papers.«arxiv-2603.00769».inner_subproblemOp_ge`,
  `Papers.«arxiv-2603.00769».opNorm_subproblemOp_le`.
- **Algorithm 1 (`alg: inner CG`) and Algorithm 2 (`alg: InADMM`)**:
  `Papers.«arxiv-2603.00769».CGState`, `Papers.«arxiv-2603.00769».cgStep`,
  `Papers.«arxiv-2603.00769».cgSeq`,
  `Papers.«arxiv-2603.00769».cgSeq_residual_eq`,
  `Papers.«arxiv-2603.00769».cgSeq_orthog_conjugate`,
  `Papers.«arxiv-2603.00769».exists_cgSeq_residual_zero_of_finiteDimensional`,
  `Papers.«arxiv-2603.00769».exists_cgSeq_mem_inexactSolutionSet_of_finiteDimensional`,
  `Papers.«arxiv-2603.00769».subproblemMatrix`,
  `Papers.«arxiv-2603.00769».subproblemMatrix_posDef`,
  `Papers.«arxiv-2603.00769».subproblemMatrix_cgIterate_chebyshev`,
  `Papers.«arxiv-2603.00769».inADMMTrajOfInnerSolver`,
  `Papers.«arxiv-2603.00769».inADMMTrajOfInnerSolver_isInexactAdmmTraj`.
- **Section 4.2 performance metrics and Section 4.3 Example 1 + joint witness**:
  `Papers.«arxiv-2603.00769».stateRelDist`, `Papers.«arxiv-2603.00769».objectiveVal`,
  `Papers.«arxiv-2603.00769».primalResidual`, `Papers.«arxiv-2603.00769».dualResidual`,
  `Papers.«arxiv-2603.00769».stoppingCriterionHolds`,
  `Papers.«arxiv-2603.00769».example1_manufactured_identities`,
  `Papers.«arxiv-2603.00769».exists_joint_nondegenerate_inexactAdmm_witness`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2603.00769`):
- Section 4.1 (`\label{sec:implementation}`): `subproblemOp`, `subproblemRhs`,
  `inexactResidual_eq_subproblemOp_sub`, `isSelfAdjoint_subproblemOp`, `inner_subproblemOp_ge`.
- Algorithm 1 (`\label{alg: inner CG}`): `CGState`, `cgStep`, `cgSeq`, `cgSeq_residual_eq`,
  `cgSeq_orthog_conjugate`, `exists_cgSeq_residual_zero_of_finiteDimensional`,
  `exists_cgSeq_mem_inexactSolutionSet_of_finiteDimensional`,
  `subproblemMatrix_posDef`, `subproblemMatrix_cgIterate_chebyshev`.
- Algorithm 2 (`\label{alg: InADMM}`) and eq. `\label{eq:update of beta}`:
  `inADMMTrajOfInnerSolver`, `inADMMTrajOfInnerSolver_isInexactAdmmTraj`, together with
  `isPenaltySchedule_of_adaptiveBetaStep`.
- Section 4.2 (`\label{sec:experiment settings}`): `stateRelDist`, `objectiveVal`,
  `primalResidual`, `dualResidual`, `stoppingCriterionHolds`.
- Section 4.3 (`\label{sec:smooth case}`, Example 1): `example1_manufactured_identities`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2603_00769

/-! ### 1. Linear subproblem operator $H^k$, right-hand side $d^k$, and finite-dim Chebyshev -/

section SubproblemOperator

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Linear operator $H^k = (1 + \beta_k) I + \gamma_d \bar{S}^* \bar{S} \in \mathcal{L}(U, U)$
for the $u$-subproblem linear system $H^k u = d^k$ in Section 4.1. -/
noncomputable def subproblemOp (SBar : U →L[ℝ] Y) (γ_d β_k : ℝ) : U →L[ℝ] U :=
  (1 + β_k) • ContinuousLinearMap.id ℝ U + γ_d • (SBar.adjoint.comp SBar)

lemma subproblemOp_def (SBar : U →L[ℝ] Y) (γ_d β_k : ℝ) :
    subproblemOp SBar γ_d β_k =
      (1 + β_k) • ContinuousLinearMap.id ℝ U + γ_d • (SBar.adjoint.comp SBar) := rfl

@[simp, grind =]
lemma subproblemOp_apply (SBar : U →L[ℝ] Y) (γ_d β_k : ℝ) (u : U) :
    subproblemOp SBar γ_d β_k u = (1 + β_k) • u + γ_d • SBar.adjoint (SBar u) := rfl

/-- Right-hand side $d^k = \beta_k z^k + \lambda^k - \gamma_d \bar{S}^*(y_0 - y_d)$ for the
$u$-subproblem linear system $H^k u = d^k$ in Section 4.1. -/
noncomputable def subproblemRhs (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d β_k : ℝ)
    (zPrev lamPrev : U) : U :=
  β_k • zPrev + lamPrev - γ_d • SBar.adjoint (y₀ - y_d)

lemma subproblemRhs_def (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d β_k : ℝ)
    (zPrev lamPrev : U) :
    subproblemRhs SBar y₀ y_d γ_d β_k zPrev lamPrev =
      β_k • zPrev + lamPrev - γ_d • SBar.adjoint (y₀ - y_d) := rfl

/-- Exact algebraic equivalence $\sigma_k(u) = H^k u - d^k$ on $L^2(\mu)$. -/
theorem inexactResidual_eq_subproblemOp_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y) (γ_d β_k : ℝ) (zPrev lamPrev u : Lp ℝ 2 μ) :
    inexactResidual SBar y₀ y_d γ_d β_k zPrev lamPrev u =
      subproblemOp SBar γ_d β_k u - subproblemRhs SBar y₀ y_d γ_d β_k zPrev lamPrev := by
  rw [inexactResidual_eq_explicit, subproblemOp_apply, subproblemRhs_def]
  have harg : y₀ + SBar u - y_d = SBar u + (y₀ - y_d) := by abel
  rw [harg, map_add, smul_add]
  abel

/-- `subproblemOp SBar γ_d β_k` is symmetric (self-adjoint):
$\langle H^k u, v \rangle = \langle u, H^k v \rangle$. -/
theorem isSelfAdjoint_subproblemOp (SBar : U →L[ℝ] Y) (γ_d β_k : ℝ) (u v : U) :
    ⟪subproblemOp SBar γ_d β_k u, v⟫_ℝ = ⟪u, subproblemOp SBar γ_d β_k v⟫_ℝ := by
  simp only [subproblemOp_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm v u]

/-- Coercivity (positive definiteness) of $H^k$ for $0 \le \gamma_d$:
$(1 + \beta_k) \|u\|^2 \le \langle H^k u, u \rangle$. -/
theorem inner_subproblemOp_ge (SBar : U →L[ℝ] Y) {γ_d : ℝ} (hγd : 0 ≤ γ_d) (β_k : ℝ) (u : U) :
    (1 + β_k) * ‖u‖ ^ 2 ≤ ⟪subproblemOp SBar γ_d β_k u, u⟫_ℝ := by
  simp only [subproblemOp_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_left]
  linarith [mul_nonneg hγd (sq_nonneg ‖SBar u‖)]

/-- Operator-norm upper bound for $H^k$ when $0 \le \gamma_d$ and $-1 \le \beta_k$:
$\|H^k u\| \le (1 + \beta_k + \gamma_d \|\bar{S}\|^2) \|u\|$. -/
theorem norm_subproblemOp_apply_le (SBar : U →L[ℝ] Y) {γ_d : ℝ} (hγd : 0 ≤ γ_d)
    {β_k : ℝ} (hβ : -1 ≤ β_k) (u : U) :
    ‖subproblemOp SBar γ_d β_k u‖ ≤ (1 + β_k + γ_d * ‖SBar‖ ^ 2) * ‖u‖ := by
  rw [subproblemOp_apply]
  have h1 : ‖(1 + β_k) • u‖ = (1 + β_k) * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have h2 : ‖γ_d • SBar.adjoint (SBar u)‖ ≤ (γ_d * ‖SBar‖ ^ 2) * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg hγd]
    have ha : ‖SBar.adjoint (SBar u)‖ ≤ ‖SBar‖ * ‖SBar u‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using SBar.adjoint.le_opNorm (SBar u)
    have hb : ‖SBar u‖ ≤ ‖SBar‖ * ‖u‖ := SBar.le_opNorm u
    have hc : ‖SBar.adjoint (SBar u)‖ ≤ ‖SBar‖ ^ 2 * ‖u‖ := by
      calc
        ‖SBar.adjoint (SBar u)‖ ≤ ‖SBar‖ * ‖SBar u‖ := ha
        _ ≤ ‖SBar‖ * (‖SBar‖ * ‖u‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ = ‖SBar‖ ^ 2 * ‖u‖ := by ring
    calc
      γ_d * ‖SBar.adjoint (SBar u)‖ ≤ γ_d * (‖SBar‖ ^ 2 * ‖u‖) :=
        mul_le_mul_of_nonneg_left hc hγd
      _ = (γ_d * ‖SBar‖ ^ 2) * ‖u‖ := by ring
  calc
    ‖(1 + β_k) • u + γ_d • SBar.adjoint (SBar u)‖
        ≤ ‖(1 + β_k) • u‖ + ‖γ_d • SBar.adjoint (SBar u)‖ := norm_add_le _ _
    _ ≤ (1 + β_k) * ‖u‖ + (γ_d * ‖SBar‖ ^ 2) * ‖u‖ := by linarith
    _ = (1 + β_k + γ_d * ‖SBar‖ ^ 2) * ‖u‖ := by ring

/-- Operator norm bound $\|H^k\| \le 1 + \beta_k + \gamma_d \|\bar{S}\|^2$. -/
theorem opNorm_subproblemOp_le (SBar : U →L[ℝ] Y) {γ_d : ℝ} (hγd : 0 ≤ γ_d)
    {β_k : ℝ} (hβ : -1 ≤ β_k) :
    ‖subproblemOp SBar γ_d β_k‖ ≤ 1 + β_k + γ_d * ‖SBar‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by nlinarith [sq_nonneg ‖SBar‖]) fun u ↦ ?_
  exact norm_subproblemOp_apply_le SBar hγd hβ u

end SubproblemOperator

section MatrixCGConnection

/-- Matrix representation of $H^k = (1 + \beta_k) I + \gamma_d \bar{S}^* \bar{S}$ on a finite
Euclidean space `EuclideanSpace ℝ I` via `Matrix.toEuclideanLin.symm`. -/
noncomputable def subproblemMatrix {I Y : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (SBar : EuclideanSpace ℝ I →L[ℝ] Y) (γ_d β_k : ℝ) : Matrix I I ℝ :=
  Matrix.toEuclideanLin.symm (subproblemOp SBar γ_d β_k).toLinearMap

lemma subproblemMatrix_toEuclideanLin {I Y : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (SBar : EuclideanSpace ℝ I →L[ℝ] Y) (γ_d β_k : ℝ) (v : EuclideanSpace ℝ I) :
    (subproblemMatrix SBar γ_d β_k).toEuclideanLin v = subproblemOp SBar γ_d β_k v := by
  dsimp only [subproblemMatrix]
  rw [Matrix.toEuclideanLin.apply_symm_apply]
  rfl

/-- For $0 \le \gamma_d$ and $0 < \beta_k$, the discrete subproblem matrix
`subproblemMatrix SBar γ_d β_k` is symmetric positive definite (`Matrix.PosDef`). -/
theorem subproblemMatrix_posDef {I Y : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (SBar : EuclideanSpace ℝ I →L[ℝ] Y) {γ_d β_k : ℝ} (hγd : 0 ≤ γ_d) (hβk : 0 < β_k) :
    (subproblemMatrix SBar γ_d β_k).PosDef := by
  have hsymm : (subproblemMatrix SBar γ_d β_k).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have hij := isSelfAdjoint_subproblemOp SBar γ_d β_k
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
    have hL : ⟪subproblemOp SBar γ_d β_k (EuclideanSpace.single j (1 : ℝ)),
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ = subproblemMatrix SBar γ_d β_k i j := by
      rw [← subproblemMatrix_toEuclideanLin]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_single_right]
    have hR : ⟪EuclideanSpace.single j (1 : ℝ),
        subproblemOp SBar γ_d β_k (EuclideanSpace.single i (1 : ℝ))⟫_ℝ =
        subproblemMatrix SBar γ_d β_k j i := by
      rw [← subproblemMatrix_toEuclideanLin]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_single_left]
    linarith
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  let x_lp : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i ↦ x i)
  have hx_lp : x_lp ≠ 0 := fun h ↦ hx <| by
    ext i
    have hi := congr_fun (congr_arg WithLp.ofLp h) i
    simpa [x_lp] using hi
  have hpos : 0 < (1 + β_k) * ‖x_lp‖ ^ 2 :=
    mul_pos (by linarith) (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hx_lp))
  have hcoerc := inner_subproblemOp_ge SBar hγd β_k x_lp
  rw [← subproblemMatrix_toEuclideanLin] at hcoerc
  have hinner_eq : ⟪(subproblemMatrix SBar γ_d β_k).toEuclideanLin x_lp, x_lp⟫_ℝ =
      x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * subproblemMatrix SBar γ_d β_k i j * xj := by
    rw [real_inner_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct, Matrix.mulVec, star_trivial, x_lp]
    rw [Finsupp.sum_fintype _ _ (fun i ↦ by
      rw [Finsupp.sum_fintype _ _ (fun j ↦ by simp)]
      simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun j ↦ by simp), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change subproblemMatrix SBar γ_d β_k i j * x j * x i =
      x i * subproblemMatrix SBar γ_d β_k i j * x j
    ring
  rw [← hinner_eq]
  exact lt_of_lt_of_le hpos hcoerc

/-- Chebyshev CG energy-norm convergence bound from
`Matrix.energyNorm_cgIterate_sub_le_l2CondNumber` applied to the positive-definite discrete
subproblem matrix `A = subproblemMatrix SBar γ_d β_k`. -/
theorem subproblemMatrix_cgIterate_chebyshev {I Y : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (SBar : EuclideanSpace ℝ I →L[ℝ] Y) {γ_d β_k : ℝ} (hγd : 0 ≤ γ_d) (hβk : 0 < β_k)
    (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    let A := subproblemMatrix SBar γ_d β_k
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.cgIterate b x₀ m - x_star) ≤
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ m *
        A.energyNorm (x₀ - x_star) :=
  Matrix.energyNorm_cgIterate_sub_le_l2CondNumber (subproblemMatrix_posDef SBar hγd hβk) b x₀ m

end MatrixCGConnection

/-! ### 3. Algorithm 1 (Hilbert Conjugate Gradient) invariants and finite termination -/

section ConjugateGradientAlgorithm

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- State triple $(u^{(m)}, r^{(m)}, q^{(m)})$ of Algorithm 1 (`alg: inner CG`). -/
structure CGState (U : Type*) where
  /-- Current iterate $u^{(m)}$. -/
  u : U
  /-- Current residual $r^{(m)} = d - H u^{(m)}$. -/
  r : U
  /-- Current conjugate search direction $q^{(m)}$. -/
  q : U

/-- One step of Algorithm 1 (`alg: inner CG`) for solving $H u = d$:
1. $\alpha_m = \langle r^{(m)}, q^{(m)} \rangle / \langle H q^{(m)}, q^{(m)} \rangle$,
2. $u^{(m+1)} = u^{(m)} + \alpha_m q^{(m)}$,
3. $r^{(m+1)} = r^{(m)} - \alpha_m H q^{(m)}$,
4. $\rho_m = \|r^{(m+1)}\|^2 / \|r^{(m)}\|^2$ and $q^{(m+1)} = r^{(m+1)} + \rho_m q^{(m)}$.
When $r^{(m)} = 0$ or $\langle H q^{(m)}, q^{(m)} \rangle = 0$, the step freezes cleanly at
$(u^{(m)}, 0, 0)$. -/
noncomputable def cgStep (H : U →L[ℝ] U) (s : CGState U) : CGState U := by
  classical
  exact if s.r = 0 ∨ ⟪H s.q, s.q⟫_ℝ = 0 then ⟨s.u, 0, 0⟩
  else
    let α := ⟪s.r, s.q⟫_ℝ / ⟪H s.q, s.q⟫_ℝ
    let u' := s.u + α • s.q
    let r' := s.r - α • H s.q
    let ρ := ⟪r', r'⟫_ℝ / ⟪s.r, s.r⟫_ℝ
    let q' := r' + ρ • s.q
    ⟨u', r', q'⟩

/-- Full iterate sequence `m ↦ CGState U` produced by Algorithm 1 from $u^{(0)}$ with
$r^{(0)} = q^{(0)} = d - H u^{(0)}$. -/
noncomputable def cgSeq (H : U →L[ℝ] U) (d u₀ : U) : ℕ → CGState U
  | 0 => ⟨u₀, d - H u₀, d - H u₀⟩
  | m + 1 => cgStep H (cgSeq H d u₀ m)

@[simp, grind =]
lemma cgSeq_zero (H : U →L[ℝ] U) (d u₀ : U) :
    cgSeq H d u₀ 0 = ⟨u₀, d - H u₀, d - H u₀⟩ := rfl

lemma cgSeq_succ (H : U →L[ℝ] U) (d u₀ : U) (m : ℕ) :
    cgSeq H d u₀ (m + 1) = cgStep H (cgSeq H d u₀ m) := rfl

private lemma cgSeq_invariant_all (H : U →L[ℝ] U) (hsymm : ∀ u v : U, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    {μ_op : ℝ} (hμ : 0 < μ_op) (hcoercive : ∀ x : U, μ_op * ‖x‖ ^ 2 ≤ ⟪H x, x⟫_ℝ) (d u₀ : U) :
    ∀ m : ℕ,
      (cgSeq H d u₀ m).r = d - H (cgSeq H d u₀ m).u ∧
      (∀ i < m, (cgSeq H d u₀ i).r = 0 → (cgSeq H d u₀ m).r = 0) ∧
      ((cgSeq H d u₀ m).r = 0 → (cgSeq H d u₀ m).q = 0) ∧
      (∀ i < m, ⟪(cgSeq H d u₀ m).r, (cgSeq H d u₀ i).r⟫_ℝ = 0) ∧
      (∀ i < m, ⟪H (cgSeq H d u₀ m).q, (cgSeq H d u₀ i).q⟫_ℝ = 0) ∧
      (∀ i < m, ⟪(cgSeq H d u₀ m).r, (cgSeq H d u₀ i).q⟫_ℝ = 0) ∧
      (⟪(cgSeq H d u₀ m).r, (cgSeq H d u₀ m).q⟫_ℝ =
        ⟪(cgSeq H d u₀ m).r, (cgSeq H d u₀ m).r⟫_ℝ) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun h ↦ h,
        fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
        fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, rfl⟩
    | succ m =>
      have ihm := ih m (Nat.lt_succ_self m)
      rcases ihm with ⟨hr_eq, hr_mono, hr0_q0, hrr_orth, hqq_orth, hrq_orth, hrq_self⟩
      set sm := cgSeq H d u₀ m
      have hq0_iff : ⟪H sm.q, sm.q⟫_ℝ = 0 ↔ sm.q = 0 := by
        constructor
        · intro h
          have hsq : μ_op * ‖sm.q‖ ^ 2 ≤ 0 := by linarith [hcoercive sm.q]
          have hle : ‖sm.q‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hμ
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
        · intro h; rw [h, map_zero, inner_zero_left]
      have hstop_iff : (sm.r = 0 ∨ ⟪H sm.q, sm.q⟫_ℝ = 0) ↔ sm.r = 0 := by
        constructor
        · rintro (hr | hq)
          · exact hr
          · have hq0 := hq0_iff.mp hq
            have hr0 : ⟪sm.r, sm.r⟫_ℝ = 0 := by
              rw [← hrq_self, hq0, inner_zero_right]
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rwa [← real_inner_self_eq_norm_sq]))
        · intro hr; exact Or.inl hr
      by_cases hr0 : sm.r = 0
      · have hstop : sm.r = 0 ∨ ⟪H sm.q, sm.q⟫_ℝ = 0 := Or.inl hr0
        have hstep_eq : cgSeq H d u₀ (m + 1) = ⟨sm.u, 0, 0⟩ := by
          rw [cgSeq_succ, cgStep]
          exact ite_eq_left_iff.mpr fun nh ↦ absurd hstop nh
        rw [hstep_eq]
        refine ⟨by dsimp only; rw [← hr_eq, hr0], fun _ _ _ ↦ rfl, fun _ ↦ rfl,
          fun i _ ↦ by simp, fun i _ ↦ by simp, fun i _ ↦ by simp, by simp⟩
      · have hstop_neg : ¬ (sm.r = 0 ∨ ⟪H sm.q, sm.q⟫_ℝ = 0) := mt hstop_iff.mp hr0
        have hHq_ne : ⟪H sm.q, sm.q⟫_ℝ ≠ 0 := fun h ↦ hstop_neg (Or.inr h)
        have hrr_ne : ⟪sm.r, sm.r⟫_ℝ ≠ 0 := by
          rw [real_inner_self_eq_norm_sq]
          exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hr0)
        set α := ⟪sm.r, sm.q⟫_ℝ / ⟪H sm.q, sm.q⟫_ℝ
        set r' := sm.r - α • H sm.q
        set ρ := ⟪r', r'⟫_ℝ / ⟪sm.r, sm.r⟫_ℝ
        set q' := r' + ρ • sm.q
        have hstep_eq : cgSeq H d u₀ (m + 1) = ⟨sm.u + α • sm.q, r', q'⟩ := by
          rw [cgSeq_succ, cgStep]
          exact ite_eq_right_iff.mpr fun ph ↦ absurd ph hstop_neg
        have hr_ne_lt : ∀ i < m, (cgSeq H d u₀ i).r ≠ 0 := fun i him hi0 ↦
          hr0 (hr_mono i him hi0)
        have hr'_eq : r' = d - H (sm.u + α • sm.q) := by
          dsimp only [r']; rw [map_add, map_smul, hr_eq]; abel
        have hr'_orth_q : ∀ i < m + 1, ⟪r', (cgSeq H d u₀ i).q⟫_ℝ = 0 := by
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
          · have hqi_mem : ⟪H sm.q, (cgSeq H d u₀ i).q⟫_ℝ = 0 := hqq_orth i him
            dsimp only [r']
            rw [inner_sub_left, real_inner_smul_left, hqi_mem, mul_zero, sub_zero]
            exact hrq_orth i him
          · dsimp only [r', α]
            change ⟪sm.r - (⟪sm.r, sm.q⟫_ℝ / ⟪H sm.q, sm.q⟫_ℝ) • H sm.q, sm.q⟫_ℝ = 0
            rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hHq_ne, sub_self]
        have hr'_orth_r : ∀ i < m + 1, ⟪r', (cgSeq H d u₀ i).r⟫_ℝ = 0 := by
          intro i hi
          cases i with
          | zero =>
            have h0 : (cgSeq H d u₀ 0).r = (cgSeq H d u₀ 0).q := rfl
            rw [h0]
            exact hr'_orth_q 0 (Nat.zero_lt_succ m)
          | succ j =>
            have hj : j < m := Nat.lt_of_succ_lt_succ hi
            have hj_ih := ih j (hj.trans (Nat.lt_succ_self m))
            have hstop_j : ¬ ((cgSeq H d u₀ j).r = 0 ∨
                ⟪H (cgSeq H d u₀ j).q, (cgSeq H d u₀ j).q⟫_ℝ = 0) := by
              intro h
              rcases h with hjr | hjq
              · exact hr_ne_lt j hj hjr
              · have hsq : μ_op * ‖(cgSeq H d u₀ j).q‖ ^ 2 ≤ 0 := by
                  linarith [hcoercive (cgSeq H d u₀ j).q]
                have hq_zero : (cgSeq H d u₀ j).q = 0 := by
                  have hle : ‖(cgSeq H d u₀ j).q‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hμ
                  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
                have hrj_zero : ⟪(cgSeq H d u₀ j).r, (cgSeq H d u₀ j).r⟫_ℝ = 0 := by
                  rw [← hj_ih.2.2.2.2.2.2, hq_zero, inner_zero_right]
                exact hr_ne_lt j hj
                  (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rwa [← real_inner_self_eq_norm_sq])))
            set sj := cgSeq H d u₀ j
            set αj := ⟪sj.r, sj.q⟫_ℝ / ⟪H sj.q, sj.q⟫_ℝ
            set rj' := sj.r - αj • H sj.q
            set ρj := ⟪rj', rj'⟫_ℝ / ⟪sj.r, sj.r⟫_ℝ
            have hstep_j : cgSeq H d u₀ (j + 1) = ⟨sj.u + αj • sj.q, rj', rj' + ρj • sj.q⟩ := by
              rw [cgSeq_succ, cgStep]
              exact ite_eq_right_iff.mpr fun ph ↦ absurd ph hstop_j
            have hqj1 : (cgSeq H d u₀ (j + 1)).q = (cgSeq H d u₀ (j + 1)).r + ρj • sj.q := by
              rw [hstep_j]
            have h1 := hr'_orth_q (j + 1) hi
            have h2 := hr'_orth_q j (hj.trans (Nat.lt_succ_self m))
            rw [hqj1, inner_add_right, real_inner_smul_right, h2, mul_zero, add_zero] at h1
            exact h1
        have hHq'_orth_q : ∀ i < m + 1, ⟪H q', (cgSeq H d u₀ i).q⟫_ℝ = 0 := by
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | heq
          · have hqi_symm : ⟪H r', (cgSeq H d u₀ i).q⟫_ℝ = ⟪r', H (cgSeq H d u₀ i).q⟫_ℝ :=
              hsymm r' (cgSeq H d u₀ i).q
            have hi_ih := ih i (him.trans (Nat.lt_succ_self m))
            have hqi_next_stop : ¬ ((cgSeq H d u₀ i).r = 0 ∨
                ⟪H (cgSeq H d u₀ i).q, (cgSeq H d u₀ i).q⟫_ℝ = 0) := by
              intro h
              rcases h with hir | hiq
              · exact hr_ne_lt i him hir
              · have hsq : μ_op * ‖(cgSeq H d u₀ i).q‖ ^ 2 ≤ 0 := by
                  linarith [hcoercive (cgSeq H d u₀ i).q]
                have hq_zero : (cgSeq H d u₀ i).q = 0 := by
                  have hle : ‖(cgSeq H d u₀ i).q‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hμ
                  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
                have hri_zero : ⟪(cgSeq H d u₀ i).r, (cgSeq H d u₀ i).r⟫_ℝ = 0 := by
                  rw [← hi_ih.2.2.2.2.2.2, hq_zero, inner_zero_right]
                exact hr_ne_lt i him
                  (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rwa [← real_inner_self_eq_norm_sq])))
            have hαi_ne : ⟪(cgSeq H d u₀ i).r, (cgSeq H d u₀ i).q⟫_ℝ /
                ⟪H (cgSeq H d u₀ i).q, (cgSeq H d u₀ i).q⟫_ℝ ≠ 0 := by
              have hnum_ne : ⟪(cgSeq H d u₀ i).r, (cgSeq H d u₀ i).q⟫_ℝ ≠ 0 := by
                rw [hi_ih.2.2.2.2.2.2, real_inner_self_eq_norm_sq]
                exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hr_ne_lt i him))
              have hden_ne : ⟪H (cgSeq H d u₀ i).q, (cgSeq H d u₀ i).q⟫_ℝ ≠ 0 :=
                fun h ↦ hqi_next_stop (Or.inr h)
              exact div_ne_zero hnum_ne hden_ne
            have hr_succ : (cgSeq H d u₀ (i + 1)).r = (cgSeq H d u₀ i).r -
                (⟪(cgSeq H d u₀ i).r, (cgSeq H d u₀ i).q⟫_ℝ /
                  ⟪H (cgSeq H d u₀ i).q, (cgSeq H d u₀ i).q⟫_ℝ) • H (cgSeq H d u₀ i).q := by
              rw [cgSeq_succ, cgStep]
              have hstep_i : cgStep H (cgSeq H d u₀ i) = _ :=
                ite_eq_right_iff.mpr fun ph ↦ absurd ph hqi_next_stop
              exact congr_arg CGState.r hstep_i
            have hHq_span : ⟪r', H (cgSeq H d u₀ i).q⟫_ℝ = 0 := by
              set αi := ⟪(cgSeq H d u₀ i).r, (cgSeq H d u₀ i).q⟫_ℝ /
                ⟪H (cgSeq H d u₀ i).q, (cgSeq H d u₀ i).q⟫_ℝ
              have hsub : αi • H (cgSeq H d u₀ i).q =
                  (cgSeq H d u₀ i).r - (cgSeq H d u₀ (i + 1)).r := by
                rw [hr_succ]; abel
              have hinner_scaled : αi * ⟪r', H (cgSeq H d u₀ i).q⟫_ℝ =
                  ⟪r', (cgSeq H d u₀ i).r - (cgSeq H d u₀ (i + 1)).r⟫_ℝ := by
                rw [← real_inner_smul_right, hsub]
              rw [inner_sub_right, hr'_orth_r i (him.trans (Nat.lt_succ_self m)),
                hr'_orth_r (i + 1) (Nat.succ_lt_succ him), sub_zero] at hinner_scaled
              exact (mul_eq_zero.mp hinner_scaled).resolve_left hαi_ne
            dsimp only [q']
            rw [map_add, map_smul, inner_add_left, real_inner_smul_left, hqi_symm, hHq_span,
              hqq_orth i him, mul_zero, zero_add]
          · rw [heq]
            have hα_eq : α = ⟪sm.r, sm.r⟫_ℝ / ⟪H sm.q, sm.q⟫_ℝ := by
              dsimp only [α]; rw [hrq_self]
            have hH_symm : ⟪H r', sm.q⟫_ℝ = ⟪r', H sm.q⟫_ℝ := hsymm r' sm.q
            have hHq_eq : H sm.q = α⁻¹ • (sm.r - r') := by
              have h1 : α • H sm.q = sm.r - r' := by dsimp only [r']; abel
              have hα_ne : α ≠ 0 := by
                rw [hα_eq]; exact div_ne_zero hrr_ne hHq_ne
              rw [← h1, inv_smul_smul₀ hα_ne]
            have hr_Hq : ⟪r', H sm.q⟫_ℝ = -(⟪r', r'⟫_ℝ / α) := by
              rw [hHq_eq, real_inner_smul_right, inner_sub_right,
                hr'_orth_r m (Nat.lt_succ_self m), zero_sub, mul_neg, inv_mul_eq_div]
            have hα_ne : α ≠ 0 := by rw [hα_eq]; exact div_ne_zero hrr_ne hHq_ne
            dsimp only [q']
            rw [map_add, map_smul, inner_add_left, real_inner_smul_left, hH_symm, hr_Hq]
            dsimp only [ρ]
            rw [hα_eq]
            field_simp [hrr_ne, hHq_ne]
            ring
        have hq'_orth_r : ∀ i < m + 1, ⟪r', (cgSeq H d u₀ i).q⟫_ℝ = 0 := hr'_orth_q
        have hr'_q'_self : ⟪r', q'⟫_ℝ = ⟪r', r'⟫_ℝ := by
          dsimp only [q']
          rw [inner_add_right, real_inner_smul_right, hr'_orth_q m (Nat.lt_succ_self m),
            mul_zero, add_zero]
        have hmono_succ : ∀ i < m + 1, (cgSeq H d u₀ i).r = 0 → r' = 0 := by
          intro i hi hi0
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
          · exact False.elim (hr_ne_lt i him hi0)
          · exact False.elim (hr0 hi0)
        have hq'_zero : r' = 0 → q' = 0 := by
          intro hr'_0
          dsimp only [q', ρ]
          rw [hr'_0, inner_zero_left, zero_div, zero_smul, zero_add]
        rw [hstep_eq]
        exact ⟨hr'_eq, hmono_succ, hq'_zero, hr'_orth_r, hHq'_orth_q, hq'_orth_r, hr'_q'_self⟩

/-- Residual identity $r^{(m)} = d - H u^{(m)}$ along Algorithm 1 (`alg: inner CG`). -/
theorem cgSeq_residual_eq (H : U →L[ℝ] U) (hsymm : ∀ u v : U, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    {μ_op : ℝ} (hμ : 0 < μ_op) (hcoercive : ∀ x : U, μ_op * ‖x‖ ^ 2 ≤ ⟪H x, x⟫_ℝ)
    (d u₀ : U) (m : ℕ) :
    (cgSeq H d u₀ m).r = d - H (cgSeq H d u₀ m).u :=
  (cgSeq_invariant_all H hsymm hμ hcoercive d u₀ m).1

/-- Mutual residual orthogonality and $H$-conjugacy of search directions along Algorithm 1:
for all $i < m$, $\langle r^{(m)}, r^{(i)} \rangle = 0$ and
$\langle H q^{(m)}, q^{(i)} \rangle = 0$. -/
theorem cgSeq_orthog_conjugate (H : U →L[ℝ] U) (hsymm : ∀ u v : U, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    {μ_op : ℝ} (hμ : 0 < μ_op) (hcoercive : ∀ x : U, μ_op * ‖x‖ ^ 2 ≤ ⟪H x, x⟫_ℝ)
    (d u₀ : U) {i m : ℕ} (him : i < m) :
    ⟪(cgSeq H d u₀ m).r, (cgSeq H d u₀ i).r⟫_ℝ = 0 ∧
      ⟪H (cgSeq H d u₀ m).q, (cgSeq H d u₀ i).q⟫_ℝ = 0 :=
  ⟨(cgSeq_invariant_all H hsymm hμ hcoercive d u₀ m).2.2.2.1 i him,
   (cgSeq_invariant_all H hsymm hμ hcoercive d u₀ m).2.2.2.2.1 i him⟩

/-- Finite-step exact termination of Algorithm 1 (`alg: inner CG`) in any finite-dimensional
real inner product space $U$: at step $m = \dim_{\mathbb{R}} U$, $r^{(m)} = 0$, hence
$H u^{(m)} = d$. -/
theorem exists_cgSeq_residual_zero_of_finiteDimensional [FiniteDimensional ℝ U]
    (H : U →L[ℝ] U) (hsymm : ∀ u v : U, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    {μ_op : ℝ} (hμ : 0 < μ_op) (hcoercive : ∀ x : U, μ_op * ‖x‖ ^ 2 ≤ ⟪H x, x⟫_ℝ)
    (d u₀ : U) :
    (cgSeq H d u₀ (Module.finrank ℝ U)).r = 0 ∧
      H (cgSeq H d u₀ (Module.finrank ℝ U)).u = d := by
  set n := Module.finrank ℝ U
  have hres : (cgSeq H d u₀ n).r = 0 := by
    by_contra hne
    have hne_le : ∀ i ≤ n, (cgSeq H d u₀ i).r ≠ 0 := fun i hin hi0 ↦ by
      rcases eq_or_lt_of_le hin with rfl | him
      · exact hne hi0
      · exact hne ((cgSeq_invariant_all H hsymm hμ hcoercive d u₀ n).2.1 i him hi0)
    have hli : LinearIndependent ℝ (fun i : Fin (n + 1) ↦ (cgSeq H d u₀ i.1).r) := by
      refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
      have hinner : ⟪∑ j ∈ s, g j • (cgSeq H d u₀ j.1).r, (cgSeq H d u₀ i.1).r⟫_ℝ = 0 := by
        rw [hg, inner_zero_left]
      rw [sum_inner] at hinner
      have hsum_single : (∑ j ∈ s, ⟪g j • (cgSeq H d u₀ j.1).r, (cgSeq H d u₀ i.1).r⟫_ℝ) =
          g i * ‖(cgSeq H d u₀ i.1).r‖ ^ 2 := by
        calc
          (∑ j ∈ s, ⟪g j • (cgSeq H d u₀ j.1).r, (cgSeq H d u₀ i.1).r⟫_ℝ)
              = ⟪g i • (cgSeq H d u₀ i.1).r, (cgSeq H d u₀ i.1).r⟫_ℝ := by
                refine Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ ?_
                rw [real_inner_smul_left]
                rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
                · have h0 := (cgSeq_orthog_conjugate H hsymm hμ hcoercive d u₀ hlt).1
                  rw [real_inner_comm] at h0
                  rw [h0, mul_zero]
                · exact False.elim (hji (Fin.ext heq))
                · have h0 := (cgSeq_orthog_conjugate H hsymm hμ hcoercive d u₀ hgt).1
                  rw [h0, mul_zero]
          _ = g i * ‖(cgSeq H d u₀ i.1).r‖ ^ 2 := by
                simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hsum_single] at hinner
      have hnorm_ne : ‖(cgSeq H d u₀ i.1).r‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne_le i.1 (Nat.lt_succ_iff.mp i.2)))
      exact (mul_eq_zero.mp hinner).resolve_right hnorm_ne
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  refine ⟨hres, ?_⟩
  have heq := cgSeq_residual_eq H hsymm hμ hcoercive d u₀ n
  rw [hres] at heq
  exact (sub_eq_zero.mp heq.symm).symm

/-- On a finite-dimensional $L^2(\mu)$ control space, running Algorithm 1 (`alg: inner CG`) on
$H^k = \mathrm{subproblemOp}\ \bar{S}\ \gamma_d\ \beta_k$ and
$d^k = \mathrm{subproblemRhs}\ \bar{S}\ y_0\ y_d\ \gamma_d\ \beta_k\ z^k\ \lambda^k$
produces an iterate $u^{(m)} \in \Theta_k$ in finitely many steps (for every $\theta_k \ge 0$). -/
theorem exists_cgSeq_mem_inexactSolutionSet_of_finiteDimensional {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ (Lp ℝ 2 μ)]
    (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y) {γ_d β_k θ_k : ℝ}
    (hγd : 0 ≤ γ_d) (hβk : 0 < β_k) (hθ : 0 ≤ θ_k) (uPrev zPrev lamPrev : Lp ℝ 2 μ) :
    ∃ m : ℕ, (cgSeq (subproblemOp SBar γ_d β_k)
        (subproblemRhs SBar y₀ y_d γ_d β_k zPrev lamPrev) uPrev m).u ∈
      inexactSolutionSet SBar y₀ y_d γ_d β_k θ_k zPrev lamPrev := by
  refine ⟨Module.finrank ℝ (Lp ℝ 2 μ), ?_⟩
  have hzero := exists_cgSeq_residual_zero_of_finiteDimensional (subproblemOp SBar γ_d β_k)
    (isSelfAdjoint_subproblemOp SBar γ_d β_k) (by linarith : 0 < 1 + β_k)
    (inner_subproblemOp_ge SBar hγd β_k)
    (subproblemRhs SBar y₀ y_d γ_d β_k zPrev lamPrev) uPrev
  rw [mem_inexactSolutionSet_iff, inexactResidual_eq_subproblemOp_sub, hzero.2, sub_self,
    norm_zero]
  exact hθ

/-- Algorithm 2 (`alg: InADMM`) trajectory generated recursively given any inner-loop solver
choosing $u^{k+1}$ inside $\Theta_k$ from $(u^k, z^k, \lambda^k)$ (such as Algorithm 1 stopped
when $\|\sigma_k(u^{(m)})\| \le \theta_k$). -/
noncomputable def inADMMTrajOfInnerSolver {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) (γ_s : ℝ) (β : ℕ → ℝ)
    (innerSolve : ℕ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ)
    (u₀ z₀ lam₀ : Lp ℝ 2 μ) : ℕ → Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ
  | 0 => (u₀, z₀, lam₀)
  | k + 1 =>
    let cur := inADMMTrajOfInnerSolver hab γ_s β innerSolve u₀ z₀ lam₀ k
    let uNext := innerSolve k cur.1 cur.2.1 cur.2.2
    let zNext := lpBoxSoft μ hab (γ_s / β k) (uNext - (β k)⁻¹ • cur.2.2)
    let lamNext := cur.2.2 - β k • (uNext - zNext)
    (uNext, zNext, lamNext)

/-- If the inner solver (e.g., Algorithm 1 stopped at $\|\sigma_k(u^{(m+1)})\| \le \theta_k$)
produces iterates in $\Theta_k$, then `inADMMTrajOfInnerSolver` defines a valid
`IsInexactAdmmTraj` to which Theorems 2 and 3 apply directly. -/
theorem inADMMTrajOfInnerSolver_isInexactAdmmTraj {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y) {a b : ℝ} (hab : a ≤ b) (γ_d γ_s : ℝ)
    (β θ : ℕ → ℝ) (innerSolve : ℕ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ)
    (hinner : ∀ k u_k z_k lam_k,
      innerSolve k u_k z_k lam_k ∈
        inexactSolutionSet SBar y₀ y_d γ_d (β k) (θ k) z_k lam_k)
    (u₀ z₀ lam₀ : Lp ℝ 2 μ) :
    let w := inADMMTrajOfInnerSolver hab γ_s β innerSolve u₀ z₀ lam₀
    IsInexactAdmmTraj SBar y₀ y_d hab γ_d γ_s β θ
      (fun k ↦ (w k).1) (fun k ↦ (w k).2.1) (fun k ↦ (w k).2.2) := by
  intro w k
  refine ⟨hinner k (w k).1 (w k).2.1 (w k).2.2, rfl, rfl⟩

end ConjugateGradientAlgorithm

/-! ### 4. Section 4.2 metrics, Section 4.3 Example 1, and joint non-vacuity witness -/

section MetricsAndExamples

variable {α : Type*} [MeasurableSpace α] {Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- State relative distance $\mathrm{SRD}(z^k) = \|y_0 + \bar{S} z^k - y_d\| / \|y_d\|$
(Section 4.2, guarded when $y_d = 0$ via division). -/
noncomputable def stateRelDist {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (z : Lp ℝ 2 μ) : ℝ :=
  ‖y₀ + SBar z - y_d‖ / ‖y_d‖

/-- Objective value $\mathrm{Obj}(z^k) = \mathcal{J}(z^k) =
\frac{\gamma_d}{2} \|y_0 + \bar{S} z^k - y_d\|^2 + \frac{1}{2} \|z^k\|^2 + \gamma_s \|z^k\|_1$
(Section 4.2). -/
noncomputable def objectiveVal {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s : ℝ) (z : Lp ℝ 2 μ) : ℝ :=
  fullObjective SBar y₀ y_d γ_d γ_s z

/-- Relative primal residual $\mathrm{PR} = \beta_k \|z^k - z^{k-1}\| / \|z^{k-1}\|$ (Section 4.2).
-/
noncomputable def primalResidual {μ : Measure α} (β_k : ℝ) (zPrev zCurr : Lp ℝ 2 μ) : ℝ :=
  (β_k * ‖zCurr - zPrev‖) / ‖zPrev‖

/-- Relative dual residual $\mathrm{DR} = \|u^k - z^k\| / \max(\|u^k\|, \|z^k\|)$ (Section 4.2).
-/
noncomputable def dualResidual {μ : Measure α} (uCurr zCurr : Lp ℝ 2 μ) : ℝ :=
  ‖uCurr - zCurr‖ / max ‖uCurr‖ ‖zCurr‖

/-- Stopping criterion $\max(\mathrm{PR}, \mathrm{DR}) \le \mathrm{tol}$ (Section 4.2). -/
noncomputable def stoppingCriterionHolds {μ : Measure α} (β_k : ℝ) (zPrev uCurr zCurr : Lp ℝ 2 μ)
    (tol : ℝ) : Prop :=
  max (primalResidual β_k zPrev zCurr) (dualResidual uCurr zCurr) ≤ tol

/-- **Section 4.3 Example 1 manufactured solution verification** (`\label{sec:smooth case}`):
for $\bar{y}(x_1, x_2, t) = (1 - t)\sin(\pi x_1)\sin(\pi x_2)$,
$\bar{p}(x_1, x_2, t) = \gamma_d^{-1}(1 - t)\sin(2\pi x_1)\sin(2\pi x_2)$,
$\bar{u} = P_{[-0.5, 0.5]}(-\gamma_d \bar{p})$,
$y_d = \bar{y} + \partial_t \bar{p} + \Delta \bar{p}$,
and $f = -\bar{u} + \partial_t \bar{y} - \Delta \bar{y}$:
1. the PDE and adjoint source identities hold pointwise on $\Omega \times (0, 1)$,
2. $\bar{y}$ vanishes on the spatial boundary $\partial([0,1]^2)$ and satisfies
   $\bar{y}(x_1, x_2, 0) = \sin(\pi x_1)\sin(\pi x_2)$, while $\bar{p}$ vanishes at $t = 1$,
3. the corrected box projection $\bar{u} = \mathrm{scalarBoxProj}(-0.5)\ 0.5\ (-\gamma_d \bar{p})$
   lies in $[-0.5, 0.5]$ and satisfies the control variational inequality
   $0 \le (\bar{u} + \gamma_d \bar{p})(v - \bar{u})$ for every $v \in [-0.5, 0.5]$, whereas the
   literal swapped expression $\min(-0.5, \max(0.5, -\gamma_d \bar{p}))$ in Example 1 collapses
   identically to $-0.5$ and violates optimality at points where $-\gamma_d \bar{p} > -0.5$. -/
theorem example1_manufactured_identities (γ_d x₁ x₂ t : ℝ) (_hγd : γ_d ≠ 0) :
    let yBar : ℝ × ℝ × ℝ → ℝ := fun (a, b, s) ↦ (1 - s) * Real.sin (Real.pi * a) *
      Real.sin (Real.pi * b)
    let pBar : ℝ × ℝ × ℝ → ℝ := fun (a, b, s) ↦ γ_d⁻¹ * (1 - s) * Real.sin (2 * Real.pi * a) *
      Real.sin (2 * Real.pi * b)
    let dt_y : ℝ := -Real.sin (Real.pi * x₁) * Real.sin (Real.pi * x₂)
    let lap_y : ℝ := -2 * Real.pi ^ 2 * (1 - t) * Real.sin (Real.pi * x₁) * Real.sin (Real.pi * x₂)
    let dt_p : ℝ := -γ_d⁻¹ * Real.sin (2 * Real.pi * x₁) * Real.sin (2 * Real.pi * x₂)
    let lap_p : ℝ := -8 * Real.pi ^ 2 * γ_d⁻¹ * (1 - t) *
      Real.sin (2 * Real.pi * x₁) * Real.sin (2 * Real.pi * x₂)
    let uBar : ℝ := scalarBoxProj (-0.5) 0.5 (-γ_d * pBar (x₁, x₂, t))
    let y_d : ℝ := yBar (x₁, x₂, t) + dt_p + lap_p
    let f : ℝ := -uBar + dt_y - lap_y
    HasDerivAt (fun s ↦ yBar (x₁, x₂, s)) dt_y t ∧
    HasDerivAt (fun s ↦ pBar (x₁, x₂, s)) dt_p t ∧
    (dt_y - lap_y = f + uBar) ∧
    (-dt_p - lap_p = yBar (x₁, x₂, t) - y_d) ∧
    (yBar (0, x₂, t) = 0 ∧ yBar (1, x₂, t) = 0 ∧ yBar (x₁, 0, t) = 0 ∧ yBar (x₁, 1, t) = 0) ∧
    (yBar (x₁, x₂, 0) = Real.sin (Real.pi * x₁) * Real.sin (Real.pi * x₂)) ∧
    (pBar (x₁, x₂, 1) = 0) ∧
    (uBar ∈ Set.Icc (-0.5 : ℝ) 0.5 ∧
      ∀ v ∈ Set.Icc (-0.5 : ℝ) 0.5, 0 ≤ (uBar + γ_d * pBar (x₁, x₂, t)) * (v - uBar)) ∧
    (min (-0.5 : ℝ) (max (0.5 : ℝ) (-γ_d * pBar (x₁, x₂, t))) = -0.5) := by
  intro yBar pBar dt_y lap_y dt_p lap_p uBar y_d f
  have hdt_y : HasDerivAt (fun s ↦ yBar (x₁, x₂, s)) dt_y t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.sin (Real.pi * x₁) * Real.sin (Real.pi * x₂))
        (-1 * Real.sin (Real.pi * x₁) * Real.sin (Real.pi * x₂)) t :=
      ((h1.mul_const _).mul_const _)
    simpa [yBar, dt_y] using h2
  have hdt_p : HasDerivAt (fun s ↦ pBar (x₁, x₂, s)) dt_p t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ γ_d⁻¹ * (1 - s)) (γ_d⁻¹ * (-1)) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul γ_d⁻¹
    have h2 : HasDerivAt (fun s : ℝ ↦ γ_d⁻¹ * (1 - s) * Real.sin (2 * Real.pi * x₁) *
        Real.sin (2 * Real.pi * x₂))
        (γ_d⁻¹ * (-1) * Real.sin (2 * Real.pi * x₁) * Real.sin (2 * Real.pi * x₂)) t :=
      ((h1.mul_const _).mul_const _)
    simpa [pBar, dt_p, mul_comm, mul_left_comm, mul_assoc] using h2
  refine ⟨hdt_y, hdt_p, by dsimp only [f]; ring, by dsimp only [y_d]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [yBar], by simp [yBar, Real.sin_pi],
      by simp [yBar], by simp [yBar, Real.sin_pi]⟩
  · simp [yBar]
  · simp [pBar]
  · refine ⟨scalarBoxProj_mem_Icc (by norm_num) _, fun v hv ↦ ?_⟩
    have hvi := scalarBoxSoft_vi_nonneg (a := -0.5) (b := 0.5) (γ_s := 0) (β := 1)
      (by norm_num) le_rfl one_pos (-γ_d * pBar (x₁, x₂, t)) hv
    have hsoft0 : scalarBoxSoft (-0.5) 0.5 (0 / 1) (-γ_d * pBar (x₁, x₂, t)) = uBar := by
      rw [scalarBoxSoft_def]
      simp [Real.softThreshold_zero_left, uBar]
    rw [hsoft0] at hvi
    simpa [one_mul, zero_mul, sub_zero, add_comm] using hvi
  · exact min_eq_left ((by norm_num : (-0.5 : ℝ) ≤ 0.5).trans (le_max_left _ _))

private noncomputable def witnessSBar : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ] ℝ :=
  innerSL ℝ (constControlLp (Measure.count : Measure (Fin 2)) 1)

private lemma witnessSBar_ne : witnessSBar ≠ 0 := by
  let μ : Measure (Fin 2) := Measure.count
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let e₀ : Lp ℝ 2 μ := constControlLp μ 1
  have he₀_sq : ‖e₀‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun p : Fin 2 ↦ ⟪e₀ p, e₀ p⟫_ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [constControlLp_ae_eq μ 1] with p hp
      rw [hp, real_inner_self_eq_norm_sq]
      norm_num
    rw [integral_congr_ae hae, integral_const]
    simp [μ, Measure.real]
  intro h0
  have hval := ContinuousLinearMap.ext_iff.mp h0 e₀
  have hinner : ⟪e₀, e₀⟫_ℝ = 0 := by
    change innerSL ℝ e₀ e₀ = (0 : Lp ℝ 2 μ →L[ℝ] ℝ) e₀ at hval
    rw [innerSL_apply_apply, zero_apply] at hval
    exact hval
  rw [real_inner_self_eq_norm_sq, he₀_sq] at hinner
  norm_num at hinner

private noncomputable def witnessUStar : Lp ℝ 2 (Measure.count : Measure (Fin 2)) :=
  constControlLp (Measure.count : Measure (Fin 2)) (1 / 2)

private noncomputable def witnessLamStar : Lp ℝ 2 (Measure.count : Measure (Fin 2)) :=
  constControlLp (Measure.count : Measure (Fin 2)) (-1 : ℝ)

private lemma witnessUStar_ne : witnessUStar ≠ 0 := by
  let μ : Measure (Fin 2) := Measure.count
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  intro h0
  have hae : (fun p : Fin 2 ↦ witnessUStar p) =ᵐ[μ] fun _ ↦ (1 / 2 : ℝ) :=
    constControlLp_ae_eq μ (1 / 2)
  have hzero := Lp.coeFn_zero ℝ 2 μ
  rw [← h0] at hzero
  have hae' : (fun p : Fin 2 ↦ (1 / 2 : ℝ)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae, hzero] with p hp1 hp2
    change witnessUStar p = (0 : ℝ) at hp2
    linarith
  have hpt0 : μ {x : Fin 2 | (1 / 2 : ℝ) ≠ 0} = 0 := ae_iff.mp hae'
  have hset : {x : Fin 2 | (1 / 2 : ℝ) ≠ 0} = Set.univ := by
    ext x; simp
  rw [hset] at hpt0
  simp [μ] at hpt0

private lemma witnessLamStar_mem :
    MemSubdiffNonsmoothReg (Measure.count : Measure (Fin 2)) 1 (-1) 1
      witnessUStar (-witnessLamStar) := by
  let μ : Measure (Fin 2) := Measure.count
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have huStar_mem : witnessUStar ∈ admissibleBox μ (-1) 1 :=
    constControlLp_mem_admissibleBox μ (by norm_num) (by norm_num)
  refine ⟨huStar_mem, fun w hw ↦ ?_⟩
  have hae_w := mem_admissibleBox_iff.mp hw
  have hae_u := constControlLp_ae_eq μ (1 / 2)
  have hae_lam := constControlLp_ae_eq μ (-1)
  rw [L2.inner_def, l1NormLp_def, l1NormLp_def, one_mul, one_mul,
    ← integral_sub (integrable_abs_lp_two w) (integrable_abs_lp_two witnessUStar)]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (-witnessLamStar) (w - witnessUStar))
    ((integrable_abs_lp_two w).sub (integrable_abs_lp_two witnessUStar)) ?_
  filter_upwards [hae_w, hae_u, hae_lam, Lp.coeFn_neg witnessLamStar,
    Lp.coeFn_sub w witnessUStar] with p _hpw hpu hplam hneg hsub
  simp only [RCLike.inner_apply, conj_trivial, hneg, Pi.neg_apply, hsub, Pi.sub_apply]
  change (w p - witnessUStar p) * -witnessLamStar p ≤ |w p| - |witnessUStar p|
  change witnessUStar p = 1 / 2 at hpu
  change witnessLamStar p = -1 at hplam
  rw [hpu, hplam]
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h12]
  rcases le_or_gt 0 (w p) with hw0 | hw0
  · rw [abs_of_nonneg hw0]; linarith
  · rw [abs_of_nonpos hw0.le]; linarith

private lemma witnessOpt :
    IsOptimalSaddlePoint witnessSBar 0 (witnessSBar witnessUStar + 3 / 2) 1 1 (-1) 1
      witnessUStar witnessUStar witnessLamStar := by
  let μ : Measure (Fin 2) := Measure.count
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let e₀ : Lp ℝ 2 μ := constControlLp μ 1
  have hSBar_adj : ∀ c : ℝ, witnessSBar.adjoint c = c • e₀ := by
    intro c
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hlhs : ⟪c, witnessSBar v⟫_ℝ = ⟪e₀, v⟫_ℝ * c := by
      change ⟪c, innerSL ℝ e₀ v⟫_ℝ = ⟪e₀, v⟫_ℝ * c
      rw [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    rw [hlhs, real_inner_smul_left, mul_comm]
  have hDJ : smoothObjectiveGrad witnessSBar 0 (witnessSBar witnessUStar + 3 / 2) 1
      witnessUStar = witnessLamStar := by
    rw [smoothObjectiveGrad_apply]
    have h1 : (0 : ℝ) + witnessSBar witnessUStar - (witnessSBar witnessUStar + 3 / 2) =
        -(3 / 2 : ℝ) := by ring
    rw [h1, one_smul, hSBar_adj (-(3 / 2))]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add witnessUStar ((-(3 / 2 : ℝ)) • e₀),
      Lp.coeFn_smul (-(3 / 2 : ℝ)) e₀,
      constControlLp_ae_eq μ (1 / 2), constControlLp_ae_eq μ 1,
      constControlLp_ae_eq μ (-1)] with p hadd hsmul hp12 hp1 hpm1
    change (witnessUStar + (-(3 / 2 : ℝ)) • e₀) p = witnessLamStar p
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
    change witnessUStar p = 1 / 2 at hp12
    change e₀ p = 1 at hp1
    change witnessLamStar p = -1 at hpm1
    rw [hp12, hp1, hpm1]
    norm_num
  exact (isOptimalSaddlePoint_iff_kkt witnessSBar 0 (witnessSBar witnessUStar + 3 / 2)
    (by norm_num) 1 (-1) 1 witnessUStar witnessUStar witnessLamStar).mpr
    ⟨rfl, hDJ, witnessLamStar_mem⟩

private noncomputable def witnessBeta (k : ℕ) : ℝ := if k = 0 then 1 else 4 / 3

private noncomputable def witnessEta (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

private lemma witnessPenalty_isSchedule :
    IsPenaltySchedule witnessBeta witnessEta := by
  refine ⟨by simp [witnessBeta], fun k ↦ by dsimp only [witnessEta]; positivity, ?_, fun k ↦ ?_⟩
  · refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2)).congr fun k ↦ ?_
    change (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1)
    rw [pow_succ']
  · cases k with
    | zero => norm_num [witnessBeta, witnessEta]
    | succ k =>
      have hpow_pos : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
      have hβk1 : witnessBeta (k + 1) = 4 / 3 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _)
      have hβk2 : witnessBeta (k + 2) = 4 / 3 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _)
      change (1 / (1 + witnessEta (k + 1))) * witnessBeta (k + 1) ≤ witnessBeta (k + 2) ∧
        witnessBeta (k + 2) ≤ (1 + witnessEta (k + 1)) * witnessBeta (k + 1)
      rw [hβk1, hβk2]
      have hηk1 : witnessEta (k + 1) = (1 / 2 : ℝ) ^ (k + 2) := rfl
      rw [hηk1]
      constructor
      · have h1 : (1 : ℝ) / (1 + (1 / 2 : ℝ) ^ (k + 2)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        nlinarith
      · nlinarith

private lemma exists_witness_saddle :
    ∃ (SBar : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ] ℝ)
      (y_d : ℝ) (uStar lamStar : Lp ℝ 2 (Measure.count : Measure (Fin 2))),
      SBar ≠ 0 ∧ uStar ≠ 0 ∧
      MemSubdiffNonsmoothReg (Measure.count : Measure (Fin 2)) 1 (-1) 1 uStar (-lamStar) ∧
      IsOptimalSaddlePoint SBar 0 y_d 1 1 (-1) 1 uStar uStar lamStar :=
  ⟨witnessSBar, witnessSBar witnessUStar + 3 / 2, witnessUStar, witnessLamStar,
    witnessSBar_ne, witnessUStar_ne, witnessLamStar_mem, witnessOpt⟩

private lemma exists_witness_traj {μ : Measure (Fin 2)} [IsFiniteMeasure μ]
    (SBar : Lp ℝ 2 μ →L[ℝ] ℝ) (y_d : ℝ) (hab : (-1 : ℝ) ≤ 1)
    (β : ℕ → ℝ) (hβ_pos : ∀ k, 0 < β k) (q₂ : ℝ) (hq₂_pos : 0 < q₂)
    (uStar lamStar : Lp ℝ 2 μ) :
    ∃ u z lam : ℕ → Lp ℝ 2 μ,
      z 0 = uStar ∧ lam 0 = lamStar ∧
      IsInexactAdmmTraj SBar 0 y_d hab 1 1 β (fun k ↦ q₂ ^ k) u z lam := by
  have h_ex : ∀ k (z lam : Lp ℝ 2 μ), ∃ uNext : Lp ℝ 2 μ,
      uNext ∈ inexactSolutionSet SBar 0 y_d 1 (β k) (q₂ ^ k) z lam :=
    fun k z lam ↦ nonempty_inexactSolutionSet SBar 0 y_d hab
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) (hβ_pos k)
      (pow_nonneg hq₂_pos.le k) 0 z lam
  let innerExact : ℕ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ :=
    fun k _u z lam ↦ (h_ex k z lam).choose
  have hinner_mem : ∀ k u_k z_k lam_k,
      innerExact k u_k z_k lam_k ∈ inexactSolutionSet SBar 0 y_d 1 (β k) (q₂ ^ k) z_k lam_k :=
    fun k _ z_k lam_k ↦ (h_ex k z_k lam_k).choose_spec
  let w := inADMMTrajOfInnerSolver hab 1 β innerExact uStar uStar lamStar
  exact ⟨(fun k ↦ (w k).1), (fun k ↦ (w k).2.1), (fun k ↦ (w k).2.2), rfl, rfl,
    inADMMTrajOfInnerSolver_isInexactAdmmTraj SBar 0 y_d hab 1 1 β
      (fun k ↦ q₂ ^ k) innerExact hinner_mem uStar uStar lamStar⟩

/-- **Non-degenerate joint non-vacuity witness** on $U = L^2(\mathrm{Fin}\ 2, \mathrm{count})$,
$Y = \mathbb{R}$, with $0 < \gamma_d$, $0 < \gamma_s$, $\bar{S} \ne 0$, nontrivial box $[-1, 1]$,
non-constant `IsPenaltySchedule`, non-zero geometric `IsSummableTolerance`, nontrivial optimal
saddle point $(u^*, z^*, \lambda^*) \ne (0, 0, 0)$, and an `IsInexactAdmmTraj` whose KKT
strong-convergence and linear-rate hypotheses hold simultaneously. -/
theorem exists_joint_nondegenerate_inexactAdmm_witness :
    ∃ (SBar : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ] ℝ)
      (y₀ y_d γ_d γ_s a b : ℝ) (hab : a ≤ b) (β η : ℕ → ℝ) (q₂ : ℝ)
      (uStar zStar lamStar : Lp ℝ 2 (Measure.count : Measure (Fin 2)))
      (u z lam : ℕ → Lp ℝ 2 (Measure.count : Measure (Fin 2))),
      SBar ≠ 0 ∧ 0 < γ_d ∧ 0 < γ_s ∧
      IsPenaltySchedule β η ∧
      0 < q₂ ∧ q₂ < 1 ∧
      q₂ ≠ exactContractionFactor (smoothLipConst SBar γ_d) (betaLower β η) (betaUpper β η) ∧
      IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar ∧
      uStar ≠ 0 ∧
      MemSubdiffNonsmoothReg (Measure.count : Measure (Fin 2)) γ_s a b (z 0) (-lam 0) ∧
      IsInexactAdmmTraj SBar y₀ y_d hab γ_d γ_s β (fun k ↦ q₂ ^ k) u z lam ∧
      (Tendsto (fun k ↦ ‖u (k + 1) - uStar‖) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖z (k + 1) - zStar‖) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖lam (k + 1) - lamStar‖) atTop (𝓝 0)) := by
  have : IsFiniteMeasure (Measure.count : Measure (Fin 2)) := ⟨by simp⟩
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  obtain ⟨SBar, y_d, uStar, lamStar, hSBar_ne, huStar_ne, hlamStar_mem, hopt⟩ :=
    exists_witness_saddle
  let β := witnessBeta
  let η := witnessEta
  have hpen : IsPenaltySchedule β η := witnessPenalty_isSchedule
  let q₁ := exactContractionFactor (smoothLipConst SBar 1) (betaLower β η) (betaUpper β η)
  let q₂ : ℝ := if q₁ = 1 / 2 then 1 / 3 else 1 / 2
  have hq₂_pos : 0 < q₂ := by dsimp only [q₂]; split_ifs <;> norm_num
  have hq₂_lt : q₂ < 1 := by dsimp only [q₂]; split_ifs <;> norm_num
  have hq_ne : q₂ ≠ q₁ := by
    dsimp only [q₂]
    split_ifs with h
    · rw [h]; norm_num
    · exact Ne.symm h
  obtain ⟨u, z, lam, hz0, hlam0, htraj⟩ := exists_witness_traj SBar y_d hab β
    (beta_pos_of_isPenaltySchedule hpen) q₂ hq₂_pos uStar lamStar
  have hsub0 :
      MemSubdiffNonsmoothReg (Measure.count : Measure (Fin 2)) 1 (-1) 1 (z 0) (-lam 0) := by
    rwa [hz0, hlam0]
  have hθ_sum : IsSummableTolerance (fun k ↦ q₂ ^ k) := by
    simpa only [one_mul] using isSummableTolerance_geometric zero_le_one hq₂_pos.le hq₂_lt
  have hconv := inexact_admm_strong_convergence hab (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) hpen hθ_sum hopt hsub0 htraj
  exact ⟨SBar, 0, y_d, 1, 1, -1, 1, hab, β, η, q₂, uStar, uStar, lamStar, u, z, lam,
    hSBar_ne, by norm_num, by norm_num, hpen, hq₂_pos, hq₂_lt, hq_ne,
    hopt, huStar_ne, hsub0, htraj, hconv⟩

end MetricsAndExamples

end Papers.arxiv_2603_00769
