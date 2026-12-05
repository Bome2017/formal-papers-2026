module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyun Tang, Kim-Chuan Toh, "A
   preconditioned augmented Lagrangian method for solving semidefinite programming problems",
   arXiv:2605.17089, https://arxiv.org/abs/2605.17089. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BurerMonteiro.SubmanifoldRegularity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2605_17089.Defs
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Preconditioning, Tangent-Space Gram Matrix, Reduced ALM Subproblem, and Facial Constraints

This module formalizes the structural and variational properties underpinning the preconditioned
augmented Lagrangian method (PALM) of Tang and Toh (`arXiv:2605.17089`), proved under standard
Lean axioms on the canonical carriers `Matrix.SymmFrobenius`, `ProperCone.psdCone`,
`EuclideanSpace`, `Optimization.bmGramMatrix`, `Optimization.metricProj`,
`VariationalAnalysis.halfInfDistSq`, and `TauCeti.cholesky`.

## Main declarations

- `Papers.arxiv_2605_17089.tangSystemOp`,
  `Papers.arxiv_2605_17089.tangSystemOp_ofLp_eq_bmGramMatrix_mulVec`,
  `Papers.arxiv_2605_17089.bmGramMatrix_posSemidef`,
  `Papers.arxiv_2605_17089.bmGramMatrix_posDef_iff_licq`,
  `Papers.arxiv_2605_17089.isSymm_mul_transpose_add`,
  `Papers.arxiv_2605_17089.bmGramMatrix_posDef_iff_jacobian_surjective`,
  `Papers.arxiv_2605_17089.bmGramMatrix_eq_zero_of_disjoint_nonzero_rows`:
  tangent-space linear system operator, Gram matrix representation, positive semidefiniteness,
  equivalence between positive definiteness, LICQ, and surjectivity of the constraint Jacobian,
  and sparsity under disjoint nonzero rows.
- `Papers.arxiv_2605_17089.precondVec`, `Papers.arxiv_2605_17089.precondMap`,
  `Papers.arxiv_2605_17089.sdprFeasibleSet_precond_eq`,
  `Papers.arxiv_2605_17089.palmSubproblemObj_eq_standardAlm_precond`,
  `Papers.arxiv_2605_17089.isPALMSequence_fixed_iff_standardAlm_precond`,
  `Papers.arxiv_2605_17089.precond_tangSystemOp_ofLp_eq_mul_bmGramMatrix_mul_transpose`,
  `Papers.arxiv_2605_17089.cholesky_det_isUnit`,
  `Papers.arxiv_2605_17089.cholesky_precond_eq_one`,
  `Papers.arxiv_2605_17089.cholesky_weight_eq_inv`,
  `Papers.arxiv_2605_17089.bmGramMatrix_cholesky_precond`:
  equivalence of fixed-weight PALM with standard ALM on the preconditioned problem, congruence
  transformation of the tangent-space Gram matrix, and exact Cholesky preconditioning.
- `Papers.arxiv_2605_17089.metricProj_eq_nearestPointProj`,
  `Papers.arxiv_2605_17089.sdpgSlackAlmObj_eq_complete_square`,
  `Papers.arxiv_2605_17089.sdpgSlackAlmObj_metricProj_eq_reduced`,
  `Papers.arxiv_2605_17089.sdpgReducedAlmObj_le_sdpgSlackAlmObj`,
  `Papers.arxiv_2605_17089.sdpgSlackAlmObj_eq_reduced_iff`,
  `Papers.arxiv_2605_17089.hasGradientAt_sdpgReducedAlmObj`,
  `Papers.arxiv_2605_17089.gradient_sdpgReducedAlmObj_eq`,
  `Papers.arxiv_2605_17089.continuous_gradient_sdpgReducedAlmObj`,
  `Papers.arxiv_2605_17089.mu_update_eq_sub_smul`,
  `Papers.arxiv_2605_17089.sub_mu_update_eq_smul`,
  `Papers.arxiv_2605_17089.zero_mem_normalCone_add_mu_update`:
  closed-form elimination of the slack variable, Fréchet gradient and continuous differentiability
  of the reduced general-SDP ALM subproblem, and normal-cone optimality of the dual update.
- `Papers.arxiv_2605_17089.facial_constraint_iff_mul_eq_zero`,
  `Papers.arxiv_2605_17089.facial_constraint_iff_transpose_mul_factor_eq_zero`:
  equivalence of facial constraints $\langle X, U U^\top \rangle = 0$, $X U = 0$, and
  $U^\top R = 0$.

## Source correspondence

Compiled source `SDPF+.tex` (`arXiv:2605.17089`):
- Section 2.1 (`\label{linsolve}`, lines 291–316): tangent-space linear
  operator, Gram matrix $M_R$, LICQ / Jacobian-surjectivity equivalence, row-disjointness
  sparsity.
- Section 2.2 (`\label{SDPRT}`, lines 363–379):
  preconditioned reformulation, equivalence of fixed-$W$ PALM with standard ALM, preconditioned
  linear system $V M_R V^\top$, and Cholesky weight matrix $W = L_R^{-\top} L_R^{-1} = M_R^{-1}$.
- Section 2.3 (`\label{ALMsubYZ}`, lines 441–466): closed-form minimization in $y \in
  \mathcal{P}$, gradient
  and $C^1$ regularity of the reduced objective, and dual update $\mu^+$.
- Appendix B (line 1700): facial constraint equivalences for $X \in \mathbb{S}^n_+$ and
  $X = R R^\top$.
-/

public section

namespace Papers.arxiv_2605_17089

open scoped InnerProductSpace Matrix Pointwise

/-! ### Tangent-space linear system and constraint Gram matrix -/

section TangentSystemAndGram

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The symmetric linear operator
$\lambda \mapsto \frac{1}{2} \mathcal{A}(\mathcal{A}^*(\lambda) R R^\top +
R R^\top \mathcal{A}^*(\lambda))$ arising in tangent-space projection and retraction. -/
noncomputable def tangSystemOp (A : κ → Matrix.SymmFrobenius ι) (R : Matrix ι τ ℝ)
    (lam : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  (1 / 2 : ℝ) •
    sdpConstraintMap A
      (Matrix.SymmFrobenius.ofIsSymm
        (((sdpConstraintMap A).adjoint lam).toMatrix * (R * Rᵀ) +
          (R * Rᵀ) * ((sdpConstraintMap A).adjoint lam).toMatrix)
        (by
          simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.SymmFrobenius.transpose_toMatrix, add_comm]))

/-- Definitional unfolding of `tangSystemOp`. -/
theorem tangSystemOp_def (A : κ → Matrix.SymmFrobenius ι) (R : Matrix ι τ ℝ)
    (lam : EuclideanSpace ℝ κ) :
    tangSystemOp A R lam =
      (1 / 2 : ℝ) •
        sdpConstraintMap A
          (Matrix.SymmFrobenius.ofIsSymm
            (((sdpConstraintMap A).adjoint lam).toMatrix * (R * Rᵀ) +
              (R * Rᵀ) * ((sdpConstraintMap A).adjoint lam).toMatrix)
            (by
              simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
                Matrix.transpose_transpose, Matrix.SymmFrobenius.transpose_toMatrix,
                add_comm])) := by
  rfl

/-- The linear operator `tangSystemOp A R` has matrix representation `Optimization.bmGramMatrix`
with entries $\langle A_i R, A_j R \rangle_F$. -/
theorem tangSystemOp_ofLp_eq_bmGramMatrix_mulVec (A : κ → Matrix.SymmFrobenius ι)
    (R : Matrix ι τ ℝ) (lam : EuclideanSpace ℝ κ) :
    (tangSystemOp A R lam).ofLp =
      Optimization.bmGramMatrix (fun i ↦ (A i).toMatrix) R *ᵥ lam.ofLp := by
  have hA : ∀ k : κ, (A k).toMatrix.IsSymm := fun k ↦ (A k).isSymm_toMatrix
  rw [tangSystemOp_def, WithLp.ofLp_smul, sdpConstraintMap_ofLp_eq_sdpLinearMap,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, toMatrix_sdpConstraintMap_adjoint]
  have htrans :
      (Optimization.sdpAdjoint (fun i ↦ (A i).toMatrix) lam.ofLp * (R * Rᵀ))ᵀ =
        (R * Rᵀ) * Optimization.sdpAdjoint (fun i ↦ (A i).toMatrix) lam.ofLp := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (Optimization.isSymm_sdpAdjoint hA lam.ofLp).eq]
  rw [Optimization.sdpLinearMap_add, ← htrans, Optimization.sdpLinearMap_transpose hA,
    ← two_smul ℝ, smul_smul]
  norm_num
  exact (Optimization.bmGramMatrix_quad_and_mulVec hA R lam.ofLp).2.symm

omit [Fintype κ] in
/-- The constraint Gram matrix $M_R$ is symmetric positive semidefinite. -/
theorem bmGramMatrix_posSemidef [Finite κ] (A : κ → Matrix.SymmFrobenius ι) (R : Matrix ι τ ℝ) :
    (Optimization.bmGramMatrix (fun i ↦ (A i).toMatrix) R).PosSemidef := by
  have : Fintype κ := Fintype.ofFinite κ
  have hA : ∀ k : κ, (A k).toMatrix.IsSymm := fun k ↦ (A k).isSymm_toMatrix
  have hH : (Optimization.bmGramMatrix (fun i ↦ (A i).toMatrix) R).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Optimization.isSymm_bmGramMatrix _ _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun w ↦ ?_
  rw [star_trivial, (Optimization.bmGramMatrix_quad_and_mulVec hA R w).1]
  exact sq_nonneg _

omit [Fintype κ] in
/-- Positive definiteness of the constraint Gram matrix $M_R$ is equivalent to the Burer–Monteiro
linear independence constraint qualification (`Optimization.IsRegularBMPoint`). -/
theorem bmGramMatrix_posDef_iff_licq [Finite κ] (A : κ → Matrix.SymmFrobenius ι)
    (R : Matrix ι τ ℝ) :
    (Optimization.bmGramMatrix (fun i ↦ (A i).toMatrix) R).PosDef ↔
      Optimization.IsRegularBMPoint (fun i ↦ (A i).toMatrix) R :=
  (Optimization.isRegularBMPoint_iff_posDef_bmGramMatrix (fun i ↦ (A i).toMatrix) R).symm

omit [Fintype ι] [Fintype κ] in
/-- The symmetrized tangent product $R H^\top + H R^\top$ is symmetric. -/
theorem isSymm_mul_transpose_add (R H : Matrix ι τ ℝ) : (R * Hᵀ + H * Rᵀ).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, add_comm]

/-- Positive definiteness of $M_R$ is equivalent to surjectivity (full row rank) of the constraint
Jacobian $H \mapsto \mathcal{A}(R H^\top + H R^\top)$. -/
theorem bmGramMatrix_posDef_iff_jacobian_surjective (A : κ → Matrix.SymmFrobenius ι)
    (R : Matrix ι τ ℝ) :
    (Optimization.bmGramMatrix (fun i ↦ (A i).toMatrix) R).PosDef ↔
      Function.Surjective (fun H : Matrix ι τ ℝ ↦
        sdpConstraintMap A
          (Matrix.SymmFrobenius.ofIsSymm (R * Hᵀ + H * Rᵀ) (isSymm_mul_transpose_add R H))) := by
  let A' : κ → Matrix ι ι ℝ := fun i ↦ (A i).toMatrix
  have hA : ∀ k : κ, (A' k).IsSymm := fun k ↦ (A k).isSymm_toMatrix
  let M : Matrix κ κ ℝ := Optimization.bmGramMatrix A' R
  constructor
  · intro hpd d
    have hinj : Function.Injective M.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      by_contra hw0
      have hpos := hpd.dotProduct_mulVec_pos hw0
      change 0 < star w ⬝ᵥ M.mulVecLin w at hpos
      rw [hw, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hsurj : Function.Surjective M.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨w, hw⟩ := hsurj d.ofLp
    let lam : EuclideanSpace ℝ κ := WithLp.toLp 2 w
    let S : Matrix ι ι ℝ := ((sdpConstraintMap A).adjoint lam).toMatrix
    let H : Matrix ι τ ℝ := (1 / 2 : ℝ) • (S * R)
    refine ⟨H, ?_⟩
    apply WithLp.ofLp_injective
    dsimp only
    have hsym : R * Hᵀ + H * Rᵀ = (1 / 2 : ℝ) • (S * (R * Rᵀ) + (R * Rᵀ) * S) := by
      have hS : Sᵀ = S := ((sdpConstraintMap A).adjoint lam).transpose_toMatrix
      simp only [H, Matrix.transpose_smul, Matrix.transpose_mul, hS, Matrix.mul_smul,
        Matrix.smul_mul, ← smul_add, Matrix.mul_assoc, add_comm]
    have hSsymm : (S * (R * Rᵀ) + (R * Rᵀ) * S).IsSymm := by
      simp only [S, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.SymmFrobenius.transpose_toMatrix, add_comm]
    have hmat :
        Matrix.SymmFrobenius.ofIsSymm (R * Hᵀ + H * Rᵀ) (isSymm_mul_transpose_add R H) =
          (1 / 2 : ℝ) • Matrix.SymmFrobenius.ofIsSymm (S * (R * Rᵀ) + (R * Rᵀ) * S) hSsymm := by
      apply Matrix.SymmFrobenius.toMatrix_injective
      rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_smul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, hsym]
    rw [hmat, map_smul]
    change (tangSystemOp A R lam).ofLp = d.ofLp
    rw [tangSystemOp_ofLp_eq_bmGramMatrix_mulVec]
    exact hw
  · intro hsurj
    have hH : M.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (Optimization.isSymm_bmGramMatrix A' R)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun w hw ↦ ?_
    rw [star_trivial, (Optimization.bmGramMatrix_quad_and_mulVec hA R w).1]
    have hne : Optimization.bmNormalMap A' R w ≠ 0 := by
      intro hzero
      rw [Optimization.bmNormalMap_apply] at hzero
      let S : Matrix ι ι ℝ := Optimization.sdpAdjoint A' w
      have hSR : S * R = 0 := hzero
      have hRTS : Rᵀ * S = 0 := by
        have hS : Sᵀ = S := (Optimization.isSymm_sdpAdjoint hA w).eq
        calc
          Rᵀ * S = Rᵀ * Sᵀ := by rw [hS]
          _ = (S * R)ᵀ := (Matrix.transpose_mul S R).symm
          _ = 0 := by rw [hSR, Matrix.transpose_zero]
      obtain ⟨H, hH_eq⟩ := hsurj (WithLp.toLp 2 w)
      have hofLp := congrArg WithLp.ofLp hH_eq
      dsimp only at hofLp
      rw [sdpConstraintMap_ofLp_eq_sdpLinearMap, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hofLp
      have hdot : w ⬝ᵥ w = 0 := by
        calc
          w ⬝ᵥ w = w ⬝ᵥ Optimization.sdpLinearMap A' (R * Hᵀ + H * Rᵀ) := by rw [hofLp]
          _ = (S * (R * Hᵀ + H * Rᵀ)).trace := (Optimization.trace_sdpAdjoint_mul A' w _).symm
          _ = 0 := by
              rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, hSR, Matrix.zero_mul,
                Matrix.trace_zero, zero_add, ← Matrix.mul_assoc, Matrix.trace_mul_comm (S * H) Rᵀ,
                ← Matrix.mul_assoc, hRTS, Matrix.zero_mul, Matrix.trace_zero]
      exact hw (dotProduct_self_eq_zero.mp hdot)
    open scoped Matrix.Norms.Frobenius in
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)

omit [Fintype κ] in
/-- If two constraint matrices $A_i$ and $A_j$ share no common nonzero rows, then the $(i, j)$
entry of the constraint Gram matrix $M_R$ vanishes. -/
theorem bmGramMatrix_eq_zero_of_disjoint_nonzero_rows (A : κ → Matrix.SymmFrobenius ι)
    (R : Matrix ι τ ℝ) {i j : κ}
    (hdisj : ∀ a : ι, (∀ b : ι, (A i).toMatrix a b = 0) ∨ (∀ b : ι, (A j).toMatrix a b = 0)) :
    Optimization.bmGramMatrix (fun k ↦ (A k).toMatrix) R i j = 0 := by
  rw [Optimization.bmGramMatrix_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Matrix.transpose_apply]
  rcases hdisj a with hi | hj
  · have hrow : ((A i).toMatrix * R) a c = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hi b, zero_mul]
    rw [hrow, zero_mul]
  · have hrow : ((A j).toMatrix * R) a c = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hj b, zero_mul]
    rw [hrow, mul_zero]

end TangentSystemAndGram

/-! ### Preconditioned ALM equivalence and Cholesky weight matrix -/

section PreconditionedALM

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- Euclidean action $v \mapsto V v$ of a preconditioning matrix $V \in \mathbb{R}^{\kappa \times
\kappa}$ on `EuclideanSpace ℝ κ`. -/
def precondVec (V : Matrix κ κ ℝ) (v : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (V *ᵥ v.ofLp)

/-- Definitional unfolding of `precondVec`. -/
theorem precondVec_def (V : Matrix κ κ ℝ) (v : EuclideanSpace ℝ κ) :
    precondVec V v = WithLp.toLp 2 (V *ᵥ v.ofLp) := by rfl

@[simp] theorem precondVec_ofLp (V : Matrix κ κ ℝ) (v : EuclideanSpace ℝ κ) :
    (precondVec V v).ofLp = V *ᵥ v.ofLp := by rfl

private theorem precondVec_sub (V : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) :
    precondVec V (u - v) = precondVec V u - precondVec V v := by
  apply WithLp.ofLp_injective
  simp [Matrix.mulVec_sub]

private theorem precondVec_smul (V : Matrix κ κ ℝ) (c : ℝ) (v : EuclideanSpace ℝ κ) :
    precondVec V (c • v) = c • precondVec V v := by
  apply WithLp.ofLp_injective
  simp [Matrix.mulVec_smul]

private theorem inner_precondVec_transpose_left (V : Matrix κ κ ℝ)
    (u v : EuclideanSpace ℝ κ) :
    ⟪precondVec Vᵀ u, v⟫_ℝ = ⟪u, precondVec V v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, precondVec_ofLp, precondVec_ofLp, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private theorem precondVec_injective_of_isUnit_det [DecidableEq κ] {V : Matrix κ κ ℝ}
    (hV : IsUnit V.det) : Function.Injective (precondVec V) := by
  intro u v huv
  have h' : V *ᵥ u.ofLp = V *ᵥ v.ofLp := by
    simpa [precondVec_ofLp] using congrArg WithLp.ofLp huv
  apply WithLp.ofLp_injective
  calc
    u.ofLp = (1 : Matrix κ κ ℝ) *ᵥ u.ofLp := (Matrix.one_mulVec _).symm
    _ = (V⁻¹ * V) *ᵥ u.ofLp := by rw [Matrix.nonsing_inv_mul V hV]
    _ = V⁻¹ *ᵥ (V *ᵥ u.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = V⁻¹ *ᵥ (V *ᵥ v.ofLp) := by rw [h']
    _ = (V⁻¹ * V) *ᵥ v.ofLp := Matrix.mulVec_mulVec _ _ _
    _ = v.ofLp := by rw [Matrix.nonsing_inv_mul V hV, Matrix.one_mulVec]

private theorem symmMulVec_symmOne [DecidableEq κ] (v : EuclideanSpace ℝ κ) :
    symmMulVec symmOne v = v := by
  apply WithLp.ofLp_injective
  rw [symmMulVec_ofLp, toMatrix_symmOne, Matrix.one_mulVec]

private theorem weightedNormSq_symmOne [DecidableEq κ] (v : EuclideanSpace ℝ κ) :
    weightedNormSq symmOne v = ‖v‖ ^ 2 := by
  rw [weightedNormSq_def, symmMulVec_symmOne, real_inner_self_eq_norm_sq]

/-- Preconditioned linear constraint operator $X \mapsto V \mathcal{A}(X)$. -/
noncomputable def precondMap (V : Matrix κ κ ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) :
    Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ precondVec V (A X)
      map_add' := fun X Y ↦ by
        apply WithLp.ofLp_injective
        simp [Matrix.mulVec_add]
      map_smul' := fun r X ↦ by
        apply WithLp.ofLp_injective
        simp [Matrix.mulVec_smul] }

/-- Definitional unfolding of `precondMap`. -/
theorem precondMap_def (V : Matrix κ κ ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) :
    ⇑(precondMap V A) = fun X ↦ precondVec V (A X) := by rfl

@[simp] theorem precondMap_apply (V : Matrix κ κ ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (X : Matrix.SymmFrobenius ι) :
    precondMap V A X = precondVec V (A X) := by rfl

/-- Multiplying the linear constraints $\mathcal{A}(R R^\top) = b$ on the left by an invertible
matrix $V$ preserves the factorized feasible set. -/
theorem sdprFeasibleSet_precond_eq [DecidableEq κ] {V : Matrix κ κ ℝ} (hV : IsUnit V.det)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) :
    sdprFeasibleSet (precondMap V A) (precondVec V b) τ = sdprFeasibleSet A b τ := by
  ext R
  simp only [mem_sdprFeasibleSet_iff, precondMap_apply]
  exact (precondVec_injective_of_isUnit_det hV).eq_iff

/-- Under a weight factorization $W = V^\top V$ and multiplier change of variables
$\lambda = V^\top \tilde{\lambda}$, the preconditioned ALM subproblem objective equals the
standard ALM subproblem objective for the preconditioned constraint system. -/
theorem palmSubproblemObj_eq_standardAlm_precond [DecidableEq κ]
    (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    {W : Matrix.SymmFrobenius κ} {V : Matrix κ κ ℝ} (hV : Vᵀ * V = W.toMatrix) (β : ℝ)
    {lam lamTilde : EuclideanSpace ℝ κ} (hlam : lam = precondVec Vᵀ lamTilde) (R : Matrix ι τ ℝ) :
    palmSubproblemObj f A b W β lam R =
      palmSubproblemObj f (precondMap V A) (precondVec V b) symmOne β lamTilde R := by
  rw [palmSubproblemObj_def, palmSubproblemObj_def, precondMap_apply, ← precondVec_sub, hlam,
    inner_precondVec_transpose_left, weightedNormSq_eq_norm_sq_mul hV, weightedNormSq_symmOne,
    precondVec_def]

/-- For an invertible preconditioner $V$ with $V^\top V = W$ and multiplier sequences related by
$\lambda^k = V^\top \tilde{\lambda}^k$, the fixed-weight PALM dual update is equivalent to the
standard ALM dual update for the preconditioned constraint system. -/
theorem isPALMSequence_fixed_iff_standardAlm_precond [DecidableEq κ]
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) (β : ℝ)
    {W : Matrix.SymmFrobenius κ} {V : Matrix κ κ ℝ} (hV_det : IsUnit V.det)
    (hV : Vᵀ * V = W.toMatrix) (R : ℕ → Matrix ι τ ℝ)
    {lam lamTilde : ℕ → EuclideanSpace ℝ κ} (hlam : ∀ k : ℕ, lam k = precondVec Vᵀ (lamTilde k)) :
    IsPALMSequence A b β (fun _ ↦ W) R lam ↔
      IsPALMSequence (precondMap V A) (precondVec V b) β (fun _ ↦ symmOne) R lamTilde := by
  have hVT_det : IsUnit Vᵀ.det := by rwa [Matrix.det_transpose]
  have hVT_inj : Function.Injective (precondVec Vᵀ) :=
    precondVec_injective_of_isUnit_det hVT_det
  rw [isPALMSequence_def, isPALMSequence_def]
  refine forall_congr' fun k ↦ ?_
  have hmul : symmMulVec W (A (factorMatrix (R (k + 1))) - b) =
      precondVec Vᵀ (precondVec V (A (factorMatrix (R (k + 1))) - b)) := by
    apply WithLp.ofLp_injective
    rw [symmMulVec_ofLp, ← hV, ← Matrix.mulVec_mulVec, precondVec_ofLp, precondVec_ofLp]
  rw [hlam (k + 1), hlam k, hmul, precondMap_apply, ← precondVec_sub, symmMulVec_symmOne,
    ← precondVec_smul, ← precondVec_sub]
  exact hVT_inj.eq_iff

/-- Applying the preconditioning transformation $V$ on the left and $V^\top$ on the right maps the
tangent-space linear system operator to the congruence matrix $V M_R V^\top$. -/
theorem precond_tangSystemOp_ofLp_eq_mul_bmGramMatrix_mul_transpose
    (A : κ → Matrix.SymmFrobenius ι) (R : Matrix ι τ ℝ)
    (V : Matrix κ κ ℝ) (mu : EuclideanSpace ℝ κ) :
    (precondVec V (tangSystemOp A R (precondVec Vᵀ mu))).ofLp =
      (V * Optimization.bmGramMatrix (fun i ↦ (A i).toMatrix) R * Vᵀ) *ᵥ mu.ofLp := by
  rw [precondVec_ofLp, tangSystemOp_ofLp_eq_bmGramMatrix_mulVec, precondVec_ofLp,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The lower-triangular Cholesky factor of any positive-definite real matrix has unit
determinant. -/
theorem cholesky_det_isUnit {m : ℕ} (M : TauCeti.PosDefMatrix m) :
    IsUnit (TauCeti.cholesky M).1.det := by
  rw [isUnit_iff_ne_zero,
    Matrix.det_of_isLowerTriangular (TauCeti.cholesky M).1 (TauCeti.cholesky M).2.1]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ((TauCeti.cholesky M).2.2 i).ne'

/-- Left-right congruence by the inverse Cholesky factor $V = L^{-1}$ reduces a positive-definite
matrix $M = L L^\top$ to the identity matrix. -/
theorem cholesky_precond_eq_one {m : ℕ} (M : TauCeti.PosDefMatrix m) :
    (TauCeti.cholesky M).1⁻¹ * (M.1 : Matrix (Fin m) (Fin m) ℝ) *
        ((TauCeti.cholesky M).1⁻¹)ᵀ = 1 := by
  let L : Matrix (Fin m) (Fin m) ℝ := (TauCeti.cholesky M).1
  have hL : IsUnit L.det := cholesky_det_isUnit M
  have hLT : IsUnit Lᵀ.det := by rwa [Matrix.det_transpose]
  calc
    L⁻¹ * (M.1 : Matrix (Fin m) (Fin m) ℝ) * (L⁻¹)ᵀ
      = L⁻¹ * (L * Lᵀ) * (Lᵀ)⁻¹ := by
          rw [← TauCeti.cholesky_mul_transpose M, Matrix.transpose_nonsing_inv]
    _ = (L⁻¹ * L) * (Lᵀ * (Lᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul L hL, Matrix.mul_nonsing_inv Lᵀ hLT, Matrix.mul_one]

/-- The induced Cholesky weight matrix $V^\top V = L^{-\top} L^{-1}$ equals $M^{-1}$. -/
theorem cholesky_weight_eq_inv {m : ℕ} (M : TauCeti.PosDefMatrix m) :
    ((TauCeti.cholesky M).1⁻¹)ᵀ * (TauCeti.cholesky M).1⁻¹ =
      (M.1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ := by
  let L : Matrix (Fin m) (Fin m) ℝ := (TauCeti.cholesky M).1
  have hL : IsUnit L.det := cholesky_det_isUnit M
  have hLT : IsUnit Lᵀ.det := by rwa [Matrix.det_transpose]
  have hright : (M.1 : Matrix (Fin m) (Fin m) ℝ) * ((L⁻¹)ᵀ * L⁻¹) = 1 := by
    calc
      (M.1 : Matrix (Fin m) (Fin m) ℝ) * ((L⁻¹)ᵀ * L⁻¹)
        = (L * Lᵀ) * ((Lᵀ)⁻¹ * L⁻¹) := by
            rw [← TauCeti.cholesky_mul_transpose M, Matrix.transpose_nonsing_inv]
      _ = L * (Lᵀ * (Lᵀ)⁻¹) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * L⁻¹ := by rw [Matrix.mul_nonsing_inv Lᵀ hLT, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv L hL
  exact (Matrix.inv_eq_right_inv hright).symm

/-- At a regular Burer–Monteiro point $R$ for $m$ constraints, the Cholesky factor $L_R$ of the
Gram matrix $M_R$ is invertible, $L_R^{-1} M_R L_R^{-\top} = I_m$, and
$L_R^{-\top} L_R^{-1} = M_R^{-1}$. -/
theorem bmGramMatrix_cholesky_precond {m : ℕ} (A : Fin m → Matrix.SymmFrobenius ι)
    (R : Matrix ι τ ℝ) (hreg : Optimization.IsRegularBMPoint (fun i ↦ (A i).toMatrix) R) :
    let M : TauCeti.PosDefMatrix m :=
      ⟨⟨Optimization.bmGramMatrix (fun i ↦ (A i).toMatrix) R,
        Matrix.isHermitian_iff_isSelfAdjoint.mp
          (Matrix.isHermitian_iff_isSymm.mpr (Optimization.isSymm_bmGramMatrix _ _))⟩,
        (bmGramMatrix_posDef_iff_licq A R).mpr hreg⟩
    let V := (TauCeti.cholesky M).1⁻¹
    IsUnit (TauCeti.cholesky M).1.det ∧
      V * Optimization.bmGramMatrix (fun i ↦ (A i).toMatrix) R * Vᵀ = 1 ∧
      Vᵀ * V = (Optimization.bmGramMatrix (fun i ↦ (A i).toMatrix) R)⁻¹ := by
  intro M V
  exact ⟨cholesky_det_isUnit M, cholesky_precond_eq_one M, cholesky_weight_eq_inv M⟩

end PreconditionedALM

/-! ### General SDP ALM subproblem reduction, gradient, and dual update -/

section ReducedALMSubproblem

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- On a nonempty closed convex subset of `EuclideanSpace ℝ ρ`, `Optimization.metricProj` agrees
with `Metric.nearestPointProj`. -/
theorem metricProj_eq_nearestPointProj {P : Set (EuclideanSpace ℝ ρ)}
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P) (u : EuclideanSpace ℝ ρ) :
    Optimization.metricProj P u = Metric.nearestPointProj P u := by
  have hunp : u ∈ Metric.unpSet P := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hclosed hconv]
    exact Set.mem_univ u
  have hmem : Optimization.metricProj P u ∈ Metric.metricProjSet P u := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero hconv]
    exact (Optimization.eq_metricProj_iff hne hclosed hconv).mp rfl
  exact Metric.eq_nearestPointProj_of_mem_unpSet hunp hmem

/-- Completing the square in the slack variable $y$ rewrites the slack ALM subproblem objective in
terms of the shifted quadratic distance to $y$. -/
theorem sdpgSlackAlmObj_eq_complete_square (f : Matrix.SymmFrobenius ι → ℝ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) {β : ℝ} (hβ : β ≠ 0)
    (mu : EuclideanSpace ℝ ρ) (X : Matrix.SymmFrobenius ι) (y : EuclideanSpace ℝ ρ) :
    sdpgSlackAlmObj f B β mu X y =
      f X + (β / 2) * ‖(B X - β⁻¹ • mu) - y‖ ^ 2 - ‖mu‖ ^ 2 / (2 * β) := by
  rw [sdpgSlackAlmObj_def]
  have hsub : (B X - β⁻¹ • mu) - y = (B X - y) - β⁻¹ • mu := by abel
  rw [hsub, norm_sub_sq_real (B X - y) (β⁻¹ • mu), real_inner_smul_right,
    real_inner_comm (B X - y) mu, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hβ]
  ring

/-- Evaluating the slack ALM objective at the metric projection
$y = \Pi_{\mathcal{P}}(\mathcal{B}(X) - \beta^{-1}\mu)$ yields the reduced ALM objective. -/
theorem sdpgSlackAlmObj_metricProj_eq_reduced (f : Matrix.SymmFrobenius ι → ℝ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) {P : Set (EuclideanSpace ℝ ρ)}
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    {β : ℝ} (hβ : 0 < β) (mu : EuclideanSpace ℝ ρ) (X : Matrix.SymmFrobenius ι) :
    sdpgSlackAlmObj f B β mu X (Optimization.metricProj P (B X - β⁻¹ • mu)) =
      sdpgReducedAlmObj f B P β mu X := by
  have hunp : B X - β⁻¹ • mu ∈ Metric.unpSet P := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hclosed hconv]
    exact Set.mem_univ _
  rw [sdpgSlackAlmObj_eq_complete_square f B hβ.ne', sdpgReducedAlmObj_def,
    metricProj_eq_nearestPointProj hne hclosed hconv, ← dist_eq_norm,
    Metric.dist_nearestPointProj_of_mem_unpSet hunp]

/-- The reduced ALM objective is a lower bound for the slack ALM objective over all
$y \in \mathcal{P}$. -/
theorem sdpgReducedAlmObj_le_sdpgSlackAlmObj (f : Matrix.SymmFrobenius ι → ℝ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) {P : Set (EuclideanSpace ℝ ρ)}
    {β : ℝ} (hβ : 0 < β) (mu : EuclideanSpace ℝ ρ) (X : Matrix.SymmFrobenius ι)
    {y : EuclideanSpace ℝ ρ} (hy : y ∈ P) :
    sdpgReducedAlmObj f B P β mu X ≤ sdpgSlackAlmObj f B β mu X y := by
  have hle : Metric.infDist (B X - β⁻¹ • mu) P ≤ ‖(B X - β⁻¹ • mu) - y‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hy
  have hsq : Metric.infDist (B X - β⁻¹ • mu) P ^ 2 ≤ ‖(B X - β⁻¹ • mu) - y‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hle 2
  have hmul : (β / 2) * Metric.infDist (B X - β⁻¹ • mu) P ^ 2 ≤
      (β / 2) * ‖(B X - β⁻¹ • mu) - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  rw [sdpgReducedAlmObj_def, sdpgSlackAlmObj_eq_complete_square f B hβ.ne']
  linarith

/-- Among $y \in \mathcal{P}$, the slack ALM objective attains the reduced ALM value if and only
if $y = \Pi_{\mathcal{P}}(\mathcal{B}(X) - \beta^{-1}\mu)$. -/
theorem sdpgSlackAlmObj_eq_reduced_iff (f : Matrix.SymmFrobenius ι → ℝ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) {P : Set (EuclideanSpace ℝ ρ)}
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    {β : ℝ} (hβ : 0 < β) (mu : EuclideanSpace ℝ ρ) (X : Matrix.SymmFrobenius ι)
    {y : EuclideanSpace ℝ ρ} (hy : y ∈ P) :
    sdpgSlackAlmObj f B β mu X y = sdpgReducedAlmObj f B P β mu X ↔
      y = Optimization.metricProj P (B X - β⁻¹ • mu) := by
  have hunp : B X - β⁻¹ • mu ∈ Metric.unpSet P := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hclosed hconv]
    exact Set.mem_univ _
  rw [sdpgSlackAlmObj_eq_complete_square f B hβ.ne', sdpgReducedAlmObj_def,
    metricProj_eq_nearestPointProj hne hclosed hconv]
  have hβ2 : (β / 2 : ℝ) ≠ 0 := by linarith
  calc
    f X + (β / 2) * ‖(B X - β⁻¹ • mu) - y‖ ^ 2 - ‖mu‖ ^ 2 / (2 * β) =
        f X + (β / 2) * Metric.infDist (B X - β⁻¹ • mu) P ^ 2 - ‖mu‖ ^ 2 / (2 * β)
      ↔ (β / 2) * ‖(B X - β⁻¹ • mu) - y‖ ^ 2 =
          (β / 2) * Metric.infDist (B X - β⁻¹ • mu) P ^ 2 := by
        constructor <;> intro h <;> linarith
    _ ↔ ‖(B X - β⁻¹ • mu) - y‖ ^ 2 = Metric.infDist (B X - β⁻¹ • mu) P ^ 2 :=
        mul_right_inj' hβ2
    _ ↔ dist (B X - β⁻¹ • mu) y = Metric.infDist (B X - β⁻¹ • mu) P := by
        rw [← dist_eq_norm]
        constructor
        · intro h
          have h1 := congrArg Real.sqrt h
          rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq Metric.infDist_nonneg] at h1
        · intro h
          rw [h]
    _ ↔ y ∈ Metric.metricProjSet P (B X - β⁻¹ • mu) := by
        rw [Metric.mem_metricProjSet_iff_dist_eq_infDist]
        exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
    _ ↔ y = Metric.nearestPointProj P (B X - β⁻¹ • mu) := by
        rw [Metric.metricProjSet_eq_singleton_of_mem_unpSet hunp, Set.mem_singleton_iff]

/-- Exact Fréchet gradient of the reduced general-SDP ALM subproblem objective. -/
theorem hasGradientAt_sdpgReducedAlmObj {f : Matrix.SymmFrobenius ι → ℝ}
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) {P : Set (EuclideanSpace ℝ ρ)}
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (β : ℝ) (mu : EuclideanSpace ℝ ρ) {gX X : Matrix.SymmFrobenius ι}
    (hf : HasGradientAt f gX X) :
    HasGradientAt (sdpgReducedAlmObj f B P β mu)
      (gX + β • B.adjoint
        (B X - β⁻¹ • mu - Optimization.metricProj P (B X - β⁻¹ • mu))) X := by
  let u : EuclideanSpace ℝ ρ := B X - β⁻¹ • mu
  let w : EuclideanSpace ℝ ρ := u - Optimization.metricProj P u
  have hdist : HasFDerivAt (VariationalAnalysis.halfInfDistSq P)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ρ) w) u := by
    have h := VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex
      hne hclosed hconv u
    rw [← metricProj_eq_nearestPointProj hne hclosed hconv u] at h
    exact h.hasFDerivAt
  have haff : HasFDerivAt (fun Z : Matrix.SymmFrobenius ι ↦ B Z - β⁻¹ • mu) B X :=
    B.hasFDerivAt.sub_const (β⁻¹ • mu)
  have hcomp := hdist.comp X haff
  have hadj : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ρ) w).comp B =
      InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι) (B.adjoint w) := by
    ext H
    simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hadj] at hcomp
  have hscaled := hcomp.const_mul β
  have hsum := (hf.hasFDerivAt.add hscaled).sub_const (‖mu‖ ^ 2 / (2 * β))
  have hcongr : sdpgReducedAlmObj f B P β mu =ᶠ[nhds X]
      fun Z ↦ (f + fun y ↦ β * (VariationalAnalysis.halfInfDistSq P ∘
        fun Z ↦ B Z - β⁻¹ • mu) y) Z - ‖mu‖ ^ 2 / (2 * β) := by
    refine Filter.Eventually.of_forall fun Z ↦ ?_
    simp only [Pi.add_apply, Function.comp_apply, sdpgReducedAlmObj_def,
      VariationalAnalysis.halfInfDistSq_def]
    ring
  have hsum' := hsum.congr_of_eventuallyEq hcongr
  have hderiv : InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι) gX +
      β • InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι) (B.adjoint w) =
      InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι) (gX + β • B.adjoint w) := by
    rw [map_add, map_smul]
  rw [hderiv] at hsum'
  exact hasGradientAt_iff_hasFDerivAt.mpr hsum'

/-- Closed-form gradient formula for the reduced general-SDP ALM subproblem objective. -/
theorem gradient_sdpgReducedAlmObj_eq {f : Matrix.SymmFrobenius ι → ℝ}
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) {P : Set (EuclideanSpace ℝ ρ)}
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (β : ℝ) (mu : EuclideanSpace ℝ ρ) (hf_diff : Differentiable ℝ f)
    (X : Matrix.SymmFrobenius ι) :
    gradient (sdpgReducedAlmObj f B P β mu) X =
      gradient f X + β • B.adjoint
        (B X - β⁻¹ • mu - Optimization.metricProj P (B X - β⁻¹ • mu)) :=
  (hasGradientAt_sdpgReducedAlmObj B hne hclosed hconv β mu (hf_diff X).hasGradientAt).gradient

/-- If $f$ is continuously differentiable, then the reduced general-SDP ALM subproblem objective
is continuously differentiable. -/
theorem continuous_gradient_sdpgReducedAlmObj {f : Matrix.SymmFrobenius ι → ℝ}
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) {P : Set (EuclideanSpace ℝ ρ)}
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (β : ℝ) (mu : EuclideanSpace ℝ ρ)
    (hf_diff : Differentiable ℝ f) (hf_cont : Continuous (gradient f)) :
    Continuous (gradient (sdpgReducedAlmObj f B P β mu)) := by
  have hgrad : gradient (sdpgReducedAlmObj f B P β mu) =
      fun X ↦ gradient f X + β • B.adjoint
        (B X - β⁻¹ • mu - Optimization.metricProj P (B X - β⁻¹ • mu)) :=
    funext fun X ↦ gradient_sdpgReducedAlmObj_eq B hne hclosed hconv β mu hf_diff X
  rw [hgrad]
  have haff : Continuous fun X : Matrix.SymmFrobenius ι ↦ B X - β⁻¹ • mu :=
    B.continuous.sub continuous_const
  exact hf_cont.add
    ((B.adjoint.continuous.comp
      (haff.sub ((Optimization.continuous_metricProj P).comp haff))).const_smul β)

/-- Equivalent residual form of the dual multiplier update for the conic constraint:
$\mu^+ = \beta (\Pi_{\mathcal{P}}(u) - u) = \mu - \beta (\mathcal{B}(X) - y^+)$. -/
theorem mu_update_eq_sub_smul (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (P : Set (EuclideanSpace ℝ ρ)) {β : ℝ} (hβ : 0 < β) (mu : EuclideanSpace ℝ ρ)
    (X : Matrix.SymmFrobenius ι) :
    β • (Optimization.metricProj P (B X - β⁻¹ • mu) - (B X - β⁻¹ • mu)) =
      mu - β • (B X - Optimization.metricProj P (B X - β⁻¹ • mu)) := by
  rw [smul_sub, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
  abel

/-- Difference identity $\mu - \mu^+ = \beta (\mathcal{B}(X) - y^+)$ for the dual update. -/
theorem sub_mu_update_eq_smul (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (P : Set (EuclideanSpace ℝ ρ)) {β : ℝ} (hβ : 0 < β) (mu : EuclideanSpace ℝ ρ)
    (X : Matrix.SymmFrobenius ι) :
    mu - β • (Optimization.metricProj P (B X - β⁻¹ • mu) - (B X - β⁻¹ • mu)) =
      β • (B X - Optimization.metricProj P (B X - β⁻¹ • mu)) := by
  rw [mu_update_eq_sub_smul B P hβ mu X]
  abel

/-- First-order optimality of the projected slack and updated multiplier:
$0 \in N_{\mathcal{P}}(y^+) + \{\mu^+\}$. -/
theorem zero_mem_normalCone_add_mu_update (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    {P : Set (EuclideanSpace ℝ ρ)} (hne : P.Nonempty) (hclosed : IsClosed P)
    (hconv : Convex ℝ P) {β : ℝ} (hβ : 0 < β) (mu : EuclideanSpace ℝ ρ)
    (X : Matrix.SymmFrobenius ι) :
    (0 : EuclideanSpace ℝ ρ) ∈
      Optimization.normalCone P (Optimization.metricProj P (B X - β⁻¹ • mu)) +
        {β • (Optimization.metricProj P (B X - β⁻¹ • mu) - (B X - β⁻¹ • mu))} := by
  let u : EuclideanSpace ℝ ρ := B X - β⁻¹ • mu
  let yPlus : EuclideanSpace ℝ ρ := Optimization.metricProj P u
  let muPlus : EuclideanSpace ℝ ρ := β • (yPlus - u)
  refine Set.mem_add.mpr ⟨-muPlus, ?_, muPlus, Set.mem_singleton muPlus, neg_add_cancel muPlus⟩
  have hneg : -muPlus = β • (u - yPlus) := by
    simp only [muPlus, ← smul_neg, neg_sub]
  rw [hneg]
  refine Optimization.smul_mem_normalCone hβ.le ?_
  rw [Optimization.mem_normalCone_iff]
  exact ⟨Optimization.metricProj_mem hne hclosed hconv u,
    fun y hy ↦ Optimization.inner_sub_metricProj_le_zero hne hclosed hconv u hy⟩

end ReducedALMSubproblem

/-! ### Facial constraint equivalences -/

section FacialConstraints

private theorem trace_mul_transpose_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) : (A * Aᵀ).trace = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [Matrix.trace] at h
    have hrow : ∀ i ∈ (Finset.univ : Finset α), (A * Aᵀ) i i = 0 := by
      have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_nonneg fun j _ ↦ by
          rw [Matrix.transpose_apply]; exact mul_self_nonneg _).mp h
      intro i hi
      simpa [Matrix.diag_apply] using h' i hi
    ext i j
    have hi := hrow i (Finset.mem_univ i)
    rw [Matrix.mul_apply] at hi
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      rw [Matrix.transpose_apply]; exact mul_self_nonneg _).mp hi j (Finset.mem_univ j)
    rw [Matrix.transpose_apply, mul_self_eq_zero] at hj
    exact hj
  · intro h
    rw [h, Matrix.zero_mul, Matrix.trace_zero]

/-- For a positive semidefinite matrix $X \in \mathbb{S}^\iota_+$, the facial constraint
$\langle X, U U^\top \rangle_F = 0$ is equivalent to $X U = 0$. -/
theorem facial_constraint_iff_mul_eq_zero {ι q : Type*} [Fintype ι] [Fintype q]
    {X : Matrix.SymmFrobenius ι} (hX : X ∈ ProperCone.psdCone ι) (U : Matrix ι q ℝ) :
    ⟪X, factorMatrix U⟫_ℝ = 0 ↔ X.toMatrix * U = 0 := by
  rw [ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX (factorMatrix_mem_psdCone U),
    toMatrix_factorMatrix]
  constructor
  · intro h
    rw [← trace_mul_transpose_eq_zero_iff]
    have hzero : (X.toMatrix * U) * (X.toMatrix * U)ᵀ = 0 := by
      calc
        (X.toMatrix * U) * (X.toMatrix * U)ᵀ
          = (X.toMatrix * (U * Uᵀ)) * X.toMatrixᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h, Matrix.zero_mul]
    rw [hzero, Matrix.trace_zero]
  · intro h
    rw [← Matrix.mul_assoc, h, Matrix.zero_mul]

/-- For a low-rank factor $R \in \mathbb{R}^{\iota \times \tau}$, the facial constraint
$\langle R R^\top, U U^\top \rangle_F = 0$ is equivalent to $U^\top R = 0$. -/
theorem facial_constraint_iff_transpose_mul_factor_eq_zero {ι τ q : Type*}
    [Fintype ι] [Fintype τ] [Fintype q] (R : Matrix ι τ ℝ) (U : Matrix ι q ℝ) :
    ⟪factorMatrix R, factorMatrix U⟫_ℝ = 0 ↔ Uᵀ * R = 0 := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_factorMatrix, toMatrix_factorMatrix,
    ← trace_mul_transpose_eq_zero_iff (Uᵀ * R)]
  have htr : ((R * Rᵀ) * (U * Uᵀ)).trace = ((Uᵀ * R) * (Uᵀ * R)ᵀ).trace := by
    calc
      ((R * Rᵀ) * (U * Uᵀ)).trace
        = (((R * Rᵀ) * U) * Uᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᵀ * ((R * Rᵀ) * U)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᵀ * R) * (Uᵀ * R)ᵀ).trace := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
  rw [htr]

end FacialConstraints

end Papers.arxiv_2605_17089
