module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Catherine E. Powell,
   Valeria Simoncini, "A class of low-rank short recurrences for nonsymmetric linear matrix
   equations", arXiv:2605.01276, https://arxiv.org/abs/2605.01276. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.MultitermSylvester
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Multiterm Matrix Equation Operators and Classical Vector Projection Methods

Core operator definitions, Kronecker-vectorization identities, Frobenius residual gradient
calculus, projected normal operators, and classical one-dimensional / `Orthomin` vector projection
Recurrences for `arXiv:2605.01276v2` (Sections 1, 2, and foundational operator equations of
Section 3).

## Main declarations

* `Papers.arxiv_2605_01276.multitermAdjoint`: Frobenius adjoint operator
  `X ↦ ∑ i, (A i)ᵀ * X * (B i)ᵀ` of `Matrix.multitermSylvesterMap A B`.
* `Papers.arxiv_2605_01276.blockRowAction`,
  `Papers.arxiv_2605_01276.blockRowTransposeAction`: horizontal block-row concatenations
  `A_⋆ • R = [A_1 R, …, A_p R]` and `B_⋆ᵀ • R = [B_1ᵀ R, …, B_pᵀ R]`.
* `Papers.arxiv_2605_01276.matrixResidual`, `Papers.arxiv_2605_01276.residualPhi`,
  `Papers.arxiv_2605_01276.residualPhiGrad`,
  `Papers.arxiv_2605_01276.hasGradientAt_residualPhi`: residual matrix `C Dᵀ - L(X)`, squared
  Frobenius residual `Φ(X) = ‖C Dᵀ - L(X)‖_F^2`, and its exact Frobenius gradient `-2 L*(R)`.
* `Papers.arxiv_2605_01276.lowRankUpdate`, `Papers.arxiv_2605_01276.projectedNormalOp`,
  `Papers.arxiv_2605_01276.projectedAlphaRHS`, `Papers.arxiv_2605_01276.projectedBetaRHS`:
  low-rank factored update `X + V_l α V_rᵀ` and projected normal equations for `α_k` and `β_k`.
* `Papers.arxiv_2605_01276.vecMRAlpha`, `Papers.arxiv_2605_01276.vecMRStep`,
  `Papers.arxiv_2605_01276.orthominLDirUpdate`, `Papers.arxiv_2605_01276.orthomin1Step`,
  `Papers.arxiv_2605_01276.orthomin1Iterates`: classical vector Minimal Residual (MR),
  `Orthomin(ℓ)`, and `Orthomin(1)` recurrences with local residual minimization and Petrov-Galerkin
  / `Aᵀ A`-orthogonality properties.

## Source correspondence

* `main_rev.tex`,
  `\label{eqn:Kron}` (lines 219–244): modeled via canonical `Matrix.multitermSylvesterMap` and
  `Matrix.multitermSylvesterKronecker` (`vec_multitermSylvesterMap`, `multiterm_eq_iff_kronecker`).
* `main_rev.tex`, Subsection 1.1 `\label{Notation}`
  (lines 292–310): `multitermAdjoint`, `blockRowAction`, `blockRowTransposeAction`.
* `main_rev.tex`, Section 2 `\label{sec:vectors}`,
  `\label{orthomin_recurrence}` (lines 316–352): `vecMRAlpha`, `vecMRStep`,
  `vecMR_isLeast_and_orthog`, `orthominBetaCoeff`, `orthominLDirUpdate`, `orthominL_dir_orthog`,
  `orthomin1Step`, `orthomin1Iterates`, `orthomin1Iterates_invariants`.
* `main_rev.tex`, and `Φ` gradient calculation (lines 359–505): `lowRankUpdate`,
  `projectedNormalOp`, `projectedNormalOp_eq_double_sum`, `projectedAlphaRHS`, `projectedBetaRHS`,
  `residualPhi`, `residualPhiGrad`, `hasGradientAt_residualPhi`.

## Source notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01276

open Matrix Filter
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Multiterm operator, Kronecker form, adjoint, and block-row actions -/

section MultitermFoundations

variable {ι m n q : Type*} [Fintype ι] [Fintype m] [Fintype n] [Fintype q]

/-- Equivalence between the multiterm matrix equation `∑ i, A i * X * B i = C * Dᵀ` and the
vectorized Kronecker linear system `(∑ i, (B i)ᵀ ⊗ₖ A i) *ᵥ X.vec = (C * Dᵀ).vec`. -/
theorem multiterm_eq_iff_kronecker
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ) :
    multitermSylvesterMap A B X = C * Dᵀ ↔
      multitermSylvesterKronecker A B *ᵥ X.vec = (C * Dᵀ).vec := by
  rw [← vec_inj, vec_multitermSylvesterMap]

end MultitermFoundations

section MultitermAdjoint

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- The Frobenius adjoint `X ↦ ∑ i, (A i)ᵀ * X * (B i)ᵀ` of the multiterm Sylvester operator
`Matrix.multitermSylvesterMap A B`. -/
def multitermAdjoint (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ :=
  multitermSylvesterMap (fun i ↦ (A i)ᵀ) (fun i ↦ (B i)ᵀ)

theorem multitermAdjoint_def (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) :
    multitermAdjoint A B = multitermSylvesterMap (fun i ↦ (A i)ᵀ) (fun i ↦ (B i)ᵀ) := by rfl

@[simp]
theorem multitermAdjoint_apply (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (X : Matrix m n ℝ) :
    multitermAdjoint A B X = ∑ i, (A i)ᵀ * X * (B i)ᵀ := by
  simp [multitermAdjoint]

/-- Adjointness of `Matrix.multitermSylvesterMap` and `multitermAdjoint` with respect to the
Frobenius inner product. -/
theorem frobenius_inner_multitermAdjoint (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (X Y : Matrix m n ℝ) :
    ⟪multitermSylvesterMap A B X, Y⟫_ℝ = ⟪X, multitermAdjoint A B Y⟫_ℝ :=
  frobenius_inner_multitermSylvesterMap_adjoint A B X Y

/-- Symmetric form of Frobenius adjointness placing `multitermAdjoint` in the first slot. -/
theorem frobenius_inner_multitermAdjoint_left (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (X Y : Matrix m n ℝ) :
    ⟪multitermAdjoint A B X, Y⟫_ℝ = ⟪X, multitermSylvesterMap A B Y⟫_ℝ := by
  rw [real_inner_comm, ← frobenius_inner_multitermAdjoint, real_inner_comm]

/-- Vectorizing `multitermAdjoint A B X` applies the transposed Kronecker matrix
`(multitermSylvesterKronecker A B)ᵀ`. -/
theorem vec_multitermAdjoint (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (X : Matrix m n ℝ) :
    (multitermAdjoint A B X).vec = (multitermSylvesterKronecker A B)ᵀ *ᵥ X.vec := by
  rw [multitermAdjoint_def, vec_multitermSylvesterMap, transpose_multitermSylvesterKronecker]

/-- Explicit `p^2`-term expansion of `L*(L(X)) = ∑ i, ∑ j, (A i)ᵀ * A j * X * B j * (B i)ᵀ`. -/
theorem multitermAdjoint_apply_multitermSylvesterMap
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (X : Matrix m n ℝ) :
    multitermAdjoint A B (multitermSylvesterMap A B X) =
      ∑ i, ∑ j, (A i)ᵀ * A j * X * B j * (B i)ᵀ := by
  simp only [multitermAdjoint_apply, multitermSylvesterMap_apply, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]

end MultitermAdjoint

section BlockRowActions

variable {ι m n s : Type*}

/-- Horizontal block-row concatenation `A_⋆ • R = [A_1 R, …, A_p R]` indexed by `ι × s`. -/
def blockRowAction [Fintype m] (A : ι → Matrix m m ℝ) (R : Matrix m s ℝ) :
    Matrix m (ι × s) ℝ :=
  Matrix.of fun r ic ↦ (A ic.1 * R) r ic.2

theorem blockRowAction_def [Fintype m] (A : ι → Matrix m m ℝ) (R : Matrix m s ℝ) :
    blockRowAction A R = Matrix.of fun r ic ↦ (A ic.1 * R) r ic.2 := by rfl

@[simp]
theorem blockRowAction_apply [Fintype m] (A : ι → Matrix m m ℝ) (R : Matrix m s ℝ)
    (r : m) (ic : ι × s) :
    blockRowAction A R r ic = (A ic.1 * R) r ic.2 := by rfl

/-- Transpose horizontal block-row concatenation `B_⋆ᵀ • R = [B_1ᵀ R, …, B_pᵀ R]`. -/
def blockRowTransposeAction [Fintype n] (B : ι → Matrix n n ℝ) (R : Matrix n s ℝ) :
    Matrix n (ι × s) ℝ :=
  blockRowAction (fun i ↦ (B i)ᵀ) R

theorem blockRowTransposeAction_def [Fintype n] (B : ι → Matrix n n ℝ) (R : Matrix n s ℝ) :
    blockRowTransposeAction B R = blockRowAction (fun i ↦ (B i)ᵀ) R := by rfl

@[simp]
theorem blockRowTransposeAction_apply [Fintype n] (B : ι → Matrix n n ℝ) (R : Matrix n s ℝ)
    (r : n) (ic : ι × s) :
    blockRowTransposeAction B R r ic = ((B ic.1)ᵀ * R) r ic.2 := by rfl

end BlockRowActions

/-! ### 2. Residual matrix, squared Frobenius objective `Φ`, and low-rank projected operators -/

section LowRankUpdate

variable {m n q_l q_r : Type*} [Fintype q_l] [Fintype q_r]

/-- Low-rank factored matrix update `X + V_l * α * V_rᵀ`. -/
def lowRankUpdate (X : Matrix m n ℝ) (V_l : Matrix m q_l ℝ)
    (α : Matrix q_l q_r ℝ) (V_r : Matrix n q_r ℝ) : Matrix m n ℝ :=
  X + V_l * α * V_rᵀ

theorem lowRankUpdate_def (X : Matrix m n ℝ) (V_l : Matrix m q_l ℝ)
    (α : Matrix q_l q_r ℝ) (V_r : Matrix n q_r ℝ) :
    lowRankUpdate X V_l α V_r = X + V_l * α * V_rᵀ := by rfl

@[simp]
theorem lowRankUpdate_zero (X : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    lowRankUpdate X V_l 0 V_r = X := by
  simp [lowRankUpdate]

/-- Vectorization of a factored term `V_l * α * V_rᵀ` equals `(V_r ⊗ₖ V_l) *ᵥ α.vec`. -/
theorem vec_mul_transpose_eq_kronecker_mulVec
    (V_l : Matrix m q_l ℝ) (α : Matrix q_l q_r ℝ) (V_r : Matrix n q_r ℝ) :
    (V_l * α * V_rᵀ).vec = (V_r ⊗ₖ V_l) *ᵥ α.vec :=
  (kronecker_mulVec_vec V_l α V_r).symm

end LowRankUpdate

section ResidualAndPhi

variable {ι m n q : Type*} [Fintype ι] [Fintype m] [Fintype n] [Fintype q]

/-- Residual matrix `R(X) = C * Dᵀ - L(X)` for the multiterm equation `L(X) = C * Dᵀ`. -/
def matrixResidual (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  C * Dᵀ - multitermSylvesterMap A B X

theorem matrixResidual_def (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ) :
    matrixResidual A B C D X = C * Dᵀ - multitermSylvesterMap A B X := by rfl

@[simp]
theorem matrixResidual_zero_right (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) :
    matrixResidual A B C D 0 = C * Dᵀ := by
  simp [matrixResidual]

/-- Updating `X` by `H` updates `matrixResidual` by `-L(H)`. -/
theorem matrixResidual_add (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X H : Matrix m n ℝ) :
    matrixResidual A B C D (X + H) =
      matrixResidual A B C D X - multitermSylvesterMap A B H := by
  rw [matrixResidual_def, matrixResidual_def, map_add, sub_sub]

/-- Updating `X` via `lowRankUpdate X V_l α V_r` updates the residual to
`R(X) - L(V_l * α * V_rᵀ)`. -/
theorem matrixResidual_lowRankUpdate {q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ)
    (V_l : Matrix m q_l ℝ) (α : Matrix q_l q_r ℝ) (V_r : Matrix n q_r ℝ) :
    matrixResidual A B C D (lowRankUpdate X V_l α V_r) =
      matrixResidual A B C D X - multitermSylvesterMap A B (V_l * α * V_rᵀ) := by
  rw [lowRankUpdate_def, matrixResidual_add]

/-- Vectorization of `matrixResidual A B C D X` equals `(C * Dᵀ).vec - A_kron *ᵥ X.vec`. -/
theorem vec_matrixResidual (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ) :
    (matrixResidual A B C D X).vec =
      (C * Dᵀ).vec - multitermSylvesterKronecker A B *ᵥ X.vec := by
  rw [matrixResidual_def, vec_sub, vec_multitermSylvesterMap]

/-- Squared Frobenius residual functional `Φ(X) = ‖C * Dᵀ - L(X)‖_F^2`. -/
def residualPhi (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ) : ℝ :=
  ‖matrixResidual A B C D X‖ ^ 2

theorem residualPhi_def (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ) :
    residualPhi A B C D X = ‖matrixResidual A B C D X‖ ^ 2 := by rfl

/-- Frobenius gradient `-2 L*(C * Dᵀ - L(X))` of the squared residual functional `Φ`. -/
def residualPhiGrad (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  (-2 : ℝ) • multitermAdjoint A B (matrixResidual A B C D X)

theorem residualPhiGrad_def (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ) :
    residualPhiGrad A B C D X =
      (-2 : ℝ) • multitermAdjoint A B (matrixResidual A B C D X) := by rfl

/-- Exact quadratic Taylor expansion of `residualPhi` along any perturbation `H`. -/
theorem residualPhi_add (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X H : Matrix m n ℝ) :
    residualPhi A B C D (X + H) =
      residualPhi A B C D X + ⟪residualPhiGrad A B C D X, H⟫_ℝ +
        ‖multitermSylvesterMap A B H‖ ^ 2 := by
  rw [residualPhi_def, residualPhi_def, matrixResidual_add, norm_sub_sq_real,
    residualPhiGrad_def, frobenius_inner_smul_left, conj_trivial,
    frobenius_inner_multitermAdjoint_left]
  ring

/-- The Frobenius gradient of `residualPhi A B C D` at `X` is `residualPhiGrad A B C D X`. -/
theorem hasGradientAt_residualPhi (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ) :
    HasGradientAt (residualPhi A B C D) (residualPhiGrad A B C D X) X := by
  classical
  have _ : CompleteSpace (Matrix m n ℝ) := inferInstanceAs (CompleteSpace (m → n → ℝ))
  let L := multitermSylvesterMap A B
  let K : ℝ := ∑ i, ∑ j, ‖L (Matrix.single i j (1 : ℝ))‖
  have hK : ∀ H : Matrix m n ℝ, ‖L H‖ ≤ K * ‖H‖ := fun H ↦ by
    have hL_eq : L H = ∑ i, ∑ j, H i j • L (Matrix.single i j (1 : ℝ)) := by
      have hdecomp : H = ∑ i, ∑ j, H i j • Matrix.single i j (1 : ℝ) := by
        ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul]
    rw [hL_eq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm ‖L _‖ ‖H‖]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs (H i j)).symm ▸ norm_apply_le_frobenius_norm H i j) (norm_nonneg _)
  rw [hasGradientAt_iff_isLittleO]
  have hrem : (fun Y : Matrix m n ℝ ↦
      residualPhi A B C D Y - residualPhi A B C D X -
        ⟪residualPhiGrad A B C D X, Y - X⟫_ℝ) =
      fun Y ↦ ‖L (Y - X)‖ ^ 2 := by
    ext Y
    have hadd := residualPhi_add A B C D X (Y - X)
    rw [add_sub_cancel] at hadd
    linarith
  have hbigO : (fun Y : Matrix m n ℝ ↦ ‖L (Y - X)‖ ^ 2) =O[𝓝 X]
      (fun Y ↦ ‖Y - X‖ * ‖Y - X‖) := by
    refine Asymptotics.IsBigO.of_bound (K ^ 2) (Filter.Eventually.of_forall fun Y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (norm_nonneg _)), ← sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK (Y - X)) 2
  have h1 : (fun Y : Matrix m n ℝ ↦ ‖Y - X‖) =o[𝓝 X] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_iff_norm_sub_tendsto_zero.mp Filter.tendsto_id)
  rw [hrem]
  exact hbigO.trans_isLittleO (by
    simpa only [one_mul, Asymptotics.isLittleO_norm_right] using
      h1.mul_isBigO (Asymptotics.isBigO_refl (fun Y ↦ ‖Y - X‖) (𝓝 X)))

end ResidualAndPhi

section ProjectedNormalOp

variable {ι m n q_l q_r : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- Right-hand side `V_lᵀ * L*(R) * V_r` of the projected equation for `α_k`. -/
def projectedAlphaRHS (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    Matrix q_l q_r ℝ :=
  V_lᵀ * multitermAdjoint A B R * V_r

theorem projectedAlphaRHS_def (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    projectedAlphaRHS A B R V_l V_r = V_lᵀ * multitermAdjoint A B R * V_r := by rfl

/-- Vectorization of `projectedAlphaRHS` equals `(A_kron * (V_r ⊗ₖ V_l))ᵀ *ᵥ R.vec`. -/
theorem vec_projectedAlphaRHS (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    (projectedAlphaRHS A B R V_l V_r).vec =
      (multitermSylvesterKronecker A B * (V_r ⊗ₖ V_l))ᵀ *ᵥ R.vec := by
  rw [projectedAlphaRHS_def, ← transpose_transpose V_r, ← kronecker_mulVec_vec,
    transpose_transpose, vec_multitermAdjoint, transpose_mul, transpose_kronecker, mulVec_mulVec]

/-- Right-hand side `-V_lᵀ * L*(L(R_{k+1})) * V_r` of the projected equation for `β_k`. -/
def projectedBetaRHS (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_next : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    Matrix q_l q_r ℝ :=
  -(V_lᵀ * multitermAdjoint A B (multitermSylvesterMap A B R_next) * V_r)

theorem projectedBetaRHS_def (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_next : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    projectedBetaRHS A B R_next V_l V_r =
      -(V_lᵀ * multitermAdjoint A B (multitermSylvesterMap A B R_next) * V_r) := by rfl

/-- Vectorization of `projectedBetaRHS` equals
`-((A_kron * (V_r ⊗ₖ V_l))ᵀ *ᵥ (A_kron *ᵥ R_next.vec))`. -/
theorem vec_projectedBetaRHS (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_next : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    (projectedBetaRHS A B R_next V_l V_r).vec =
      -((multitermSylvesterKronecker A B * (V_r ⊗ₖ V_l))ᵀ *ᵥ
        (multitermSylvesterKronecker A B *ᵥ R_next.vec)) := by
  rw [projectedBetaRHS_def, vec_neg, ← transpose_transpose V_r, ← kronecker_mulVec_vec,
    transpose_transpose, vec_multitermAdjoint, vec_multitermSylvesterMap, transpose_mul,
    transpose_kronecker, mulVec_mulVec]

variable [Fintype q_l] [Fintype q_r]

/-- Projected normal operator `α ↦ V_lᵀ * L*(L(V_l * α * V_rᵀ)) * V_r` governing the reduced
multiterm equations for both `α_k` and `β_k`. -/
def projectedNormalOp (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    Matrix q_l q_r ℝ →ₗ[ℝ] Matrix q_l q_r ℝ :=
  twoSidedProjOp ((multitermAdjoint A B).comp (multitermSylvesterMap A B)) V_l V_r

theorem projectedNormalOp_def (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    projectedNormalOp A B V_l V_r =
      twoSidedProjOp ((multitermAdjoint A B).comp (multitermSylvesterMap A B)) V_l V_r := by rfl

@[simp]
theorem projectedNormalOp_apply (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) (α : Matrix q_l q_r ℝ) :
    projectedNormalOp A B V_l V_r α =
      V_lᵀ * multitermAdjoint A B (multitermSylvesterMap A B (V_l * α * V_rᵀ)) * V_r := by rfl

/-- Explicit `p^2`-term representation of `projectedNormalOp`:
`∑ i, ∑ j, (V_lᵀ * (A i)ᵀ * A j * V_l) * α * (V_rᵀ * B j * (B i)ᵀ * V_r)`. -/
theorem projectedNormalOp_eq_double_sum (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) (α : Matrix q_l q_r ℝ) :
    projectedNormalOp A B V_l V_r α =
      ∑ i, ∑ j, (V_lᵀ * (A i)ᵀ * A j * V_l) * α * (V_rᵀ * B j * (B i)ᵀ * V_r) := by
  rw [projectedNormalOp_apply, multitermAdjoint_apply_multitermSylvesterMap]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- Frobenius bilinear identity for `projectedNormalOp`:
`⟪β, projectedNormalOp A B V_l V_r α⟫_ℝ = ⟪L(V_l * β * V_rᵀ), L(V_l * α * V_rᵀ)⟫_ℝ`. -/
theorem frobenius_inner_projectedNormalOp (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) (α β : Matrix q_l q_r ℝ) :
    ⟪β, projectedNormalOp A B V_l V_r α⟫_ℝ =
      ⟪multitermSylvesterMap A B (V_l * β * V_rᵀ),
        multitermSylvesterMap A B (V_l * α * V_rᵀ)⟫_ℝ := by
  rw [projectedNormalOp_def, frobenius_inner_twoSidedProjOp, LinearMap.comp_apply,
    ← frobenius_inner_multitermAdjoint]

/-- Vectorizing `projectedNormalOp A B V_l V_r α` applies `((A_kron * W)ᵀ * (A_kron * W))` to
`α.vec`, where `W = V_r ⊗ₖ V_l`. -/
theorem vec_projectedNormalOp (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) (α : Matrix q_l q_r ℝ) :
    (projectedNormalOp A B V_l V_r α).vec =
      ((multitermSylvesterKronecker A B * (V_r ⊗ₖ V_l))ᵀ *
        (multitermSylvesterKronecker A B * (V_r ⊗ₖ V_l))) *ᵥ α.vec := by
  rw [projectedNormalOp_apply]
  conv_lhs => rw [← transpose_transpose V_r]
  rw [← kronecker_mulVec_vec, transpose_transpose, vec_multitermAdjoint,
    vec_multitermSylvesterMap, vec_mul_transpose_eq_kronecker_mulVec]
  simp only [transpose_mul, transpose_kronecker, mulVec_mulVec, Matrix.mul_assoc]

end ProjectedNormalOp

/-! ### 3. Classical vector Minimal Residual and `Orthomin` projection methods (Section 2) -/

section VectorProjectionMethods

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vector residual `r = b - A x` on `EuclideanSpace ℝ ι`. -/
def vecResidual (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  b - A.toEuclideanLin x

@[simp]
theorem vecResidual_apply (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    vecResidual A b x = b - A.toEuclideanLin x := by rfl

/-- Step size `(A p)ᵀ r / (A p)ᵀ (A p)` for one-dimensional Minimal Residual / `Orthomin` updates
along direction `p` (`0` when `A p = 0`). -/
def vecProjAlpha (A : Matrix ι ι ℝ) (r p : EuclideanSpace ℝ ι) : ℝ :=
  ⟪A.toEuclideanLin p, r⟫_ℝ / ⟪A.toEuclideanLin p, A.toEuclideanLin p⟫_ℝ

theorem vecProjAlpha_def (A : Matrix ι ι ℝ) (r p : EuclideanSpace ℝ ι) :
    vecProjAlpha A r p =
      ⟪A.toEuclideanLin p, r⟫_ℝ / ⟪A.toEuclideanLin p, A.toEuclideanLin p⟫_ℝ := by rfl

/-- Vector Minimal Residual step size `α_k = (A r_k)ᵀ r_k / (A r_k)ᵀ (A r_k)`. -/
def vecMRAlpha (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) : ℝ :=
  vecProjAlpha A (vecResidual A b x) (vecResidual A b x)

/-- One step `x_{k+1} = x_k + α_k r_k` of the classical vector Minimal Residual (MR) iteration. -/
def vecMRStep (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x + (vecMRAlpha A b x) • vecResidual A b x

theorem vecMRStep_def (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    vecMRStep A b x = x + (vecMRAlpha A b x) • vecResidual A b x := by rfl

/-- For any direction `p`, `α = vecProjAlpha A (vecResidual A b x) p` enforces the Petrov-Galerkin
orthogonality `r_{k+1} ⊥ A p`. -/
theorem vecProj_residual_orthog (A : Matrix ι ι ℝ) (b x p : EuclideanSpace ℝ ι) :
    ⟪vecResidual A b (x + (vecProjAlpha A (vecResidual A b x) p) • p),
      A.toEuclideanLin p⟫_ℝ = 0 := by
  set r := vecResidual A b x
  set q := A.toEuclideanLin p
  have hres : vecResidual A b (x + (vecProjAlpha A r p) • p) = r - (vecProjAlpha A r p) • q := by
    simp [vecResidual, map_add, map_smul, r, q, sub_add_eq_sub_sub]
  rw [hres, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  by_cases hq : q = 0
  · simp [hq]
  · have hqq : ⟪q, q⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hq
    rw [vecProjAlpha_def, real_inner_comm q r, div_mul_cancel₀ _ hqq, sub_self]

/-- For any direction `p`, `vecProjAlpha A (vecResidual A b x) p` globally minimizes the
one-dimensional residual function `φ(α) = ‖b - A (x + α p)‖^2`. -/
theorem vecProj_isLeast_norm_sq (A : Matrix ι ι ℝ) (b x p : EuclideanSpace ℝ ι) :
    ∀ α : ℝ,
      ‖vecResidual A b (x + (vecProjAlpha A (vecResidual A b x) p) • p)‖ ^ 2 ≤
        ‖vecResidual A b (x + α • p)‖ ^ 2 := by
  intro α
  set α₀ := vecProjAlpha A (vecResidual A b x) p
  set r₁ := vecResidual A b (x + α₀ • p)
  have hsplit : vecResidual A b (x + α • p) = r₁ + (α₀ - α) • A.toEuclideanLin p := by
    simp only [r₁, vecResidual, map_add, map_smul]
    module
  have horth : ⟪r₁, (α₀ - α) • A.toEuclideanLin p⟫_ℝ = 0 := by
    rw [inner_smul_right, vecProj_residual_orthog, mul_zero]
  rw [hsplit, norm_add_sq_real, horth]
  nlinarith [sq_nonneg ‖(α₀ - α) • A.toEuclideanLin p‖]

/-- Classical vector Minimal Residual optimality and Petrov-Galerkin orthogonality
(`main_rev.tex`, equation `eqn:x_rec_MR`, lines 319–330): `vecMRAlpha` minimizes
`φ(α) = ‖b - A (x_k + α r_k)‖^2` and renders `r_{k+1}` orthogonal to `A r_k`. -/
theorem vecMR_isLeast_and_orthog (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    (∀ α : ℝ, ‖vecResidual A b (vecMRStep A b x)‖ ^ 2 ≤
      ‖vecResidual A b (x + α • vecResidual A b x)‖ ^ 2) ∧
      ⟪vecResidual A b (vecMRStep A b x), A.toEuclideanLin (vecResidual A b x)⟫_ℝ = 0 :=
  ⟨vecProj_isLeast_norm_sq A b x (vecResidual A b x),
    vecProj_residual_orthog A b x (vecResidual A b x)⟩

/-- Orthogonalization coefficient `β_k^{(j)} = -(A r_{k+1})ᵀ (A p_j) / (A p_j)ᵀ (A p_j)` in
`Orthomin(ℓ)` (`main_rev.tex`, equation `eqn:pvec`). -/
def orthominBetaCoeff (A : Matrix ι ι ℝ) (r_next p_j : EuclideanSpace ℝ ι) : ℝ :=
  -(⟪A.toEuclideanLin r_next, A.toEuclideanLin p_j⟫_ℝ /
    ⟪A.toEuclideanLin p_j, A.toEuclideanLin p_j⟫_ℝ)

theorem orthominBetaCoeff_def (A : Matrix ι ι ℝ) (r_next p_j : EuclideanSpace ℝ ι) :
    orthominBetaCoeff A r_next p_j =
      -(⟪A.toEuclideanLin r_next, A.toEuclideanLin p_j⟫_ℝ /
        ⟪A.toEuclideanLin p_j, A.toEuclideanLin p_j⟫_ℝ) := by rfl

/-- Direction update `p_{k+1} = r_{k+1} + ∑ j ∈ S, β_k^{(j)} p_j` of `Orthomin(ℓ)` over a finite
window `S` of previous directions (`main_rev.tex`, equation `eqn:pvec`). -/
def orthominLDirUpdate {J : Type*} (A : Matrix ι ι ℝ) (r_next : EuclideanSpace ℝ ι)
    (S : Finset J) (p : J → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  r_next + ∑ j ∈ S, (orthominBetaCoeff A r_next (p j)) • p j

/-- If the window images `{A p_j | j ∈ S}` are pairwise orthogonal, then `A p_{k+1}` produced by
`orthominLDirUpdate` is orthogonal to `A p_i` for every `i ∈ S`. -/
theorem orthominL_dir_orthog {J : Type*} (A : Matrix ι ι ℝ) (r_next : EuclideanSpace ℝ ι)
    (S : Finset J) (p : J → EuclideanSpace ℝ ι)
    (hPairwise : (S : Set J).Pairwise fun i j ↦
      ⟪A.toEuclideanLin (p i), A.toEuclideanLin (p j)⟫_ℝ = 0)
    {i : J} (hi : i ∈ S) :
    ⟪A.toEuclideanLin (orthominLDirUpdate A r_next S p), A.toEuclideanLin (p i)⟫_ℝ = 0 := by
  classical
  rw [orthominLDirUpdate, map_add, map_sum, inner_add_left, sum_inner]
  have hsum : (∑ j ∈ S, ⟪A.toEuclideanLin ((orthominBetaCoeff A r_next (p j)) • p j),
      A.toEuclideanLin (p i)⟫_ℝ) =
      orthominBetaCoeff A r_next (p i) * ⟪A.toEuclideanLin (p i), A.toEuclideanLin (p i)⟫_ℝ := by
    rw [Finset.sum_eq_single i]
    · rw [map_smul, inner_smul_left, RCLike.conj_to_real]
    · intro j hj hji
      rw [map_smul, inner_smul_left, RCLike.conj_to_real, hPairwise hj hi hji, mul_zero]
    · intro hni; exact absurd hi hni
  rw [hsum]
  by_cases hpi : A.toEuclideanLin (p i) = 0
  · simp [hpi]
  · have hne : ⟪A.toEuclideanLin (p i), A.toEuclideanLin (p i)⟫_ℝ ≠ 0 :=
      inner_self_ne_zero.mpr hpi
    rw [orthominBetaCoeff, neg_mul, div_mul_cancel₀ _ hne, add_neg_cancel]

/-- State `(x_k, r_k, p_k)` of the `Orthomin(1)` recurrence (`main_rev.tex`, equation
`orthomin_recurrence`, lines 347–351). -/
structure Orthomin1State (ι : Type*) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ ι
  /-- Current residual `r_k`. -/
  r : EuclideanSpace ℝ ι
  /-- Current search direction `p_k`. -/
  p : EuclideanSpace ℝ ι

/-- One step of classical `Orthomin(1)` (`main_rev.tex`, equation `orthomin_recurrence`). -/
def orthomin1Step (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (st : Orthomin1State ι) : Orthomin1State ι :=
  let α := vecProjAlpha A st.r st.p
  let x_next := st.x + α • st.p
  let r_next := vecResidual A b x_next
  let β := orthominBetaCoeff A r_next st.p
  let p_next := r_next + β • st.p
  ⟨x_next, r_next, p_next⟩

theorem orthomin1Step_def (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (st : Orthomin1State ι) :
    orthomin1Step A b st =
      let α := vecProjAlpha A st.r st.p
      let x_next := st.x + α • st.p
      let r_next := vecResidual A b x_next
      let β := orthominBetaCoeff A r_next st.p
      ⟨x_next, r_next, r_next + β • st.p⟩ := by rfl

/-- `Orthomin(1)` iterate sequence initialized with `r_0 = b - A x_0` and `p_0 = r_0`. -/
def orthomin1Iterates (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) : ℕ → Orthomin1State ι
  | 0 => ⟨x₀, vecResidual A b x₀, vecResidual A b x₀⟩
  | k + 1 => orthomin1Step A b (orthomin1Iterates A b x₀ k)

theorem orthomin1Iterates_zero (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    orthomin1Iterates A b x₀ 0 = ⟨x₀, vecResidual A b x₀, vecResidual A b x₀⟩ := by rfl

theorem orthomin1Iterates_succ (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    orthomin1Iterates A b x₀ (k + 1) = orthomin1Step A b (orthomin1Iterates A b x₀ k) := by rfl

/-- At every step `k` of `Orthomin(1)`: (1) `r_k = b - A x_k`, (2) `r_{k+1} ⊥ A p_k`, and
(3) `A p_{k+1} ⊥ A p_k`. -/
theorem orthomin1Iterates_invariants (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    let st := orthomin1Iterates A b x₀ k
    let st' := orthomin1Iterates A b x₀ (k + 1)
    st.r = vecResidual A b st.x ∧
      ⟪st'.r, A.toEuclideanLin st.p⟫_ℝ = 0 ∧
      ⟪A.toEuclideanLin st'.p, A.toEuclideanLin st.p⟫_ℝ = 0 := by
  have hr : ∀ m : ℕ,
      (orthomin1Iterates A b x₀ m).r = vecResidual A b (orthomin1Iterates A b x₀ m).x := by
    intro m
    cases m <;> rfl
  refine ⟨hr k, ?_, ?_⟩
  · change ⟪vecResidual A b ((orthomin1Iterates A b x₀ k).x +
      (vecProjAlpha A (orthomin1Iterates A b x₀ k).r (orthomin1Iterates A b x₀ k).p) •
        (orthomin1Iterates A b x₀ k).p),
      A.toEuclideanLin (orthomin1Iterates A b x₀ k).p⟫_ℝ = 0
    rw [hr k]
    exact vecProj_residual_orthog A b (orthomin1Iterates A b x₀ k).x (orthomin1Iterates A b x₀ k).p
  · set st := orthomin1Iterates A b x₀ k
    let S : Finset Unit := {()}
    have hsingleton : (S : Set Unit).Pairwise
        fun _ _ ↦ ⟪A.toEuclideanLin st.p, A.toEuclideanLin st.p⟫_ℝ = 0 := by
      intro u _ v _ huv; exact absurd (Subsingleton.elim u v) huv
    simpa [orthomin1Iterates, orthomin1Step, orthominLDirUpdate, S] using
      orthominL_dir_orthog A (vecResidual A b (st.x + (vecProjAlpha A st.r st.p) • st.p))
        S (fun _ ↦ st.p) hsingleton (Finset.mem_singleton_self ())

end VectorProjectionMethods

end Papers.arxiv_2605_01276
