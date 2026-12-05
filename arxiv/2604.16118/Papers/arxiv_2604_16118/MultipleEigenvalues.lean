module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bachmayr, Sebastian Krämer, Max
   Pfeffer, "Low-rank eigenvalue solvers for block-sparse matrix product states",
   arXiv:2604.16118v1, https://arxiv.org/abs/2604.16118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2604_16118.Preconditioning

/-!
# Simultaneous Approximation of Multiple Eigenvalues and Subspace Minimization

Formalization of Section 5 (`sec:multiple`) and Section 5.1 (`ssc:stepsize`) of
`arXiv:2604.16118v1`: multi-vector Rayleigh quotients, block residuals, exact preconditioner-sum
expansions, and rescaled subspace minimization, plus a formal discrepancy check for Algorithm
`alg:jointinnerpinvit`. Section 5.2 (`sec:jointMPS`, joint block-sparse MPS parameterization
`JointMPS` and the explicit `K = 4, N = 2, D = 2` example) lives in `JointMPS.lean`.

## Main declarations

- Multi-vector Gram matrices, Rayleigh quotients, and block residuals (`sec:multiple`): `gramOp`,
  `linCombVec`, `diagRayleigh`, `blockResidual`, `blockResidual_sqPrecond_eq_sum`,
  `gramOp_sqPrecond_eq_sum`, `blockResidual_sqPrecondOp_eq_sum`, `gramOp_sqPrecondOp_eq_sum`.
- Subspace minimization (`ssc:stepsize`): `concatVec`, `xiDiag`, `blockXi`, `reducedB`,
  `reducedM`, `isHermitian_reducedB`, `isHermitian_reducedM`, `gramOp_E_eq_xiDiag_sq`,
  `blockXi_inv_mul_gramOp_A_mul_inv`, `blockXi_inv_mul_gramOp_E_mul_inv`,
  `reduced_evp_rescaled_iff`, `subspaceUpdate`, `subspaceUpdate_eq_add`,
  `gramOp_subspaceUpdate_A`, `gramOp_subspaceUpdate_E`, `isDiagonal_gram_of_distinct_eigenvalues`,
  `subspaceUpdate_biOrthogonal`, `subspaceUpdate_rescaled_normal`,
  `erratum_jointinnerpinvit_delta_direction_false`.

## Source correspondence

Corresponds to `BKPsqpinvit.tex` (`arXiv:2604.16118v1`, Section 5,
L1616–1715 and L1822–1873):
- Multi-vector Rayleigh quotients & block residual (`rpara`, `respara`, L1618–1638, L1701).
- Section 5.1 (`ssc:stepsize`, `eq:subspacerescale`, `eq:Xnnormal`, L1647–1715).
- Algorithm `alg:jointinnerpinvit` (L1822–1873).

## Formalization Notes

One discrepancy in Algorithm `alg:jointinnerpinvit` (`BKPsqpinvit.tex`, L1829): the requirement
`δ ≤ 1 - λ₁ / λ₂` inverts both the fraction and the inequality compared with
`δ ≥ δ₀ := λ₂ / (λ₂ - λ₁) ∈ (1, ∞)` used in `aposterbound` (L1263, L1381, L1588); proved
incompatible with `δ > 1` and `eq:sinbound` in `erratum_jointinnerpinvit_delta_direction_false`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2604_16118

/-! ### Private Helpers -/

section Helpers

private lemma isHermitian_iff_transpose_eq_real {ι : Type*} (M : Matrix ι ι ℝ) :
    M.IsHermitian ↔ Mᵀ = M := by
  have h : Mᴴ = Mᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [Matrix.IsHermitian, h]

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x y : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  have hadj := Matrix.adjoint_toEuclideanCLM (𝕜 := ℝ) A
  calc ⟪A.toEuclideanLin x, y⟫_ℝ
      = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, y⟫_ℝ := by rw [Matrix.toEuclideanCLM_apply]
    _ = ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint y⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_right _ x y).symm
    _ = ⟪x, A.toEuclideanLin y⟫_ℝ := by rw [hadj, hA.eq, Matrix.toEuclideanCLM_apply]

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

private lemma diag_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (hd i)

end Helpers

/-! ### 1. Multi-Vector Gram Matrices, Rayleigh Quotients, and Block Residuals -/

section MultiVector

/-- Bilinear Gram matrix `(gramOp A X Y)_{ij} = ⟪A (X i), Y j⟫_ℝ`. -/
noncomputable def gramOp {V ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) (X : ι → V) (Y : κ → V) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ⟪A (X i), Y j⟫_ℝ
/-- Definitional expansion of `gramOp`. -/
theorem gramOp_def {V ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) (X : ι → V) (Y : κ → V) :
    gramOp A X Y = Matrix.of fun i j ↦ ⟪A (X i), Y j⟫_ℝ := by rfl
@[simp] theorem gramOp_apply {V ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) (X : ι → V) (Y : κ → V) (i : ι) (j : κ) :
    gramOp A X Y i j = ⟪A (X i), Y j⟫_ℝ := by rfl

/-- For a symmetric operator `A`, transposing `gramOp A X Y` swaps `X` and `Y`. -/
theorem gramOp_transpose {V ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V →ₗ[ℝ] V} (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (X : ι → V) (Y : κ → V) :
    (gramOp A X Y)ᵀ = gramOp A Y X := by
  ext i j; rw [Matrix.transpose_apply, gramOp_apply, gramOp_apply, hA, real_inner_comm]

/-- For a symmetric operator `A`, the self-Gram matrix `gramOp A X X` is symmetric. -/
theorem isHermitian_gramOp_self {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V →ₗ[ℝ] V} (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (X : ι → V) :
    (gramOp A X X).IsHermitian :=
  (isHermitian_iff_transpose_eq_real _).mpr (gramOp_transpose hA X X)

/-- Column linear combination `(X W)_j = ∑ i, W_{ij} • X_i`. -/
def linCombVec {V ι κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype ι]
    (X : ι → V) (W : Matrix ι κ ℝ) : κ → V := fun j ↦ ∑ i : ι, W i j • X i
/-- Definitional expansion of `linCombVec`. -/
theorem linCombVec_def {V ι κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype ι]
    (X : ι → V) (W : Matrix ι κ ℝ) : linCombVec X W = fun j ↦ ∑ i : ι, W i j • X i := by rfl
@[simp] theorem linCombVec_apply {V ι κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype ι]
    (X : ι → V) (W : Matrix ι κ ℝ) (j : κ) : linCombVec X W j = ∑ i : ι, W i j • X i := by rfl

/-- Associativity of column linear combinations: `(X W₁) W₂ = X (W₁ W₂)`. -/
theorem linCombVec_mul {V ι κ μ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype ι] [Fintype κ]
    (X : ι → V) (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ μ ℝ) :
    linCombVec (linCombVec X W₁) W₂ = linCombVec X (W₁ * W₂) := by
  funext l
  simp only [linCombVec_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

/-- Congruence law for Gram matrices: `(X W₁)ᵀ A (Y W₂) = W₁ᵀ (Xᵀ A Y) W₂`. -/
theorem gramOp_linCombVec {V ι₁ ι₂ κ₁ κ₂ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι₁] [Fintype ι₂] (A : V →ₗ[ℝ] V) (X : ι₁ → V) (Y : ι₂ → V)
    (W₁ : Matrix ι₁ κ₁ ℝ) (W₂ : Matrix ι₂ κ₂ ℝ) :
    gramOp A (linCombVec X W₁) (linCombVec Y W₂) = W₁ᵀ * gramOp A X Y * W₂ := by
  ext k l
  rw [gramOp_apply, linCombVec_apply, linCombVec_apply, map_sum, sum_inner, Matrix.mul_apply]
  simp_rw [map_smul, real_inner_smul_left, inner_sum, real_inner_smul_right, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [gramOp_apply]; ring

/-- Diagonal matrix `Λ(X) = diag(λ(x_1), ..., λ(x_D))` of Rayleigh quotients (`rpara`). -/
noncomputable def diagRayleigh {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (A E : V →ₗ[ℝ] V) (X : Fin D → V) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal fun i ↦ ⟪A (X i), X i⟫_ℝ / ⟪E (X i), X i⟫_ℝ
/-- Definitional expansion of `diagRayleigh`. -/
theorem diagRayleigh_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (A E : V →ₗ[ℝ] V) (X : Fin D → V) :
    diagRayleigh A E X = Matrix.diagonal fun i ↦ ⟪A (X i), X i⟫_ℝ / ⟪E (X i), X i⟫_ℝ := by rfl
@[simp] theorem diagRayleigh_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (A E : V →ₗ[ℝ] V) (X : Fin D → V) (i j : Fin D) :
    diagRayleigh A E X i j = if i = j then ⟪A (X i), X i⟫_ℝ / ⟪E (X i), X i⟫_ℝ else 0 := by
  rw [diagRayleigh_def, Matrix.diagonal_apply]

/-- Multi-vector block residual `R(X) = A X - E X Λ(X)` (`respara`, `BKPsqpinvit.tex`, L1636). -/
noncomputable def blockResidual {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (A E : V →ₗ[ℝ] V) (X : Fin D → V) : Fin D → V :=
  fun i ↦ A (X i) - (⟪A (X i), X i⟫_ℝ / ⟪E (X i), X i⟫_ℝ) • E (X i)
/-- Definitional expansion of `blockResidual`. -/
theorem blockResidual_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (A E : V →ₗ[ℝ] V) (X : Fin D → V) :
    blockResidual A E X =
      fun i ↦ A (X i) - (⟪A (X i), X i⟫_ℝ / ⟪E (X i), X i⟫_ℝ) • E (X i) := by rfl
@[simp] theorem blockResidual_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (A E : V →ₗ[ℝ] V) (X : Fin D → V) (i : Fin D) :
    blockResidual A E X i = A (X i) - (⟪A (X i), X i⟫_ℝ / ⟪E (X i), X i⟫_ℝ) • E (X i) := by rfl

/-- Columnwise identification `R(X)_i = A X_i - (E X Λ(X))_i`. -/
theorem blockResidual_eq_sub_linCombVec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (A E : V →ₗ[ℝ] V) (X : Fin D → V) (i : Fin D) :
    blockResidual A E X i = A (X i) - linCombVec (fun j ↦ E (X j)) (diagRayleigh A E X) i := by
  rw [blockResidual_apply, linCombVec_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact False.elim (h (Finset.mem_univ i))

/-- **Preconditioner double-sum expansion of the block residual (`respara`, L1636)**. -/
theorem blockResidual_sqPrecond_eq_sum {K D : ℕ} {I : Type*} (s : Finset I)
    (H_γ : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (S_term : I → Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (X : Fin D → EuclideanSpace ℝ (Fin K → Fin 2)) (i : Fin D) :
    let S := ∑ m ∈ s, S_term m
    let A := (S * H_γ * S).toEuclideanLin
    let E := (S * S).toEuclideanLin
    blockResidual A E X i =
      ∑ m ∈ s, ∑ m' ∈ s,
        ((S_term m * H_γ * S_term m').toEuclideanLin (X i) -
          (diagRayleigh A E X i i) • (S_term m * S_term m').toEuclideanLin (X i)) := by
  intro S A E
  have hSHS : S * H_γ * S = ∑ m ∈ s, ∑ m' ∈ s, S_term m * H_γ * S_term m' := by
    dsimp [S]; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  have hSS : S * S = ∑ m ∈ s, ∑ m' ∈ s, S_term m * S_term m' := by
    dsimp [S]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  have hA : A (X i) = ∑ m ∈ s, ∑ m' ∈ s, (S_term m * H_γ * S_term m').toEuclideanLin (X i) := by
    dsimp [A]; rw [hSHS]; simp [map_sum, LinearMap.sum_apply]
  have hE : E (X i) = ∑ m ∈ s, ∑ m' ∈ s, (S_term m * S_term m').toEuclideanLin (X i) := by
    dsimp [E]; rw [hSS]; simp [map_sum, LinearMap.sum_apply]
  rw [blockResidual_apply, diagRayleigh_apply, ite_eq_left rfl, hA, hE, Finset.smul_sum]
  simp_rw [Finset.smul_sum, ← Finset.sum_sub_distrib]

/-- **Exact preconditioner double-sum Gram formulas (`BKPsqpinvit.tex`, L1701)**. -/
theorem gramOp_sqPrecond_eq_sum {K D₁ D₂ : ℕ} {I : Type*} (s : Finset I)
    (H_γ : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (S_term : I → Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (hSymm : ∀ m ∈ s, (S_term m).IsHermitian)
    (Y : Fin D₁ → EuclideanSpace ℝ (Fin K → Fin 2))
    (Z : Fin D₂ → EuclideanSpace ℝ (Fin K → Fin 2)) :
    let S := ∑ m ∈ s, S_term m
    gramOp (S * H_γ * S).toEuclideanLin Y Z =
        ∑ m ∈ s, ∑ m' ∈ s,
          gramOp H_γ.toEuclideanLin
            (fun a ↦ (S_term m).toEuclideanLin (Y a))
            (fun b ↦ (S_term m').toEuclideanLin (Z b)) ∧
      gramOp (S * S).toEuclideanLin Y Z =
        ∑ m ∈ s, ∑ m' ∈ s,
          gramOp LinearMap.id
            (fun a ↦ (S_term m).toEuclideanLin (Y a))
            (fun b ↦ (S_term m').toEuclideanLin (Z b)) := by
  intro S
  have hS_symm : S.IsHermitian := by
    dsimp [S]; rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun m hm ↦ (hSymm m hm).eq
  have hS_apply : ∀ w : EuclideanSpace ℝ (Fin K → Fin 2),
      S.toEuclideanLin w = ∑ m ∈ s, (S_term m).toEuclideanLin w := fun w ↦ by
    dsimp [S]; simp [map_sum, LinearMap.sum_apply]
  constructor <;> (ext i j; rw [gramOp_apply, toEuclideanLin_mul_apply])
  · rw [toEuclideanLin_mul_apply, inner_toEuclideanLin_symm hS_symm, hS_apply (Y i), hS_apply (Z j),
      map_sum, sum_inner, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum, Matrix.sum_apply]; exact Finset.sum_congr rfl fun m' _ ↦ rfl
  · rw [inner_toEuclideanLin_symm hS_symm, hS_apply (Y i), hS_apply (Z j), sum_inner,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum, Matrix.sum_apply]; exact Finset.sum_congr rfl fun m' _ ↦ rfl

/-- Specialization of `blockResidual_sqPrecond_eq_sum` to `sqPrecondOp` and `sqPrecondTerm`. -/
theorem blockResidual_sqPrecondOp_eq_sum {K D : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ : ℝ)
    (H_γ : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (X : Fin D → EuclideanSpace ℝ (Fin K → Fin 2)) (i : Fin D) :
    let S := sqPrecondOp d t_min t_max C_lower C_upper c₀
    let A := (S * H_γ * S).toEuclideanLin
    let E := (S * S).toEuclideanLin
    let s := Finset.Icc (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
      (NumericalAnalysis.invSqrtUpperIdx c₀)
    blockResidual A E X i =
      ∑ m ∈ s, ∑ m' ∈ s,
        ((sqPrecondTerm d t_min C_lower C_upper c₀ m * H_γ *
            sqPrecondTerm d t_min C_lower C_upper c₀ m').toEuclideanLin (X i) -
          (diagRayleigh A E X i i) •
            (sqPrecondTerm d t_min C_lower C_upper c₀ m *
              sqPrecondTerm d t_min C_lower C_upper c₀ m').toEuclideanLin (X i)) := by
  intro S A E s
  have hS := sqPrecondOp_eq_sum_kronProdMatrix d t_min t_max C_lower C_upper c₀
  simpa only [A, E, S, s, hS] using
    blockResidual_sqPrecond_eq_sum s H_γ (sqPrecondTerm d t_min C_lower C_upper c₀) X i

/-- Specialization of `gramOp_sqPrecond_eq_sum` to `sqPrecondOp` and `sqPrecondTerm`. -/
theorem gramOp_sqPrecondOp_eq_sum {K D₁ D₂ : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ : ℝ)
    (H_γ : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (Y : Fin D₁ → EuclideanSpace ℝ (Fin K → Fin 2))
    (Z : Fin D₂ → EuclideanSpace ℝ (Fin K → Fin 2)) :
    let S := sqPrecondOp d t_min t_max C_lower C_upper c₀
    let s := Finset.Icc (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
      (NumericalAnalysis.invSqrtUpperIdx c₀)
    gramOp (S * H_γ * S).toEuclideanLin Y Z =
        ∑ m ∈ s, ∑ m' ∈ s,
          gramOp H_γ.toEuclideanLin
            (fun a ↦ (sqPrecondTerm d t_min C_lower C_upper c₀ m).toEuclideanLin (Y a))
            (fun b ↦ (sqPrecondTerm d t_min C_lower C_upper c₀ m').toEuclideanLin (Z b)) ∧
      gramOp (S * S).toEuclideanLin Y Z =
        ∑ m ∈ s, ∑ m' ∈ s,
          gramOp LinearMap.id
            (fun a ↦ (sqPrecondTerm d t_min C_lower C_upper c₀ m).toEuclideanLin (Y a))
            (fun b ↦ (sqPrecondTerm d t_min C_lower C_upper c₀ m').toEuclideanLin (Z b)) := by
  intro S s
  have hS := sqPrecondOp_eq_sum_kronProdMatrix d t_min t_max C_lower C_upper c₀
  simpa only [S, s, hS] using
    gramOp_sqPrecond_eq_sum s H_γ (sqPrecondTerm d t_min C_lower C_upper c₀)
      (fun m _ ↦ isHermitian_sqPrecondTerm d t_min C_lower C_upper c₀ m) Y Z

end MultiVector

/-! ### 2. Section 5.1: Subspace Minimization and Rescaled Generalized EVP -/

section SubspaceMinimization

/-- Concatenated column family `𝒳 = (X^n  R^n)` indexed by `Fin D ⊕ Fin D` (L1653). -/
def concatVec {V : Type*} {D : ℕ} (X R : Fin D → V) : Fin D ⊕ Fin D → V := Sum.elim X R
/-- Definitional expansion of `concatVec`. -/
theorem concatVec_def {V : Type*} {D : ℕ} (X R : Fin D → V) :
    concatVec X R = Sum.elim X R := by rfl
@[simp] theorem concatVec_inl {V : Type*} {D : ℕ} (X R : Fin D → V) (i : Fin D) :
    concatVec X R (Sum.inl i) = X i := by rfl
@[simp] theorem concatVec_inr {V : Type*} {D : ℕ} (X R : Fin D → V) (i : Fin D) :
    concatVec X R (Sum.inr i) = R i := by rfl

/-- Block form of the Gram matrix on the concatenated basis `𝒳 = (X^n  R^n)`. -/
theorem gramOp_concatVec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    (A : V →ₗ[ℝ] V) (X R : Fin D → V) :
    gramOp A (concatVec X R) (concatVec X R) =
      Matrix.fromBlocks (gramOp A X X) (gramOp A X R) (gramOp A R X) (gramOp A R R) := by
  ext (i | i) (j | j) <;> simp

/-- Diagonal `E`-norm rescaling matrix `Ξ_x = diag(‖x_1‖_E, ..., ‖x_D‖_E)` (L1657). -/
noncomputable def xiDiag {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    (E : V →ₗ[ℝ] V) (X : Fin D → V) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt ⟪E (X i), X i⟫_ℝ
/-- Definitional expansion of `xiDiag`. -/
theorem xiDiag_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    (E : V →ₗ[ℝ] V) (X : Fin D → V) :
    xiDiag E X = Matrix.diagonal fun i ↦ Real.sqrt ⟪E (X i), X i⟫_ℝ := by rfl
@[simp] theorem xiDiag_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    (E : V →ₗ[ℝ] V) (X : Fin D → V) (i j : Fin D) :
    xiDiag E X i j = if i = j then Real.sqrt ⟪E (X i), X i⟫_ℝ else 0 := by
  rw [xiDiag_def, Matrix.diagonal_apply]

/-- Explicit diagonal form of `(xiDiag E X)⁻¹` when all columns have positive `E`-norm. -/
theorem xiDiag_inv_eq_diagonal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {E : V →ₗ[ℝ] V} {X : Fin D → V} (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) :
    (xiDiag E X)⁻¹ = Matrix.diagonal fun i ↦ (Real.sqrt ⟪E (X i), X i⟫_ℝ)⁻¹ :=
  diag_inv_eq fun i ↦ (Real.sqrt_pos.mpr (hX i)).ne'

/-- Right-inverse identity `xiDiag E X * (xiDiag E X)⁻¹ = 1` under positive `E`-norms. -/
theorem xiDiag_mul_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {E : V →ₗ[ℝ] V} {X : Fin D → V} (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) :
    xiDiag E X * (xiDiag E X)⁻¹ = 1 := by
  rw [xiDiag_inv_eq_diagonal hX, xiDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hX i)).ne'

/-- Left-inverse identity `(xiDiag E X)⁻¹ * xiDiag E X = 1` under positive `E`-norms. -/
theorem xiDiag_inv_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {E : V →ₗ[ℝ] V} {X : Fin D → V} (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) :
    (xiDiag E X)⁻¹ * xiDiag E X = 1 := by
  rw [xiDiag_inv_eq_diagonal hX, xiDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hX i)).ne'

/-- Symmetry of `(xiDiag E X)⁻¹`. -/
theorem xiDiag_inv_transpose {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (E : V →ₗ[ℝ] V) (X : Fin D → V) : ((xiDiag E X)⁻¹)ᵀ = (xiDiag E X)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, xiDiag_def, Matrix.diagonal_transpose]

/-- Block-diagonal rescaling matrix `diag(Ξ_x, Ξ_r)` (`BKPsqpinvit.tex`, L1655). -/
noncomputable def blockXi {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    (E : V →ₗ[ℝ] V) (X R : Fin D → V) : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℝ :=
  Matrix.fromBlocks (xiDiag E X) 0 0 (xiDiag E R)
/-- Definitional expansion of `blockXi`. -/
theorem blockXi_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    (E : V →ₗ[ℝ] V) (X R : Fin D → V) :
    blockXi E X R = Matrix.fromBlocks (xiDiag E X) 0 0 (xiDiag E R) := by rfl

/-- Block form of `(blockXi E X R)⁻¹` under positive `E`-norms on `X` and `R`. -/
theorem blockXi_inv_eq_fromBlocks {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ) :
    (blockXi E X R)⁻¹ = Matrix.fromBlocks (xiDiag E X)⁻¹ 0 0 (xiDiag E R)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [blockXi_def, Matrix.fromBlocks_multiply]
  simp [xiDiag_mul_inv hX, xiDiag_mul_inv hR, Matrix.fromBlocks_one]

/-- Right-inverse identity `blockXi E X R * (blockXi E X R)⁻¹ = 1`. -/
theorem blockXi_mul_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ) :
    blockXi E X R * (blockXi E X R)⁻¹ = 1 := by
  rw [blockXi_inv_eq_fromBlocks hX hR, blockXi_def, Matrix.fromBlocks_multiply]
  simp [xiDiag_mul_inv hX, xiDiag_mul_inv hR, Matrix.fromBlocks_one]

/-- Left-inverse identity `(blockXi E X R)⁻¹ * blockXi E X R = 1`. -/
theorem blockXi_inv_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ) :
    (blockXi E X R)⁻¹ * blockXi E X R = 1 := by
  rw [blockXi_inv_eq_fromBlocks hX hR, blockXi_def, Matrix.fromBlocks_multiply]
  simp [xiDiag_inv_mul hX, xiDiag_inv_mul hR, Matrix.fromBlocks_one]

/-- Symmetry of `(blockXi E X R)⁻¹`. -/
theorem blockXi_inv_transpose {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (E : V →ₗ[ℝ] V) (X R : Fin D → V) : ((blockXi E X R)⁻¹)ᵀ = (blockXi E X R)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, blockXi_def, Matrix.fromBlocks_transpose]; simp [xiDiag_def]

/-- Rescaled reduced stiffness matrix `B` (`BKPsqpinvit.tex`, L1669–1674). -/
noncomputable def reducedB {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    (A E : V →ₗ[ℝ] V) (X R : Fin D → V) : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℝ :=
  Matrix.fromBlocks (diagRayleigh A E X)
    ((xiDiag E X)⁻¹ * gramOp A X R * (xiDiag E R)⁻¹)
    ((xiDiag E R)⁻¹ * gramOp A R X * (xiDiag E X)⁻¹)
    ((xiDiag E R)⁻¹ * gramOp A R R * (xiDiag E R)⁻¹)
/-- Definitional expansion of `reducedB`. -/
theorem reducedB_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    (A E : V →ₗ[ℝ] V) (X R : Fin D → V) :
    reducedB A E X R = Matrix.fromBlocks (diagRayleigh A E X)
      ((xiDiag E X)⁻¹ * gramOp A X R * (xiDiag E R)⁻¹)
      ((xiDiag E R)⁻¹ * gramOp A R X * (xiDiag E X)⁻¹)
      ((xiDiag E R)⁻¹ * gramOp A R R * (xiDiag E R)⁻¹) := by rfl

/-- Rescaled reduced mass matrix `M` (`BKPsqpinvit.tex`, L1685–1690). -/
noncomputable def reducedM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    (E : V →ₗ[ℝ] V) (X R : Fin D → V) : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin D) (Fin D) ℝ)
    ((xiDiag E X)⁻¹ * gramOp E X R * (xiDiag E R)⁻¹)
    ((xiDiag E R)⁻¹ * gramOp E R X * (xiDiag E X)⁻¹)
    ((xiDiag E R)⁻¹ * gramOp E R R * (xiDiag E R)⁻¹)
/-- Definitional expansion of `reducedM`. -/
theorem reducedM_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    (E : V →ₗ[ℝ] V) (X R : Fin D → V) :
    reducedM E X R = Matrix.fromBlocks (1 : Matrix (Fin D) (Fin D) ℝ)
      ((xiDiag E X)⁻¹ * gramOp E X R * (xiDiag E R)⁻¹)
      ((xiDiag E R)⁻¹ * gramOp E R X * (xiDiag E X)⁻¹)
      ((xiDiag E R)⁻¹ * gramOp E R R * (xiDiag E R)⁻¹) := by rfl

/-- Symmetry of the rescaled reduced stiffness matrix `B` (`BKPsqpinvit.tex`, L1669–1675). -/
theorem isHermitian_reducedB {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    {A : V →ₗ[ℝ] V} (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (E : V →ₗ[ℝ] V) (X R : Fin D → V) :
    (reducedB A E X R).IsHermitian := by
  rw [isHermitian_iff_transpose_eq_real, reducedB_def, Matrix.fromBlocks_transpose]
  congr 1
  · rw [diagRayleigh_def, Matrix.diagonal_transpose]
  · simp [Matrix.transpose_mul, xiDiag_inv_transpose, gramOp_transpose hA, Matrix.mul_assoc]
  · simp [Matrix.transpose_mul, xiDiag_inv_transpose, gramOp_transpose hA, Matrix.mul_assoc]
  · simp [Matrix.transpose_mul, xiDiag_inv_transpose, gramOp_transpose hA, Matrix.mul_assoc]

/-- Symmetry of the rescaled reduced weight matrix `M` (`BKPsqpinvit.tex`, L1675–1690). -/
theorem isHermitian_reducedM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    {E : V →ₗ[ℝ] V} (hE : ∀ u v, ⟪E u, v⟫_ℝ = ⟪u, E v⟫_ℝ) (X R : Fin D → V) :
    (reducedM E X R).IsHermitian := by
  rw [isHermitian_iff_transpose_eq_real, reducedM_def, Matrix.fromBlocks_transpose]
  congr 1
  · exact Matrix.transpose_one
  · simp [Matrix.transpose_mul, xiDiag_inv_transpose, gramOp_transpose hE, Matrix.mul_assoc]
  · simp [Matrix.transpose_mul, xiDiag_inv_transpose, gramOp_transpose hE, Matrix.mul_assoc]
  · simp [Matrix.transpose_mul, xiDiag_inv_transpose, gramOp_transpose hE, Matrix.mul_assoc]

/-- Under `eq:Xnnormal` with positive `E`-norms, `(X^n)ᵀ E X^n = Ξ_x^2`,
`Ξ_x⁻¹ ((X^n)ᵀ A X^n) Ξ_x⁻¹ = Λ^n`, and `Ξ_x⁻¹ ((X^n)ᵀ E X^n) Ξ_x⁻¹ = I`. -/
theorem gramOp_E_eq_xiDiag_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    {A E : V →ₗ[ℝ] V} {X : Fin D → V} (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ)
    (hA_id : gramOp A X X = 1) (hAE : gramOp A X X = gramOp E X X * diagRayleigh A E X) :
    gramOp E X X = xiDiag E X * xiDiag E X ∧
      (xiDiag E X)⁻¹ * gramOp A X X * (xiDiag E X)⁻¹ = diagRayleigh A E X ∧
      (xiDiag E X)⁻¹ * gramOp E X X * (xiDiag E X)⁻¹ = 1 := by
  have hAii : ∀ i : Fin D, ⟪A (X i), X i⟫_ℝ = 1 := fun i ↦ by
    simpa using congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M i i) hA_id
  have hE_eq : gramOp E X X = xiDiag E X * xiDiag E X := by
    rw [xiDiag_def, Matrix.diagonal_mul_diagonal]; ext i j; rw [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, gramOp_apply, Real.mul_self_sqrt (hX i).le]
    · rw [ite_eq_right hij]
      have h := congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M i j) hAE
      rw [hA_id, Matrix.one_apply_ne hij, diagRayleigh_def, Matrix.mul_diagonal] at h
      have hpos : 0 < ⟪A (X j), X j⟫_ℝ / ⟪E (X j), X j⟫_ℝ := by
        rw [hAii j]; exact div_pos one_pos (hX j)
      exact (mul_eq_zero.mp h.symm).resolve_right hpos.ne'
  have hB11 : (xiDiag E X)⁻¹ * gramOp A X X * (xiDiag E X)⁻¹ = diagRayleigh A E X := by
    rw [hA_id, Matrix.mul_one, xiDiag_inv_eq_diagonal hX, Matrix.diagonal_mul_diagonal,
      diagRayleigh_def]
    congr 1; funext i; rw [hAii i, one_div, ← mul_inv, Real.mul_self_sqrt (hX i).le]
  have hM11 : (xiDiag E X)⁻¹ * gramOp E X X * (xiDiag E X)⁻¹ = 1 := by
    rw [hE_eq, ← Matrix.mul_assoc, xiDiag_inv_mul hX, Matrix.one_mul, xiDiag_mul_inv hX]
  exact ⟨hE_eq, hB11, hM11⟩

/-- Congruence identity `diag(Ξ_x, Ξ_r)⁻¹ (𝒳ᵀ A 𝒳) diag(Ξ_x, Ξ_r)⁻¹ = B` (L1663–1674). -/
theorem blockXi_inv_mul_gramOp_A_mul_inv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {D : ℕ} {A E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ)
    (hA_id : gramOp A X X = 1) (hAE : gramOp A X X = gramOp E X X * diagRayleigh A E X) :
    (blockXi E X R)⁻¹ * gramOp A (concatVec X R) (concatVec X R) * (blockXi E X R)⁻¹ =
      reducedB A E X R := by
  have h11 := (gramOp_E_eq_xiDiag_sq hX hA_id hAE).2.1
  rw [blockXi_inv_eq_fromBlocks hX hR, gramOp_concatVec, reducedB_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [h11]

/-- Congruence identity `diag(Ξ_x, Ξ_r)⁻¹ (𝒳ᵀ E 𝒳) diag(Ξ_x, Ξ_r)⁻¹ = M` (L1663, L1685–1690). -/
theorem blockXi_inv_mul_gramOp_E_mul_inv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {D : ℕ} {A E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ)
    (hA_id : gramOp A X X = 1) (hAE : gramOp A X X = gramOp E X X * diagRayleigh A E X) :
    (blockXi E X R)⁻¹ * gramOp E (concatVec X R) (concatVec X R) * (blockXi E X R)⁻¹ =
      reducedM E X R := by
  have h11 := (gramOp_E_eq_xiDiag_sq hX hA_id hAE).2.2
  rw [blockXi_inv_eq_fromBlocks hX hR, gramOp_concatVec, reducedM_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [h11]

/-- **Equivalence of the reduced and rescaled generalized eigenvalue problems (L1652–1698)**:
with `W = diag(Ξ_x, Ξ_r) V`, `(𝒳ᵀ A 𝒳) V = (𝒳ᵀ E 𝒳) V Λ_*` iff `B W = M W Λ_*`. -/
theorem reduced_evp_rescaled_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {A E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ)
    (hA_id : gramOp A X X = 1) (hAE : gramOp A X X = gramOp E X X * diagRayleigh A E X)
    (Vmat : Matrix (Fin D ⊕ Fin D) (Fin D) ℝ) (Λ_star : Matrix (Fin D) (Fin D) ℝ) :
    gramOp A (concatVec X R) (concatVec X R) * Vmat =
        gramOp E (concatVec X R) (concatVec X R) * Vmat * Λ_star ↔
      reducedB A E X R * (blockXi E X R * Vmat) =
        reducedM E X R * (blockXi E X R * Vmat) * Λ_star := by
  rw [← blockXi_inv_mul_gramOp_A_mul_inv hX hR hA_id hAE,
    ← blockXi_inv_mul_gramOp_E_mul_inv hX hR hA_id hAE]
  have hL := blockXi_inv_mul hX hR
  have hR' := blockXi_mul_inv hX hR
  have hsimp : ∀ G : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℝ,
      (blockXi E X R)⁻¹ * G * (blockXi E X R)⁻¹ * (blockXi E X R * Vmat) =
        (blockXi E X R)⁻¹ * (G * Vmat) := fun G ↦ by
    calc (blockXi E X R)⁻¹ * G * (blockXi E X R)⁻¹ * (blockXi E X R * Vmat)
        = (blockXi E X R)⁻¹ * G * ((blockXi E X R)⁻¹ * blockXi E X R) * Vmat := by
            simp [Matrix.mul_assoc]
      _ = (blockXi E X R)⁻¹ * (G * Vmat) := by rw [hL, Matrix.mul_one, Matrix.mul_assoc]
  rw [hsimp, hsimp, Matrix.mul_assoc ((blockXi E X R)⁻¹)]
  exact ⟨fun heq ↦ by rw [heq], fun heq ↦ by
    simpa [← Matrix.mul_assoc, hR'] using congrArg (blockXi E X R * ·) heq⟩

/-- Unperturbed subspace-minimization update `X_* = 𝒳 diag(Ξ_x, Ξ_r)⁻¹ W` (L1706–1710). -/
noncomputable def subspaceUpdate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (E : V →ₗ[ℝ] V) (X R : Fin D → V)
    (W : Matrix (Fin D ⊕ Fin D) (Fin D) ℝ) : Fin D → V :=
  linCombVec (concatVec X R) ((blockXi E X R)⁻¹ * W)
/-- Definitional expansion of `subspaceUpdate`. -/
theorem subspaceUpdate_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} (E : V →ₗ[ℝ] V) (X R : Fin D → V) (W : Matrix (Fin D ⊕ Fin D) (Fin D) ℝ) :
    subspaceUpdate E X R W = linCombVec (concatVec X R) ((blockXi E X R)⁻¹ * W) := by rfl

/-- Block-split formula `X_* = X^n Ξ_x⁻¹ W_1 + R^n Ξ_r⁻¹ W_2` (`BKPsqpinvit.tex`, L1707). -/
theorem subspaceUpdate_eq_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ)
    (W : Matrix (Fin D ⊕ Fin D) (Fin D) ℝ) (j : Fin D) :
    let W₁ : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i k ↦ W (Sum.inl i) k
    let W₂ : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i k ↦ W (Sum.inr i) k
    subspaceUpdate E X R W j =
      linCombVec X ((xiDiag E X)⁻¹ * W₁) j + linCombVec R ((xiDiag E R)⁻¹ * W₂) j := by
  intro W₁ W₂
  rw [subspaceUpdate_def, linCombVec_apply, Fintype.sum_sum_type, blockXi_inv_eq_fromBlocks hX hR]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : (∑ k : Fin D,
        Matrix.fromBlocks (xiDiag E X)⁻¹ 0 0 (xiDiag E R)⁻¹ (Sum.inl i) (Sum.inr k) *
          W (Sum.inr k) j) = 0 := Finset.sum_eq_zero fun k _ ↦ by simp
    rw [concatVec_inl, Matrix.mul_apply, Fintype.sum_sum_type, h0, add_zero]; rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [concatVec_inr, Matrix.mul_apply, Fintype.sum_sum_type,
      Finset.sum_eq_zero (fun k _ ↦ by simp), zero_add]; rfl

/-- Reduced `A`-Gram identity `X_*ᵀ A X_* = Wᵀ B W` (`BKPsqpinvit.tex`, L1714). -/
theorem gramOp_subspaceUpdate_A {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {A E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ)
    (hA_id : gramOp A X X = 1) (hAE : gramOp A X X = gramOp E X X * diagRayleigh A E X)
    (W : Matrix (Fin D ⊕ Fin D) (Fin D) ℝ) :
    gramOp A (subspaceUpdate E X R W) (subspaceUpdate E X R W) =
      Wᵀ * reducedB A E X R * W := by
  rw [subspaceUpdate_def, gramOp_linCombVec, Matrix.transpose_mul, blockXi_inv_transpose,
    ← blockXi_inv_mul_gramOp_A_mul_inv hX hR hA_id hAE]
  simp [Matrix.mul_assoc]

/-- Reduced `E`-Gram identity `X_*ᵀ E X_* = Wᵀ M W` (`BKPsqpinvit.tex`, L1714). -/
theorem gramOp_subspaceUpdate_E {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {A E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ)
    (hA_id : gramOp A X X = 1) (hAE : gramOp A X X = gramOp E X X * diagRayleigh A E X)
    (W : Matrix (Fin D ⊕ Fin D) (Fin D) ℝ) :
    gramOp E (subspaceUpdate E X R W) (subspaceUpdate E X R W) =
      Wᵀ * reducedM E X R * W := by
  rw [subspaceUpdate_def, gramOp_linCombVec, Matrix.transpose_mul, blockXi_inv_transpose,
    ← blockXi_inv_mul_gramOp_E_mul_inv hX hR hA_id hAE]
  simp [Matrix.mul_assoc]

/-- For symmetric `B, M` and `B W = M W diag(lam)` with distinct `lam`, `Wᵀ M W` is diagonal. -/
theorem isDiagonal_gram_of_distinct_eigenvalues {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {B M : Matrix m m ℝ} {W : Matrix m n ℝ} {lam : n → ℝ}
    (hB : B.IsHermitian) (hM : M.IsHermitian)
    (hEV : B * W = M * W * Matrix.diagonal lam) (hinj : Function.Injective lam) :
    Wᵀ * M * W = Matrix.diagonal (fun i ↦ (Wᵀ * M * W) i i) := by
  have hBt : Bᵀ = B := (isHermitian_iff_transpose_eq_real B).mp hB
  have hMt : Mᵀ = M := (isHermitian_iff_transpose_eq_real M).mp hM
  have hcomm : Matrix.diagonal lam * (Wᵀ * M * W) = (Wᵀ * M * W) * Matrix.diagonal lam := by
    have h1 : Wᵀ * B * W = (Wᵀ * M * W) * Matrix.diagonal lam := by
      rw [Matrix.mul_assoc, hEV]; simp [Matrix.mul_assoc]
    have h2 : (Wᵀ * B * W)ᵀ = Wᵀ * B * W := by
      simp [Matrix.transpose_mul, hBt, Matrix.mul_assoc]
    have h3 : ((Wᵀ * M * W) * Matrix.diagonal lam)ᵀ = Matrix.diagonal lam * (Wᵀ * M * W) := by
      simp [Matrix.transpose_mul, hMt, Matrix.mul_assoc]
    rw [← h3, ← h1, h2]
  ext i j; rw [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij]
    have h := congrArg (fun Z : Matrix n n ℝ ↦ Z i j) hcomm
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hdiff : (lam i - lam j) * (Wᵀ * M * W) i j = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr fun heq ↦ hij (hinj heq))

/-- **Bi-orthogonality of the subspace update (L1712–1714)**:
when `B W = M W diag(lam)` and `Wᵀ M W = diag(dM)`, both `X_*ᵀ E X_*` and `X_*ᵀ A X_*` are
diagonal and satisfy `X_*ᵀ A X_* = (X_*ᵀ E X_*) diag(lam)`. -/
theorem subspaceUpdate_biOrthogonal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {A E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ)
    (hA_id : gramOp A X X = 1) (hAE : gramOp A X X = gramOp E X X * diagRayleigh A E X)
    {W : Matrix (Fin D ⊕ Fin D) (Fin D) ℝ} {lam dM : Fin D → ℝ}
    (hEV : reducedB A E X R * W = reducedM E X R * W * Matrix.diagonal lam)
    (hMdiag : Wᵀ * reducedM E X R * W = Matrix.diagonal dM) :
    let X_star := subspaceUpdate E X R W
    gramOp E X_star X_star = Matrix.diagonal dM ∧
      gramOp A X_star X_star = Matrix.diagonal (fun i ↦ dM i * lam i) ∧
      gramOp A X_star X_star = gramOp E X_star X_star * Matrix.diagonal lam := by
  intro X_star
  have hE : gramOp E X_star X_star = Matrix.diagonal dM := by
    rw [gramOp_subspaceUpdate_E hX hR hA_id hAE W, hMdiag]
  have hA_rel : gramOp A X_star X_star = gramOp E X_star X_star * Matrix.diagonal lam := by
    rw [gramOp_subspaceUpdate_A hX hR hA_id hAE W, gramOp_subspaceUpdate_E hX hR hA_id hAE W,
      Matrix.mul_assoc, hEV]
    simp [Matrix.mul_assoc]
  exact ⟨hE, by rw [hA_rel, hE, Matrix.diagonal_mul_diagonal], hA_rel⟩

/-- **Inductive preservation of `eq:Xnnormal` after column rescaling (L1714–1715)**. -/
theorem subspaceUpdate_rescaled_normal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : ℕ} {A E : V →ₗ[ℝ] V} {X R : Fin D → V}
    (hX : ∀ i, 0 < ⟪E (X i), X i⟫_ℝ) (hR : ∀ i, 0 < ⟪E (R i), R i⟫_ℝ)
    (hA_id : gramOp A X X = 1) (hAE : gramOp A X X = gramOp E X X * diagRayleigh A E X)
    {W : Matrix (Fin D ⊕ Fin D) (Fin D) ℝ} {lam dM : Fin D → ℝ}
    (hEV : reducedB A E X R * W = reducedM E X R * W * Matrix.diagonal lam)
    (hMdiag : Wᵀ * reducedM E X R * W = Matrix.diagonal dM)
    (hdM : ∀ i, 0 < dM i) (hlam : ∀ i, 0 < lam i) :
    let s : Fin D → ℝ := fun i ↦ (Real.sqrt (dM i * lam i))⁻¹
    let X_norm := subspaceUpdate E X R (W * Matrix.diagonal s)
    (∀ i, 0 < ⟪E (X_norm i), X_norm i⟫_ℝ) ∧
      gramOp A X_norm X_norm = 1 ∧
      diagRayleigh A E X_norm = Matrix.diagonal lam ∧
      gramOp A X_norm X_norm = gramOp E X_norm X_norm * diagRayleigh A E X_norm ∧
      gramOp E X_norm X_norm = xiDiag E X_norm * xiDiag E X_norm := by
  intro s X_norm
  have hbi := subspaceUpdate_biOrthogonal hX hR hA_id hAE hEV hMdiag
  have hX_eq : X_norm = linCombVec (subspaceUpdate E X R W) (Matrix.diagonal s) := by
    dsimp [X_norm]; rw [subspaceUpdate_def, subspaceUpdate_def, linCombVec_mul, Matrix.mul_assoc]
  have hA_norm : gramOp A X_norm X_norm = 1 := by
    rw [hX_eq, gramOp_linCombVec, Matrix.diagonal_transpose, hbi.2.1,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    have hpos := mul_pos (hdM i) (hlam i)
    dsimp [s]; rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hE_norm : gramOp E X_norm X_norm = Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
    rw [hX_eq, gramOp_linCombVec, Matrix.diagonal_transpose, hbi.1,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    have hpos := mul_pos (hdM i) (hlam i)
    dsimp [s]
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv, mul_comm (dM i)⁻¹,
      mul_assoc, inv_mul_cancel₀ (hdM i).ne', mul_one]
  have hE_pos : ∀ i, 0 < ⟪E (X_norm i), X_norm i⟫_ℝ := fun i ↦ by
    have h := congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M i i) hE_norm
    simp only [gramOp_apply, Matrix.diagonal_apply_eq] at h
    rw [h]; exact inv_pos.mpr (hlam i)
  have hRay : diagRayleigh A E X_norm = Matrix.diagonal lam := by
    rw [diagRayleigh_def]; congr 1; funext i
    have hAi := congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M i i) hA_norm
    have hEi := congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M i i) hE_norm
    simp only [gramOp_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at hAi hEi
    rw [hAi, hEi, div_inv_eq_mul, one_mul]
  have hAE_norm : gramOp A X_norm X_norm = gramOp E X_norm X_norm * diagRayleigh A E X_norm := by
    rw [hA_norm, hE_norm, hRay, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact (inv_mul_cancel₀ (hlam i).ne').symm
  exact ⟨hE_pos, hA_norm, hRay, hAE_norm, (gramOp_E_eq_xiDiag_sq hE_pos hA_norm hAE_norm).1⟩

/-- **Discrepancy witness for Algorithm `alg:jointinnerpinvit` (`BKPsqpinvit.tex`, L1829)**:
for any `0 < λ₁ < λ₂`, every `δ ≤ 1 - λ₁ / λ₂` satisfies `δ < 1 < λ₂ / (λ₂ - λ₁)` and
`δ (1 - λ₁ / λ₂) < 1`, violating `δ ≥ λ₂ / (λ₂ - λ₁)` and `δ > 1` required by `aposterbound`. -/
theorem erratum_jointinnerpinvit_delta_direction_false {lam₁ lam₂ δ : ℝ}
    (h₁ : 0 < lam₁) (h₁₂ : lam₁ < lam₂) (hδ : δ ≤ 1 - lam₁ / lam₂) :
    δ < 1 ∧ 1 < lam₂ / (lam₂ - lam₁) ∧ ¬ (lam₂ / (lam₂ - lam₁) ≤ δ) ∧
      δ * (1 - lam₁ / lam₂) < 1 := by
  have h₂ : 0 < lam₂ := h₁.trans h₁₂
  have hgap : 0 < lam₂ - lam₁ := sub_pos.mpr h₁₂
  have hratio_pos : 0 < lam₁ / lam₂ := div_pos h₁ h₂
  have hratio_lt : lam₁ / lam₂ < 1 := (div_lt_one h₂).mpr h₁₂
  have h1sub_pos : 0 < 1 - lam₁ / lam₂ := by linarith
  have h1sub_lt : 1 - lam₁ / lam₂ < 1 := by linarith
  have hδ_lt1 : δ < 1 := hδ.trans_lt h1sub_lt
  have hδ0_gt1 : 1 < lam₂ / (lam₂ - lam₁) := (one_lt_div hgap).mpr (by linarith)
  refine ⟨hδ_lt1, hδ0_gt1, not_le.mpr (hδ_lt1.trans hδ0_gt1), ?_⟩
  calc δ * (1 - lam₁ / lam₂) ≤ (1 - lam₁ / lam₂) * (1 - lam₁ / lam₂) :=
        mul_le_mul_of_nonneg_right hδ h1sub_pos.le
    _ < 1 * 1 := mul_lt_mul'' h1sub_lt h1sub_lt h1sub_pos.le h1sub_pos.le
    _ = 1 := one_mul 1

end SubspaceMinimization


end Papers.arxiv_2604_16118
