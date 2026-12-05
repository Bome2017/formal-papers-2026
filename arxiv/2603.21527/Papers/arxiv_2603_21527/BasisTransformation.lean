module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpei Miyamoto, "A linear-algebraic
   formulation of dimensional analysis with constraints", arXiv:2603.21527 (v2),
   https://arxiv.org/abs/2603.21527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21527.MechanicalElimination

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Basis Transformation and Invariance of the Reduction (`arXiv:2603.21527v2`, Appendix B.1)

Formalization of Appendix B.1 ("Transformation of the basis and constraint matrix") of Umpei
Miyamoto, *A linear-algebraic formulation of dimensional analysis with constraints*
(`arXiv:2603.21527v2`), verified using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_21527.isKernelBasisMatrix_mul`: invariance of `IsKernelBasisMatrix A E`
  under right-multiplication `E ↦ E * M` for invertible `M : Matrix (Fin d) (Fin d) ℝ`.
- `Papers.arxiv_2603_21527.logVec_piVec_mul`, `Papers.arxiv_2603_21527.piVec_mul_apply`:
  transformation laws `ln π̃ = Mᵀ ln π` and `π̃_k = ∏ j, π_j ^ (M j k)`.
- `Papers.arxiv_2603_21527.reducedConstraintMatrix_mul`,
  `Papers.arxiv_2603_21527.eq_reducedConstraintMatrix_mul_of_mul_transpose_eq`,
  `Papers.arxiv_2603_21527.reducedConstraintMatrix_mul_mul_transpose`: covariance
  `C̃ = C (Mᵀ)⁻¹`, uniqueness from `C * Eᵀ = J` and `C̃ * (E * M)ᵀ = J`, and `C̃ * (E * M)ᵀ = J`.
- `Papers.arxiv_2603_21527.rank_reducedConstraintMatrix_mul`,
  `Papers.arxiv_2603_21527.effectiveDimlessCount_mul`,
  `Papers.arxiv_2603_21527.effectiveDimlessCount_mul_eq_sub_rank`: invariance of `rank C` and
  `d_eff = d - rank C̃`.
- `Papers.arxiv_2603_21527.reducedConstraintMatrix_mul_mulVec_transpose_eq`,
  `Papers.arxiv_2603_21527.reducedConstraintMatrix_mulVec_eq_zero_iff_mul`,
  `Papers.arxiv_2603_21527.kerReducedConstraintMatrixMulEquiv`: invariance of the admissible
  subspace `ker C ≃ₗ[ℝ] ker C̃` under `v ↦ Mᵀ *ᵥ v`.
- `Papers.arxiv_2603_21527.basisTransformation_nondegenerate_witness`: unconditional
  non-degenerate witness with `M ≠ 1` and `C̃ ≠ C`.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2603.21527v2`, Appendix B.1, lines
  930–970):
  - Equation (79): `isKernelBasisMatrix_mul`.
  - Equation (80): `logVec_piVec_mul`, `piVec_mul_apply`.
  - Equations (81)–(82): `reducedConstraintMatrix_mul`,
    `eq_reducedConstraintMatrix_mul_of_mul_transpose_eq`,
    `reducedConstraintMatrix_mul_mul_transpose`.
  - Equation (83): `rank_reducedConstraintMatrix_mul`, `effectiveDimlessCount_mul`,
    `effectiveDimlessCount_mul_eq_sub_rank`.
  - Lines 969–970: `reducedConstraintMatrix_mul_mulVec_transpose_eq`,
    `reducedConstraintMatrix_mulVec_eq_zero_iff_mul`, `kerReducedConstraintMatrixMulEquiv`.

## Formalization notes

None in Appendix B.1.
-/

public section

namespace Papers.arxiv_2603_21527

open Function Matrix Module Set
open scoped Matrix

/-! ### Private invertibility and monomial helpers -/

private theorem isUnit_det_transpose_of_isUnit {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) : IsUnit Mᵀ.det :=
  Matrix.isUnit_det_transpose M ((Matrix.isUnit_iff_isUnit_det M).1 hM)

private theorem mul_nonsing_inv_self {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).1 hM)

private theorem nonsing_inv_mul_self {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).1 hM)

private theorem mul_nonsing_inv_transpose {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) : Mᵀ * (Mᵀ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv Mᵀ (isUnit_det_transpose_of_isUnit hM)

private theorem nonsing_inv_mul_transpose {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) : (Mᵀ)⁻¹ * Mᵀ = 1 :=
  Matrix.nonsing_inv_mul Mᵀ (isUnit_det_transpose_of_isUnit hM)

private theorem isUnit_inv_transpose_of_isUnit {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) : IsUnit (Mᵀ)⁻¹ :=
  ⟨⟨(Mᵀ)⁻¹, Mᵀ, nonsing_inv_mul_transpose hM, mul_nonsing_inv_transpose hM⟩, rfl⟩

private theorem piVec_eq_dimScaleFactor {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ)
    (x : Fin n → ℝ) : piVec E x = Matrix.dimScaleFactor E x := by
  ext k
  rw [piVec_apply, monomial_def, Matrix.dimScaleFactor_apply]
  rfl

/-! ### Kernel basis transformation and dimensionless coordinate transformation -/

/-- Right-multiplying a kernel basis matrix `E` of `A` by an invertible matrix `M` produces
another kernel basis matrix `E * M` of `A`. -/
theorem isKernelBasisMatrix_mul {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M) :
    IsKernelBasisMatrix A (E * M) where
  dim_eq := hE.dim_eq
  mul_eq_zero := by rw [← Matrix.mul_assoc, hE.mul_eq_zero, Matrix.zero_mul]
  rank_eq := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det M E ((Matrix.isUnit_iff_isUnit_det M).1 hM),
      hE.rank_eq]

/-- Under a change of kernel basis `E ↦ E * M`, the Euclidean logarithmic coordinate map
`Eᵀ ↦ (E * M)ᵀ` factors as `Mᵀ ∘ Eᵀ`. -/
theorem toEuclideanLin_transpose_mul {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (E * M)ᵀ y =
      Matrix.toEuclideanLin Mᵀ (Matrix.toEuclideanLin Eᵀ y) := by
  ext k
  change ((E * M)ᵀ *ᵥ WithLp.ofLp y) k = (Mᵀ *ᵥ (Eᵀ *ᵥ WithLp.ofLp y)) k
  rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Transformation of logarithmic dimensionless variables `ln π̃ = Mᵀ ln π` under `E ↦ E * M`. -/
theorem logVec_piVec_mul {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) {x : Fin n → ℝ} (hx : IsPosVec x) :
    logVec (piVec (E * M) x) = Matrix.toEuclideanLin Mᵀ (logVec (piVec E x)) := by
  rw [logVec_piVec (E * M) hx, logVec_piVec E hx, toEuclideanLin_transpose_mul]

/-- Power-product transformation `π̃_k = ∏ j, π_j ^ M_{jk}` under `E ↦ E * M` for positive
physical quantities `x`. -/
theorem piVec_mul_apply {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) {x : Fin n → ℝ} (hx : IsPosVec x) (k : Fin d) :
    piVec (E * M) x k = ∏ j : Fin d, (piVec E x j) ^ (M j k) := by
  rw [piVec_eq_dimScaleFactor, ← Matrix.dimScaleFactor_dimScaleFactor E M hx,
    Matrix.dimScaleFactor_apply, ← piVec_eq_dimScaleFactor]

/-! ### Transformation of the reduced constraint matrix and invariance of `rank C` and `d_eff` -/

/-- Transformation law `C̃ = C (Mᵀ)⁻¹` for the reduced constraint matrix under `E ↦ E * M` with
`M` invertible, valid for an arbitrary matrix `J`. -/
theorem reducedConstraintMatrix_mul {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    (J : Matrix (Fin l) (Fin n) ℝ) :
    reducedConstraintMatrix J (E * M) = reducedConstraintMatrix J E * (Mᵀ)⁻¹ := by
  have hEM : IsKernelBasisMatrix A (E * M) := isKernelBasisMatrix_mul hE hM
  let G : Matrix (Fin d) (Fin d) ℝ := Eᵀ * E
  let Q : Matrix (Fin d) (Fin d) ℝ := (E * M)ᵀ * (E * M)
  let P : Matrix (Fin d) (Fin d) ℝ := M⁻¹ * G⁻¹ * (Mᵀ)⁻¹
  have hGinv : G⁻¹ * G = 1 :=
    Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).1 hE.isUnit_transpose_mul_self)
  have hQinv : Q * Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).1 hEM.isUnit_transpose_mul_self)
  have hPQ : P * Q = 1 := by
    calc P * Q = (M⁻¹ * G⁻¹ * (Mᵀ)⁻¹) * (Mᵀ * G * M) := by
          simp only [P, Q, G, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M⁻¹ * (G⁻¹ * ((Mᵀ)⁻¹ * Mᵀ) * G) * M := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (G⁻¹ * G) * M := by rw [nonsing_inv_mul_transpose hM, Matrix.mul_one]
      _ = M⁻¹ * M := by rw [hGinv, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul_self hM
  have hQ_eq : Q⁻¹ = P := by
    calc Q⁻¹ = 1 * Q⁻¹ := (Matrix.one_mul _).symm
      _ = (P * Q) * Q⁻¹ := by rw [hPQ]
      _ = P * (Q * Q⁻¹) := Matrix.mul_assoc _ _ _
      _ = P * 1 := by rw [hQinv]
      _ = P := Matrix.mul_one _
  calc reducedConstraintMatrix J (E * M)
      = J * (E * M) * Q⁻¹ := rfl
    _ = J * (E * M) * (M⁻¹ * G⁻¹ * (Mᵀ)⁻¹) := by rw [hQ_eq]
    _ = J * E * (M * M⁻¹) * G⁻¹ * (Mᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = J * E * G⁻¹ * (Mᵀ)⁻¹ := by rw [mul_nonsing_inv_self hM, Matrix.mul_one]
    _ = reducedConstraintMatrix J E * (Mᵀ)⁻¹ := rfl

/-- Uniqueness form of the reduced constraint transformation: if `C * Eᵀ = J` and
`C_tilde * (E * M)ᵀ = J`, then `C_tilde = C * (Mᵀ)⁻¹`. -/
theorem eq_reducedConstraintMatrix_mul_of_mul_transpose_eq {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    {J : Matrix (Fin l) (Fin n) ℝ} {C C_tilde : Matrix (Fin l) (Fin d) ℝ}
    (hC : C * Eᵀ = J) (hC_tilde : C_tilde * (E * M)ᵀ = J) :
    C_tilde = C * (Mᵀ)⁻¹ := by
  have hC_eq : C = reducedConstraintMatrix J E :=
    eq_reducedConstraintMatrix_of_mul_transpose_eq hE hC
  have hCtilde_eq : C_tilde = reducedConstraintMatrix J (E * M) :=
    eq_reducedConstraintMatrix_of_mul_transpose_eq (isKernelBasisMatrix_mul hE hM) hC_tilde
  rw [hCtilde_eq, hC_eq, reducedConstraintMatrix_mul hE hM J]

/-- For a scale-invariant Jacobian `J`, the transformed reduced constraint matrix satisfies
`C̃ * (E * M)ᵀ = J`. -/
theorem reducedConstraintMatrix_mul_mul_transpose {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    {J : Matrix (Fin l) (Fin n) ℝ} (hJA : IsScaleInvariantJacobian A J) :
    reducedConstraintMatrix J (E * M) * (E * M)ᵀ = J :=
  reducedConstraintMatrix_mul_transpose (isKernelBasisMatrix_mul hE hM) hJA

/-- Rank invariance of the reduced constraint matrix: `rank C̃ = rank C` under `E ↦ E * M`. -/
theorem rank_reducedConstraintMatrix_mul {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    (J : Matrix (Fin l) (Fin n) ℝ) :
    (reducedConstraintMatrix J (E * M)).rank = (reducedConstraintMatrix J E).rank := by
  rw [reducedConstraintMatrix_mul hE hM J]
  exact Matrix.rank_mul_eq_left_of_isUnit_det (Mᵀ)⁻¹ (reducedConstraintMatrix J E)
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_inv_transpose_of_isUnit hM))

/-- Basis invariance of the effective dimensionless count: `d_eff` is invariant under
`E ↦ E * M`. -/
theorem effectiveDimlessCount_mul {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    (J : Matrix (Fin l) (Fin n) ℝ) :
    effectiveDimlessCount J (E * M) = effectiveDimlessCount J E := by
  rw [effectiveDimlessCount_eq_sub_rank_reducedConstraintMatrix (isKernelBasisMatrix_mul hE hM),
    effectiveDimlessCount_eq_sub_rank_reducedConstraintMatrix hE,
    rank_reducedConstraintMatrix_mul hE hM]

/-- Effective dimensionless count in the transformed basis: `d_eff = d - rank C̃`. -/
theorem effectiveDimlessCount_mul_eq_sub_rank {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    (J : Matrix (Fin l) (Fin n) ℝ) :
    effectiveDimlessCount J (E * M) = d - (reducedConstraintMatrix J (E * M)).rank :=
  effectiveDimlessCount_eq_sub_rank_reducedConstraintMatrix (isKernelBasisMatrix_mul hE hM) J

/-! ### Invariance of the admissible subspace `C δ(ln π) = 0` -/

/-- Evaluation invariance `C̃ (Mᵀ v) = C v` under the coordinate change `v ↦ Mᵀ v`. -/
theorem reducedConstraintMatrix_mul_mulVec_transpose_eq {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    (J : Matrix (Fin l) (Fin n) ℝ) (v : Fin d → ℝ) :
    reducedConstraintMatrix J (E * M) *ᵥ (Mᵀ *ᵥ v) = reducedConstraintMatrix J E *ᵥ v := by
  rw [reducedConstraintMatrix_mul hE hM J, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    nonsing_inv_mul_transpose hM, Matrix.mul_one]

/-- Admissible variation equivalence `C v = 0 ↔ C̃ (Mᵀ v) = 0`. -/
theorem reducedConstraintMatrix_mulVec_eq_zero_iff_mul {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    (J : Matrix (Fin l) (Fin n) ℝ) (v : Fin d → ℝ) :
    reducedConstraintMatrix J E *ᵥ v = 0 ↔
      reducedConstraintMatrix J (E * M) *ᵥ (Mᵀ *ᵥ v) = 0 := by
  rw [reducedConstraintMatrix_mul_mulVec_transpose_eq hE hM J v]

/-- Linear isomorphism `ker C ≃ₗ[ℝ] ker C̃` induced by `v ↦ Mᵀ *ᵥ v`, showing that the
admissible subspace `C δ(ln π) = 0` is invariant across kernel bases. -/
noncomputable def kerReducedConstraintMatrixMulEquiv {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    (J : Matrix (Fin l) (Fin n) ℝ) :
    LinearMap.ker (reducedConstraintMatrix J E).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (reducedConstraintMatrix J (E * M)).mulVecLin where
  toFun v := ⟨Mᵀ *ᵥ v.1, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      reducedConstraintMatrix_mul_mulVec_transpose_eq hE hM J v.1]
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using v.2⟩
  invFun w := ⟨(Mᵀ)⁻¹ *ᵥ w.1, by
    have hw : reducedConstraintMatrix J (E * M) *ᵥ w.1 = 0 := by
      simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using w.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hmul : reducedConstraintMatrix J E *ᵥ ((Mᵀ)⁻¹ *ᵥ w.1) =
        reducedConstraintMatrix J (E * M) *ᵥ w.1 := by
      rw [Matrix.mulVec_mulVec, ← reducedConstraintMatrix_mul hE hM J]
    rw [hmul, hw]⟩
  left_inv v := by
    ext j
    change ((Mᵀ)⁻¹ *ᵥ (Mᵀ *ᵥ v.1)) j = v.1 j
    rw [Matrix.mulVec_mulVec, nonsing_inv_mul_transpose hM, Matrix.one_mulVec]
  right_inv w := by
    ext j
    change (Mᵀ *ᵥ ((Mᵀ)⁻¹ *ᵥ w.1)) j = w.1 j
    rw [Matrix.mulVec_mulVec, mul_nonsing_inv_transpose hM, Matrix.one_mulVec]
  map_add' _ _ := by ext; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext; simp [Matrix.mulVec_smul]

@[simp]
theorem kerReducedConstraintMatrixMulEquiv_apply {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    (J : Matrix (Fin l) (Fin n) ℝ)
    (v : LinearMap.ker (reducedConstraintMatrix J E).mulVecLin) :
    (kerReducedConstraintMatrixMulEquiv hE hM J v : Fin d → ℝ) = Mᵀ *ᵥ (v : Fin d → ℝ) := by
  delta kerReducedConstraintMatrixMulEquiv
  rfl

@[simp]
theorem kerReducedConstraintMatrixMulEquiv_symm_apply {m n d l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    (J : Matrix (Fin l) (Fin n) ℝ)
    (w : LinearMap.ker (reducedConstraintMatrix J (E * M)).mulVecLin) :
    ((kerReducedConstraintMatrixMulEquiv hE hM J).symm w : Fin d → ℝ) =
      (Mᵀ)⁻¹ *ᵥ (w : Fin d → ℝ) := by
  delta kerReducedConstraintMatrixMulEquiv
  rfl

/-! ### Unconditional non-degenerate witness -/

/-- Unconditional non-degenerate Appendix B.1 witness with `m = 1`, `n = 3`, `d = 2`, `l = 1`,
`A = [1, 1, 0]`, kernel basis `E = [[1, 0], [-1, 0], [0, 1]]`, shear basis change
`M = [[1, 1], [0, 1]] ≠ 1`, and scale-invariant `J = [1, -1, 1] ≠ 0`, yielding
`C = [1, 1]`, `C̃ = [0, 1] ≠ C`, `rank C̃ = rank C = 1`, and `d_eff = 1`. -/
theorem basisTransformation_nondegenerate_witness :
    ∃ (A : Matrix (Fin 1) (Fin 3) ℝ) (E : Matrix (Fin 3) (Fin 2) ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℝ) (J : Matrix (Fin 1) (Fin 3) ℝ),
      A ≠ 0 ∧ A.rank = 1 ∧ IsKernelBasisMatrix A E ∧ IsUnit M ∧ M ≠ 1 ∧
      J ≠ 0 ∧ IsScaleInvariantJacobian A J ∧
      IsKernelBasisMatrix A (E * M) ∧
      reducedConstraintMatrix J (E * M) = reducedConstraintMatrix J E * (Mᵀ)⁻¹ ∧
      reducedConstraintMatrix J (E * M) ≠ reducedConstraintMatrix J E ∧
      (reducedConstraintMatrix J (E * M)).rank = 1 ∧
      (reducedConstraintMatrix J E).rank = 1 ∧
      effectiveDimlessCount J (E * M) = 1 ∧
      effectiveDimlessCount J E = 1 := by
  let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 0]]
  let E : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![0, 1]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
  let J : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, -1, 1]]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let Ctilde : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  have hAne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 0
  have hliA : LinearIndependent ℝ A.row := Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    fin_cases i; simpa [A] using congrFun hc 0
  have hArank : A.rank = 1 := (LinearIndependent.rank_matrix hliA).trans (Fintype.card_fin 1)
  have hE : IsKernelBasisMatrix A E := by
    refine ⟨by rw [dimlessCount_eq, hArank], ?_, ?_⟩
    · ext i k; fin_cases i; fin_cases k <;> simp [A, E, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [← Matrix.rank_transpose]
      have hliE : LinearIndependent ℝ Eᵀ.row := Fintype.linearIndependent_iff.2 fun c hc k ↦ by
        fin_cases k <;> [simpa [E] using congrFun hc 0; simpa [E] using congrFun hc 2]
      exact (LinearIndependent.rank_matrix hliE).trans (Fintype.card_fin 2)
  have hM_mul : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
  have hMinv_mul : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
  have hM : IsUnit M := ⟨⟨M, Minv, hM_mul, hMinv_mul⟩, rfl⟩
  have hM_ne : M ≠ 1 := fun h ↦ by simpa [M] using congrFun (congrFun h 0) 1
  have hJne : J ≠ 0 := fun h ↦ by simpa [J] using congrFun (congrFun h 0) 0
  have hJA : IsScaleInvariantJacobian A J :=
    (isScaleInvariantJacobian_iff_mul_transpose_eq_zero A J).2 <| by
      ext i k; fin_cases i; fin_cases k; simp [J, A, Matrix.mul_apply, Fin.sum_univ_three]
  have hEM : IsKernelBasisMatrix A (E * M) := isKernelBasisMatrix_mul hE hM
  have hCE : C * Eᵀ = J := by
    ext i j; fin_cases i; fin_cases j <;> simp [C, E, J, Matrix.mul_apply, Fin.sum_univ_two]
  have hC_eq : reducedConstraintMatrix J E = C :=
    (eq_reducedConstraintMatrix_of_mul_transpose_eq hE hCE).symm
  have hCtilde_ET : Ctilde * (E * M)ᵀ = J := by
    ext i j
    fin_cases i
    fin_cases j <;>
      simp [Ctilde, E, M, J, Matrix.mul_apply, Fin.sum_univ_two]
  have hCtilde_eq : reducedConstraintMatrix J (E * M) = Ctilde :=
    (eq_reducedConstraintMatrix_of_mul_transpose_eq hEM hCtilde_ET).symm
  have hC_ne : reducedConstraintMatrix J (E * M) ≠ reducedConstraintMatrix J E := by
    rw [hCtilde_eq, hC_eq]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Ctilde, C] at h00
  have hliC : LinearIndependent ℝ C.row := Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    fin_cases i; simpa [C] using congrFun hc 0
  have hCrank : (reducedConstraintMatrix J E).rank = 1 := by
    rw [hC_eq]
    exact (LinearIndependent.rank_matrix hliC).trans (Fintype.card_fin 1)
  have hCtrank : (reducedConstraintMatrix J (E * M)).rank = 1 := by
    rw [rank_reducedConstraintMatrix_mul hE hM J, hCrank]
  have hdeff : effectiveDimlessCount J E = 1 := by
    rw [effectiveDimlessCount_eq_sub_rank_reducedConstraintMatrix hE J, hCrank]
  have hdeff_tilde : effectiveDimlessCount J (E * M) = 1 := by
    rw [effectiveDimlessCount_mul hE hM J, hdeff]
  exact ⟨A, E, M, J, hAne, hArank, hE, hM, hM_ne, hJne, hJA, hEM,
    reducedConstraintMatrix_mul hE hM J, hC_ne, hCtrank, hCrank, hdeff_tilde, hdeff⟩

end Papers.arxiv_2603_21527
