module

public import Papers.arxiv_2609_07377.Preliminaries

/-!
# Matrix System for Rota–Baxter Operators on the Grassmann Algebra (`arXiv:2609.07377v2`)

This module formalizes Section 3 (*The Rota-Baxter operators on $\bigwedge(\mathbb{R}^2)$*) of
Kamran Shakoor and Noor-ul-Ain, *The Classification of the Rota-Baxter Operators on
Four-dimensional Grassmann Algebra* (`arXiv:2609.07377v2`,
`The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`).

Working over any commutative ring `R` on Mathlib's exterior algebra
`ExteriorAlgebra R (Fin 2 → R)` equipped with its standard four-element basis
`ExteriorAlgebra.finTwoBasis R`, we establish:

1. The `4 × 1` column extraction helper `Matrix.finFourCol` representing the column vectors `ηᵢ`
   of the `4 × 4` operator matrix `M = LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P`,
   together with the `4 × 16` multiplication structure-constant matrix
   `ExteriorAlgebra.finTwoProdMatrix R`, the left-multiplication matrices
   `ExteriorAlgebra.finTwoLeftMulMatrix R` and horizontal block matrix
   `ExteriorAlgebra.finTwoLeftMulBlock R`, and the right-multiplication matrices
   `ExteriorAlgebra.finTwoRightMulMatrix1 R`, `ExteriorAlgebra.finTwoRightMulMatrix2 R`, and
   `ExteriorAlgebra.finTwoRightMulMatrix3 R`.
2. The matrix expansion formulas for basis products `P (eᵢ) * P (eⱼ)`, `eᵢ * P (eⱼ)`, and
   `P (eᵢ) * eⱼ` (`j = 1, 2, 3`).
3. The matrix characterization `ExteriorAlgebra.IsFinTwoMatrixEquations` of Rota–Baxter operators
   of weight `w` (`ExteriorAlgebra.isRotaBaxterOperator_finTwo_iff_matrixEquations`, specialized to
   `ℝ` in `ExteriorAlgebra.isRotaBaxterOperator_finTwo_real_iff_matrixEquations`), together with
   entrywise matrix-product formulas and the explicit `55`-equation scalar polynomial coordinate
   expansions `ExteriorAlgebra.isFinTwoMatrixEquations_iff_coord` and
   `ExteriorAlgebra.isFinTwoMatrixEquations_zero_iff_coord`.
4. An explicit rank-one weight-`0` Rota–Baxter operator `ExteriorAlgebra.socleUnitOperator` on
   `ExteriorAlgebra ℝ (Fin 2 → ℝ)` witnessing that the literal compiled fourth matrix equation
   `ExteriorAlgebra.IsCompiledFourthMatrixEquation` (where `%^{T}` omits a transpose on line 573)
   fails without the transpose derived in the source proof.

## Main declarations

- `Matrix.finFourCol`: `4 × 1` column vector `ηᵢ` extracted from `M : Matrix (Fin 4) (Fin 4) R`.
- `ExteriorAlgebra.finTwoProdMatrix`: `4 × 16` structure-constant matrix `C` encoding basis
  multiplication in `ExteriorAlgebra R (Fin 2 → R)`.
- `ExteriorAlgebra.finTwoLeftMulMatrix`, `ExteriorAlgebra.finTwoLeftMulBlock`: `4 × 4` left
  basis-multiplication matrices `I₀, I₁, I₂, I₃` and their `4 × 16` horizontal block matrix
  `(I₀, I₁, I₂, I₃)`.
- `ExteriorAlgebra.finTwoRightMulMatrix1`, `ExteriorAlgebra.finTwoRightMulMatrix2`,
  `ExteriorAlgebra.finTwoRightMulMatrix3`: `4 × 4` right basis-multiplication matrices for
  `e₁, e₂, e₃`.
- `ExteriorAlgebra.finTwo_apply_mul_apply_eq`: matrix coordinate expansion of `P (eᵢ) * P (eⱼ)`.
- `ExteriorAlgebra.finTwo_basis_mul_apply_eq`, `ExteriorAlgebra.finTwo_apply_mul_basis_one_eq`,
  `ExteriorAlgebra.finTwo_apply_mul_basis_two_eq`,
  `ExteriorAlgebra.finTwo_apply_mul_basis_three_eq`: matrix coordinate expansions of
  `eᵢ * P (eⱼ)` and `P (eᵢ) * eⱼ` (`j = 1, 2, 3`).
- `ExteriorAlgebra.IsFinTwoMatrixEquations`: conjunction of the four `4 × 4` matrix equations
  characterizing Rota–Baxter operators of weight `w` on `ExteriorAlgebra R (Fin 2 → R)`.
- `ExteriorAlgebra.isRotaBaxterOperator_finTwo_iff_matrixEquations`,
  `ExteriorAlgebra.isRotaBaxterOperator_finTwo_real_iff_matrixEquations`,
  `ExteriorAlgebra.isRotaBaxterOperator_toLin_finTwo_iff_matrixEquations`: equivalence between
  `IsRotaBaxterOperator` and `IsFinTwoMatrixEquations`.
- `ExteriorAlgebra.isFinTwoMatrixEquations_iff_coord`,
  `ExteriorAlgebra.isFinTwoMatrixEquations_zero_iff_coord`: explicit `55`-equation scalar
  polynomial coordinate characterizations of `IsFinTwoMatrixEquations w M` and
  `IsFinTwoMatrixEquations 0 M`.
- `ExteriorAlgebra.IsCompiledFourthMatrixEquation`, `ExteriorAlgebra.socleUnitOperator`,
  `ExteriorAlgebra.socleUnitOperator_ne_zero`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_socleUnitOperator`,
  `ExteriorAlgebra.isFinTwoMatrixEquations_zero_socleUnitOperator`,
  `ExteriorAlgebra.not_isCompiledFourthMatrixEquation_socleUnitOperator`: counterexample to the
  untransposed fourth matrix equation in the compiled TeX statement.

## Source correspondence

- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 3:
  column representation `P = (η₀, η₁, η₂, η₃)` via `Matrix.finFourCol`, `Matrix.finFourCol_def`,
  `Matrix.finFourCol_apply`.
- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 3,
  Lemma 3.1 and equation (3.1): `ExteriorAlgebra.finTwoProdMatrix`,
  `ExteriorAlgebra.finTwoProdMatrix_def`, `ExteriorAlgebra.finTwoProdMatrix_apply`,
  `ExteriorAlgebra.finTwoProdMatrix_finProdFinEquiv`,
  `ExteriorAlgebra.finTwo_apply_mul_apply_eq`.
- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 3,
  Lemma 3.2:
  `ExteriorAlgebra.finTwoLeftMulMatrix`, `ExteriorAlgebra.finTwoLeftMulMatrix_def`,
  `ExteriorAlgebra.finTwoLeftMulMatrix_apply`, `ExteriorAlgebra.finTwoLeftMulBlock`,
  `ExteriorAlgebra.finTwoLeftMulBlock_def`, `ExteriorAlgebra.finTwoLeftMulBlock_apply`,
  `ExteriorAlgebra.finTwoRightMulMatrix1`, `ExteriorAlgebra.finTwoRightMulMatrix2`,
  `ExteriorAlgebra.finTwoRightMulMatrix3`, `ExteriorAlgebra.finTwo_basis_mul_apply_eq`,
  `ExteriorAlgebra.finTwo_apply_mul_basis_one_eq`,
  `ExteriorAlgebra.finTwo_apply_mul_basis_two_eq`,
  `ExteriorAlgebra.finTwo_apply_mul_basis_three_eq`.
- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 3,
  Theorem 3.1:
  `ExteriorAlgebra.IsFinTwoMatrixEquations`, `ExteriorAlgebra.isFinTwoMatrixEquations_def`,
  `ExteriorAlgebra.isFinTwoMatrixEquations_iff`,
  `ExteriorAlgebra.isRotaBaxterOperator_finTwo_iff_matrixEquations`,
  `ExteriorAlgebra.isRotaBaxterOperator_finTwo_real_iff_matrixEquations`,
  `ExteriorAlgebra.isRotaBaxterOperator_toLin_finTwo_iff_matrixEquations`,
  `ExteriorAlgebra.fourBlockCol_mul_finTwoProdMatrix_mul_apply`,
  `ExteriorAlgebra.mul_finTwoLeftMulBlock_mul_fourBlockCol_apply`,
  `ExteriorAlgebra.mul_finTwoRightMulMatrix1_transpose_apply`,
  `ExteriorAlgebra.mul_finTwoRightMulMatrix1_transpose_mul_apply`,
  `ExteriorAlgebra.mul_finTwoRightMulMatrix2_transpose_apply`,
  `ExteriorAlgebra.mul_finTwoRightMulMatrix2_transpose_mul_apply`,
  `ExteriorAlgebra.mul_finTwoRightMulMatrix3_transpose_apply`,
  `ExteriorAlgebra.mul_finTwoRightMulMatrix3_transpose_mul_apply`,
  `ExteriorAlgebra.isFinTwoMatrixEquations_iff_coord`,
  `ExteriorAlgebra.isFinTwoMatrixEquations_zero_iff_coord`.

## Historical note on `arXiv:2609.07377v1`

In `arXiv:2609.07377v2`, the fourth matrix equation of Theorem 3.1 already includes the transpose
on the middle factor `finTwoRightMulMatrix3`. `ExteriorAlgebra.IsFinTwoMatrixEquations` models
this exact `v2` system, while `ExteriorAlgebra.IsCompiledFourthMatrixEquation` and
`ExteriorAlgebra.not_isCompiledFourthMatrixEquation_socleUnitOperator` record that the
untransposed fourth equation from `v1` is refuted by `ExteriorAlgebra.socleUnitOperator`.
-/

@[expose] public section

namespace Papers.«arxiv_2609_07377»

namespace Matrix

/-- The `i`-th column of a `4 × 4` matrix `M`, viewed as a `4 × 1` column matrix `ηᵢ`. -/
def finFourCol {R : Type*} (M : Matrix (Fin 4) (Fin 4) R) (i : Fin 4) :
    Matrix (Fin 4) (Fin 1) R :=
  Matrix.of fun r _ ↦ M r i

lemma finFourCol_def {R : Type*} (M : Matrix (Fin 4) (Fin 4) R) (i : Fin 4) :
    finFourCol M i = Matrix.of fun r _ ↦ M r i :=
  rfl

@[simp, grind =]
lemma finFourCol_apply {R : Type*} (M : Matrix (Fin 4) (Fin 4) R) (i r : Fin 4) (c : Fin 1) :
    finFourCol M i r c = M r i :=
  rfl

end Matrix

namespace ExteriorAlgebra

open _root_.ExteriorAlgebra
open scoped _root_.Matrix

section StructureMatrices

/-- The `4 × 16` multiplication structure-constant matrix `C` for `ExteriorAlgebra R (Fin 2 → R)`
with respect to `finTwoBasis R`, consisting of four `4 × 4` blocks encoding the `e₀, e₁, e₂, e₃`
coordinates of basis products `eᵣ * eₖ`. -/
def finTwoProdMatrix (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 16) R :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 | 0, 5 | 1, 4 | 0, 10 | 2, 8 | 0, 15 | 1, 14 | 3, 12 => 1
    | 2, 13 => -1
    | _, _ => 0

/-- The `4 × 4` matrix `Iᵢ` representing left multiplication by `finTwoBasis R i` on
`ExteriorAlgebra R (Fin 2 → R)` in the basis `finTwoBasis R`. -/
def finTwoLeftMulMatrix (R : Type*) [CommRing R] (i : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r c ↦
    match i.val, r.val, c.val with
    | 0, 0, 0 | 0, 1, 1 | 0, 2, 2 | 0, 3, 3 => 1
    | 1, 1, 0 | 1, 3, 2 => 1
    | 2, 2, 0 => 1
    | 2, 3, 1 => -1
    | 3, 3, 0 => 1
    | _, _, _ => 0

/-- The `4 × 16` horizontal block concatenation `(I₀, I₁, I₂, I₃)` of the four left-multiplication
matrices `finTwoLeftMulMatrix R i` (`i : Fin 4`). -/
def finTwoLeftMulBlock (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 16) R :=
  Matrix.of fun r c ↦
    finTwoLeftMulMatrix R ⟨c.val / 4, by omega⟩ r ⟨c.val % 4, by omega⟩

/-- The `4 × 4` right-multiplication structure matrix for `finTwoBasis R 1`, with `(0, 1)`-entry
`1`, `(2, 3)`-entry `-1`, and `0` elsewhere. -/
def finTwoRightMulMatrix1 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 1 => 1
    | 2, 3 => -1
    | _, _ => 0

/-- The `4 × 4` right-multiplication structure matrix for `finTwoBasis R 2`, with `(0, 2)`-entry
`1`, `(1, 3)`-entry `1`, and `0` elsewhere. -/
def finTwoRightMulMatrix2 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 2 | 1, 3 => 1
    | _, _ => 0

/-- The `4 × 4` right-multiplication structure matrix for `finTwoBasis R 3`, with `(0, 3)`-entry
`1` and `0` elsewhere. -/
def finTwoRightMulMatrix3 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 3 => 1
    | _, _ => 0

section MatrixAPI

variable {R : Type*} [CommRing R]

lemma finTwoProdMatrix_def :
    finTwoProdMatrix R =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 0, 0 | 0, 5 | 1, 4 | 0, 10 | 2, 8 | 0, 15 | 1, 14 | 3, 12 => 1
        | 2, 13 => -1
        | _, _ => 0 :=
  rfl

@[simp, grind =]
lemma finTwoProdMatrix_apply (r : Fin 4) (c : Fin 16) :
    finTwoProdMatrix R r c =
      match r.val, c.val with
      | 0, 0 | 0, 5 | 1, 4 | 0, 10 | 2, 8 | 0, 15 | 1, 14 | 3, 12 => 1
      | 2, 13 => -1
      | _, _ => 0 :=
  rfl

lemma finTwoLeftMulMatrix_def (i : Fin 4) :
    finTwoLeftMulMatrix R i =
      Matrix.of fun r c ↦
        match i.val, r.val, c.val with
        | 0, 0, 0 | 0, 1, 1 | 0, 2, 2 | 0, 3, 3 => 1
        | 1, 1, 0 | 1, 3, 2 => 1
        | 2, 2, 0 => 1
        | 2, 3, 1 => -1
        | 3, 3, 0 => 1
        | _, _, _ => 0 :=
  rfl

@[simp, grind =]
lemma finTwoLeftMulMatrix_apply (i r c : Fin 4) :
    finTwoLeftMulMatrix R i r c =
      match i.val, r.val, c.val with
      | 0, 0, 0 | 0, 1, 1 | 0, 2, 2 | 0, 3, 3 => 1
      | 1, 1, 0 | 1, 3, 2 => 1
      | 2, 2, 0 => 1
      | 2, 3, 1 => -1
      | 3, 3, 0 => 1
      | _, _, _ => 0 :=
  rfl

lemma finTwoLeftMulBlock_def :
    finTwoLeftMulBlock R =
      Matrix.of fun r c ↦
        finTwoLeftMulMatrix R ⟨c.val / 4, by omega⟩ r ⟨c.val % 4, by omega⟩ :=
  rfl

@[simp, grind =]
lemma finTwoLeftMulBlock_apply (r : Fin 4) (c : Fin 16) :
    finTwoLeftMulBlock R r c =
      finTwoLeftMulMatrix R ⟨c.val / 4, by omega⟩ r ⟨c.val % 4, by omega⟩ :=
  rfl

@[grind =]
lemma finTwoLeftMulBlock_finProdFinEquiv (r b k : Fin 4) :
    finTwoLeftMulBlock R r (finProdFinEquiv (b, k)) = finTwoLeftMulMatrix R b r k := by
  fin_cases b <;> fin_cases k <;> rfl

lemma finTwoRightMulMatrix1_def :
    finTwoRightMulMatrix1 R =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 0, 1 => 1
        | 2, 3 => -1
        | _, _ => 0 :=
  rfl

@[simp, grind =]
lemma finTwoRightMulMatrix1_apply (r c : Fin 4) :
    finTwoRightMulMatrix1 R r c =
      match r.val, c.val with
      | 0, 1 => 1
      | 2, 3 => -1
      | _, _ => 0 :=
  rfl

lemma finTwoRightMulMatrix2_def :
    finTwoRightMulMatrix2 R =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 0, 2 | 1, 3 => 1
        | _, _ => 0 :=
  rfl

@[simp, grind =]
lemma finTwoRightMulMatrix2_apply (r c : Fin 4) :
    finTwoRightMulMatrix2 R r c =
      match r.val, c.val with
      | 0, 2 | 1, 3 => 1
      | _, _ => 0 :=
  rfl

lemma finTwoRightMulMatrix3_def :
    finTwoRightMulMatrix3 R =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 0, 3 => 1
        | _, _ => 0 :=
  rfl

@[simp, grind =]
lemma finTwoRightMulMatrix3_apply (r c : Fin 4) :
    finTwoRightMulMatrix3 R r c =
      match r.val, c.val with
      | 0, 3 => 1
      | _, _ => 0 :=
  rfl

/-- Block-coordinate characterization of `finTwoProdMatrix R`: entry `(r, 4b + k)` equals the
`b`-th coordinate of `finTwoBasis R r * finTwoBasis R k` along `finTwoBasis R`. -/
@[grind =]
theorem finTwoProdMatrix_finProdFinEquiv (r b k : Fin 4) :
    finTwoProdMatrix R r (finProdFinEquiv (b, k)) =
      (finTwoBasis R).repr (finTwoBasis R r * finTwoBasis R k) b := by
  fin_cases b <;> fin_cases r <;> fin_cases k <;> simp [finProdFinEquiv]

private lemma finTwoLeftMulMatrix_eq_repr (i r c : Fin 4) :
    finTwoLeftMulMatrix R i r c =
      (finTwoBasis R).repr (finTwoBasis R i * finTwoBasis R c) r := by
  fin_cases r <;> fin_cases i <;> fin_cases c <;> simp

private lemma finTwoRightMulMatrix1_eq_repr (r k : Fin 4) :
    finTwoRightMulMatrix1 R r k =
      (finTwoBasis R).repr (finTwoBasis R r * finTwoBasis R 1) k := by
  fin_cases k <;> fin_cases r <;> simp

private lemma finTwoRightMulMatrix2_eq_repr (r k : Fin 4) :
    finTwoRightMulMatrix2 R r k =
      (finTwoBasis R).repr (finTwoBasis R r * finTwoBasis R 2) k := by
  fin_cases k <;> fin_cases r <;> simp

private lemma finTwoRightMulMatrix3_eq_repr (r k : Fin 4) :
    finTwoRightMulMatrix3 R r k =
      (finTwoBasis R).repr (finTwoBasis R r * finTwoBasis R 3) k := by
  fin_cases k <;> fin_cases r <;> simp

end MatrixAPI

end StructureMatrices

section BasisProductExpansions

variable {R : Type*} [CommRing R]

private lemma apply_finTwoBasis_eq_sum
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R)) (j : Fin 4) :
    P (finTwoBasis R j) =
      ∑ r : Fin 4,
        LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P r j • finTwoBasis R r := by
  conv_lhs => rw [← (finTwoBasis R).sum_repr (P (finTwoBasis R j))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.toMatrix_apply]

private lemma repr_apply_eq_sum_toMatrix_mul
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R))
    (x : ExteriorAlgebra R (Fin 2 → R)) (k : Fin 4) :
    (finTwoBasis R).repr (P x) k =
      ∑ r : Fin 4,
        LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P k r *
          (finTwoBasis R).repr x r := by
  have h := congr_arg (fun v ↦ v k)
    (LinearMap.toMatrix_mulVec_repr (finTwoBasis R) (finTwoBasis R) P x)
  simpa only [Matrix.mulVec, dotProduct] using h.symm

private lemma finFourCol_mul_finTwoProdMatrix_mul_fourBlockCol
    (M : Matrix (Fin 4) (Fin 4) R) (i j b : Fin 4) :
    (((Matrix.finFourCol M i)ᵀ * finTwoProdMatrix R *
        Matrix.fourBlockCol (fun r ↦ M r j)) 0 b) =
      ∑ r : Fin 4, ∑ s : Fin 4,
        M r i * M s j * (finTwoBasis R).repr (finTwoBasis R r * finTwoBasis R s) b := by
  rw [Matrix.mul_apply, ← (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).sum_comp,
    Fintype.sum_prod_type]
  simp only [Matrix.fourBlockCol_finProdFinEquiv, mul_ite, mul_zero]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply, Matrix.finFourCol_apply,
      finTwoProdMatrix_finProdFinEquiv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  · intro b' _ hb'
    simp [hb']
  · intro h
    exact (h (Finset.mem_univ b)).elim

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Fin 4 →₀ R) (b : Fin 4) :
    (∑ x ∈ s, f x) b = ∑ x ∈ s, f x b := by
  induction s using Finset.cons_induction <;> simp [*]

/-- Matrix coordinate expansion of `P (finTwoBasis R i) * P (finTwoBasis R j)` in terms of the
column vectors `ηᵢ, ηⱼ` of `LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P`, the structure
matrix `finTwoProdMatrix R`, and `Matrix.fourBlockCol`. -/
theorem finTwo_apply_mul_apply_eq
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R))
    (i j : Fin 4) :
    P (finTwoBasis R i) * P (finTwoBasis R j) =
      ∑ k : Fin 4,
        (((Matrix.finFourCol (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) i)ᵀ *
            finTwoProdMatrix R *
            Matrix.fourBlockCol
              (fun r ↦ LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P r j)) 0 k) •
          finTwoBasis R k := by
  apply (finTwoBasis R).repr.injective
  ext b
  rw [finTwoBasis_repr_sum, finFourCol_mul_finTwoProdMatrix_mul_fourBlockCol]
  conv_lhs => rw [apply_finTwoBasis_eq_sum P i, apply_finTwoBasis_eq_sum P j]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    finsupp_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Matrix coordinate expansion of `finTwoBasis R i * P (finTwoBasis R j)` in terms of column `j`
of `LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P` and `(finTwoLeftMulMatrix R i)ᵀ`. -/
theorem finTwo_basis_mul_apply_eq
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R))
    (i j : Fin 4) :
    finTwoBasis R i * P (finTwoBasis R j) =
      ∑ k : Fin 4,
        (((Matrix.finFourCol (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) j)ᵀ *
            (finTwoLeftMulMatrix R i)ᵀ) 0 k) • finTwoBasis R k := by
  apply (finTwoBasis R).repr.injective
  ext k
  rw [finTwoBasis_repr_sum, Matrix.mul_apply]
  conv_lhs => rw [apply_finTwoBasis_eq_sum P j, Finset.mul_sum]
  simp only [mul_smul_comm, map_sum, map_smul, finsupp_sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Matrix.transpose_apply, Matrix.finFourCol_apply, finTwoLeftMulMatrix_eq_repr]

private lemma finTwo_apply_mul_basis_of_eq_repr
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R))
    (i m : Fin 4) (N : Matrix (Fin 4) (Fin 4) R)
    (hN : ∀ r k : Fin 4, N r k = (finTwoBasis R).repr (finTwoBasis R r * finTwoBasis R m) k) :
    P (finTwoBasis R i) * finTwoBasis R m =
      ∑ k : Fin 4,
        (((Matrix.finFourCol (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) i)ᵀ * N) 0 k) •
          finTwoBasis R k := by
  apply (finTwoBasis R).repr.injective
  ext k
  rw [finTwoBasis_repr_sum, Matrix.mul_apply]
  conv_lhs => rw [apply_finTwoBasis_eq_sum P i, Finset.sum_mul]
  simp only [smul_mul_assoc, map_sum, map_smul, finsupp_sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Matrix.transpose_apply, Matrix.finFourCol_apply, hN]

/-- Matrix coordinate expansion of `P (finTwoBasis R i) * finTwoBasis R 1` via
`finTwoRightMulMatrix1 R`. -/
theorem finTwo_apply_mul_basis_one_eq
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R))
    (i : Fin 4) :
    P (finTwoBasis R i) * finTwoBasis R 1 =
      ∑ k : Fin 4,
        (((Matrix.finFourCol (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) i)ᵀ *
            finTwoRightMulMatrix1 R) 0 k) • finTwoBasis R k :=
  finTwo_apply_mul_basis_of_eq_repr P i 1 (finTwoRightMulMatrix1 R) finTwoRightMulMatrix1_eq_repr

/-- Matrix coordinate expansion of `P (finTwoBasis R i) * finTwoBasis R 2` via
`finTwoRightMulMatrix2 R`. -/
theorem finTwo_apply_mul_basis_two_eq
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R))
    (i : Fin 4) :
    P (finTwoBasis R i) * finTwoBasis R 2 =
      ∑ k : Fin 4,
        (((Matrix.finFourCol (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) i)ᵀ *
            finTwoRightMulMatrix2 R) 0 k) • finTwoBasis R k :=
  finTwo_apply_mul_basis_of_eq_repr P i 2 (finTwoRightMulMatrix2 R) finTwoRightMulMatrix2_eq_repr

/-- Matrix coordinate expansion of `P (finTwoBasis R i) * finTwoBasis R 3` via
`finTwoRightMulMatrix3 R`. -/
theorem finTwo_apply_mul_basis_three_eq
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R))
    (i : Fin 4) :
    P (finTwoBasis R i) * finTwoBasis R 3 =
      ∑ k : Fin 4,
        (((Matrix.finFourCol (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) i)ᵀ *
            finTwoRightMulMatrix3 R) 0 k) • finTwoBasis R k :=
  finTwo_apply_mul_basis_of_eq_repr P i 3 (finTwoRightMulMatrix3 R) finTwoRightMulMatrix3_eq_repr

end BasisProductExpansions

section MatrixEquationsCharacterization

/-- The four `4 × 4` matrix equations characterizing when a `4 × 4` matrix `M` over `R` represents
a Rota–Baxter operator of weight `w` on `ExteriorAlgebra R (Fin 2 → R)` with respect to
`finTwoBasis R`. -/
def IsFinTwoMatrixEquations {R : Type*} [CommRing R] (w : R)
    (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  (Matrix.fourBlockCol (fun r ↦ M r 0))ᵀ * (finTwoProdMatrix R)ᵀ * M =
      M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 0) + M ^ 2 + w • M ∧
    (Matrix.fourBlockCol (fun r ↦ M r 1))ᵀ * (finTwoProdMatrix R)ᵀ * M =
      M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 1) +
        M * (finTwoRightMulMatrix1 R)ᵀ * M + w • (M * (finTwoRightMulMatrix1 R)ᵀ) ∧
    (Matrix.fourBlockCol (fun r ↦ M r 2))ᵀ * (finTwoProdMatrix R)ᵀ * M =
      M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 2) +
        M * (finTwoRightMulMatrix2 R)ᵀ * M + w • (M * (finTwoRightMulMatrix2 R)ᵀ) ∧
    (Matrix.fourBlockCol (fun r ↦ M r 3))ᵀ * (finTwoProdMatrix R)ᵀ * M =
      M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 3) +
        M * (finTwoRightMulMatrix3 R)ᵀ * M + w • (M * (finTwoRightMulMatrix3 R)ᵀ)

section CharacterizationOverCommRing

variable {R : Type*} [CommRing R]

lemma isFinTwoMatrixEquations_def (w : R) (M : Matrix (Fin 4) (Fin 4) R) :
    IsFinTwoMatrixEquations w M ↔
      (Matrix.fourBlockCol (fun r ↦ M r 0))ᵀ * (finTwoProdMatrix R)ᵀ * M =
          M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 0) + M ^ 2 + w • M ∧
        (Matrix.fourBlockCol (fun r ↦ M r 1))ᵀ * (finTwoProdMatrix R)ᵀ * M =
          M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 1) +
            M * (finTwoRightMulMatrix1 R)ᵀ * M + w • (M * (finTwoRightMulMatrix1 R)ᵀ) ∧
        (Matrix.fourBlockCol (fun r ↦ M r 2))ᵀ * (finTwoProdMatrix R)ᵀ * M =
          M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 2) +
            M * (finTwoRightMulMatrix2 R)ᵀ * M + w • (M * (finTwoRightMulMatrix2 R)ᵀ) ∧
        (Matrix.fourBlockCol (fun r ↦ M r 3))ᵀ * (finTwoProdMatrix R)ᵀ * M =
          M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 3) +
            M * (finTwoRightMulMatrix3 R)ᵀ * M + w • (M * (finTwoRightMulMatrix3 R)ᵀ) :=
  Iff.rfl

@[simp, grind =]
lemma isFinTwoMatrixEquations_iff (w : R) (M : Matrix (Fin 4) (Fin 4) R) :
    IsFinTwoMatrixEquations w M ↔
      (Matrix.fourBlockCol (fun r ↦ M r 0))ᵀ * (finTwoProdMatrix R)ᵀ * M =
          M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 0) + M ^ 2 + w • M ∧
        (Matrix.fourBlockCol (fun r ↦ M r 1))ᵀ * (finTwoProdMatrix R)ᵀ * M =
          M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 1) +
            M * (finTwoRightMulMatrix1 R)ᵀ * M + w • (M * (finTwoRightMulMatrix1 R)ᵀ) ∧
        (Matrix.fourBlockCol (fun r ↦ M r 2))ᵀ * (finTwoProdMatrix R)ᵀ * M =
          M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 2) +
            M * (finTwoRightMulMatrix2 R)ᵀ * M + w • (M * (finTwoRightMulMatrix2 R)ᵀ) ∧
        (Matrix.fourBlockCol (fun r ↦ M r 3))ᵀ * (finTwoProdMatrix R)ᵀ * M =
          M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 3) +
            M * (finTwoRightMulMatrix3 R)ᵀ * M + w • (M * (finTwoRightMulMatrix3 R)ᵀ) :=
  Iff.rfl

private lemma forall_finFour_iff {P : Fin 4 → Prop} :
    (∀ j : Fin 4, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j ↦ by fin_cases j <;> assumption⟩

private lemma transpose_fourBlockCol_mul_prodMatrix_mul_eq
    (M : Matrix (Fin 4) (Fin 4) R) (j k i : Fin 4) :
    ((Matrix.fourBlockCol (fun r ↦ M r j))ᵀ * (finTwoProdMatrix R)ᵀ * M) k i =
      (((Matrix.finFourCol M i)ᵀ * finTwoProdMatrix R *
          Matrix.fourBlockCol (fun r ↦ M r j)) 0 k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.finFourCol_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  ring

private lemma finTwoLeftMulBlock_mul_fourBlockCol_apply
    (M : Matrix (Fin 4) (Fin 4) R) (j r i : Fin 4) :
    (finTwoLeftMulBlock R * Matrix.fourBlockCol (fun s ↦ M s j)) r i =
      (((Matrix.finFourCol M j)ᵀ * (finTwoLeftMulMatrix R i)ᵀ) 0 r) := by
  rw [Matrix.mul_apply, ← (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).sum_comp,
    Fintype.sum_prod_type]
  simp only [Matrix.fourBlockCol_finProdFinEquiv, mul_ite, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, finTwoLeftMulBlock_finProdFinEquiv, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.finFourCol_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  · intro b _ hb
    simp [hb]
  · intro h
    exact (h (Finset.mem_univ i)).elim

private lemma repr_apply_basis_mul_apply_eq
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R))
    (i j k : Fin 4) :
    (finTwoBasis R).repr (P (finTwoBasis R i * P (finTwoBasis R j))) k =
      ((LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) * finTwoLeftMulBlock R *
          Matrix.fourBlockCol
            (fun r ↦ LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P r j)) k i := by
  rw [repr_apply_eq_sum_toMatrix_mul, finTwo_basis_mul_apply_eq]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [finTwoBasis_repr_sum, finTwoLeftMulBlock_mul_fourBlockCol_apply]

private lemma basis_rb_fixed_j_iff_coord
    (w : R) (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R))
    (j : Fin 4) :
    (∀ i : Fin 4,
        P (finTwoBasis R i) * P (finTwoBasis R j) =
          P (P (finTwoBasis R i) * finTwoBasis R j +
            finTwoBasis R i * P (finTwoBasis R j) +
            w • (finTwoBasis R i * finTwoBasis R j))) ↔
      ∀ k i : Fin 4,
        (finTwoBasis R).repr (P (finTwoBasis R i) * P (finTwoBasis R j)) k =
          (finTwoBasis R).repr (P (finTwoBasis R i * P (finTwoBasis R j))) k +
            (finTwoBasis R).repr (P (P (finTwoBasis R i) * finTwoBasis R j)) k +
            (finTwoBasis R).repr (P (w • (finTwoBasis R i * finTwoBasis R j))) k := by
  rw [forall_congr' fun i ↦
    (finTwoBasis R).repr.injective.eq_iff.symm.trans Finsupp.ext_iff]
  rw [forall_comm]
  refine forall_congr' fun k ↦ forall_congr' fun i ↦ ?_
  simp only [map_add, Finsupp.coe_add, Pi.add_apply]
  rw [add_comm ((finTwoBasis R).repr (P (P (finTwoBasis R i) * finTwoBasis R j)) k)]

private lemma basis_rb_zero_iff_matrixEq
    (w : R) (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R)) :
    (∀ i : Fin 4,
        P (finTwoBasis R i) * P (finTwoBasis R 0) =
          P (P (finTwoBasis R i) * finTwoBasis R 0 +
            finTwoBasis R i * P (finTwoBasis R 0) +
            w • (finTwoBasis R i * finTwoBasis R 0))) ↔
      (Matrix.fourBlockCol
          (fun r ↦ LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P r 0))ᵀ *
        (finTwoProdMatrix R)ᵀ *
        LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P =
      LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P * finTwoLeftMulBlock R *
          Matrix.fourBlockCol
            (fun r ↦ LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P r 0) +
        LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P ^ 2 +
        w • LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P := by
  let M := LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P
  rw [basis_rb_fixed_j_iff_coord, ← Matrix.ext_iff]
  refine forall_congr' fun k ↦ forall_congr' fun i ↦ ?_
  have hLHS : (finTwoBasis R).repr (P (finTwoBasis R i) * P (finTwoBasis R 0)) k =
      ((Matrix.fourBlockCol (fun r ↦ M r 0))ᵀ * (finTwoProdMatrix R)ᵀ * M) k i := by
    rw [finTwo_apply_mul_apply_eq, finTwoBasis_repr_sum,
      transpose_fourBlockCol_mul_prodMatrix_mul_eq]
  have hMid : (finTwoBasis R).repr (P (P (finTwoBasis R i) * finTwoBasis R 0)) k =
      (M ^ 2) k i := by
    rw [finTwoBasis_zero, mul_one, repr_apply_eq_sum_toMatrix_mul, sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← LinearMap.toMatrix_apply]
  have hSmul : (finTwoBasis R).repr (P (w • (finTwoBasis R i * finTwoBasis R 0))) k =
      (w • M) k i := by
    rw [mul_finTwoBasis_zero, map_smul, map_smul, Finsupp.smul_apply, Matrix.smul_apply,
      ← LinearMap.toMatrix_apply]
  rw [hLHS, repr_apply_basis_mul_apply_eq, hMid, hSmul, Matrix.add_apply, Matrix.add_apply]

private lemma basis_rb_right_iff_matrixEq
    (w : R) (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R))
    (j : Fin 4) (N : Matrix (Fin 4) (Fin 4) R)
    (hN : ∀ r s : Fin 4, N r s = (finTwoBasis R).repr (finTwoBasis R r * finTwoBasis R j) s)
    (hMul : ∀ i : Fin 4,
      P (finTwoBasis R i) * finTwoBasis R j =
        ∑ s : Fin 4,
          (((Matrix.finFourCol
              (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) i)ᵀ * N) 0 s) •
            finTwoBasis R s) :
    (∀ i : Fin 4,
        P (finTwoBasis R i) * P (finTwoBasis R j) =
          P (P (finTwoBasis R i) * finTwoBasis R j +
            finTwoBasis R i * P (finTwoBasis R j) +
            w • (finTwoBasis R i * finTwoBasis R j))) ↔
      (Matrix.fourBlockCol
          (fun r ↦ LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P r j))ᵀ *
        (finTwoProdMatrix R)ᵀ *
        LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P =
      LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P * finTwoLeftMulBlock R *
          Matrix.fourBlockCol
            (fun r ↦ LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P r j) +
        LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P * Nᵀ *
          LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P +
        w • (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P * Nᵀ) := by
  let M := LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P
  rw [basis_rb_fixed_j_iff_coord, ← Matrix.ext_iff]
  refine forall_congr' fun k ↦ forall_congr' fun i ↦ ?_
  have hLHS : (finTwoBasis R).repr (P (finTwoBasis R i) * P (finTwoBasis R j)) k =
      ((Matrix.fourBlockCol (fun r ↦ M r j))ᵀ * (finTwoProdMatrix R)ᵀ * M) k i := by
    rw [finTwo_apply_mul_apply_eq, finTwoBasis_repr_sum,
      transpose_fourBlockCol_mul_prodMatrix_mul_eq]
  have hMid : (finTwoBasis R).repr (P (P (finTwoBasis R i) * finTwoBasis R j)) k =
      (M * Nᵀ * M) k i := by
    rw [hMul i, repr_apply_eq_sum_toMatrix_mul, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [finTwoBasis_repr_sum
      (fun t ↦ ((Matrix.finFourCol
        (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) i)ᵀ * N) 0 t) s]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.finFourCol_apply]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hSmul : (finTwoBasis R).repr (P (w • (finTwoBasis R i * finTwoBasis R j))) k =
      (w • (M * Nᵀ)) k i := by
    rw [map_smul, map_smul, Finsupp.smul_apply, repr_apply_eq_sum_toMatrix_mul,
      Matrix.smul_apply, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.transpose_apply, hN]
  rw [hLHS, repr_apply_basis_mul_apply_eq, hMid, hSmul, Matrix.add_apply, Matrix.add_apply]

/-- An `R`-linear endomorphism `P` of `ExteriorAlgebra R (Fin 2 → R)` is a Rota–Baxter operator of
weight `w` if and only if its matrix with respect to `finTwoBasis R` satisfies
`IsFinTwoMatrixEquations w`. -/
theorem isRotaBaxterOperator_finTwo_iff_matrixEquations (w : R)
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R)) :
    IsRotaBaxterOperator w P ↔
      IsFinTwoMatrixEquations w (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) := by
  rw [isRotaBaxterOperator_finTwo_iff_forall_basis, forall_comm, forall_finFour_iff,
    isFinTwoMatrixEquations_iff]
  exact and_congr (basis_rb_zero_iff_matrixEq w P)
    (and_congr
      (basis_rb_right_iff_matrixEq w P 1 (finTwoRightMulMatrix1 R) finTwoRightMulMatrix1_eq_repr
        (finTwo_apply_mul_basis_one_eq P))
      (and_congr
        (basis_rb_right_iff_matrixEq w P 2 (finTwoRightMulMatrix2 R) finTwoRightMulMatrix2_eq_repr
          (finTwo_apply_mul_basis_two_eq P))
        (basis_rb_right_iff_matrixEq w P 3 (finTwoRightMulMatrix3 R) finTwoRightMulMatrix3_eq_repr
          (finTwo_apply_mul_basis_three_eq P))))

/-- A `4 × 4` matrix `M` over `R` defines a Rota–Baxter operator
`Matrix.toLin (finTwoBasis R) (finTwoBasis R) M` of weight `w` on `ExteriorAlgebra R (Fin 2 → R)`
if and only if `M` satisfies `IsFinTwoMatrixEquations w M`. -/
theorem isRotaBaxterOperator_toLin_finTwo_iff_matrixEquations (w : R)
    (M : Matrix (Fin 4) (Fin 4) R) :
    IsRotaBaxterOperator w (Matrix.toLin (finTwoBasis R) (finTwoBasis R) M) ↔
      IsFinTwoMatrixEquations w M := by
  rw [isRotaBaxterOperator_finTwo_iff_matrixEquations, LinearMap.toMatrix_toLin]

end CharacterizationOverCommRing

/-- Over `ℝ`, an `ℝ`-linear endomorphism `P` of `ExteriorAlgebra ℝ (Fin 2 → ℝ)` is a Rota–Baxter
operator of weight `w` if and only if its matrix with respect to `finTwoBasis ℝ` satisfies
`IsFinTwoMatrixEquations w`. -/
theorem isRotaBaxterOperator_finTwo_real_iff_matrixEquations (w : ℝ)
    (P : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ)) :
    IsRotaBaxterOperator w P ↔
      IsFinTwoMatrixEquations w (LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) P) :=
  isRotaBaxterOperator_finTwo_iff_matrixEquations w P

section CoordinateExpansion

private lemma finFour_val_zero : (0 : Fin 4).val = 0 := rfl
private lemma finFour_val_one : (1 : Fin 4).val = 1 := rfl
private lemma finFour_val_two : (2 : Fin 4).val = 2 := rfl
private lemma finFour_val_three : (3 : Fin 4).val = 3 := rfl

private lemma matrix_finFour_eq_iff {R : Type*} {A B : Matrix (Fin 4) (Fin 4) R} :
    A = B ↔
      A 0 0 = B 0 0 ∧ A 1 0 = B 1 0 ∧ A 2 0 = B 2 0 ∧ A 3 0 = B 3 0 ∧
        A 0 1 = B 0 1 ∧ A 1 1 = B 1 1 ∧ A 2 1 = B 2 1 ∧ A 3 1 = B 3 1 ∧
        A 0 2 = B 0 2 ∧ A 1 2 = B 1 2 ∧ A 2 2 = B 2 2 ∧ A 3 2 = B 3 2 ∧
        A 0 3 = B 0 3 ∧ A 1 3 = B 1 3 ∧ A 2 3 = B 2 3 ∧ A 3 3 = B 3 3 := by
  constructor
  · intro h
    simp [h]
  · rintro ⟨h00, h10, h20, h30, h01, h11, h21, h31, h02, h12, h22, h32, h03, h13, h23, h33⟩
    ext r c
    fin_cases r <;> fin_cases c <;> assumption

variable {R : Type*} [CommRing R]

/-- Entrywise formula for `(Matrix.fourBlockCol η)ᵀ * (finTwoProdMatrix R)ᵀ * M`. -/
@[grind =]
theorem fourBlockCol_mul_finTwoProdMatrix_mul_apply
    (M : Matrix (Fin 4) (Fin 4) R) (η : Fin 4 → R) (r c : Fin 4) :
    ((Matrix.fourBlockCol η)ᵀ * (finTwoProdMatrix R)ᵀ * M) r c =
      match r.val with
      | 0 => M 0 c * η 0
      | 1 => M 0 c * η 1 + M 1 c * η 0
      | 2 => M 0 c * η 2 + M 2 c * η 0
      | _ => M 0 c * η 3 + M 1 c * η 2 - M 2 c * η 1 + M 3 c * η 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    ← (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).sum_comp, Fintype.sum_prod_type,
    Matrix.fourBlockCol_finProdFinEquiv, finTwoProdMatrix_finProdFinEquiv, Fin.sum_univ_four]
  fin_cases r <;>
    · simp
      ring

/-- Entrywise formula for `M * finTwoLeftMulBlock R * Matrix.fourBlockCol η`. -/
@[grind =]
theorem mul_finTwoLeftMulBlock_mul_fourBlockCol_apply
    (M : Matrix (Fin 4) (Fin 4) R) (η : Fin 4 → R) (r c : Fin 4) :
    (M * finTwoLeftMulBlock R * Matrix.fourBlockCol η) r c =
      match c.val with
      | 0 => M r 0 * η 0 + M r 1 * η 1 + M r 2 * η 2 + M r 3 * η 3
      | 1 => M r 1 * η 0 + M r 3 * η 2
      | 2 => M r 2 * η 0 - M r 3 * η 1
      | _ => M r 3 * η 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, ← (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).sum_comp,
    Fintype.sum_prod_type, Matrix.fourBlockCol_finProdFinEquiv,
    finTwoLeftMulBlock_finProdFinEquiv, Fin.sum_univ_four]
  fin_cases c
  · simp
  · simp
  · simp; ring
  · simp

/-- Entrywise formula for `M * (finTwoRightMulMatrix1 R)ᵀ`. -/
@[grind =]
theorem mul_finTwoRightMulMatrix1_transpose_apply
    (M : Matrix (Fin 4) (Fin 4) R) (r c : Fin 4) :
    (M * (finTwoRightMulMatrix1 R)ᵀ) r c =
      match c.val with
      | 0 => M r 1
      | 2 => -M r 3
      | _ => 0 := by
  fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Entrywise formula for `M * (finTwoRightMulMatrix1 R)ᵀ * M`. -/
@[grind =]
theorem mul_finTwoRightMulMatrix1_transpose_mul_apply
    (M : Matrix (Fin 4) (Fin 4) R) (r c : Fin 4) :
    (M * (finTwoRightMulMatrix1 R)ᵀ * M) r c = M r 1 * M 0 c - M r 3 * M 2 c := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [mul_finTwoRightMulMatrix1_transpose_apply, finFour_val_zero, finFour_val_one,
    finFour_val_two, finFour_val_three]
  ring

/-- Entrywise formula for `M * (finTwoRightMulMatrix2 R)ᵀ`. -/
@[grind =]
theorem mul_finTwoRightMulMatrix2_transpose_apply
    (M : Matrix (Fin 4) (Fin 4) R) (r c : Fin 4) :
    (M * (finTwoRightMulMatrix2 R)ᵀ) r c =
      match c.val with
      | 0 => M r 2
      | 1 => M r 3
      | _ => 0 := by
  fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Entrywise formula for `M * (finTwoRightMulMatrix2 R)ᵀ * M`. -/
@[grind =]
theorem mul_finTwoRightMulMatrix2_transpose_mul_apply
    (M : Matrix (Fin 4) (Fin 4) R) (r c : Fin 4) :
    (M * (finTwoRightMulMatrix2 R)ᵀ * M) r c = M r 2 * M 0 c + M r 3 * M 1 c := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [mul_finTwoRightMulMatrix2_transpose_apply, finFour_val_zero, finFour_val_one,
    finFour_val_two, finFour_val_three]
  ring

/-- Entrywise formula for `M * (finTwoRightMulMatrix3 R)ᵀ`. -/
@[grind =]
theorem mul_finTwoRightMulMatrix3_transpose_apply
    (M : Matrix (Fin 4) (Fin 4) R) (r c : Fin 4) :
    (M * (finTwoRightMulMatrix3 R)ᵀ) r c =
      match c.val with
      | 0 => M r 3
      | _ => 0 := by
  fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Entrywise formula for `M * (finTwoRightMulMatrix3 R)ᵀ * M`. -/
@[grind =]
theorem mul_finTwoRightMulMatrix3_transpose_mul_apply
    (M : Matrix (Fin 4) (Fin 4) R) (r c : Fin 4) :
    (M * (finTwoRightMulMatrix3 R)ᵀ * M) r c = M r 3 * M 0 c := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [mul_finTwoRightMulMatrix3_transpose_apply, finFour_val_zero, finFour_val_one,
    finFour_val_two, finFour_val_three]
  ring

private lemma sq_finFour_apply (M : Matrix (Fin 4) (Fin 4) R) (r c : Fin 4) :
    (M ^ 2) r c = M r 0 * M 0 c + M r 1 * M 1 c + M r 2 * M 2 c + M r 3 * M 3 c := by
  rw [sq, Matrix.mul_apply, Fin.sum_univ_four]

private lemma eq_iff_rhs_sub {a b p : R} (hp : b - a = p) : a = b ↔ p = 0 := by
  rw [← hp, sub_eq_zero, eq_comm]

private lemma eq_iff_lhs_sub {a b p : R} (hp : a - b = p) : a = b ↔ p = 0 := by
  rw [← hp, sub_eq_zero]

private lemma and_congr_drop_left {a b : R} {P Q : Prop} (hab : a - b = 0) (hPQ : P ↔ Q) :
    (a = b ∧ P) ↔ Q := by
  rw [sub_eq_zero.mp hab, eq_self_iff_true, true_and, hPQ]

private lemma tail_drop3 {a₀ b₀ p₀ a₁ b₁ a₂ b₂ a₃ b₃ : R}
    (h0 : b₀ - a₀ = p₀) (h1 : a₁ - b₁ = 0) (h2 : a₂ - b₂ = 0) (h3 : a₃ - b₃ = 0) :
    (a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) ↔ p₀ = 0 := by
  simp [eq_iff_rhs_sub h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3]

private lemma col_rhs4 {a₀ b₀ p₀ a₁ b₁ p₁ a₂ b₂ p₂ a₃ b₃ p₃ : R} {P Q : Prop}
    (h0 : b₀ - a₀ = p₀) (h1 : b₁ - a₁ = p₁) (h2 : b₂ - a₂ = p₂) (h3 : b₃ - a₃ = p₃)
    (hPQ : P ↔ Q) :
    (a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ P) ↔
      (p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 ∧ Q) :=
  and_congr (eq_iff_rhs_sub h0) <| and_congr (eq_iff_rhs_sub h1) <|
    and_congr (eq_iff_rhs_sub h2) <| and_congr (eq_iff_rhs_sub h3) hPQ

private lemma col_lhs4 {a₀ b₀ p₀ a₁ b₁ p₁ a₂ b₂ p₂ a₃ b₃ p₃ : R} {P Q : Prop}
    (h0 : a₀ - b₀ = p₀) (h1 : a₁ - b₁ = p₁) (h2 : a₂ - b₂ = p₂) (h3 : a₃ - b₃ = p₃)
    (hPQ : P ↔ Q) :
    (a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ P) ↔
      (p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 ∧ Q) :=
  and_congr (eq_iff_lhs_sub h0) <| and_congr (eq_iff_lhs_sub h1) <|
    and_congr (eq_iff_lhs_sub h2) <| and_congr (eq_iff_lhs_sub h3) hPQ

private lemma tail_rhs4 {a₀ b₀ p₀ a₁ b₁ p₁ a₂ b₂ p₂ a₃ b₃ p₃ : R}
    (h0 : b₀ - a₀ = p₀) (h1 : b₁ - a₁ = p₁) (h2 : b₂ - a₂ = p₂) (h3 : b₃ - a₃ = p₃) :
    (a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) ↔
      (p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0) :=
  and_congr (eq_iff_rhs_sub h0) <| and_congr (eq_iff_rhs_sub h1) <|
    and_congr (eq_iff_rhs_sub h2) (eq_iff_rhs_sub h3)

private lemma tail_lhs4 {a₀ b₀ p₀ a₁ b₁ p₁ a₂ b₂ p₂ a₃ b₃ p₃ : R}
    (h0 : a₀ - b₀ = p₀) (h1 : a₁ - b₁ = p₁) (h2 : a₂ - b₂ = p₂) (h3 : a₃ - b₃ = p₃) :
    (a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) ↔
      (p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0) :=
  and_congr (eq_iff_lhs_sub h0) <| and_congr (eq_iff_lhs_sub h1) <|
    and_congr (eq_iff_lhs_sub h2) (eq_iff_lhs_sub h3)

private lemma col_drop3 {a₀ b₀ p₀ a₁ b₁ a₂ b₂ a₃ b₃ : R} {P Q : Prop}
    (h0 : b₀ - a₀ = p₀) (h1 : a₁ - b₁ = 0) (h2 : a₂ - b₂ = 0) (h3 : a₃ - b₃ = 0)
    (hPQ : P ↔ Q) :
    (a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ P) ↔ (p₀ = 0 ∧ Q) :=
  and_congr (eq_iff_rhs_sub h0) <| and_congr_drop_left h1 <|
    and_congr_drop_left h2 <| and_congr_drop_left h3 hPQ

private lemma finTwoMatrixEq0_iff (w : R) (M : Matrix (Fin 4) (Fin 4) R) :
    (Matrix.fourBlockCol (fun r ↦ M r 0))ᵀ * (finTwoProdMatrix R)ᵀ * M =
      M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 0) + M ^ 2 + w • M ↔
      M 0 0 ^ 2 + 2 * M 0 1 * M 1 0 + 2 * M 0 2 * M 2 0 + 2 * M 0 3 * M 3 0 + w * M 0 0 = 0 ∧
      2 * M 1 0 * M 1 1 + 2 * M 1 2 * M 2 0 + 2 * M 1 3 * M 3 0 + w * M 1 0 = 0 ∧
      2 * M 1 0 * M 2 1 + 2 * M 2 0 * M 2 2 + 2 * M 2 3 * M 3 0 + w * M 2 0 = 0 ∧
      2 * M 1 0 * M 3 1 + 2 * M 2 0 * M 3 2 + 2 * M 3 0 * M 3 3 + w * M 3 0 = 0 ∧
      M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 + M 0 3 * M 2 0 + M 0 3 * M 3 1 +
        w * M 0 1 = 0 ∧
      M 1 1 ^ 2 + M 1 2 * M 2 1 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + w * M 1 1 = 0 ∧
      M 1 1 * M 2 1 + M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 + w * M 2 1 = 0 ∧
      M 1 0 * M 2 1 - M 1 1 * M 2 0 + M 1 1 * M 3 1 + M 2 0 * M 3 3 + M 2 1 * M 3 2 +
        M 3 1 * M 3 3 + w * M 3 1 = 0 ∧
      M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 - M 0 3 * M 1 0 + M 0 3 * M 3 2 +
        w * M 0 2 = 0 ∧
      -M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 + w * M 1 2 = 0 ∧
      -M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 + w * M 2 2 = 0 ∧
      M 1 0 * M 2 2 - M 1 0 * M 3 3 - M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
        M 3 2 * M 3 3 + w * M 3 2 = 0 ∧
      M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 + w * M 1 3 = 0 ∧
      M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 + w * M 2 3 = 0 ∧
      M 1 0 * M 2 3 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 +
        w * M 3 3 = 0 := by
  rw [matrix_finFour_eq_iff]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    fourBlockCol_mul_finTwoProdMatrix_mul_apply, mul_finTwoLeftMulBlock_mul_fourBlockCol_apply,
    sq_finFour_apply, Fin.isValue, finFour_val_zero, finFour_val_one,
    finFour_val_two, finFour_val_three]
  exact col_rhs4 (by ring) (by ring) (by ring) (by ring) <|
    col_rhs4 (by ring) (by ring) (by ring) (by ring) <|
    col_rhs4 (by ring) (by ring) (by ring) (by ring) <|
    tail_rhs4 (by ring) (by ring) (by ring) (by ring)

private lemma finTwoMatrixEq1_iff (w : R) (M : Matrix (Fin 4) (Fin 4) R) :
    (Matrix.fourBlockCol (fun r ↦ M r 1))ᵀ * (finTwoProdMatrix R)ᵀ * M =
      M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 1) +
        M * (finTwoRightMulMatrix1 R)ᵀ * M + w • (M * (finTwoRightMulMatrix1 R)ᵀ) ↔
      M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 - M 0 3 * M 2 0 + M 0 3 * M 3 1 +
        w * M 0 1 = 0 ∧
      M 1 1 ^ 2 + M 1 2 * M 2 1 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + w * M 1 1 = 0 ∧
      M 1 1 * M 2 1 - M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 + w * M 2 1 = 0 ∧
      -M 1 0 * M 2 1 + M 1 1 * M 2 0 + M 1 1 * M 3 1 - M 2 0 * M 3 3 + M 2 1 * M 3 2 +
        M 3 1 * M 3 3 + w * M 3 1 = 0 ∧
      M 0 1 ^ 2 = 0 ∧
      -M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 3 * M 2 2 + w * M 1 3 = 0 ∧
      M 1 1 * M 2 3 + M 2 2 * M 2 3 + w * M 2 3 = 0 ∧
      -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + w * M 3 3 = 0 ∧
      -M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 2 3 ^ 2 = 0 ∧
      -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 := by
  rw [matrix_finFour_eq_iff]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    fourBlockCol_mul_finTwoProdMatrix_mul_apply, mul_finTwoLeftMulBlock_mul_fourBlockCol_apply,
    mul_finTwoRightMulMatrix1_transpose_mul_apply,
    mul_finTwoRightMulMatrix1_transpose_apply, Fin.isValue, finFour_val_zero, finFour_val_one,
    finFour_val_two, finFour_val_three]
  exact col_rhs4 (by ring) (by ring) (by ring) (by ring) <|
    col_drop3 (by ring) (by ring) (by ring) (by ring) <|
    col_lhs4 (by ring) (by ring) (by ring) (by ring) <|
    tail_lhs4 (by ring) (by ring) (by ring) (by ring)

private lemma finTwoMatrixEq2_iff (w : R) (M : Matrix (Fin 4) (Fin 4) R) :
    (Matrix.fourBlockCol (fun r ↦ M r 2))ᵀ * (finTwoProdMatrix R)ᵀ * M =
      M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 2) +
        M * (finTwoRightMulMatrix2 R)ᵀ * M + w • (M * (finTwoRightMulMatrix2 R)ᵀ) ↔
      M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 + M 0 3 * M 1 0 + M 0 3 * M 3 2 +
        w * M 0 2 = 0 ∧
      M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 + w * M 1 2 = 0 ∧
      M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 + w * M 2 2 = 0 ∧
      -M 1 0 * M 2 2 + M 1 0 * M 3 3 + M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
        M 3 2 * M 3 3 + w * M 3 2 = 0 ∧
      M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 3 * M 2 2 + w * M 1 3 = 0 ∧
      M 1 1 * M 2 3 + M 2 2 * M 2 3 + w * M 2 3 = 0 ∧
      -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + w * M 3 3 = 0 ∧
      M 0 2 ^ 2 = 0 ∧
      M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
      M 1 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 := by
  rw [matrix_finFour_eq_iff]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    fourBlockCol_mul_finTwoProdMatrix_mul_apply, mul_finTwoLeftMulBlock_mul_fourBlockCol_apply,
    mul_finTwoRightMulMatrix2_transpose_mul_apply,
    mul_finTwoRightMulMatrix2_transpose_apply, Fin.isValue, finFour_val_zero, finFour_val_one,
    finFour_val_two, finFour_val_three]
  exact col_rhs4 (by ring) (by ring) (by ring) (by ring) <|
    col_rhs4 (by ring) (by ring) (by ring) (by ring) <|
    col_drop3 (by ring) (by ring) (by ring) (by ring) <|
    tail_rhs4 (by ring) (by ring) (by ring) (by ring)

private lemma finTwoMatrixEq3_iff (w : R) (M : Matrix (Fin 4) (Fin 4) R) :
    (Matrix.fourBlockCol (fun r ↦ M r 3))ᵀ * (finTwoProdMatrix R)ᵀ * M =
      M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 3) +
        M * (finTwoRightMulMatrix3 R)ᵀ * M + w • (M * (finTwoRightMulMatrix3 R)ᵀ) ↔
      M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 + w * M 1 3 = 0 ∧
      M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 + w * M 2 3 = 0 ∧
      -M 1 0 * M 2 3 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 + w * M 3 3 = 0 ∧
      M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 2 3 ^ 2 = 0 ∧
      -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
      -M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
      M 1 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
      M 0 3 ^ 2 = 0 := by
  rw [matrix_finFour_eq_iff]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    fourBlockCol_mul_finTwoProdMatrix_mul_apply, mul_finTwoLeftMulBlock_mul_fourBlockCol_apply,
    mul_finTwoRightMulMatrix3_transpose_mul_apply,
    mul_finTwoRightMulMatrix3_transpose_apply, Fin.isValue, finFour_val_zero, finFour_val_one,
    finFour_val_two, finFour_val_three]
  exact col_rhs4 (by ring) (by ring) (by ring) (by ring) <|
    col_rhs4 (by ring) (by ring) (by ring) (by ring) <|
    col_lhs4 (by ring) (by ring) (by ring) (by ring) <|
    tail_drop3 (by ring) (by ring) (by ring) (by ring)

/-- Explicit `55`-equation scalar polynomial coordinate characterization of
`IsFinTwoMatrixEquations w M` over any commutative ring `R`, matching equations `(d1)`–`(d55)` on
the matrix entries `p_{r+1, c+1} = M r c`. -/
theorem isFinTwoMatrixEquations_iff_coord (w : R) (M : Matrix (Fin 4) (Fin 4) R) :
    IsFinTwoMatrixEquations w M ↔
      M 0 0 ^ 2 + 2 * M 0 1 * M 1 0 + 2 * M 0 2 * M 2 0 + 2 * M 0 3 * M 3 0 + w * M 0 0 = 0 ∧
      2 * M 1 0 * M 1 1 + 2 * M 1 2 * M 2 0 + 2 * M 1 3 * M 3 0 + w * M 1 0 = 0 ∧
      2 * M 1 0 * M 2 1 + 2 * M 2 0 * M 2 2 + 2 * M 2 3 * M 3 0 + w * M 2 0 = 0 ∧
      2 * M 1 0 * M 3 1 + 2 * M 2 0 * M 3 2 + 2 * M 3 0 * M 3 3 + w * M 3 0 = 0 ∧
      M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 - M 0 3 * M 2 0 + M 0 3 * M 3 1 +
        w * M 0 1 = 0 ∧
      M 1 1 ^ 2 + M 1 2 * M 2 1 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + w * M 1 1 = 0 ∧
      M 1 1 * M 2 1 - M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 + w * M 2 1 = 0 ∧
      -M 1 0 * M 2 1 + M 1 1 * M 2 0 + M 1 1 * M 3 1 - M 2 0 * M 3 3 + M 2 1 * M 3 2 +
        M 3 1 * M 3 3 + w * M 3 1 = 0 ∧
      M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 + M 0 3 * M 1 0 + M 0 3 * M 3 2 +
        w * M 0 2 = 0 ∧
      M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 + w * M 1 2 = 0 ∧
      M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 + w * M 2 2 = 0 ∧
      -M 1 0 * M 2 2 + M 1 0 * M 3 3 + M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
        M 3 2 * M 3 3 + w * M 3 2 = 0 ∧
      M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 + w * M 1 3 = 0 ∧
      M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 + w * M 2 3 = 0 ∧
      -M 1 0 * M 2 3 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 + w * M 3 3 = 0 ∧
      M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 + M 0 3 * M 2 0 + M 0 3 * M 3 1 +
        w * M 0 1 = 0 ∧
      M 1 1 ^ 2 + M 1 2 * M 2 1 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + w * M 1 1 = 0 ∧
      M 1 1 * M 2 1 + M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 + w * M 2 1 = 0 ∧
      M 1 0 * M 2 1 - M 1 1 * M 2 0 + M 1 1 * M 3 1 + M 2 0 * M 3 3 + M 2 1 * M 3 2 +
        M 3 1 * M 3 3 + w * M 3 1 = 0 ∧
      M 0 1 ^ 2 = 0 ∧
      M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 3 * M 2 2 + w * M 1 3 = 0 ∧
      M 1 1 * M 2 3 + M 2 2 * M 2 3 + w * M 2 3 = 0 ∧
      -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + w * M 3 3 = 0 ∧
      M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
      M 2 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
      M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 - M 0 3 * M 1 0 + M 0 3 * M 3 2 +
        w * M 0 2 = 0 ∧
      -M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 + w * M 1 2 = 0 ∧
      -M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 + w * M 2 2 = 0 ∧
      M 1 0 * M 2 2 - M 1 0 * M 3 3 - M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
        M 3 2 * M 3 3 + w * M 3 2 = 0 ∧
      -M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 3 * M 2 2 + w * M 1 3 = 0 ∧
      M 1 1 * M 2 3 + M 2 2 * M 2 3 + w * M 2 3 = 0 ∧
      -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + w * M 3 3 = 0 ∧
      M 0 2 ^ 2 = 0 ∧
      -M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
      M 1 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
      M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 + w * M 1 3 = 0 ∧
      M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 + w * M 2 3 = 0 ∧
      M 1 0 * M 2 3 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 + w * M 3 3 = 0 ∧
      -M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 2 3 ^ 2 = 0 ∧
      -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
      M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
      M 1 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
      M 0 3 ^ 2 = 0 := by
  rw [isFinTwoMatrixEquations_iff, finTwoMatrixEq0_iff, finTwoMatrixEq1_iff, finTwoMatrixEq2_iff,
    finTwoMatrixEq3_iff]
  constructor
  · rintro ⟨⟨hd1, hd2, hd3, hd4, hd17, hd18, hd19, hd20, hd30, hd31, hd32, hd33, hd43, hd44,
        hd45, hd46⟩,
      ⟨hd5, hd6, hd7, hd8, hd21, hd34, hd35, hd36, hd37, hd47, hd48, hd49, hd50⟩,
      ⟨hd9, hd10, hd11, hd12, hd22, hd23, hd24, hd25, hd38, hd51, hd52, hd53, hd54⟩,
      ⟨hd13, hd14, hd15, hd16, hd26, hd28, hd27, hd29, hd39, hd40, hd41, hd42, hd55⟩⟩
    exact ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15,
      hd16, hd17, hd18, hd19, hd20, hd21, hd22, hd23, hd24, hd25, hd26, hd27, hd28, hd29,
      hd30, hd31, hd32, hd33, hd34, hd35, hd36, hd37, hd38, hd39, hd40, hd41, hd42, hd43,
      hd44, hd45, hd46, hd47, hd48, hd49, hd50, hd51, hd52, hd53, hd54, hd55⟩
  · rintro ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15,
        hd16, hd17, hd18, hd19, hd20, hd21, hd22, hd23, hd24, hd25, hd26, hd27, hd28, hd29,
        hd30, hd31, hd32, hd33, hd34, hd35, hd36, hd37, hd38, hd39, hd40, hd41, hd42, hd43,
        hd44, hd45, hd46, hd47, hd48, hd49, hd50, hd51, hd52, hd53, hd54, hd55⟩
    exact ⟨⟨hd1, hd2, hd3, hd4, hd17, hd18, hd19, hd20, hd30, hd31, hd32, hd33, hd43, hd44,
        hd45, hd46⟩,
      ⟨hd5, hd6, hd7, hd8, hd21, hd34, hd35, hd36, hd37, hd47, hd48, hd49, hd50⟩,
      ⟨hd9, hd10, hd11, hd12, hd22, hd23, hd24, hd25, hd38, hd51, hd52, hd53, hd54⟩,
      ⟨hd13, hd14, hd15, hd16, hd26, hd28, hd27, hd29, hd39, hd40, hd41, hd42, hd55⟩⟩

/-- Explicit `55`-equation scalar polynomial coordinate characterization of
`IsFinTwoMatrixEquations (0 : R) M` over any commutative ring `R`, matching equations `(c1)`–`(c55)`
on the matrix entries `p_{r+1, c+1} = M r c`. -/
theorem isFinTwoMatrixEquations_zero_iff_coord (M : Matrix (Fin 4) (Fin 4) R) :
    IsFinTwoMatrixEquations (0 : R) M ↔
      M 0 0 ^ 2 + 2 * M 0 1 * M 1 0 + 2 * M 0 2 * M 2 0 + 2 * M 0 3 * M 3 0 = 0 ∧
      2 * M 1 0 * M 1 1 + 2 * M 1 2 * M 2 0 + 2 * M 1 3 * M 3 0 = 0 ∧
      2 * M 1 0 * M 2 1 + 2 * M 2 0 * M 2 2 + 2 * M 2 3 * M 3 0 = 0 ∧
      2 * M 1 0 * M 3 1 + 2 * M 2 0 * M 3 2 + 2 * M 3 0 * M 3 3 = 0 ∧
      M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 - M 0 3 * M 2 0 + M 0 3 * M 3 1 = 0 ∧
      M 1 1 ^ 2 + M 1 2 * M 2 1 - M 1 3 * M 2 0 + M 1 3 * M 3 1 = 0 ∧
      M 1 1 * M 2 1 - M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 = 0 ∧
      -M 1 0 * M 2 1 + M 1 1 * M 2 0 + M 1 1 * M 3 1 - M 2 0 * M 3 3 + M 2 1 * M 3 2 +
        M 3 1 * M 3 3 = 0 ∧
      M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 + M 0 3 * M 1 0 + M 0 3 * M 3 2 = 0 ∧
      M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 = 0 ∧
      M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 = 0 ∧
      -M 1 0 * M 2 2 + M 1 0 * M 3 3 + M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
        M 3 2 * M 3 3 = 0 ∧
      M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 = 0 ∧
      M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 = 0 ∧
      -M 1 0 * M 2 3 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 = 0 ∧
      M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 + M 0 3 * M 2 0 + M 0 3 * M 3 1 = 0 ∧
      M 1 1 ^ 2 + M 1 2 * M 2 1 + M 1 3 * M 2 0 + M 1 3 * M 3 1 = 0 ∧
      M 1 1 * M 2 1 + M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 = 0 ∧
      M 1 0 * M 2 1 - M 1 1 * M 2 0 + M 1 1 * M 3 1 + M 2 0 * M 3 3 + M 2 1 * M 3 2 +
        M 3 1 * M 3 3 = 0 ∧
      M 0 1 ^ 2 = 0 ∧
      M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 = 0 ∧
      M 1 1 * M 1 3 + M 1 3 * M 2 2 = 0 ∧
      M 1 1 * M 2 3 + M 2 2 * M 2 3 = 0 ∧
      -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 = 0 ∧
      M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
      M 2 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
      M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 - M 0 3 * M 1 0 + M 0 3 * M 3 2 = 0 ∧
      -M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 = 0 ∧
      -M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 = 0 ∧
      M 1 0 * M 2 2 - M 1 0 * M 3 3 - M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
        M 3 2 * M 3 3 = 0 ∧
      -M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 = 0 ∧
      M 1 1 * M 1 3 + M 1 3 * M 2 2 = 0 ∧
      M 1 1 * M 2 3 + M 2 2 * M 2 3 = 0 ∧
      -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 = 0 ∧
      M 0 2 ^ 2 = 0 ∧
      -M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
      M 1 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
      M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 = 0 ∧
      M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 = 0 ∧
      M 1 0 * M 2 3 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 = 0 ∧
      -M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 2 3 ^ 2 = 0 ∧
      -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
      M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
      M 1 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
      M 0 3 ^ 2 = 0 := by
  simpa only [zero_mul, add_zero] using isFinTwoMatrixEquations_iff_coord (0 : R) M

end CoordinateExpansion

end MatrixEquationsCharacterization

section SourceDiscrepancyCounterexample

/-- Literal fourth `4 × 4` matrix equation printed in the compiled TeX statement, where `%^{T}`
omits the transpose on the middle factor `finTwoRightMulMatrix3 R`. -/
def IsCompiledFourthMatrixEquation {R : Type*} [CommRing R] (w : R)
    (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  (Matrix.fourBlockCol (fun r ↦ M r 3))ᵀ * (finTwoProdMatrix R)ᵀ * M =
    M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 3) +
      M * finTwoRightMulMatrix3 R * M + w • (M * (finTwoRightMulMatrix3 R)ᵀ)

lemma isCompiledFourthMatrixEquation_def {R : Type*} [CommRing R] (w : R)
    (M : Matrix (Fin 4) (Fin 4) R) :
    IsCompiledFourthMatrixEquation w M ↔
      (Matrix.fourBlockCol (fun r ↦ M r 3))ᵀ * (finTwoProdMatrix R)ᵀ * M =
        M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 3) +
          M * finTwoRightMulMatrix3 R * M + w • (M * (finTwoRightMulMatrix3 R)ᵀ) :=
  Iff.rfl

@[simp, grind =]
lemma isCompiledFourthMatrixEquation_iff {R : Type*} [CommRing R] (w : R)
    (M : Matrix (Fin 4) (Fin 4) R) :
    IsCompiledFourthMatrixEquation w M ↔
      (Matrix.fourBlockCol (fun r ↦ M r 3))ᵀ * (finTwoProdMatrix R)ᵀ * M =
        M * finTwoLeftMulBlock R * Matrix.fourBlockCol (fun r ↦ M r 3) +
          M * finTwoRightMulMatrix3 R * M + w • (M * (finTwoRightMulMatrix3 R)ᵀ) :=
  Iff.rfl

/-- Rank-one `ℝ`-linear operator on `ExteriorAlgebra ℝ (Fin 2 → ℝ)` sending `x` to
`((finTwoBasis ℝ).repr x 0) • finTwoBasis ℝ 3` (mapping `e₀ ↦ e₃` and `e₁, e₂, e₃ ↦ 0`). -/
noncomputable def socleUnitOperator :
    ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ) where
  toFun x := ((finTwoBasis ℝ).repr x 0) • finTwoBasis ℝ 3
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [mul_smul]

lemma socleUnitOperator_def (x : ExteriorAlgebra ℝ (Fin 2 → ℝ)) :
    socleUnitOperator x = ((finTwoBasis ℝ).repr x 0) • finTwoBasis ℝ 3 :=
  rfl

@[simp, grind =]
lemma socleUnitOperator_apply (x : ExteriorAlgebra ℝ (Fin 2 → ℝ)) :
    socleUnitOperator x = ((finTwoBasis ℝ).repr x 0) • finTwoBasis ℝ 3 :=
  rfl

/-- `socleUnitOperator` is a nonzero `ℝ`-linear endomorphism of `ExteriorAlgebra ℝ (Fin 2 → ℝ)`. -/
theorem socleUnitOperator_ne_zero : socleUnitOperator ≠ 0 := by
  intro h
  have h0 : socleUnitOperator (finTwoBasis ℝ 0) = 0 := by rw [h, LinearMap.zero_apply]
  rw [socleUnitOperator_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul] at h0
  exact (finTwoBasis ℝ).ne_zero 3 h0

/-- `socleUnitOperator` is a Rota–Baxter operator of weight `0` on
`ExteriorAlgebra ℝ (Fin 2 → ℝ)`. -/
theorem isRotaBaxterOperator_zero_socleUnitOperator :
    IsRotaBaxterOperator (0 : ℝ) socleUnitOperator := by
  rw [isRotaBaxterOperator_zero_weight_iff]
  intro x y
  have hLHS : socleUnitOperator x * socleUnitOperator y = 0 := by
    rw [socleUnitOperator_apply, socleUnitOperator_apply, smul_mul_assoc, mul_smul_comm,
      finTwoBasis_three_mul_self, smul_zero, smul_zero]
  have hRHS : socleUnitOperator (socleUnitOperator x * y + x * socleUnitOperator y) = 0 := by
    rw [socleUnitOperator_apply]
    have h0 : (finTwoBasis ℝ).repr (socleUnitOperator x * y + x * socleUnitOperator y) 0 = 0 := by
      simp [socleUnitOperator_apply]
    rw [h0, zero_smul]
  rw [hLHS, hRHS]

/-- The matrix of `socleUnitOperator` with respect to `finTwoBasis ℝ` satisfies the repaired
weight-`0` matrix system `IsFinTwoMatrixEquations (0 : ℝ)`. -/
theorem isFinTwoMatrixEquations_zero_socleUnitOperator :
    IsFinTwoMatrixEquations (0 : ℝ)
      (LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) socleUnitOperator) :=
  (isRotaBaxterOperator_finTwo_real_iff_matrixEquations 0 socleUnitOperator).mp
    isRotaBaxterOperator_zero_socleUnitOperator

/-- The matrix of `socleUnitOperator` with respect to `finTwoBasis ℝ` refutes the untransposed
fourth matrix equation `IsCompiledFourthMatrixEquation (0 : ℝ)`. -/
theorem not_isCompiledFourthMatrixEquation_socleUnitOperator :
    ¬ IsCompiledFourthMatrixEquation (0 : ℝ)
        (LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) socleUnitOperator) := by
  let M := LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) socleUnitOperator
  intro hEq
  rw [isCompiledFourthMatrixEquation_iff] at hEq
  have hCol3 : (fun r : Fin 4 ↦ M r 3) = 0 := by
    ext r
    change LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) socleUnitOperator r 3 = 0
    rw [LinearMap.toMatrix_apply, socleUnitOperator_apply]
    simp
  have hFourCol : Matrix.fourBlockCol (fun r ↦ M r 3) = 0 := by
    rw [hCol3, Matrix.fourBlockCol_zero]
  rw [hFourCol, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, zero_smul, add_zero] at hEq
  have hEntry := congr_arg (fun A ↦ A 3 0) hEq
  have hM30 : M 3 0 = 1 := by
    change LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) socleUnitOperator 3 0 = 1
    rw [LinearMap.toMatrix_apply, socleUnitOperator_apply]
    simp
  have hProd : (M * finTwoRightMulMatrix3 ℝ * M) 3 0 = 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue, finTwoRightMulMatrix3_apply]
    simp [hM30]
  rw [hProd] at hEntry
  exact zero_ne_one hEntry

end SourceDiscrepancyCounterexample

end ExteriorAlgebra

end Papers.«arxiv_2609_07377»
