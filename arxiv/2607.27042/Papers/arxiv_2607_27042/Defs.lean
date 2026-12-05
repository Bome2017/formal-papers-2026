module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Torsten Hoefler, Dan Alistarh,
   "GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding", arXiv:2607.27042,
   https://arxiv.org/abs/2607.27042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Matrix.LDL
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Analysis.Matrix.LDL
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding

This module introduces the mathematical foundations formalized from Jiale Chen, Torsten Hoefler,
and Dan Alistarh, *GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding* (`arXiv:2607.27042`).

## Main definitions

* `IsUnitLowerTriangular`: unit lower triangular matrices, defined via `TauCeti`'s
  `Matrix.IsUpperUnitriangular` on the transpose.
* `colMajorVec`, `colMajorUnvec`, `kronColMajor`: column-major vectorization and Kronecker
  reindexing on `Fin (n * m)` via `Matrix.vec` and `finProdFinEquiv`.
* `rowGram`, `colGram`, `rowFeedback`, `colFeedback`: two-sided Gram matrices `G = Aᵀ A`,
  `H = B Bᵀ`, and their inverse-Gram LDL feedback factors `L` and `U`.
* `IsNearestIntRounding`, `AdaptiveRound1DState`, `alg1D`, `adaptiveRound1DByOrder`, `DependsOn`,
  `IsAdmissibleOrder`: one-dimensional adaptive rounding (Algorithm 1, `alg:1d`) and
  dependency-respecting visitation orders (`thm:order`).
* `antiDiag`, `antiDiagDepth`: anti-diagonal wavefront index sets (`eq:anti-diagonal`).
-/

public section

namespace Papers.arxiv_2607_27042

open Matrix
open scoped Kronecker

/-! ### Unit Lower Triangular Matrices -/

section UnitLowerTriangular

variable {m R : Type*}

/-- A square matrix `M` over an ordered index type is unit lower triangular if it is lower
triangular with every diagonal entry equal to `1`, equivalently `Mᵀ` is upper unitriangular. -/
def IsUnitLowerTriangular [LT m] [Zero R] [One R] (M : Matrix m m R) : Prop :=
  Mᵀ.IsUpperUnitriangular

/-- Characterization of `IsUnitLowerTriangular` into lower triangularity and unit diagonal. -/
theorem isUnitLowerTriangular_iff [LT m] [Zero R] [One R] (M : Matrix m m R) :
    IsUnitLowerTriangular M ↔ M.IsLowerTriangular ∧ ∀ i : m, M i i = 1 := by
  rw [IsUnitLowerTriangular, Matrix.isUpperUnitriangular_def]
  constructor
  · rintro ⟨hU, hD⟩
    refine ⟨fun i j hij ↦ hU (show i < j from hij), fun i ↦ hD i⟩
  · rintro ⟨hL, hD⟩
    refine ⟨fun i j hij ↦ hL (show OrderDual.toDual i < OrderDual.toDual j from hij),
      fun i ↦ hD i⟩

/-- A unit lower triangular matrix is lower triangular. -/
theorem IsUnitLowerTriangular.isLowerTriangular [LT m] [Zero R] [One R]
    {M : Matrix m m R} (hM : IsUnitLowerTriangular M) : M.IsLowerTriangular :=
  ((isUnitLowerTriangular_iff M).1 hM).1

/-- Every diagonal entry of a unit lower triangular matrix is `1`. -/
theorem IsUnitLowerTriangular.apply_diag [LT m] [Zero R] [One R]
    {M : Matrix m m R} (hM : IsUnitLowerTriangular M) (i : m) : M i i = 1 :=
  ((isUnitLowerTriangular_iff M).1 hM).2 i

/-- Entries strictly above the diagonal of a unit lower triangular matrix vanish. -/
theorem IsUnitLowerTriangular.apply_of_lt [LT m] [Zero R] [One R]
    {M : Matrix m m R} (hM : IsUnitLowerTriangular M) {i j : m} (hij : i < j) :
    M i j = 0 :=
  hM.isLowerTriangular hij

/-- The transpose of a unit lower triangular matrix is upper unitriangular. -/
theorem IsUnitLowerTriangular.transpose [LT m] [Zero R] [One R]
    {M : Matrix m m R} (hM : IsUnitLowerTriangular M) : Mᵀ.IsUpperUnitriangular :=
  hM

/-- Transposing converts upper unitriangularity into lower unitriangularity. -/
theorem isUnitLowerTriangular_transpose_iff [LT m] [Zero R] [One R] (M : Matrix m m R) :
    IsUnitLowerTriangular Mᵀ ↔ M.IsUpperUnitriangular := by
  simp [IsUnitLowerTriangular]

/-- The identity matrix is unit lower triangular. -/
@[simp]
theorem isUnitLowerTriangular_one [Preorder m] [DecidableEq m] [Zero R] [One R] :
    IsUnitLowerTriangular (1 : Matrix m m R) := by
  rw [IsUnitLowerTriangular, transpose_one]
  exact Matrix.isUpperUnitriangular_one

/-- Product of two unit lower triangular matrices is unit lower triangular. -/
theorem IsUnitLowerTriangular.mul [Fintype m] [LinearOrder m] [CommSemiring R]
    {M N : Matrix m m R} (hM : IsUnitLowerTriangular M) (hN : IsUnitLowerTriangular N) :
    IsUnitLowerTriangular (M * N) := by
  rw [IsUnitLowerTriangular, transpose_mul]
  exact hN.transpose.mul hM.transpose

/-- Determinant of a unit lower triangular matrix is `1`. -/
theorem IsUnitLowerTriangular.det_eq_one [Fintype m] [LinearOrder m] [CommRing R]
    {M : Matrix m m R} (hM : IsUnitLowerTriangular M) : M.det = 1 := by
  rw [← det_transpose]
  exact hM.transpose.det_eq_one

/-- A unit lower triangular matrix over a commutative ring is invertible. -/
theorem IsUnitLowerTriangular.isUnit [Fintype m] [LinearOrder m] [CommRing R]
    {M : Matrix m m R} (hM : IsUnitLowerTriangular M) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, hM.det_eq_one]
  exact isUnit_one

/-- Inverse of a unit lower triangular matrix is unit lower triangular. -/
theorem IsUnitLowerTriangular.inv [Fintype m] [LinearOrder m] [CommRing R]
    {M : Matrix m m R} (hM : IsUnitLowerTriangular M) : IsUnitLowerTriangular M⁻¹ := by
  rw [IsUnitLowerTriangular, Matrix.transpose_nonsing_inv]
  exact hM.transpose.inv

end UnitLowerTriangular

/-! ### Column-Major Vectorization and Kronecker Reindexing -/

section Vectorization

variable {m n : ℕ} {R : Type*}

/-- Column-major vectorization of an `m × n` matrix into `Fin (n * m) → R`, placing entry `(i, j)`
at index `j * m + i` (`finProdFinEquiv (j, i)`), matching footnote 1 of `main.tex`. -/
def colMajorVec (X : Matrix (Fin m) (Fin n) R) : Fin (n * m) → R :=
  X.vec ∘ finProdFinEquiv.symm

/-- Inverse of column-major vectorization, reshaping `Fin (n * m) → R` to an `m × n` matrix. -/
def colMajorUnvec (v : Fin (n * m) → R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (j, i))

/-- Evaluation of `colMajorVec` at `finProdFinEquiv (j, i)`. -/
@[simp]
theorem colMajorVec_finProdFinEquiv (X : Matrix (Fin m) (Fin n) R) (j : Fin n) (i : Fin m) :
    colMajorVec X (finProdFinEquiv (j, i)) = X i j := by
  simp [colMajorVec]

/-- Evaluation of `colMajorVec` at an arbitrary index `k : Fin (n * m)`. -/
theorem colMajorVec_apply (X : Matrix (Fin m) (Fin n) R) (k : Fin (n * m)) :
    colMajorVec X k = X (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by
  rfl

/-- Evaluation of `colMajorUnvec` at `(i, j)`. -/
@[simp]
theorem colMajorUnvec_apply (v : Fin (n * m) → R) (i : Fin m) (j : Fin n) :
    colMajorUnvec v i j = v (finProdFinEquiv (j, i)) := by
  rfl

/-- `colMajorUnvec` is a left inverse of `colMajorVec`. -/
@[simp]
theorem colMajorUnvec_colMajorVec (X : Matrix (Fin m) (Fin n) R) :
    colMajorUnvec (colMajorVec X) = X := by
  ext i j
  simp

/-- `colMajorVec` is a left inverse of `colMajorUnvec`. -/
@[simp]
theorem colMajorVec_colMajorUnvec (v : Fin (n * m) → R) :
    colMajorVec (colMajorUnvec v) = v := by
  funext k
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp

/-- Column-major vectorization is injective. -/
theorem colMajorVec_injective : Function.Injective (@colMajorVec m n R) :=
  Function.LeftInverse.injective colMajorUnvec_colMajorVec

/-- `colMajorVec` of the zero matrix is zero. -/
@[simp]
theorem colMajorVec_zero [Zero R] : colMajorVec (0 : Matrix (Fin m) (Fin n) R) = 0 := by
  funext k
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp

/-- `colMajorVec` preserves addition. -/
@[simp]
theorem colMajorVec_add [Add R] (X Y : Matrix (Fin m) (Fin n) R) :
    colMajorVec (X + Y) = colMajorVec X + colMajorVec Y := by
  funext k
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp

/-- `colMajorVec` preserves subtraction. -/
@[simp]
theorem colMajorVec_sub [Sub R] (X Y : Matrix (Fin m) (Fin n) R) :
    colMajorVec (X - Y) = colMajorVec X - colMajorVec Y := by
  funext k
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp

/-- `colMajorVec` commutes with entrywise map. -/
theorem colMajorVec_map {S : Type*} (X : Matrix (Fin m) (Fin n) R) (f : R → S) :
    colMajorVec (X.map f) = f ∘ colMajorVec X := by
  funext k
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp

/-- Kronecker product `B ⊗ₖ A` reindexed from `Fin n × Fin m` to `Fin (n * m)` via
`finProdFinEquiv` (column-major order). -/
def kronColMajor [Mul R] (B : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (n * m)) (Fin (n * m)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ A)

/-- Evaluation of `kronColMajor B A` at `finProdFinEquiv` indices. -/
@[simp]
theorem kronColMajor_apply_finProdFinEquiv [Mul R]
    (B : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin m) (Fin m) R)
    (j j' : Fin n) (i i' : Fin m) :
    kronColMajor B A (finProdFinEquiv (j, i)) (finProdFinEquiv (j', i')) = B j j' * A i i' := by
  simp [kronColMajor]

/-- Characterization of `kronColMajor` via `Matrix.submatrix`. -/
theorem kronColMajor_eq_submatrix [Mul R]
    (B : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin m) (Fin m) R) :
    kronColMajor B A = (B ⊗ₖ A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  rfl

/-- Transpose commutes with `kronColMajor`. -/
theorem kronColMajor_transpose [Mul R]
    (B : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin m) (Fin m) R) :
    (kronColMajor B A)ᵀ = kronColMajor Bᵀ Aᵀ := by
  ext k l
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective l
  simp

/-- Mixed-product property for `kronColMajor`. -/
theorem kronColMajor_mul [CommSemiring R]
    (B₁ B₂ : Matrix (Fin n) (Fin n) R) (A₁ A₂ : Matrix (Fin m) (Fin m) R) :
    kronColMajor B₁ A₁ * kronColMajor B₂ A₂ = kronColMajor (B₁ * B₂) (A₁ * A₂) := by
  rw [kronColMajor_eq_submatrix, kronColMajor_eq_submatrix, kronColMajor_eq_submatrix,
    Matrix.submatrix_mul_equiv (M := B₁ ⊗ₖ A₁) (N := B₂ ⊗ₖ A₂)
      (e₁ := finProdFinEquiv.symm) (e₂ := finProdFinEquiv.symm) (e₃ := finProdFinEquiv.symm),
    ← Matrix.mul_kronecker_mul]

/-- `kronColMajor` of identity matrices is the identity matrix. -/
@[simp]
theorem kronColMajor_one [CommSemiring R] :
    kronColMajor (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext k l
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective l
  by_cases h : (j, i) = (j', i')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · have hne : finProdFinEquiv (j, i) ≠ finProdFinEquiv (j', i') :=
      fun heq ↦ h (finProdFinEquiv.injective heq)
    rw [kronColMajor_apply_finProdFinEquiv, one_apply_ne hne]
    by_cases hj : j = j'
    · subst hj
      have hi : i ≠ i' := fun hi ↦ h (by rw [hi])
      simp [one_apply_ne hi]
    · simp [one_apply_ne hj]

end Vectorization

/-! ### Gram Matrices and LDL Feedback Factors -/

section GramAndLDL

/-- Row Gram matrix `G = Aᵀ A` (`eq:GH`). -/
def rowGram {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Aᵀ * A

/-- Column Gram matrix `H = B Bᵀ` (`eq:GH`). -/
def colGram {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B * Bᵀ

/-- Formula `rowGram A = Aᵀ * A`. -/
theorem rowGram_eq_transpose_mul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    rowGram A = Aᵀ * A := by
  rfl

/-- Formula `colGram B = B * Bᵀ`. -/
theorem colGram_eq_mul_transpose {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    colGram B = B * Bᵀ := by
  rfl

/-- Row Gram matrix of the identity is the identity. -/
@[simp]
theorem rowGram_one {m : ℕ} : rowGram (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  simp [rowGram]

/-- Column Gram matrix of the identity is the identity. -/
@[simp]
theorem colGram_one {n : ℕ} : colGram (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [colGram]

/-- Row Gram matrix `Aᵀ A` is positive definite whenever `A` is nonsingular (`IsUnit A`). -/
theorem rowGram_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    (rowGram A).PosDef := by
  have hinj : Function.Injective A.mulVec := by
    obtain ⟨u, rfl⟩ := hA
    intro x y hxy
    have h := congrArg (fun v ↦ (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) hxy
    simpa [Matrix.mulVec_mulVec] using h
  simpa [rowGram] using Matrix.PosDef.conjTranspose_mul_self A hinj

/-- Column Gram matrix `B Bᵀ` is positive definite whenever `B` is nonsingular (`IsUnit B`). -/
theorem colGram_posDef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) :
    (colGram B).PosDef := by
  have hinj : Function.Injective B.vecMul := by
    obtain ⟨u, rfl⟩ := hB
    intro x y hxy
    have h := congrArg (fun v ↦ v ᵥ* (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ)) hxy
    simpa [Matrix.vecMul_vecMul] using h
  simpa [colGram] using Matrix.PosDef.mul_conjTranspose_self B hinj

/-- Unit lower triangular row feedback factor `L = LDL((Aᵀ A)⁻¹)` (`sec:feedback`). -/
noncomputable def rowFeedback {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    Matrix (Fin m) (Fin m) ℝ :=
  LDL.lower (rowGram_posDef hA).inv

/-- Unit upper triangular column feedback factor `U = LDL((B Bᵀ)⁻¹)ᵀ` (`sec:feedback`). -/
noncomputable def colFeedback {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) :
    Matrix (Fin n) (Fin n) ℝ :=
  (LDL.lower (colGram_posDef hB).inv)ᵀ

/-- `rowFeedback hA` equals `LDL.lower` of `(rowGram A)⁻¹`. -/
theorem rowFeedback_eq_ldl_lower {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    rowFeedback hA = LDL.lower (rowGram_posDef hA).inv := by rfl

/-- `colFeedback hB` equals the transpose of `LDL.lower` of `(colGram B)⁻¹`. -/
theorem colFeedback_eq_ldl_lower_transpose {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) :
    colFeedback hB = (LDL.lower (colGram_posDef hB).inv)ᵀ := by rfl

/-- `rowFeedback hA` is unit lower triangular. -/
theorem rowFeedback_isUnitLowerTriangular {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    IsUnitLowerTriangular (rowFeedback hA) :=
  (isUnitLowerTriangular_iff _).2
    ⟨LDL.isLowerTriangular_lower (rowGram_posDef hA).inv,
     fun i ↦ LDL.lower_apply_diag (rowGram_posDef hA).inv i⟩

/-- `colFeedback hB` is upper unitriangular. -/
theorem colFeedback_isUpperUnitriangular {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) :
    (colFeedback hB).IsUpperUnitriangular := by
  rw [← isUnitLowerTriangular_transpose_iff, colFeedback, transpose_transpose]
  exact (isUnitLowerTriangular_iff _).2
    ⟨LDL.isLowerTriangular_lower (colGram_posDef hB).inv,
     fun i ↦ LDL.lower_apply_diag (colGram_posDef hB).inv i⟩

/-- `rowFeedback hA` satisfies the LDL factorization `L * Λ_L * Lᵀ = G⁻¹`. -/
theorem rowFeedback_ldl {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    rowFeedback hA * LDL.diag (rowGram_posDef hA).inv * (rowFeedback hA)ᵀ = (rowGram A)⁻¹ := by
  simpa [rowFeedback] using LDL.lower_conj_diag (rowGram_posDef hA).inv

/-- `colFeedback hB` satisfies the transposed LDL factorization `Uᵀ * Λ_U * U = H⁻¹`. -/
theorem colFeedback_ldl {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) :
    (colFeedback hB)ᵀ * LDL.diag (colGram_posDef hB).inv * colFeedback hB = (colGram B)⁻¹ := by
  simpa [colFeedback] using LDL.lower_conj_diag (colGram_posDef hB).inv

end GramAndLDL

/-! ### Rounding Operators and One-Dimensional Adaptive Rounding (`alg:1d`, `thm:order`) -/

section AdaptiveRounding1D

/-- A deterministic rounding rule `rnd : ℝ → ℤ` is a nearest-integer rounding operator if every
real number is rounded within distance `1 / 2`. -/
def IsNearestIntRounding (rnd : ℝ → ℤ) : Prop :=
  ∀ x : ℝ, |x - (rnd x : ℝ)| ≤ (1 : ℝ) / 2

/-- Mathlib's `round : ℝ → ℤ` (breaking ties toward `+∞`) is a nearest-integer rounding rule. -/
theorem isNearestIntRounding_round : IsNearestIntRounding (round : ℝ → ℤ) := by
  intro x
  simpa [abs_sub_comm] using abs_sub_round x

/-- State of one-dimensional adaptive rounding on `Fin d`. -/
@[ext]
structure AdaptiveRound1DState (d : ℕ) where
  /-- Current corrected vector `y`. -/
  y : Fin d → ℝ
  /-- Corrected value `y_k` observed at the moment coordinate `k` is rounded. -/
  yAtRound : Fin d → ℝ
  /-- Rounded integer output vector `z`. -/
  z : Fin d → ℤ
  /-- Local rounding error vector `E`, zero on coordinates not yet rounded. -/
  e : Fin d → ℝ

/-- Initial state for one-dimensional adaptive rounding with input vector `x`. -/
def AdaptiveRound1DState.init {d : ℕ} (x : Fin d → ℝ) : AdaptiveRound1DState d where
  y := x
  yAtRound := 0
  z := 0
  e := 0

/-- Initial corrected vector equals `x`. -/
@[simp]
theorem AdaptiveRound1DState.init_y {d : ℕ} (x : Fin d → ℝ) :
    (AdaptiveRound1DState.init x).y = x := by rfl

/-- Initial rounding-time corrected vector is zero. -/
@[simp]
theorem AdaptiveRound1DState.init_yAtRound {d : ℕ} (x : Fin d → ℝ) :
    (AdaptiveRound1DState.init x).yAtRound = 0 := by rfl

/-- Initial rounded vector is zero. -/
@[simp]
theorem AdaptiveRound1DState.init_z {d : ℕ} (x : Fin d → ℝ) :
    (AdaptiveRound1DState.init x).z = 0 := by rfl

/-- Initial local error vector is zero. -/
@[simp]
theorem AdaptiveRound1DState.init_e {d : ℕ} (x : Fin d → ℝ) :
    (AdaptiveRound1DState.init x).e = 0 := by rfl

/-- Single forward-sweep step of Algorithm 1 (`alg:1d`), updating only suffix coordinates `i ≥ k`
as written in line 5 (`y_{k:d} ← y_{k:d} + F_{k:d, k} E_k`). -/
def alg1DStep {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ)
    (st : AdaptiveRound1DState d) (k : Fin d) : AdaptiveRound1DState d :=
  let zk := rnd (st.y k)
  let ek := (zk : ℝ) - st.y k
  { y := fun i ↦ if k ≤ i then st.y i + F i k * ek else st.y i
    yAtRound := Function.update st.yAtRound k (st.y k)
    z := Function.update st.z k zk
    e := Function.update st.e k ek }

/-- Corrected vector after one `alg1DStep`. -/
theorem alg1DStep_y {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ)
    (st : AdaptiveRound1DState d) (k i : Fin d) :
    (alg1DStep F rnd st k).y i =
      if k ≤ i then st.y i + F i k * ((rnd (st.y k) : ℝ) - st.y k) else st.y i := by rfl

/-- Rounding-time corrected vector after one `alg1DStep`. -/
theorem alg1DStep_yAtRound {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ)
    (st : AdaptiveRound1DState d) (k : Fin d) :
    (alg1DStep F rnd st k).yAtRound = Function.update st.yAtRound k (st.y k) := by rfl

/-- Rounded vector after one `alg1DStep`. -/
theorem alg1DStep_z {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ)
    (st : AdaptiveRound1DState d) (k : Fin d) :
    (alg1DStep F rnd st k).z = Function.update st.z k (rnd (st.y k)) := by rfl

/-- Local error vector after one `alg1DStep`. -/
theorem alg1DStep_e {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ)
    (st : AdaptiveRound1DState d) (k : Fin d) :
    (alg1DStep F rnd st k).e = Function.update st.e k ((rnd (st.y k) : ℝ) - st.y k) := by rfl

/-- Single coordinate step of one-dimensional adaptive rounding under an arbitrary visitation order,
applying `y ← y + F_{:, k} E_k` (Eq. (216)). -/
def adaptiveRound1DStep {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ)
    (st : AdaptiveRound1DState d) (k : Fin d) : AdaptiveRound1DState d :=
  let zk := rnd (st.y k)
  let ek := (zk : ℝ) - st.y k
  { y := fun i ↦ st.y i + F i k * ek
    yAtRound := Function.update st.yAtRound k (st.y k)
    z := Function.update st.z k zk
    e := Function.update st.e k ek }

/-- Corrected vector after one `adaptiveRound1DStep`. -/
theorem adaptiveRound1DStep_y {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ)
    (st : AdaptiveRound1DState d) (k i : Fin d) :
    (adaptiveRound1DStep F rnd st k).y i =
      st.y i + F i k * ((rnd (st.y k) : ℝ) - st.y k) := by rfl

/-- Rounding-time corrected vector after one `adaptiveRound1DStep`. -/
theorem adaptiveRound1DStep_yAtRound {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ)
    (st : AdaptiveRound1DState d) (k : Fin d) :
    (adaptiveRound1DStep F rnd st k).yAtRound = Function.update st.yAtRound k (st.y k) := by rfl

/-- Rounded vector after one `adaptiveRound1DStep`. -/
theorem adaptiveRound1DStep_z {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ)
    (st : AdaptiveRound1DState d) (k : Fin d) :
    (adaptiveRound1DStep F rnd st k).z = Function.update st.z k (rnd (st.y k)) := by rfl

/-- Local error vector after one `adaptiveRound1DStep`. -/
theorem adaptiveRound1DStep_e {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ)
    (st : AdaptiveRound1DState d) (k : Fin d) :
    (adaptiveRound1DStep F rnd st k).e =
      Function.update st.e k ((rnd (st.y k) : ℝ) - st.y k) := by rfl

/-- Algorithm 1 (`alg:1d`): forward sweep `k = 0, ..., d - 1` of one-dimensional adaptive
rounding. -/
def alg1D {d : ℕ} (x : Fin d → ℝ) (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ) :
    AdaptiveRound1DState d :=
  (List.finRange d).foldl (alg1DStep F rnd) (AdaptiveRound1DState.init x)

/-- First `t` steps of one-dimensional adaptive rounding under visitation order `σ`. -/
def adaptiveRound1DPrefix {d : ℕ} (x : Fin d → ℝ) (F : Matrix (Fin d) (Fin d) ℝ)
    (rnd : ℝ → ℤ) (σ : Equiv.Perm (Fin d)) (t : ℕ) : AdaptiveRound1DState d :=
  (((List.finRange d).map σ).take t).foldl (adaptiveRound1DStep F rnd)
    (AdaptiveRound1DState.init x)

/-- One-dimensional adaptive rounding visiting coordinates in the order `σ 0, σ 1, ..., σ (d - 1)`.
-/
def adaptiveRound1DByOrder {d : ℕ} (x : Fin d → ℝ) (F : Matrix (Fin d) (Fin d) ℝ)
    (rnd : ℝ → ℤ) (σ : Equiv.Perm (Fin d)) : AdaptiveRound1DState d :=
  ((List.finRange d).map σ).foldl (adaptiveRound1DStep F rnd) (AdaptiveRound1DState.init x)

/-- Zero steps of `adaptiveRound1DPrefix` yields the initial state. -/
@[simp]
theorem adaptiveRound1DPrefix_zero {d : ℕ} (x : Fin d → ℝ) (F : Matrix (Fin d) (Fin d) ℝ)
    (rnd : ℝ → ℤ) (σ : Equiv.Perm (Fin d)) :
    adaptiveRound1DPrefix x F rnd σ 0 = AdaptiveRound1DState.init x := by
  simp [adaptiveRound1DPrefix]

/-- One additional step of `adaptiveRound1DPrefix` visits coordinate `σ ⟨t, ht⟩`. -/
theorem adaptiveRound1DPrefix_succ {d : ℕ} (x : Fin d → ℝ) (F : Matrix (Fin d) (Fin d) ℝ)
    (rnd : ℝ → ℤ) (σ : Equiv.Perm (Fin d)) {t : ℕ} (ht : t < d) :
    adaptiveRound1DPrefix x F rnd σ (t + 1) =
      adaptiveRound1DStep F rnd (adaptiveRound1DPrefix x F rnd σ t) (σ ⟨t, ht⟩) := by
  have hlen : t < ((List.finRange d).map σ).length := by simp [ht]
  have hget : ((List.finRange d).map σ)[t]? = some (σ ⟨t, ht⟩) := by
    rw [List.getElem?_eq_getElem hlen]
    simp
  have htake : ((List.finRange d).map σ).take (t + 1) =
      ((List.finRange d).map σ).take t ++ [σ ⟨t, ht⟩] := by
    rw [List.take_add_one, hget]
    rfl
  simp only [adaptiveRound1DPrefix, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Taking all `d` steps of `adaptiveRound1DPrefix` equals `adaptiveRound1DByOrder`. -/
theorem adaptiveRound1DPrefix_full {d : ℕ} (x : Fin d → ℝ) (F : Matrix (Fin d) (Fin d) ℝ)
    (rnd : ℝ → ℤ) (σ : Equiv.Perm (Fin d)) :
    adaptiveRound1DPrefix x F rnd σ d = adaptiveRound1DByOrder x F rnd σ := by
  have htake : ((List.finRange d).map σ).take d = (List.finRange d).map σ :=
    List.take_of_length_le (by simp)
  simp [adaptiveRound1DPrefix, adaptiveRound1DByOrder, htake]

/-- When `F` is lower triangular, `alg1DStep` agrees with `adaptiveRound1DStep`. -/
theorem alg1DStep_eq_adaptiveRound1DStep {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsLowerTriangular) (rnd : ℝ → ℤ) (st : AdaptiveRound1DState d) (k : Fin d) :
    alg1DStep F rnd st k = adaptiveRound1DStep F rnd st k := by
  ext i
  · rw [alg1DStep_y, adaptiveRound1DStep_y]
    split_ifs with hki
    · rfl
    · have hik : i < k := lt_of_not_ge hki
      have h0 : F i k = 0 := hF hik
      simp [h0]
  · rfl
  · rfl
  · rfl

/-- When `F` is lower triangular, `alg1D` equals `adaptiveRound1DByOrder` under the identity order.
-/
theorem alg1D_eq_adaptiveRound1DByOrder_refl {d : ℕ} (x : Fin d → ℝ)
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.IsLowerTriangular) (rnd : ℝ → ℤ) :
    alg1D x F rnd = adaptiveRound1DByOrder x F rnd (Equiv.refl (Fin d)) := by
  have hstep : alg1DStep F rnd = adaptiveRound1DStep F rnd := by
    funext st k
    exact alg1DStep_eq_adaptiveRound1DStep hF rnd st k
  simp [alg1D, adaptiveRound1DByOrder, hstep]

/-- Dependency relation of Theorem 1 (`thm:order`): `k' ≺ k` iff `F k k' ≠ 0` and `k' ≠ k`. -/
def DependsOn {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (k' k : Fin d) : Prop :=
  F k k' ≠ 0 ∧ k' ≠ k

/-- Characterization of `DependsOn`. -/
theorem dependsOn_iff {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (k' k : Fin d) :
    DependsOn F k' k ↔ F k k' ≠ 0 ∧ k' ≠ k :=
  Iff.rfl

/-- Admissible visitation order (`thm:order`): a permutation `σ` (where `σ t` is visited at step
`t`) such that whenever `k' ≺ k`, `k'` is visited strictly before `k` (`σ.symm k' < σ.symm k`). -/
def IsAdmissibleOrder {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (σ : Equiv.Perm (Fin d)) : Prop :=
  ∀ k' k : Fin d, DependsOn F k' k → σ.symm k' < σ.symm k

/-- Characterization of `IsAdmissibleOrder`. -/
theorem isAdmissibleOrder_iff {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (σ : Equiv.Perm (Fin d)) :
    IsAdmissibleOrder F σ ↔ ∀ k' k : Fin d, DependsOn F k' k → σ.symm k' < σ.symm k :=
  Iff.rfl

end AdaptiveRounding1D

/-! ### Anti-Diagonals (`eq:anti-diagonal`) -/

section AntiDiagonals

/-- The `s`-th anti-diagonal `{(i, j) ∈ Fin m × Fin n | i + j = s}` (0-indexed version of
`eq:anti-diagonal`, corresponding to 1-indexed `s + 2`). -/
def antiDiag (m n s : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p : Fin m × Fin n ↦ p.1.val + p.2.val = s

/-- Membership characterization for `antiDiag`. -/
theorem mem_antiDiag {m n s : ℕ} {p : Fin m × Fin n} :
    p ∈ antiDiag m n s ↔ p.1.val + p.2.val = s := by
  simp [antiDiag]

/-- Filter representation of `antiDiag`. -/
theorem antiDiag_eq_filter (m n s : ℕ) :
    antiDiag m n s = Finset.univ.filter fun p : Fin m × Fin n ↦ p.1.val + p.2.val = s := by
  rfl

/-- Number of anti-diagonal wavefront stages for an `m × n` matrix (`m + n - 1`). -/
def antiDiagDepth (m n : ℕ) : ℕ :=
  m + n - 1

/-- Formula for `antiDiagDepth`. -/
theorem antiDiagDepth_eq (m n : ℕ) : antiDiagDepth m n = m + n - 1 := by rfl

end AntiDiagonals

end Papers.arxiv_2607_27042
