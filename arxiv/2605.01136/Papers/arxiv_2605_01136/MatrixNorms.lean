module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjukta Krishnagopal, "Spectral Graph
   Sparsification Preserves Representation Geometry in Graph Neural Networks", arXiv:2605.01136
   (v2), https://arxiv.org/abs/2605.01136. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Norms, Hadamard Bounds, and Smooth-Activation Helpers

This module provides the shared matrix-norm disambiguation layer and perturbation helpers for
the Lean 4 formalization of Sanjukta Krishnagopal, *Spectral Graph Sparsification Preserves
Representation Geometry in Graph Neural Networks* (`arXiv:2605.01136v2`), under standard Lean
axioms.

Because Mathlib equips `Matrix m n ℝ` with two distinct scoped norms — the Euclidean operator
norm `Matrix.instL2OpNormedAddCommGroup` (`‖·‖₂`) and the Frobenius norm
`Matrix.frobeniusNormedAddCommGroup` (`‖·‖_F`) — we wrap them as `opNorm` and `frobNorm` (and
the Frobenius inner product from `TauCeti.Analysis.Matrix.Frobenius` as `frobInner`) so that
mixed spectral/Frobenius inequalities can be stated without conflicting `Norm` instances.

## Main declarations

* `Papers.«arxiv-2605.01136».opNorm`, `Papers.«arxiv-2605.01136».frobNorm`,
  `Papers.«arxiv-2605.01136».frobInner`: canonical Euclidean operator norm, Frobenius norm, and
  Frobenius inner product on finite real matrices.
* `Papers.«arxiv-2605.01136».opNorm_le_frobNorm`,
  `Papers.«arxiv-2605.01136».frobNorm_opNorm_mul_le`,
  `Papers.«arxiv-2605.01136».frobNorm_mul_opNorm_le`: comparison and mixed submultiplicativity.
* `Papers.«arxiv-2605.01136».frobNorm_hadamard_le_of_abs_le`,
  `Papers.«arxiv-2605.01136».frobNorm_hadamard_le_mul`: Hadamard-product Frobenius bounds.
* `Papers.«arxiv-2605.01136».frobNorm_map_sub_map_le`,
  `Papers.«arxiv-2605.01136».frobNorm_map_le`: entrywise Lipschitz activation bounds.
* `Papers.«arxiv-2605.01136».abs_sub_le_of_contDiff_one_abs_deriv_le`: global Lipschitz bound
  for `C¹` activations with uniformly bounded derivative.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01136

open Matrix WithLp
open scoped BigOperators Matrix InnerProductSpace

/-! ### Canonical Matrix Norms and Frobenius Inner Product -/

/-- The Euclidean operator norm `‖A‖₂` of a finite real matrix `A : Matrix m n ℝ`, induced by
Mathlib's `Matrix.instL2OpNormedAddCommGroup`. -/
def opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- The Frobenius norm `‖A‖_F = (∑ᵢ ∑ⱼ Aᵢⱼ²)^{1/2}` of a finite real matrix `A : Matrix m n ℝ`,
induced by Mathlib's `Matrix.frobeniusNormedAddCommGroup`. -/
def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A

/-- The Frobenius inner product `⟪A, B⟫_F = ∑ᵢ ∑ⱼ Aᵢⱼ Bᵢⱼ` on finite real matrices, induced by
`Matrix.frobeniusInnerProductSpace`. -/
def frobInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  @Inner.inner ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toInner A B

/-- Definitional unfolding of `opNorm` as the `Matrix.instL2OpNormedAddCommGroup` norm. -/
theorem opNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    opNorm A = @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  rfl

/-- Definitional unfolding of `frobNorm` as the `Matrix.frobeniusNormedAddCommGroup` norm. -/
theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A := by
  rfl

/-- Definitional unfolding of `frobInner` as the `Matrix.frobeniusInnerProductSpace` inner
product. -/
theorem frobInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B =
      @Inner.inner ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toInner A B := by
  rfl

section MatrixNormAPI

variable {k l m n : Type*} [Fintype k] [Fintype l] [Fintype m] [Fintype n]

open scoped Matrix.Norms.Frobenius in
/-- Explicit double-sum formula for `frobInner`. -/
theorem frobInner_eq_sum (A B : Matrix m n ℝ) :
    frobInner A B = ∑ i : m, ∑ j : n, A i j * B i j := by
  simpa only [frobInner_def] using Matrix.frobenius_real_inner_eq_sum_mul A B

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of the zero matrix is zero. -/
@[simp, grind =]
theorem opNorm_zero [DecidableEq n] : opNorm (0 : Matrix m n ℝ) = 0 :=
  norm_zero

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm of the zero matrix is zero. -/
@[simp, grind =]
theorem frobNorm_zero : frobNorm (0 : Matrix m n ℝ) = 0 :=
  norm_zero

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm is invariant under negation. -/
@[simp, grind =]
theorem opNorm_neg [DecidableEq n] (A : Matrix m n ℝ) : opNorm (-A) = opNorm A :=
  norm_neg A

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm is invariant under negation. -/
@[simp, grind =]
theorem frobNorm_neg (A : Matrix m n ℝ) : frobNorm (-A) = frobNorm A :=
  norm_neg A

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of any matrix is nonnegative. -/
theorem opNorm_nonneg [DecidableEq n] (A : Matrix m n ℝ) : 0 ≤ opNorm A :=
  norm_nonneg A

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm of any matrix is nonnegative. -/
theorem frobNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ frobNorm A :=
  norm_nonneg A

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of a difference is symmetric. -/
theorem opNorm_sub_comm [DecidableEq n] (A B : Matrix m n ℝ) : opNorm (A - B) = opNorm (B - A) :=
  norm_sub_rev A B

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm of a difference is symmetric. -/
theorem frobNorm_sub_comm (A B : Matrix m n ℝ) : frobNorm (A - B) = frobNorm (B - A) :=
  norm_sub_rev A B

open scoped Matrix.Norms.L2Operator in
/-- The triangle inequality for the Euclidean operator norm. -/
theorem opNorm_add_le [DecidableEq n] (A B : Matrix m n ℝ) :
    opNorm (A + B) ≤ opNorm A + opNorm B :=
  norm_add_le A B

open scoped Matrix.Norms.Frobenius in
/-- The triangle inequality for the Frobenius norm. -/
theorem frobNorm_add_le (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B :=
  norm_add_le A B

open scoped Matrix.Norms.L2Operator in
/-- The triangle inequality for a difference in the Euclidean operator norm. -/
theorem opNorm_sub_le [DecidableEq n] (A B : Matrix m n ℝ) :
    opNorm (A - B) ≤ opNorm A + opNorm B :=
  norm_sub_le A B

open scoped Matrix.Norms.Frobenius in
/-- The triangle inequality for a difference in the Frobenius norm. -/
theorem frobNorm_sub_le (A B : Matrix m n ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B :=
  norm_sub_le A B

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of a finite sum is bounded by the sum of the operator norms. -/
theorem opNorm_sum_le {ι : Type*} [DecidableEq n] (s : Finset ι) (f : ι → Matrix m n ℝ) :
    opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) :=
  norm_sum_le s f

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm of a finite sum is bounded by the sum of the Frobenius norms. -/
theorem frobNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℝ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) :=
  norm_sum_le s f

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm is homogeneous with respect to real scalar multiplication. -/
theorem opNorm_smul [DecidableEq n] (c : ℝ) (A : Matrix m n ℝ) :
    opNorm (c • A) = |c| * opNorm A := by
  simpa only [opNorm_def, Real.norm_eq_abs] using norm_smul c A

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm is homogeneous with respect to real scalar multiplication. -/
theorem frobNorm_smul (c : ℝ) (A : Matrix m n ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  simpa only [frobNorm_def, Real.norm_eq_abs] using norm_smul c A

open scoped Matrix.Norms.L2Operator in
/-- Transposition preserves the Euclidean operator norm of a real matrix. -/
@[simp, grind =]
theorem opNorm_transpose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    opNorm Aᵀ = opNorm A := by
  simpa only [opNorm_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose A

open scoped Matrix.Norms.Frobenius in
/-- Transposition preserves the Frobenius norm of a real matrix. -/
@[simp, grind =]
theorem frobNorm_transpose (A : Matrix m n ℝ) :
    frobNorm Aᵀ = frobNorm A :=
  Matrix.frobenius_norm_transpose A

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of the identity matrix is at most `1`. -/
theorem opNorm_one_le [DecidableEq n] : opNorm (1 : Matrix n n ℝ) ≤ 1 :=
  Matrix.l2_opNorm_one_le

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm is zero if and only if the matrix is zero. -/
@[simp, grind =]
theorem opNorm_eq_zero [DecidableEq n] {A : Matrix m n ℝ} : opNorm A = 0 ↔ A = 0 :=
  norm_eq_zero

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of a nonzero matrix is strictly positive. -/
theorem opNorm_pos_of_ne_zero [DecidableEq n] {A : Matrix m n ℝ} (hA : A ≠ 0) : 0 < opNorm A :=
  norm_pos_iff.mpr hA

open scoped Matrix.Norms.L2Operator in
/-- Submultiplicativity of the Euclidean operator norm under matrix multiplication. -/
theorem opNorm_mul_le [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    opNorm (A * B) ≤ opNorm A * opNorm B :=
  Matrix.l2_opNorm_mul A B

/-- Power submultiplicativity for the Euclidean operator norm on square matrices. -/
theorem opNorm_pow_le [DecidableEq n] (A : Matrix n n ℝ) (r : ℕ) :
    opNorm (A ^ r) ≤ opNorm A ^ r := by
  induction r with
  | zero =>
    simpa only [pow_zero] using opNorm_one_le (n := n)
  | succ r ih =>
    rw [pow_succ, pow_succ]
    calc
      opNorm (A ^ r * A) ≤ opNorm (A ^ r) * opNorm A := opNorm_mul_le (A ^ r) A
      _ ≤ opNorm A ^ r * opNorm A := mul_le_mul_of_nonneg_right ih (opNorm_nonneg A)

open scoped Matrix.Norms.Frobenius in
/-- Submultiplicativity of the Frobenius norm under matrix multiplication. -/
theorem frobNorm_mul_le (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B :=
  Matrix.frobenius_norm_mul A B

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm of a real matrix is the sum of the squares of its entries. -/
theorem frobNorm_sq_eq_sum (A : Matrix m n ℝ) :
    frobNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobNorm_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-- The Frobenius norm of a real matrix is the square root of the sum of squared entries. -/
theorem frobNorm_eq_sqrt_sum (A : Matrix m n ℝ) :
    frobNorm A = Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by
  rw [← Real.sqrt_sq (frobNorm_nonneg A), frobNorm_sq_eq_sum]

open scoped Matrix.Norms.L2Operator in
/-- Every entry of a real matrix is bounded in absolute value by its Euclidean operator norm. -/
theorem abs_apply_le_opNorm [DecidableEq n] (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j| ≤ opNorm A := by
  simpa only [opNorm_def, Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A i j

open scoped Matrix.Norms.Frobenius in
/-- Every entry of a real matrix is bounded in absolute value by its Frobenius norm. -/
theorem abs_apply_le_frobNorm (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j| ≤ frobNorm A := by
  simpa only [frobNorm_def, Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm A i j

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of a finite real matrix is bounded by its Frobenius norm:
`‖A‖₂ ≤ ‖A‖_F`. -/
theorem opNorm_le_frobNorm [DecidableEq n] (A : Matrix m n ℝ) :
    opNorm A ≤ frobNorm A := by
  rw [opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun x ↦ ?_
  have hnonneg : 0 ≤ frobNorm A * ‖x‖ := mul_nonneg (frobNorm_nonneg A) (norm_nonneg x)
  refine (sq_le_sq₀ (norm_nonneg _) hnonneg).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, frobNorm_sq_eq_sum, EuclideanSpace.norm_sq_eq]
  calc
    ∑ i : m, ‖((toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap A) x i‖ ^ 2
      = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    _ ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * (∑ j : n, x j ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, ‖x j‖ ^ 2 := by
        rw [← Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp

open scoped Matrix.Norms.L2Operator in
/-- Left operator-norm / right Frobenius-norm mixed submultiplicativity:
`‖A * B‖_F ≤ ‖A‖₂ ‖B‖_F`. -/
theorem frobNorm_opNorm_mul_le [DecidableEq m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    frobNorm (A * B) ≤ opNorm A * frobNorm B := by
  have hnonneg : 0 ≤ opNorm A * frobNorm B := mul_nonneg (opNorm_nonneg A) (frobNorm_nonneg B)
  refine (sq_le_sq₀ (frobNorm_nonneg _) hnonneg).mp ?_
  rw [frobNorm_sq_eq_sum, mul_pow, frobNorm_sq_eq_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset l)) (t := (Finset.univ : Finset n))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset n))]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let b : EuclideanSpace ℝ m := toLp 2 (fun k : m ↦ B k j)
  have hb : ‖b‖ ^ 2 = ∑ k : m, B k j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [b]
  have hcol : ∑ i : l, (A * B) i j ^ 2 = ‖(EuclideanSpace.equiv l ℝ).symm (A *ᵥ b)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b, Matrix.mul_apply, mulVec, dotProduct]
  have hmv : ‖(EuclideanSpace.equiv l ℝ).symm (A *ᵥ b)‖ ≤ opNorm A * ‖b‖ :=
    A.l2_opNorm_mulVec b
  rw [hcol, ← hb, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hmv 2

/-- Left Frobenius-norm / right operator-norm mixed submultiplicativity:
`‖A * B‖_F ≤ ‖A‖_F ‖B‖₂`. -/
theorem frobNorm_mul_opNorm_le [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    frobNorm (A * B) ≤ frobNorm A * opNorm B := by
  classical
  calc
    frobNorm (A * B) = frobNorm (A * B)ᵀ := (frobNorm_transpose (A * B)).symm
    _ = frobNorm (Bᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
    _ ≤ opNorm Bᵀ * frobNorm Aᵀ := frobNorm_opNorm_mul_le Bᵀ Aᵀ
    _ = frobNorm A * opNorm B := by rw [opNorm_transpose, frobNorm_transpose, mul_comm]

/-! ### Hadamard Product and Entrywise Lipschitz Bounds -/

/-- Hadamard product Frobenius bound under a uniform entrywise bound on the second factor:
if `|B i j| ≤ M` for all `i, j`, then `‖A ⊙ B‖_F ≤ M ‖A‖_F`. -/
theorem frobNorm_hadamard_le_of_abs_le (A B : Matrix m n ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hB : ∀ i j, |B i j| ≤ M) :
    frobNorm (A ⊙ B) ≤ M * frobNorm A := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg hM (frobNorm_nonneg A))).mp ?_
  rw [frobNorm_sq_eq_sum, mul_pow, frobNorm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.hadamard_apply]
  have hBij : B i j ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (B i j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2
  calc
    (A i j * B i j) ^ 2 = B i j ^ 2 * A i j ^ 2 := by ring
    _ ≤ M ^ 2 * A i j ^ 2 := mul_le_mul_of_nonneg_right hBij (sq_nonneg _)

/-- Submultiplicativity of the Frobenius norm under the Hadamard (entrywise) product:
`‖A ⊙ B‖_F ≤ ‖A‖_F ‖B‖_F`. -/
theorem frobNorm_hadamard_le_mul (A B : Matrix m n ℝ) :
    frobNorm (A ⊙ B) ≤ frobNorm A * frobNorm B := by
  rw [mul_comm]
  exact frobNorm_hadamard_le_of_abs_le A B (frobNorm_nonneg B) (abs_apply_le_frobNorm B)

/-- Entrywise application of an `L_σ`-Lipschitz scalar map `σ : ℝ → ℝ` is `L_σ`-Lipschitz in the
Frobenius norm: `‖σ(U) - σ(V)‖_F ≤ L_σ ‖U - V‖_F`. -/
theorem frobNorm_map_sub_map_le {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (U V : Matrix m n ℝ) :
    frobNorm (U.map σ - V.map σ) ≤ L_σ * frobNorm (U - V) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg hL (frobNorm_nonneg _))).mp ?_
  rw [frobNorm_sq_eq_sum, mul_pow, frobNorm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.map_apply]
  have h1 : (σ (U i j) - σ (V i j)) ^ 2 ≤ (L_σ * |U i j - V i j|) ^ 2 := by
    rw [← sq_abs (σ (U i j) - σ (V i j))]
    exact pow_le_pow_left₀ (abs_nonneg _) (hσ (U i j) (V i j)) 2
  exact h1.trans_eq (by rw [mul_pow, sq_abs])

/-- Frobenius norm of a constant matrix whose entries are all equal to `c`. -/
theorem frobNorm_const (c : ℝ) :
    frobNorm (Matrix.of fun (_ : m) (_ : n) ↦ c) =
      |c| * Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by
  rw [frobNorm_eq_sqrt_sum]
  simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card m : ℝ) * ((Fintype.card n : ℝ) * c ^ 2) =
      c ^ 2 * ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by ring
  rw [hcard, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Forward Frobenius-norm growth bound for an entrywise `L_σ`-Lipschitz activation `σ : ℝ → ℝ`:
`‖σ(U)‖_F ≤ L_σ ‖U‖_F + |σ(0)| √(|m| |n|)`. -/
theorem frobNorm_map_le {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (U : Matrix m n ℝ) :
    frobNorm (U.map σ) ≤
      L_σ * frobNorm U + |σ 0| * Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by
  let Z : Matrix m n ℝ := 0
  have hsplit : U.map σ = (U.map σ - Z.map σ) + Z.map σ := by abel
  rw [hsplit]
  refine (frobNorm_add_le _ _).trans ?_
  have h1 : frobNorm (U.map σ - Z.map σ) ≤ L_σ * frobNorm U := by
    simpa [Z] using frobNorm_map_sub_map_le hL hσ U Z
  have h2 : frobNorm (Z.map σ) =
      |σ 0| * Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by
    have hZ : Z.map σ = Matrix.of fun (_ : m) (_ : n) ↦ σ 0 := by ext; rfl
    rw [hZ, frobNorm_const]
  linarith

/-! ### Triple-Product Frobenius Bounds and Smooth-Activation Lipschitz Lemma -/

/-- Mixed operator–Frobenius–operator bound on a triple matrix product:
`‖A * B * C‖_F ≤ a * b * c`. -/
theorem frobNorm_mul3_op_frob_op [DecidableEq l] [DecidableEq n]
    {A : Matrix k l ℝ} {B : Matrix l m ℝ} {C : Matrix m n ℝ} {a b c : ℝ}
    (hA : opNorm A ≤ a) (hB : frobNorm B ≤ b) (hC : opNorm C ≤ c) :
    frobNorm (A * B * C) ≤ a * b * c := by
  have ha : 0 ≤ a := (opNorm_nonneg A).trans hA
  have hb : 0 ≤ b := (frobNorm_nonneg B).trans hB
  exact (frobNorm_mul_opNorm_le (A * B) C).trans
    (mul_le_mul ((frobNorm_opNorm_mul_le A B).trans
      (mul_le_mul hA hB (frobNorm_nonneg B) ha)) hC (opNorm_nonneg C) (mul_nonneg ha hb))

/-- Mixed operator–Frobenius–Frobenius bound on a triple matrix product:
`‖A * B * C‖_F ≤ a * b * c`. -/
theorem frobNorm_mul3_op_frob_frob [DecidableEq l]
    {A : Matrix k l ℝ} {B : Matrix l m ℝ} {C : Matrix m n ℝ} {a b c : ℝ}
    (hA : opNorm A ≤ a) (hB : frobNorm B ≤ b) (hC : frobNorm C ≤ c) :
    frobNorm (A * B * C) ≤ a * b * c := by
  have ha : 0 ≤ a := (opNorm_nonneg A).trans hA
  have hb : 0 ≤ b := (frobNorm_nonneg B).trans hB
  exact (frobNorm_mul_le (A * B) C).trans
    (mul_le_mul ((frobNorm_opNorm_mul_le A B).trans
      (mul_le_mul hA hB (frobNorm_nonneg B) ha)) hC (frobNorm_nonneg C) (mul_nonneg ha hb))

/-- Mixed Frobenius–operator–Frobenius bound on a triple matrix product:
`‖A * B * C‖_F ≤ a * b * c`. -/
theorem frobNorm_mul3_frob_op_frob [DecidableEq m]
    {A : Matrix k l ℝ} {B : Matrix l m ℝ} {C : Matrix m n ℝ} {a b c : ℝ}
    (hA : frobNorm A ≤ a) (hB : opNorm B ≤ b) (hC : frobNorm C ≤ c) :
    frobNorm (A * B * C) ≤ a * b * c := by
  have ha : 0 ≤ a := (frobNorm_nonneg A).trans hA
  have hb : 0 ≤ b := (opNorm_nonneg B).trans hB
  exact (frobNorm_mul_le (A * B) C).trans
    (mul_le_mul ((frobNorm_mul_opNorm_le A B).trans
      (mul_le_mul hA hB (opNorm_nonneg B) ha)) hC (frobNorm_nonneg C) (mul_nonneg ha hb))

/-- A `C¹` scalar function `σ : ℝ → ℝ` whose derivative is uniformly bounded by `B` is globally
`B`-Lipschitz: `|σ x - σ y| ≤ B |x - y|`. -/
theorem abs_sub_le_of_contDiff_one_abs_deriv_le {σ : ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hB : ∀ u : ℝ, |deriv σ u| ≤ B) (x y : ℝ) :
    |σ x - σ y| ≤ B * |x - y| := by
  have hdiff : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  have hB0 : 0 ≤ B := (abs_nonneg (deriv σ 0)).trans (hB 0)
  have hbound : ∀ u ∈ (Set.univ : Set ℝ), ‖deriv σ u‖ ≤ B := fun u _ ↦ by
    simpa only [Real.norm_eq_abs] using hB u
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hdiff u) hbound convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hmv

end MatrixNormAPI

end Papers.arxiv_2605_01136
