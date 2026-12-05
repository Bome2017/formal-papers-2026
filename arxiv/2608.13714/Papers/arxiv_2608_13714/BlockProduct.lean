module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kane, Lucas Onisk, Lothar Reichel,
   Giuseppe Rodriguez, "Approximating matrix functions by block Krylov methods with randomized
   vectors", arXiv:2608.13714, https://arxiv.org/abs/2608.13714. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.NumericalAnalysis.LinearAlgebra.CholeskyQR.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockKrylov

/-!
# Block Products, Scaling Functions, and Initial Block Normalization

This module formalizes Section 2 of Kane–Onisk–Reichel–Rodriguez (`arXiv:2608.13714`),
including the Frobenius inner product and norm, Euclidean column norms, prepending the target
vector `b` to a random block `Ω`, the unified `BlockFramework` abstraction of Table 1
(`prd` and `N`), and the three concrete block methods:
- Classical (`classicalFramework`),
- Global (`globalFramework`),
- Loop-Interchange (`loopInterchangeFramework`).
-/

namespace Papers.arxiv_2608_13714

open Matrix BigOperators

public section

/-! ### Vector, Column, and Frobenius Norms -/

/-- Euclidean 2-norm of a real vector `b : Fin n → ℝ`. -/
noncomputable def vecNorm {n : ℕ} (b : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (b i) ^ 2)

/-- Definitional unfolding of `vecNorm`. -/
theorem vecNorm_def {n : ℕ} (b : Fin n → ℝ) :
    vecNorm b = Real.sqrt (∑ i : Fin n, (b i) ^ 2) := by rfl

/-- `vecNorm b` is nonnegative. -/
@[simp]
theorem vecNorm_nonneg {n : ℕ} (b : Fin n → ℝ) : 0 ≤ vecNorm b :=
  Real.sqrt_nonneg _

/-- Squared Euclidean 2-norm equals the sum of squared entries. -/
theorem vecNorm_sq {n : ℕ} (b : Fin n → ℝ) :
    (vecNorm b) ^ 2 = ∑ i : Fin n, (b i) ^ 2 := by
  rw [vecNorm_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i)

/-- `vecNorm b = 0` if and only if `b = 0`. -/
@[simp]
theorem vecNorm_eq_zero_iff {n : ℕ} {b : Fin n → ℝ} :
    vecNorm b = 0 ↔ b = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin n, (b i) ^ 2 = 0 := by
      rw [← vecNorm_sq, h, sq, mul_zero]
    funext i
    have hi : (b i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (b j)).mp hsq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [vecNorm_def]

/-- `0 < vecNorm b` if and only if `b ≠ 0`. -/
theorem vecNorm_pos_iff {n : ℕ} {b : Fin n → ℝ} :
    0 < vecNorm b ↔ b ≠ 0 := by
  constructor
  · intro h hb; rw [hb, vecNorm_eq_zero_iff.mpr rfl] at h; exact lt_irrefl 0 h
  · intro hb
    exact lt_of_le_of_ne (vecNorm_nonneg b) (Ne.symm (mt vecNorm_eq_zero_iff.mp hb))

/-- `vecNorm b` agrees with the canonical `EuclideanSpace ℝ (Fin n)` norm. -/
theorem vecNorm_eq_euclidean_norm {n : ℕ} (b : Fin n → ℝ) :
    vecNorm b = ‖WithLp.toLp 2 b‖ := by
  rw [vecNorm_def, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean 2-norm of the `k`-th column of a matrix `M : Matrix (Fin n) (Fin ℓ) ℝ`. -/
noncomputable def colNorm {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ) (k : Fin ℓ) : ℝ :=
  vecNorm (M.col k)

/-- Definitional unfolding of `colNorm`. -/
theorem colNorm_def {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ) (k : Fin ℓ) :
    colNorm M k = vecNorm (M.col k) := by rfl

/-- `colNorm M k` is nonnegative. -/
@[simp]
theorem colNorm_nonneg {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ) (k : Fin ℓ) :
    0 ≤ colNorm M k :=
  vecNorm_nonneg _

/-- Squared column norm equals the diagonal entry of `Mᵀ * M`. -/
theorem colNorm_sq {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ) (k : Fin ℓ) :
    (colNorm M k) ^ 2 = (Mᵀ * M) k k := by
  rw [colNorm_def, vecNorm_sq, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.col_apply, sq]

/-- `colNorm M k = 0` if and only if the `k`-th column of `M` is zero. -/
@[simp]
theorem colNorm_eq_zero_iff {n ℓ : ℕ} {M : Matrix (Fin n) (Fin ℓ) ℝ} {k : Fin ℓ} :
    colNorm M k = 0 ↔ M.col k = 0 :=
  vecNorm_eq_zero_iff

/-- Frobenius inner product `⟨M₁, M₂⟩_F = trace(M₁ᵀ M₂)` (Section 2.2). -/
def frobInner {n ℓ : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin ℓ) ℝ) : ℝ :=
  (M₁ᵀ * M₂).trace

/-- Definitional unfolding of `frobInner`. -/
theorem frobInner_def {n ℓ : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin ℓ) ℝ) :
    frobInner M₁ M₂ = (M₁ᵀ * M₂).trace := by rfl

/-- Entrywise sum formula for `frobInner`. -/
theorem frobInner_eq_sum {n ℓ : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin ℓ) ℝ) :
    frobInner M₁ M₂ = ∑ j : Fin ℓ, ∑ i : Fin n, M₁ i j * M₂ i j := by
  simp [frobInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Symmetry of the Frobenius inner product. -/
theorem frobInner_symm {n ℓ : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin ℓ) ℝ) :
    frobInner M₁ M₂ = frobInner M₂ M₁ := by
  simp only [frobInner_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `frobInner M M` is nonnegative. -/
theorem frobInner_self_nonneg {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    0 ≤ frobInner M M := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (M i j)

/-- `frobInner M M = 0` if and only if `M = 0`. -/
@[simp]
theorem frobInner_self_eq_zero_iff {n ℓ : ℕ} {M : Matrix (Fin n) (Fin ℓ) ℝ} :
    frobInner M M = 0 ↔ M = 0 := by
  constructor
  · intro h
    rw [frobInner_eq_sum] at h
    have hj : ∀ j : Fin ℓ, ∑ i : Fin n, M i j * M i j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (M i k)).mp h j (Finset.mem_univ j)
    ext i j
    have hi : M i j * M i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_self_nonneg (M r j)).mp
        (hj j) i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    simp [frobInner_def]

/-- Matrix Frobenius norm `‖M‖_F = √(⟨M, M⟩_F)` (Section 2.2). -/
noncomputable def frobNorm {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ) : ℝ :=
  Real.sqrt (frobInner M M)

/-- Definitional unfolding of `frobNorm`. -/
theorem frobNorm_def {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    frobNorm M = Real.sqrt (frobInner M M) := by rfl

/-- `frobNorm M` is nonnegative. -/
@[simp]
theorem frobNorm_nonneg {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

/-- `‖M‖_F^2 = ⟨M, M⟩_F` (Section 2.2). -/
theorem frobNorm_sq {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    (frobNorm M) ^ 2 = frobInner M M :=
  Real.sq_sqrt (frobInner_self_nonneg M)

/-- `frobNorm M = 0` if and only if `M = 0`. -/
@[simp]
theorem frobNorm_eq_zero_iff {n ℓ : ℕ} {M : Matrix (Fin n) (Fin ℓ) ℝ} :
    frobNorm M = 0 ↔ M = 0 := by
  rw [frobNorm_def, Real.sqrt_eq_zero (frobInner_self_nonneg M), frobInner_self_eq_zero_iff]

/-- `0 < frobNorm M` if and only if `M ≠ 0`. -/
theorem frobNorm_pos_iff {n ℓ : ℕ} {M : Matrix (Fin n) (Fin ℓ) ℝ} :
    0 < frobNorm M ↔ M ≠ 0 := by
  constructor
  · intro h hM; rw [hM, frobNorm_eq_zero_iff.mpr rfl] at h; exact lt_irrefl 0 h
  · intro hM
    exact lt_of_le_of_ne (frobNorm_nonneg M) (Ne.symm (mt frobNorm_eq_zero_iff.mp hM))

/-- Homogeneity of `frobNorm` under scalar multiplication. -/
theorem frobNorm_smul {n ℓ : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    frobNorm (c • M) = |c| * frobNorm M := by
  rw [frobNorm_def, frobNorm_def]
  have h : frobInner (c • M) (c • M) = c ^ 2 * frobInner M M := by
    simp only [frobInner_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, sq, mul_assoc]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

open scoped Matrix.Norms.Frobenius in
/-- `frobNorm M` coincides with Mathlib's `Matrix.Norms.Frobenius` norm. -/
theorem frobNorm_eq_frobenius_norm {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    frobNorm M = ‖M‖ := by
  rw [frobNorm_def, frobInner_eq_sum, Matrix.frobenius_norm_def, Finset.sum_comm, Real.sqrt_eq_rpow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]

/-! ### Prepending `b` to a Random Block -/

/-- Prepend the vector `b ∈ ℝ^n` to a block `Ω ∈ ℝ^{n × r}` to form
`Ω_{r+1} = [b, Ω] ∈ ℝ^{n × (r + 1)}` (Algorithms 1–4). -/
def prependVec {n r : ℕ} (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (b i) (fun k ↦ Ω i k) j

/-- Definitional unfolding of `prependVec`. -/
theorem prependVec_def {n r : ℕ} (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ) :
    prependVec b Ω = Matrix.of fun i j ↦ Fin.cases (b i) (fun k ↦ Ω i k) j := by rfl

/-- Entry `0` of `prependVec b Ω` is `b`. -/
@[simp]
theorem prependVec_apply_zero {n r : ℕ} (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (i : Fin n) : prependVec b Ω i 0 = b i := by rfl

/-- Entry `k.succ` of `prependVec b Ω` is `Ω i k`. -/
@[simp]
theorem prependVec_apply_succ {n r : ℕ} (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (i : Fin n) (k : Fin r) : prependVec b Ω i k.succ = Ω i k := by rfl

/-- The first column of `prependVec b Ω` is `b`. -/
@[simp]
theorem prependVec_col_zero {n r : ℕ} (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ) :
    (prependVec b Ω).col 0 = b := by
  funext i; exact prependVec_apply_zero b Ω i

/-- Column `k.succ` of `prependVec b Ω` is `Ω.col k`. -/
@[simp]
theorem prependVec_col_succ {n r : ℕ} (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (k : Fin r) : (prependVec b Ω).col k.succ = Ω.col k := by
  funext i; exact prependVec_apply_succ b Ω i k

/-- Column norm of column `0` of `prependVec b Ω` is `vecNorm b`. -/
@[simp]
theorem colNorm_prependVec_zero {n r : ℕ} (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ) :
    colNorm (prependVec b Ω) 0 = vecNorm b := by
  rw [colNorm_def, prependVec_col_zero]

/-! ### Unified Block Framework (Section 2.3, Table 1) -/

/-- Unified framework of a block vector product `prd`, a scaling function `scale` (`N` in
Table 1), and the associated coefficient matrix class `isCoeff` closed under transpose and
inversion of units. -/
structure BlockFramework (n ℓ : ℕ) where
  /-- Block vector product `prd(M₁, M₂) ∈ ℝ^{ℓ × ℓ}`. -/
  prd : Matrix (Fin n) (Fin ℓ) ℝ → Matrix (Fin n) (Fin ℓ) ℝ → Matrix (Fin ℓ) (Fin ℓ) ℝ
  /-- Scaling function `N(M) ∈ ℝ^{ℓ × ℓ}`. -/
  scale : Matrix (Fin n) (Fin ℓ) ℝ → Matrix (Fin ℓ) (Fin ℓ) ℝ
  /-- Subclass of `ℓ × ℓ` coefficient matrices produced by `prd` and `scale`. -/
  isCoeff : Matrix (Fin ℓ) (Fin ℓ) ℝ → Prop
  /-- Every block product lies in `isCoeff`. -/
  isCoeff_prd : ∀ M₁ M₂, isCoeff (prd M₁ M₂)
  /-- Every scaling matrix lies in `isCoeff`. -/
  isCoeff_scale : ∀ M, isCoeff (scale M)
  /-- The identity matrix lies in `isCoeff`. -/
  isCoeff_one : isCoeff 1
  /-- The zero matrix lies in `isCoeff`. -/
  isCoeff_zero : isCoeff 0
  /-- `isCoeff` is closed under transpose. -/
  isCoeff_transpose : ∀ {C}, isCoeff C → isCoeff Cᵀ
  /-- `isCoeff` is closed under matrix inverse of units. -/
  isCoeff_inv : ∀ {C}, isCoeff C → IsUnit C → isCoeff C⁻¹
  /-- Right additivity of `prd`. -/
  prd_add_right : ∀ M₁ M₂ M₃, prd M₁ (M₂ + M₃) = prd M₁ M₂ + prd M₁ M₃
  /-- Right negation of `prd`. -/
  prd_neg_right : ∀ M₁ M₂, prd M₁ (-M₂) = -prd M₁ M₂
  /-- Right zero of `prd`. -/
  prd_zero_right : ∀ M₁, prd M₁ 0 = 0
  /-- Right `isCoeff`-linearity of `prd`. -/
  prd_mul_right : ∀ M₁ M₂ {C}, isCoeff C → prd M₁ (M₂ * C) = prd M₁ M₂ * C
  /-- Transpose symmetry `prd(M₁, M₂)ᵀ = prd(M₂, M₁)`. -/
  prd_transpose : ∀ M₁ M₂, (prd M₁ M₂)ᵀ = prd M₂ M₁
  /-- Adjoint property `prd(A M₁, M₂) = prd(M₁, Aᵀ M₂)`. -/
  prd_mul_left_symm : ∀ (A : Matrix (Fin n) (Fin n) ℝ) M₁ M₂,
    prd (A * M₁) M₂ = prd M₁ (Aᵀ * M₂)
  /-- Normalization: `V = M N(M)⁻¹` satisfies `prd(V, V) = I_ℓ` when `N(M)` is invertible. -/
  prd_normalize : ∀ M, IsUnit (scale M) →
    prd (M * (scale M)⁻¹) (M * (scale M)⁻¹) = 1

namespace BlockFramework

variable {n ℓ : ℕ} (F : BlockFramework n ℓ)

/-- A block vector `M` is normalized if `prd(M, M) = I_ℓ` (Section 2.3). -/
def IsNormalized (M : Matrix (Fin n) (Fin ℓ) ℝ) : Prop :=
  F.prd M M = 1

/-- Definitional unfolding of `BlockFramework.IsNormalized`. -/
theorem isNormalized_def (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    F.IsNormalized M ↔ F.prd M M = 1 := by rfl

/-- Normalized block vector `M (N(M))⁻¹` (Algorithm 4). -/
noncomputable def normalize (M : Matrix (Fin n) (Fin ℓ) ℝ) : Matrix (Fin n) (Fin ℓ) ℝ :=
  M * (F.scale M)⁻¹

/-- Definitional unfolding of `BlockFramework.normalize`. -/
theorem normalize_def (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    F.normalize M = M * (F.scale M)⁻¹ := by rfl

/-- Right subtraction for `prd`. -/
theorem prd_sub_right (M₁ M₂ M₃ : Matrix (Fin n) (Fin ℓ) ℝ) :
    F.prd M₁ (M₂ - M₃) = F.prd M₁ M₂ - F.prd M₁ M₃ := by
  rw [sub_eq_add_neg, F.prd_add_right, F.prd_neg_right, ← sub_eq_add_neg]

/-- Right finite sum for `prd`. -/
theorem prd_sum_right {ι : Type*} (s : Finset ι) (M₁ : Matrix (Fin n) (Fin ℓ) ℝ)
    (f : ι → Matrix (Fin n) (Fin ℓ) ℝ) :
    F.prd M₁ (∑ i ∈ s, f i) = ∑ i ∈ s, F.prd M₁ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F.prd_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, F.prd_add_right, ih, Finset.sum_insert ha]

/-- Left additivity of `prd`. -/
theorem prd_add_left (M₁ M₂ M₃ : Matrix (Fin n) (Fin ℓ) ℝ) :
    F.prd (M₁ + M₂) M₃ = F.prd M₁ M₃ + F.prd M₂ M₃ := by
  have h := congrArg Matrix.transpose (F.prd_add_right M₃ M₁ M₂)
  simpa only [F.prd_transpose, Matrix.transpose_add] using h

/-- Left zero of `prd`. -/
theorem prd_zero_left (M₂ : Matrix (Fin n) (Fin ℓ) ℝ) :
    F.prd 0 M₂ = 0 := by
  have h := congrArg Matrix.transpose (F.prd_zero_right M₂)
  simpa only [F.prd_transpose, Matrix.transpose_zero] using h

/-- Left subtraction of `prd`. -/
theorem prd_sub_left (M₁ M₂ M₃ : Matrix (Fin n) (Fin ℓ) ℝ) :
    F.prd (M₁ - M₂) M₃ = F.prd M₁ M₃ - F.prd M₂ M₃ := by
  have h := congrArg Matrix.transpose (F.prd_sub_right M₃ M₁ M₂)
  simpa only [F.prd_transpose, Matrix.transpose_sub] using h

/-- Left `isCoeff`-linearity of `prd`: `prd(M₁ C, M₂) = Cᵀ prd(M₁, M₂)`. -/
theorem prd_mul_left (M₁ M₂ : Matrix (Fin n) (Fin ℓ) ℝ) {C : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hC : F.isCoeff C) : F.prd (M₁ * C) M₂ = Cᵀ * F.prd M₁ M₂ := by
  have h := congrArg Matrix.transpose (F.prd_mul_right M₂ M₁ hC)
  simpa only [F.prd_transpose, Matrix.transpose_mul] using h

/-- For symmetric `A`, `prd(M₁, A M₂) = (prd(M₂, A M₁))ᵀ`. -/
theorem prd_mul_right_symm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (M₁ M₂ : Matrix (Fin n) (Fin ℓ) ℝ) :
    F.prd M₁ (A * M₂) = (F.prd M₂ (A * M₁))ᵀ := by
  rw [F.prd_transpose, F.prd_mul_left_symm, hA.eq]

/-- Normalization produces a normalized block vector when `N(M)` is invertible. -/
theorem isNormalized_normalize {M : Matrix (Fin n) (Fin ℓ) ℝ} (h : IsUnit (F.scale M)) :
    F.IsNormalized (F.normalize M) :=
  F.prd_normalize M h

/-- Reconstruction `normalize M * scale M = M` whenever `scale M` is invertible. -/
theorem normalize_mul_scale {M : Matrix (Fin n) (Fin ℓ) ℝ} (h : IsUnit (F.scale M)) :
    F.normalize M * F.scale M = M := by
  have hdet : IsUnit (F.scale M).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [normalize_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- `prd` vanishes after normalization if it vanished before normalization. -/
theorem prd_normalize_eq_zero {V W : Matrix (Fin n) (Fin ℓ) ℝ}
    (hVW : F.prd V W = 0) (hW : IsUnit (F.scale W)) :
    F.prd V (F.normalize W) = 0 := by
  rw [normalize_def, F.prd_mul_right V W (F.isCoeff_inv (F.isCoeff_scale W) hW), hVW,
    Matrix.zero_mul]

end BlockFramework

/-! ### Table 1 Concrete Methods: Classical, Global, and Loop-Interchange -/

/-- Classical block framework (`prd(M₁, M₂) = M₁ᵀ M₂`, `N(M) = R` from skinny QR; Table 1). -/
noncomputable def classicalFramework {n ℓ : ℕ} (hℓn : ℓ ≤ n) : BlockFramework n ℓ where
  prd M₁ M₂ := M₁ᵀ * M₂
  scale M := (PaperLib.Matrix.thinQR hℓn M).2
  isCoeff _ := True
  isCoeff_prd _ _ := trivial
  isCoeff_scale _ := trivial
  isCoeff_one := trivial
  isCoeff_zero := trivial
  isCoeff_transpose _ := trivial
  isCoeff_inv _ _ := trivial
  prd_add_right _ _ _ := Matrix.mul_add _ _ _
  prd_neg_right _ _ := Matrix.mul_neg _ _
  prd_zero_right _ := Matrix.mul_zero _
  prd_mul_right _ _ := fun _ ↦ (Matrix.mul_assoc _ _ _).symm
  prd_transpose M₁ M₂ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  prd_mul_left_symm A M₁ M₂ := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
  prd_normalize M hR := by
    have hdet : IsUnit (PaperLib.Matrix.thinQR hℓn M).2.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hR
    have hQ : M * (PaperLib.Matrix.thinQR hℓn M).2⁻¹ =
        (PaperLib.Matrix.thinQR hℓn M).1 := by
      calc M * (PaperLib.Matrix.thinQR hℓn M).2⁻¹
          = (PaperLib.Matrix.thinQR hℓn M).1 * (PaperLib.Matrix.thinQR hℓn M).2 *
              (PaperLib.Matrix.thinQR hℓn M).2⁻¹ := by
              rw [PaperLib.Matrix.thinQR_mul hℓn M]
        _ = (PaperLib.Matrix.thinQR hℓn M).1 *
              ((PaperLib.Matrix.thinQR hℓn M).2 * (PaperLib.Matrix.thinQR hℓn M).2⁻¹) := by
              rw [Matrix.mul_assoc]
        _ = (PaperLib.Matrix.thinQR hℓn M).1 := by
              rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [hQ]
    have hU := Matrix.isUnitaryCols_iff.mp (PaperLib.Matrix.thinQR_Q_isUnitaryCols hℓn M)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU

/-- Definitional formula for `classicalFramework.prd`. -/
@[simp]
theorem classicalFramework_prd {n ℓ : ℕ} (hℓn : ℓ ≤ n) (M₁ M₂ : Matrix (Fin n) (Fin ℓ) ℝ) :
    (classicalFramework hℓn).prd M₁ M₂ = M₁ᵀ * M₂ := by rfl

/-- Definitional formula for `classicalFramework.scale`. -/
@[simp]
theorem classicalFramework_scale {n ℓ : ℕ} (hℓn : ℓ ≤ n) (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    (classicalFramework hℓn).scale M = (PaperLib.Matrix.thinQR hℓn M).2 := by rfl

/-- The classical scaling factor `R = N(M)` is upper triangular. -/
theorem classicalFramework_scale_isUpperTriangular {n ℓ : ℕ} (hℓn : ℓ ≤ n)
    (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    ((classicalFramework hℓn).scale M).IsUpperTriangular := by
  rw [classicalFramework_scale]
  exact PaperLib.Matrix.thinQR_R_isUpperTriangular hℓn M

/-- Full column rank implies the classical scaling factor `N(M)` is invertible. -/
theorem classicalFramework_scale_isUnit_of_rank {n ℓ : ℕ} (hℓn : ℓ ≤ n)
    {M : Matrix (Fin n) (Fin ℓ) ℝ} (hrank : M.rank = ℓ) :
    IsUnit ((classicalFramework hℓn).scale M) := by
  rw [classicalFramework_scale]
  exact PaperLib.Matrix.thinQR_R_isUnit hℓn M hrank

/-- When `R = N(M)` is invertible, classical normalization returns the skinny-QR factor `Q`. -/
theorem classicalFramework_normalize_eq_thinQR_Q {n ℓ : ℕ} (hℓn : ℓ ≤ n)
    {M : Matrix (Fin n) (Fin ℓ) ℝ} (hR : IsUnit ((classicalFramework hℓn).scale M)) :
    (classicalFramework hℓn).normalize M = (PaperLib.Matrix.thinQR hℓn M).1 := by
  rw [classicalFramework_scale] at hR
  have hdet : IsUnit (PaperLib.Matrix.thinQR hℓn M).2.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hR
  rw [BlockFramework.normalize_def, classicalFramework_scale]
  calc M * (PaperLib.Matrix.thinQR hℓn M).2⁻¹
      = (PaperLib.Matrix.thinQR hℓn M).1 * (PaperLib.Matrix.thinQR hℓn M).2 *
          (PaperLib.Matrix.thinQR hℓn M).2⁻¹ := by
          rw [PaperLib.Matrix.thinQR_mul hℓn M]
    _ = (PaperLib.Matrix.thinQR hℓn M).1 *
          ((PaperLib.Matrix.thinQR hℓn M).2 * (PaperLib.Matrix.thinQR hℓn M).2⁻¹) := by
          rw [Matrix.mul_assoc]
    _ = (PaperLib.Matrix.thinQR hℓn M).1 := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- For the classical method with `Ω_{r+1} = [b, Ω]`, the first column of `V₁ = normalize Ω_{r+1}`
satisfies `‖b‖₂ • V₁(:, 0) = b`, justifying `ξ = ‖b‖₂` (Section 3). -/
theorem classicalFramework_prependVec_first_col {n r : ℕ} (h : r + 1 ≤ n)
    (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hR : IsUnit ((classicalFramework h).scale (prependVec b Ω))) :
    vecNorm b • ((classicalFramework h).normalize (prependVec b Ω)).col 0 = b := by
  rw [classicalFramework_normalize_eq_thinQR_Q h hR]
  set Q := (PaperLib.Matrix.thinQR h (prependVec b Ω)).1
  set R := (PaperLib.Matrix.thinQR h (prependVec b Ω)).2
  have hQR : Q * R = prependVec b Ω := PaperLib.Matrix.thinQR_mul h (prependVec b Ω)
  have hU : R.IsUpperTriangular := PaperLib.Matrix.thinQR_R_isUpperTriangular h (prependVec b Ω)
  have hR00_nn : 0 ≤ R 0 0 := PaperLib.Matrix.thinQR_R_diag_nonneg h (prependVec b Ω) 0
  have hcol0 : b = R 0 0 • Q.col 0 := by
    funext i
    have hmul : (Q * R) i 0 = b i := by
      simpa using congrFun (congrFun hQR i) 0
    rw [← hmul, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp [Matrix.col_apply, mul_comm]
    · intro k _ hk
      have hk0 : (0 : Fin (r + 1)) < k := Fin.pos_of_ne_zero hk
      rw [hU hk0, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hQ0 : ∑ i : Fin n, (Q i 0) ^ 2 = 1 := by
    have hQunit : Qᵀ * Q = 1 := by
      have hU' := Matrix.isUnitaryCols_iff.mp
        (PaperLib.Matrix.thinQR_Q_isUnitaryCols h (prependVec b Ω))
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU'
    have h00 := congrFun (congrFun hQunit 0) 0
    simpa [Matrix.mul_apply, sq] using h00
  have hR00_eq : R 0 0 = vecNorm b := by
    rw [vecNorm_def]
    have hsum : ∑ i : Fin n, (b i) ^ 2 = (R 0 0) ^ 2 := by
      calc ∑ i : Fin n, (b i) ^ 2
          = ∑ i : Fin n, (R 0 0 * Q i 0) ^ 2 := by
              apply Finset.sum_congr rfl; intro i _
              simp [congrFun hcol0 i, Matrix.col_apply]
        _ = (R 0 0) ^ 2 * ∑ i : Fin n, (Q i 0) ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ = (R 0 0) ^ 2 := by rw [hQ0, mul_one]
    rw [hsum, Real.sqrt_sq hR00_nn]
  rw [← hR00_eq, hcol0]

/-- Global block framework (`prd(M₁, M₂) = trace(M₁ᵀ M₂) I_ℓ`, `N(M) = ‖M‖_F I_ℓ`; Table 1). -/
noncomputable def globalFramework (n ℓ : ℕ) : BlockFramework n ℓ where
  prd M₁ M₂ := frobInner M₁ M₂ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)
  scale M := frobNorm M • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)
  isCoeff C := ∃ c : ℝ, C = c • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)
  isCoeff_prd M₁ M₂ := ⟨frobInner M₁ M₂, rfl⟩
  isCoeff_scale M := ⟨frobNorm M, rfl⟩
  isCoeff_one := ⟨1, (one_smul ℝ _).symm⟩
  isCoeff_zero := ⟨0, (zero_smul ℝ _).symm⟩
  isCoeff_transpose := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c, by simp [Matrix.transpose_smul]⟩
  isCoeff_inv := by
    rintro _ ⟨c, rfl⟩ _
    by_cases hc : c = 0
    · subst hc
      refine ⟨0, ?_⟩
      simp [Matrix.inv_zero]
    · refine ⟨c⁻¹, ?_⟩
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc,
        one_smul]
  prd_add_right M₁ M₂ M₃ := by
    simp only [frobInner_def, Matrix.mul_add, Matrix.trace_add, add_smul]
  prd_neg_right M₁ M₂ := by
    simp only [frobInner_def, Matrix.mul_neg, Matrix.trace_neg, neg_smul]
  prd_zero_right M₁ := by
    simp [frobInner_def]
  prd_mul_right M₁ M₂ := by
    rintro _ ⟨c, rfl⟩
    simp only [frobInner_def, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      smul_smul]
  prd_transpose M₁ M₂ := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, frobInner_symm]
  prd_mul_left_symm A M₁ M₂ := by
    simp only [frobInner_def, Matrix.transpose_mul, Matrix.mul_assoc]
  prd_normalize M hN := by
    by_cases hM : M = 0
    · subst hM
      by_cases hℓ : ℓ = 0
      · subst hℓ; exact Subsingleton.elim _ _
      · exfalso
        have : Nonempty (Fin ℓ) := ⟨⟨0, Nat.pos_of_ne_zero hℓ⟩⟩
        have hdet : IsUnit (0 : Matrix (Fin ℓ) (Fin ℓ) ℝ).det := by
          have h0 : frobNorm (0 : Matrix (Fin n) (Fin ℓ) ℝ) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) = 0 :=
            by simp
          rw [h0] at hN
          exact (Matrix.isUnit_iff_isUnit_det _).mp hN
        rw [Matrix.det_zero] at hdet
        exact not_isUnit_zero hdet
    · have hnorm : frobNorm M ≠ 0 := mt frobNorm_eq_zero_iff.mp hM
      have hinv : (frobNorm M • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ))⁻¹ =
          (frobNorm M)⁻¹ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hnorm,
          one_smul]
      rw [hinv, Matrix.mul_smul, Matrix.mul_one]
      have htr : frobInner ((frobNorm M)⁻¹ • M) ((frobNorm M)⁻¹ • M) = 1 := by
        simp only [frobInner_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul]
        rw [← frobInner_def, ← frobNorm_sq]
        field_simp [hnorm]
      rw [htr, one_smul]

/-- Definitional formula for `globalFramework.prd`. -/
@[simp]
theorem globalFramework_prd (n ℓ : ℕ) (M₁ M₂ : Matrix (Fin n) (Fin ℓ) ℝ) :
    (globalFramework n ℓ).prd M₁ M₂ = frobInner M₁ M₂ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) := by rfl

/-- Definitional formula for `globalFramework.scale`. -/
@[simp]
theorem globalFramework_scale (n ℓ : ℕ) (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    (globalFramework n ℓ).scale M = frobNorm M • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) := by rfl

/-- For positive block size `0 < ℓ`, the global scaling matrix `‖M‖_F I_ℓ` is invertible
if and only if `M ≠ 0`. -/
theorem globalFramework_scale_isUnit_iff {n ℓ : ℕ} (hℓ : 0 < ℓ)
    {M : Matrix (Fin n) (Fin ℓ) ℝ} :
    IsUnit ((globalFramework n ℓ).scale M) ↔ M ≠ 0 := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  rw [globalFramework_scale, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one,
    mul_one, Fintype.card_fin, isUnit_iff_ne_zero, pow_ne_zero_iff (Nat.ne_of_gt hℓ),
    ne_eq, frobNorm_eq_zero_iff]

/-- Explicit formula for global normalization: `V = ‖M‖_F⁻¹ • M` whenever `M ≠ 0`. -/
theorem globalFramework_normalize_eq {n ℓ : ℕ} {M : Matrix (Fin n) (Fin ℓ) ℝ} (hM : M ≠ 0) :
    (globalFramework n ℓ).normalize M = (frobNorm M)⁻¹ • M := by
  have hnorm : frobNorm M ≠ 0 := mt frobNorm_eq_zero_iff.mp hM
  rw [BlockFramework.normalize_def, globalFramework_scale]
  have hinv : (frobNorm M • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ))⁻¹ =
      (frobNorm M)⁻¹ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hnorm,
      one_smul]
  rw [hinv, Matrix.mul_smul, Matrix.mul_one]

/-- The normalized initial block `V₁` in the global method always has Frobenius norm `1`
whenever `M ≠ 0`. -/
theorem frobNorm_globalFramework_normalize {n ℓ : ℕ} {M : Matrix (Fin n) (Fin ℓ) ℝ}
    (hM : M ≠ 0) : frobNorm ((globalFramework n ℓ).normalize M) = 1 := by
  have hpos : 0 < frobNorm M := frobNorm_pos_iff.mpr hM
  rw [globalFramework_normalize_eq hM, frobNorm_smul, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Sharp repair for Section 3 (line 648): for the global method with `Ω_{r+1} = [b, Ω]`,
scaling the first column of `V₁ = normalize Ω_{r+1}` by `ξ = ‖Ω_{r+1}‖_F` (not `‖V₁‖_F = 1`)
recovers `b`. -/
theorem globalFramework_prependVec_first_col {n r : ℕ}
    (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ) (hΩ : prependVec b Ω ≠ 0) :
    frobNorm (prependVec b Ω) •
      ((globalFramework n (r + 1)).normalize (prependVec b Ω)).col 0 = b := by
  have hnorm : frobNorm (prependVec b Ω) ≠ 0 := mt frobNorm_eq_zero_iff.mp hΩ
  rw [globalFramework_normalize_eq hΩ]
  funext i
  simp [mul_inv_cancel_left₀ hnorm]

/-- Loop-interchange block framework (`prd(M₁, M₂) = diag(M₁ᵀ M₂)`,
`N(M) = diag(‖m₁‖₂, …, ‖m_ℓ‖₂)`; Table 1). -/
noncomputable def loopInterchangeFramework (n ℓ : ℕ) : BlockFramework n ℓ where
  prd M₁ M₂ := Matrix.diagonal (Matrix.diag (M₁ᵀ * M₂))
  scale M := Matrix.diagonal (colNorm M)
  isCoeff C := ∃ d : Fin ℓ → ℝ, C = Matrix.diagonal d
  isCoeff_prd M₁ M₂ := ⟨Matrix.diag (M₁ᵀ * M₂), rfl⟩
  isCoeff_scale M := ⟨colNorm M, rfl⟩
  isCoeff_one := ⟨fun _ ↦ 1, Matrix.diagonal_one.symm⟩
  isCoeff_zero := ⟨0, Matrix.diagonal_zero.symm⟩
  isCoeff_transpose := by
    rintro _ ⟨d, rfl⟩
    exact ⟨d, Matrix.diagonal_transpose d⟩
  isCoeff_inv := by
    rintro _ ⟨d, rfl⟩ hD
    have hd : ∀ k, d k ≠ 0 := by
      have hdet : IsUnit (Matrix.diagonal d).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero] at hdet
      exact fun k ↦ Finset.prod_ne_zero_iff.mp hdet k (Finset.mem_univ k)
    refine ⟨fun k ↦ (d k)⁻¹, ?_⟩
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [hij]
  prd_add_right M₁ M₂ M₃ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.mul_add]
    · simp [hij]
  prd_neg_right M₁ M₂ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.mul_neg]
    · simp [hij]
  prd_zero_right M₁ := by
    ext i j; simp
  prd_mul_right M₁ M₂ := by
    rintro _ ⟨d, rfl⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.mul_diagonal]
      rw [← Matrix.mul_assoc, Matrix.mul_diagonal]
    · simp [hij]
  prd_transpose M₁ M₂ := by
    rw [Matrix.diagonal_transpose]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · simp [hij]
  prd_mul_left_symm A M₁ M₂ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  prd_normalize M hN := by
    have hd : ∀ k, colNorm M k ≠ 0 := by
      have hdet : IsUnit (Matrix.diagonal (colNorm M)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hN
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero] at hdet
      exact fun k ↦ Finset.prod_ne_zero_iff.mp hdet k (Finset.mem_univ k)
    have hinv : (Matrix.diagonal (colNorm M))⁻¹ = Matrix.diagonal (fun k ↦ (colNorm M k)⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd i)]
      · simp [hij]
    rw [hinv]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.one_apply_eq]
      have hmul : ((M * Matrix.diagonal fun k ↦ (colNorm M k)⁻¹)ᵀ *
          (M * Matrix.diagonal fun k ↦ (colNorm M k)⁻¹)) i i =
          (colNorm M i)⁻¹ * (Mᵀ * M) i i * (colNorm M i)⁻¹ := by
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
          ← Matrix.mul_assoc Mᵀ, Matrix.diagonal_mul, Matrix.mul_diagonal]
        ring
      rw [hmul, ← colNorm_sq]
      field_simp [hd i]
    · simp [hij]

/-- Definitional formula for `loopInterchangeFramework.prd`. -/
@[simp]
theorem loopInterchangeFramework_prd (n ℓ : ℕ) (M₁ M₂ : Matrix (Fin n) (Fin ℓ) ℝ) :
    (loopInterchangeFramework n ℓ).prd M₁ M₂ = Matrix.diagonal (Matrix.diag (M₁ᵀ * M₂)) := by rfl

/-- Definitional formula for `loopInterchangeFramework.scale`. -/
@[simp]
theorem loopInterchangeFramework_scale (n ℓ : ℕ) (M : Matrix (Fin n) (Fin ℓ) ℝ) :
    (loopInterchangeFramework n ℓ).scale M = Matrix.diagonal (colNorm M) := by rfl

/-- The loop-interchange scaling matrix is invertible iff every column of `M` is nonzero. -/
theorem loopInterchangeFramework_scale_isUnit_iff {n ℓ : ℕ} {M : Matrix (Fin n) (Fin ℓ) ℝ} :
    IsUnit ((loopInterchangeFramework n ℓ).scale M) ↔ ∀ k : Fin ℓ, M.col k ≠ 0 := by
  rw [loopInterchangeFramework_scale, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, ne_eq, colNorm_eq_zero_iff]

/-- Explicit column formula for loop-interchange normalization. -/
theorem loopInterchangeFramework_normalize_col {n ℓ : ℕ} {M : Matrix (Fin n) (Fin ℓ) ℝ}
    (hM : ∀ k : Fin ℓ, M.col k ≠ 0) (k : Fin ℓ) :
    ((loopInterchangeFramework n ℓ).normalize M).col k = (colNorm M k)⁻¹ • M.col k := by
  have hd : ∀ j, colNorm M j ≠ 0 := fun j ↦ mt colNorm_eq_zero_iff.mp (hM j)
  have hinv : (Matrix.diagonal (colNorm M))⁻¹ = Matrix.diagonal (fun j ↦ (colNorm M j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [hij]
  rw [BlockFramework.normalize_def, loopInterchangeFramework_scale, hinv]
  funext i
  simp [Matrix.col_apply, Matrix.mul_diagonal, mul_comm]

/-- For the loop-interchange method with `Ω_{r+1} = [b, Ω]`, scaling the first column of
`V₁ = normalize Ω_{r+1}` by `ξ = ‖b‖₂` recovers `b` (Section 3). -/
theorem loopInterchangeFramework_prependVec_first_col {n r : ℕ}
    (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hΩ : ∀ k : Fin (r + 1), (prependVec b Ω).col k ≠ 0) :
    vecNorm b • ((loopInterchangeFramework n (r + 1)).normalize (prependVec b Ω)).col 0 = b := by
  rw [loopInterchangeFramework_normalize_col hΩ 0, colNorm_prependVec_zero, prependVec_col_zero]
  have hb : vecNorm b ≠ 0 := by
    have h0 := hΩ 0
    rw [prependVec_col_zero] at h0
    exact mt vecNorm_eq_zero_iff.mp h0
  rw [smul_smul, mul_inv_cancel₀ hb, one_smul]

end

end Papers.arxiv_2608_13714
