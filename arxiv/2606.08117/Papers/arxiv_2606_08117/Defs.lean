module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Berthier, Gabriel Niebel, Edoardo
   Provenzi, "Markovian dynamics of single-rebit open quantum systems with applications to
   colour perception", arXiv:2606.08117 (v1), https://arxiv.org/abs/2606.08117v1, DOI:
   https://doi.org/10.1007/s10773-026-06379-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Normed

/-!
# Rebit Bloch Disk, Pauli Basis, Channel Constraints, and Markovian Rebit Channels

This module formalizes the Section 1 state-space contrasts and Section 2.1–2.2 definitions and
complete-positivity constraints of Berthier, Niebel, and Provenzi (`arXiv:2606.08117v1`) for
single-rebit open quantum systems:

* **Real vs. complex state-space contrasts (Section 1)**: `real_symm_dim_gt_qubit_pow`,
  `real_symm_dim_two_rebit`, `complex_hermitian_dim_eq_pow`, `complex_hermitian_dim_two_rebit`,
  `twoRebitWernerLikeState`, `isDensityMatrix_twoRebitWernerLikeState`,
  `twoRebitWernerLikeState_complex_separable`, and `not_real_separable_twoRebitWernerLikeState`.
* **Bloch vectors and Bloch disk**: `blochVec`, `blochDisk`, and `toEuclideanLin_mul` in
  `EuclideanSpace ℝ (Fin 2)`, with coordinate (`norm_sq_eq_coords`, `norm_eq_sqrt_coords`,
  `inner_eq_coords`), convexity, and compactness APIs.
* **Real Pauli basis**: `sigma0`, `sigma1`, `sigma2`, and `sigma3` in `Matrix (Fin 2) (Fin 2) ℝ`,
  together with their multiplication table, traces, transposes, and basis expansion.
* **Rebit density matrices**: `rebitDensity` and inverse `blochVecOf`, establishing the exact
  characterization `(rebitDensity v).IsDensityMatrix ↔ v ∈ blochDisk` on the canonical
  `Matrix.IsDensityMatrix` predicate.
* **Rotations, scaling, and complete-positivity constraints**: `rotMat`, `scaleMat`,
  `affineAction`, `rebitChannelAction`, `PreservesBlochDisk`, `admissibilityRegion`,
  `convex_admissibilityRegion`, `vertices_mem_admissibilityRegion`, `symmChoiMatrix`,
  `SatisfiesChannelConstraints`, `satisfiesChannelConstraints_iff_div`,
  `exists_literal_channelConstraints_not_abs_le_one`, and
  `exists_satisfiesChannelConstraints_not_preservesBlochDisk`.
* **Homogeneous affine matrices and Markovian rebit channels**: `homogAffineMat`,
  `MarkovianRebitChannel` (Definition 1), and its core projection API (`action`, `linMat`,
  `shiftVec`, `homogMat`, and `action_eq_linMat_add_shiftVec`).

## Main declarations

* `Papers.arxiv_2606_08117.real_symm_dim_gt_qubit_pow`,
  `Papers.arxiv_2606_08117.real_symm_dim_two_rebit`,
  `Papers.arxiv_2606_08117.complex_hermitian_dim_eq_pow`,
  `Papers.arxiv_2606_08117.complex_hermitian_dim_two_rebit`,
  `Papers.arxiv_2606_08117.twoRebitWernerLikeState`,
  `Papers.arxiv_2606_08117.twoRebitWernerLikeState_complex_separable`,
  `Papers.arxiv_2606_08117.not_real_separable_twoRebitWernerLikeState`
* `Papers.arxiv_2606_08117.blochVec`, `Papers.arxiv_2606_08117.blochDisk`
* `Papers.arxiv_2606_08117.sigma0`, `Papers.arxiv_2606_08117.sigma1`,
  `Papers.arxiv_2606_08117.sigma2`, `Papers.arxiv_2606_08117.sigma3`
* `Papers.arxiv_2606_08117.rebitDensity`, `Papers.arxiv_2606_08117.blochVecOf`,
  `Papers.arxiv_2606_08117.isDensityMatrix_rebitDensity_iff`
* `Papers.arxiv_2606_08117.rotMat`, `Papers.arxiv_2606_08117.scaleMat`,
  `Papers.arxiv_2606_08117.affineAction`, `Papers.arxiv_2606_08117.rebitChannelAction`
* `Papers.arxiv_2606_08117.PreservesBlochDisk`, `Papers.arxiv_2606_08117.admissibilityRegion`,
  `Papers.arxiv_2606_08117.convex_admissibilityRegion`,
  `Papers.arxiv_2606_08117.vertices_mem_admissibilityRegion`,
  `Papers.arxiv_2606_08117.symmChoiMatrix`,
  `Papers.arxiv_2606_08117.SatisfiesChannelConstraints`,
  `Papers.arxiv_2606_08117.exists_satisfiesChannelConstraints_not_preservesBlochDisk`
* `Papers.arxiv_2606_08117.homogAffineMat`, `Papers.arxiv_2606_08117.MarkovianRebitChannel`

## Source correspondence

* `arXiv:2606.08117v1`, Section 1 (`sec1`, real vs. complex symmetric/Hermitian matrix dimension and
  two-rebit Werner-like state separability contrast) and Section 2.1
  (`subsec:generalclassification`, equations `eq:densmatrebit`, `eq:Paulireal`, `eq:affineaction`,
  `eq:channelconstraints`, Figure 1 `fig:adm_region`, `eq:l-notations`, and Definition 1).

## Formalization notes

* In Section 2.1, equation `eq:channelconstraints` states three linear inequalities
  `1 + λ₁ + λ₂ ≥ 0`, `1 + λ₁ - λ₂ ≥ 0`, `1 - λ₁ + λ₂ ≥ 0` and remarks that they confine
  `(λ₁, λ₂)` to `|λᵢ| ≤ 1`; the upper bounds `λ₁ ≤ 1` and `λ₂ ≤ 1` (needed for
  `PreservesBlochDisk`) are bundled explicitly in `SatisfiesChannelConstraints` alongside
  `w ∈ blochDisk` and `max λ₁ λ₂ = 1 → w = 0`. Even with these bounds,
  `SatisfiesChannelConstraints` does not imply `PreservesBlochDisk`
  (`exists_satisfiesChannelConstraints_not_preservesBlochDisk`).
-/

public section
noncomputable section
namespace Papers.arxiv_2606_08117

open Matrix
open scoped InnerProductSpace

/-! ### Part 1: Bloch vectors and the Bloch disk -/

/-- Two-component Bloch vector `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def blochVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]
/-- Definitional unfolding of `blochVec`. -/
theorem blochVec_def (x y : ℝ) : blochVec x y = !₂[x, y] := by rfl
@[simp] theorem blochVec_zero (x y : ℝ) : blochVec x y 0 = x := by rfl
@[simp] theorem blochVec_one (x y : ℝ) : blochVec x y 1 = y := by rfl

/-- Coordinatewise extensionality on `EuclideanSpace ℝ (Fin 2)`. -/
theorem ext_blochVec {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i <;> assumption

@[simp] theorem blochVec_zero_zero : blochVec 0 0 = 0 := by apply ext_blochVec <;> simp
theorem blochVec_add (x₁ y₁ x₂ y₂ : ℝ) :
    blochVec (x₁ + x₂) (y₁ + y₂) = blochVec x₁ y₁ + blochVec x₂ y₂ := by
  apply ext_blochVec <;> simp
theorem blochVec_sub (x₁ y₁ x₂ y₂ : ℝ) :
    blochVec (x₁ - x₂) (y₁ - y₂) = blochVec x₁ y₁ - blochVec x₂ y₂ := by
  apply ext_blochVec <;> simp
theorem blochVec_smul (c x y : ℝ) : blochVec (c * x) (c * y) = c • blochVec x y := by
  apply ext_blochVec <;> simp
theorem blochVec_neg (x y : ℝ) : blochVec (-x) (-y) = -blochVec x y := by
  apply ext_blochVec <;> simp
@[simp] theorem blochVec_eta (v : EuclideanSpace ℝ (Fin 2)) : blochVec (v 0) (v 1) = v := by
  apply ext_blochVec <;> simp

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
theorem norm_sq_eq_coords (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean norm on `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
theorem norm_eq_sqrt_coords (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ = √(v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean inner product on `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
theorem inner_eq_coords (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp]
theorem toEuclideanLin_apply_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    M.toEuclideanLin v 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem toEuclideanLin_apply_one (M : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    M.toEuclideanLin v 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem toEuclideanLin_blochVec (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    M.toEuclideanLin (blochVec x y) =
      blochVec (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) := by
  apply ext_blochVec <;> simp

theorem toEuclideanLin_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply ext_blochVec <;> · simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- The rebit Bloch disk `𝒟 = {v ∈ ℝ² : ‖v‖ ≤ 1}`. -/
def blochDisk : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1

/-- Definitional unfolding of `blochDisk`. -/
theorem blochDisk_def : blochDisk = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

@[simp] theorem mem_blochDisk_iff {v : EuclideanSpace ℝ (Fin 2)} : v ∈ blochDisk ↔ ‖v‖ ≤ 1 := by
  simp [blochDisk]

/-- Coordinate characterization of membership in the Bloch disk `blochDisk`. -/
theorem mem_blochDisk_iff_coords {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ blochDisk ↔ v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
  rw [mem_blochDisk_iff, ← norm_sq_eq_coords]
  exact ⟨fun hv ↦ by nlinarith [norm_nonneg v], fun hv ↦ by nlinarith [norm_nonneg v]⟩

theorem blochVec_mem_blochDisk_iff {x y : ℝ} :
    blochVec x y ∈ blochDisk ↔ x ^ 2 + y ^ 2 ≤ 1 := by
  rw [mem_blochDisk_iff_coords, blochVec_zero, blochVec_one]

theorem zero_mem_blochDisk : (0 : EuclideanSpace ℝ (Fin 2)) ∈ blochDisk := by simp
theorem neg_mem_blochDisk {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ blochDisk) :
    -v ∈ blochDisk := by simpa using hv
theorem neg_mem_blochDisk_iff {v : EuclideanSpace ℝ (Fin 2)} :
    -v ∈ blochDisk ↔ v ∈ blochDisk := by simp

/-- Each coordinate of a vector in `blochDisk` has absolute value at most `1`. -/
theorem abs_coords_le_one_of_mem_blochDisk {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ blochDisk) :
    |v 0| ≤ 1 ∧ |v 1| ≤ 1 := by
  rw [mem_blochDisk_iff_coords] at hv
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- The Bloch disk is convex. -/
theorem convex_blochDisk : Convex ℝ blochDisk := by
  rw [blochDisk_def]; exact convex_closedBall 0 1
/-- The Bloch disk is compact. -/
theorem isCompact_blochDisk : IsCompact blochDisk := by
  rw [blochDisk_def]; exact isCompact_closedBall 0 1
/-- The Bloch disk is nonempty. -/
theorem blochDisk_nonempty : blochDisk.Nonempty := by exact ⟨0, zero_mem_blochDisk⟩

/-! ### Part 2: Real Pauli matrices -/

/-- The `2 × 2` identity matrix `σ₀ = I₂`. -/
def sigma0 : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- The real Pauli matrix `σ₁ = diag(1, -1)`. -/
def sigma1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
/-- The real Pauli matrix `σ₂ = ((0, 1), (1, 0))`. -/
def sigma2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
/-- The skew-symmetric matrix `σ₃ = σ₂ σ₁ = ((0, -1), (1, 0))`. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]

theorem sigma0_def : sigma0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
theorem sigma1_def : sigma1 = Matrix.of ![![1, 0], ![0, -1]] := by rfl
theorem sigma2_def : sigma2 = Matrix.of ![![0, 1], ![1, 0]] := by rfl
theorem sigma3_def : sigma3 = Matrix.of ![![0, -1], ![1, 0]] := by rfl
theorem sigma0_apply (i j : Fin 2) : sigma0 i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem sigma0_zero_zero : sigma0 0 0 = 1 := by rfl
@[simp] theorem sigma0_zero_one : sigma0 0 1 = 0 := by rfl
@[simp] theorem sigma0_one_zero : sigma0 1 0 = 0 := by rfl
@[simp] theorem sigma0_one_one : sigma0 1 1 = 1 := by rfl
@[simp] theorem sigma1_zero_zero : sigma1 0 0 = 1 := by rfl
@[simp] theorem sigma1_zero_one : sigma1 0 1 = 0 := by rfl
@[simp] theorem sigma1_one_zero : sigma1 1 0 = 0 := by rfl
@[simp] theorem sigma1_one_one : sigma1 1 1 = -1 := by rfl
@[simp] theorem sigma2_zero_zero : sigma2 0 0 = 0 := by rfl
@[simp] theorem sigma2_zero_one : sigma2 0 1 = 1 := by rfl
@[simp] theorem sigma2_one_zero : sigma2 1 0 = 1 := by rfl
@[simp] theorem sigma2_one_one : sigma2 1 1 = 0 := by rfl
@[simp] theorem sigma3_zero_zero : sigma3 0 0 = 0 := by rfl
@[simp] theorem sigma3_zero_one : sigma3 0 1 = -1 := by rfl
@[simp] theorem sigma3_one_zero : sigma3 1 0 = 1 := by rfl
@[simp] theorem sigma3_one_one : sigma3 1 1 = 0 := by rfl

@[simp] theorem trace_sigma0 : sigma0.trace = 2 := by
  simp [Matrix.trace, Fin.sum_univ_two]; norm_num
@[simp] theorem trace_sigma1 : sigma1.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]
@[simp] theorem trace_sigma2 : sigma2.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]
@[simp] theorem trace_sigma3 : sigma3.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]

@[simp] theorem sigma0_transpose : sigma0ᵀ = sigma0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem sigma1_transpose : sigma1ᵀ = sigma1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem sigma2_transpose : sigma2ᵀ = sigma2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem sigma3_transpose : sigma3ᵀ = -sigma3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem isSymm_sigma0 : sigma0.IsSymm := sigma0_transpose
theorem isSymm_sigma1 : sigma1.IsSymm := sigma1_transpose
theorem isSymm_sigma2 : sigma2.IsSymm := sigma2_transpose
theorem isHermitian_sigma0 : sigma0.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, sigma0_transpose]
theorem isHermitian_sigma1 : sigma1.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, sigma1_transpose]
theorem isHermitian_sigma2 : sigma2.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, sigma2_transpose]

@[simp] theorem sigma0_mul (M : Matrix (Fin 2) (Fin 2) ℝ) : sigma0 * M = M := by
  rw [sigma0_def, one_mul]
@[simp] theorem mul_sigma0 (M : Matrix (Fin 2) (Fin 2) ℝ) : M * sigma0 = M := by
  rw [sigma0_def, mul_one]
@[simp] theorem sigma1_mul_self : sigma1 * sigma1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma2_mul_self : sigma2 * sigma2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma3_mul_self : sigma3 * sigma3 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma2_mul_sigma1 : sigma2 * sigma1 = sigma3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma1_mul_sigma2 : sigma1 * sigma2 = -sigma3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma1_mul_sigma3 : sigma1 * sigma3 = -sigma2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma3_mul_sigma1 : sigma3 * sigma1 = sigma2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma2_mul_sigma3 : sigma2 * sigma3 = sigma1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma3_mul_sigma2 : sigma3 * sigma2 = -sigma1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Linear independence of `(sigma0, sigma1, sigma2, sigma3)` over `ℝ`. -/
@[simp]
theorem pauli_eq_zero_iff {c₀ c₁ c₂ c₃ : ℝ} :
    c₀ • sigma0 + c₁ • sigma1 + c₂ • sigma2 + c₃ • sigma3 = 0 ↔
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  constructor
  · intro h
    have h00 := congr_fun₂ h 0 0; have h01 := congr_fun₂ h 0 1
    have h10 := congr_fun₂ h 1 0; have h11 := congr_fun₂ h 1 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, sigma0_zero_zero,
      sigma1_zero_zero, sigma2_zero_zero, sigma3_zero_zero, sigma0_zero_one, sigma1_zero_one,
      sigma2_zero_one, sigma3_zero_one, sigma0_one_zero, sigma1_one_zero, sigma2_one_zero,
      sigma3_one_zero, sigma0_one_one, sigma1_one_one, sigma2_one_one, sigma3_one_one,
      smul_eq_mul, mul_one, mul_zero, mul_neg] at h00 h01 h10 h11
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp

/-- Coefficient uniqueness in the real Pauli basis `(sigma0, sigma1, sigma2, sigma3)`. -/
theorem pauli_eq_iff {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ} :
    a₀ • sigma0 + a₁ • sigma1 + a₂ • sigma2 + a₃ • sigma3 =
      b₀ • sigma0 + b₁ • sigma1 + b₂ • sigma2 + b₃ • sigma3 ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  rw [← sub_eq_zero]
  have hsub : (a₀ • sigma0 + a₁ • sigma1 + a₂ • sigma2 + a₃ • sigma3) -
      (b₀ • sigma0 + b₁ • sigma1 + b₂ • sigma2 + b₃ • sigma3) =
      (a₀ - b₀) • sigma0 + (a₁ - b₁) • sigma1 + (a₂ - b₂) • sigma2 + (a₃ - b₃) • sigma3 := by
    ext i j; simp [sub_mul, add_sub_add_comm]
  rw [hsub, pauli_eq_zero_iff]; simp [sub_eq_zero]

/-- Decomposition of any `2 × 2` real matrix in the basis `(sigma0, sigma1, sigma2, sigma3)`. -/
theorem matrix_eq_pauli_sum (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M = (M.trace / 2) • sigma0 + ((M * sigma1).trace / 2) • sigma1 +
      ((M * sigma2).trace / 2) • sigma2 + ((M * sigma3ᵀ).trace / 2) • sigma3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Decomposition of any symmetric `2 × 2` real matrix in `(sigma0, sigma1, sigma2)`. -/
theorem isSymm_eq_pauli_sum {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    M = (M.trace / 2) • sigma0 + ((M * sigma1).trace / 2) • sigma1 +
      ((M * sigma2).trace / 2) • sigma2 := by
  have h01 : M 1 0 = M 0 1 := congr_fun₂ hM 0 1
  have htr3 : (M * sigma3ᵀ).trace = 0 := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h01]
  have h := matrix_eq_pauli_sum M
  rw [htr3, zero_div, zero_smul, add_zero] at h
  exact h

/-! ### Part 3: Rebit density matrices and the Bloch disk correspondence -/

/-- The `2 × 2` real symmetric matrix `ρ_v = (1/2)(σ₀ + v₀ σ₁ + v₁ σ₂)` associated to `v`. -/
def rebitDensity (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (sigma0 + v 0 • sigma1 + v 1 • sigma2)

/-- Definitional unfolding of `rebitDensity`. -/
theorem rebitDensity_def (v : EuclideanSpace ℝ (Fin 2)) :
    rebitDensity v = (1 / 2 : ℝ) • (sigma0 + v 0 • sigma1 + v 1 • sigma2) := by rfl

@[simp] theorem rebitDensity_zero_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rebitDensity v 0 0 = (1 + v 0) / 2 := by simp [rebitDensity]; ring
@[simp] theorem rebitDensity_zero_one (v : EuclideanSpace ℝ (Fin 2)) :
    rebitDensity v 0 1 = v 1 / 2 := by simp [rebitDensity]; ring
@[simp] theorem rebitDensity_one_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rebitDensity v 1 0 = v 1 / 2 := by simp [rebitDensity]; ring
@[simp] theorem rebitDensity_one_one (v : EuclideanSpace ℝ (Fin 2)) :
    rebitDensity v 1 1 = (1 - v 0) / 2 := by simp [rebitDensity]; ring
@[simp] theorem rebitDensity_zero_vec : rebitDensity 0 = (1 / 2 : ℝ) • sigma0 := by
  simp [rebitDensity]

theorem isSymm_rebitDensity (v : EuclideanSpace ℝ (Fin 2)) : (rebitDensity v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem isHermitian_rebitDensity (v : EuclideanSpace ℝ (Fin 2)) :
    (rebitDensity v).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact isSymm_rebitDensity v

@[simp] theorem trace_rebitDensity (v : EuclideanSpace ℝ (Fin 2)) :
    (rebitDensity v).trace = 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]; ring

/-- Determinant of `rebitDensity v` in terms of `‖v‖`. -/
theorem det_rebitDensity (v : EuclideanSpace ℝ (Fin 2)) :
    (rebitDensity v).det = (1 - ‖v‖ ^ 2) / 4 := by
  rw [Matrix.det_fin_two, norm_sq_eq_coords]; simp; ring

/-- Injectivity of `rebitDensity`. -/
theorem rebitDensity_injective : Function.Injective rebitDensity := by
  intro u v h
  have h00 := congr_fun₂ h 0 0; have h01 := congr_fun₂ h 0 1
  simp only [rebitDensity_zero_zero, rebitDensity_zero_one] at h00 h01
  exact ext_blochVec (by linarith) (by linarith)

@[simp] theorem rebitDensity_eq_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    rebitDensity u = rebitDensity v ↔ u = v := by exact rebitDensity_injective.eq_iff

/-- `rebitDensity v` is positive semidefinite if and only if `v ∈ blochDisk`. -/
theorem posSemidef_rebitDensity_iff (v : EuclideanSpace ℝ (Fin 2)) :
    (rebitDensity v).PosSemidef ↔ v ∈ blochDisk := by
  rw [mem_blochDisk_iff_coords]
  constructor
  · intro h
    have hd : 0 ≤ (rebitDensity v).det := h.det_nonneg
    rw [det_rebitDensity, norm_sq_eq_coords] at hd; linarith
  · intro hv
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_rebitDensity v, fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ (rebitDensity v) *ᵥ x =
        ((x 0 ^ 2 + x 1 ^ 2) + v 0 * (x 0 ^ 2 - x 1 ^ 2) + 2 * v 1 * x 0 * x 1) / 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hq]
    set P := (x 0 ^ 2 + x 1 ^ 2) + v 0 * (x 0 ^ 2 - x 1 ^ 2) + 2 * v 1 * x 0 * x 1
    set Q := (x 0 ^ 2 + x 1 ^ 2) - v 0 * (x 0 ^ 2 - x 1 ^ 2) - 2 * v 1 * x 0 * x 1
    have hsum : 0 ≤ P + Q := by
      have : P + Q = 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      rw [this]; positivity
    have hprod : 0 ≤ P * Q := by
      have hid : P * Q = (1 - v 0 ^ 2 - v 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) ^ 2 +
          (v 1 * (x 0 ^ 2 - x 1 ^ 2) - 2 * v 0 * x 0 * x 1) ^ 2 := by ring
      rw [hid]
      have h1 : 0 ≤ 1 - v 0 ^ 2 - v 1 ^ 2 := by linarith
      positivity
    have hP : 0 ≤ P := by
      by_contra hlt; push Not at hlt
      have hQ : 0 < Q := by linarith
      have : P * Q < 0 := mul_neg_of_neg_of_pos hlt hQ; linarith
    linarith

/-- `rebitDensity v` is a density matrix (`Matrix.IsDensityMatrix`) iff `v ∈ blochDisk`. -/
@[simp] theorem isDensityMatrix_rebitDensity_iff (v : EuclideanSpace ℝ (Fin 2)) :
    (rebitDensity v).IsDensityMatrix ↔ v ∈ blochDisk := by
  rw [Matrix.isDensityMatrix_iff, posSemidef_rebitDensity_iff, trace_rebitDensity]; simp

/-- Inverse Bloch-vector extraction `ρ ↦ (Tr(ρ σ₁), Tr(ρ σ₂))` for `2 × 2` real matrices. -/
def blochVecOf (ρ : Matrix (Fin 2) (Fin 2) ℝ) : EuclideanSpace ℝ (Fin 2) :=
  blochVec (ρ * sigma1).trace (ρ * sigma2).trace

/-- Definitional unfolding of `blochVecOf`. -/
theorem blochVecOf_def (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
    blochVecOf ρ = blochVec (ρ * sigma1).trace (ρ * sigma2).trace := by rfl

@[simp] theorem blochVecOf_apply_zero (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
    blochVecOf ρ 0 = (ρ * sigma1).trace := by rfl
@[simp] theorem blochVecOf_apply_one (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
    blochVecOf ρ 1 = (ρ * sigma2).trace := by rfl

@[simp] theorem blochVecOf_rebitDensity (v : EuclideanSpace ℝ (Fin 2)) :
    blochVecOf (rebitDensity v) = v := by
  apply ext_blochVec
  · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every unit-trace symmetric `2 × 2` real matrix equals `rebitDensity (blochVecOf ρ)`. -/
theorem rebitDensity_blochVecOf_of_isSymm_trace_one {ρ : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : ρ.IsSymm) (hTr : ρ.trace = 1) :
    rebitDensity (blochVecOf ρ) = ρ := by
  conv_rhs => rw [isSymm_eq_pauli_sum hSymm]
  rw [hTr, rebitDensity_def]; ext i j; simp; ring

/-- A `2 × 2` real matrix is a density matrix iff it is `rebitDensity v` for some `v ∈ blochDisk`.
-/
theorem isDensityMatrix_iff_exists_blochDisk (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
    ρ.IsDensityMatrix ↔ ∃ v ∈ blochDisk, ρ = rebitDensity v := by
  constructor
  · intro hρ
    have hSymm : ρ.IsSymm := by
      have hH := hρ.isHermitian
      rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hH
    have heq := (rebitDensity_blochVecOf_of_isSymm_trace_one hSymm hρ.trace).symm
    refine ⟨blochVecOf ρ, ?_, heq⟩
    rwa [← isDensityMatrix_rebitDensity_iff, ← heq]
  · rintro ⟨v, hv, rfl⟩; rwa [isDensityMatrix_rebitDensity_iff]

/-! ### Part 4: Rotations, scaling, affine/channel actions, and CP constraints -/

/-- Planar rotation matrix `R(θ) = cos θ σ₀ + sin θ σ₃ = ((cos θ, -sin θ), (sin θ, cos θ))`. -/
def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos θ • sigma0 + Real.sin θ • sigma3

/-- Definitional unfolding of `rotMat`. -/
theorem rotMat_def (θ : ℝ) : rotMat θ = Real.cos θ • sigma0 + Real.sin θ • sigma3 := by rfl

@[simp] theorem rotMat_zero_zero (θ : ℝ) : rotMat θ 0 0 = Real.cos θ := by simp [rotMat]
@[simp] theorem rotMat_zero_one (θ : ℝ) : rotMat θ 0 1 = -Real.sin θ := by simp [rotMat]
@[simp] theorem rotMat_one_zero (θ : ℝ) : rotMat θ 1 0 = Real.sin θ := by simp [rotMat]
@[simp] theorem rotMat_one_one (θ : ℝ) : rotMat θ 1 1 = Real.cos θ := by simp [rotMat]
@[simp] theorem rotMat_zero : rotMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem rotMat_add (θ₁ θ₂ : ℝ) : rotMat (θ₁ + θ₂) = rotMat θ₁ * rotMat θ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem rotMat_neg (θ : ℝ) : rotMat (-θ) = (rotMat θ)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem rotMat_transpose (θ : ℝ) : (rotMat θ)ᵀ = rotMat (-θ) := by
  exact (rotMat_neg θ).symm

theorem rotMat_sub (θ₁ θ₂ : ℝ) : rotMat (θ₁ - θ₂) = rotMat θ₁ * rotMat (-θ₂) := by
  rw [sub_eq_add_neg, rotMat_add]

@[simp] theorem rotMat_mul_neg (θ : ℝ) : rotMat θ * rotMat (-θ) = 1 := by
  rw [← rotMat_add, add_neg_cancel, rotMat_zero]

@[simp] theorem rotMat_neg_mul (θ : ℝ) : rotMat (-θ) * rotMat θ = 1 := by
  rw [← rotMat_add, neg_add_cancel, rotMat_zero]

theorem rotMat_mul_transpose (θ : ℝ) : rotMat θ * (rotMat θ)ᵀ = 1 := by
  rw [rotMat_transpose, rotMat_mul_neg]

theorem transpose_mul_rotMat (θ : ℝ) : (rotMat θ)ᵀ * rotMat θ = 1 := by
  rw [rotMat_transpose, rotMat_neg_mul]

@[simp] theorem det_rotMat (θ : ℝ) : (rotMat θ).det = 1 := by
  rw [Matrix.det_fin_two]; simp; linarith [Real.sin_sq_add_cos_sq θ]

theorem rotMat_inv (θ : ℝ) : (rotMat θ)⁻¹ = rotMat (-θ) := by
  apply Matrix.inv_eq_left_inv; rw [← rotMat_transpose, transpose_mul_rotMat]

@[simp]
theorem rotMat_neg_toEuclideanLin (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (rotMat (-α)).toEuclideanLin ((rotMat α).toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul, ← rotMat_add, neg_add_cancel, rotMat_zero]
  apply ext_blochVec <;> simp

@[simp]
theorem toEuclideanLin_rotMat_neg (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (rotMat α).toEuclideanLin ((rotMat (-α)).toEuclideanLin v) = v := by
  simpa using rotMat_neg_toEuclideanLin (-α) v

/-- `rotMat θ` acts isometrically on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem norm_rotMat_toEuclideanLin (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(rotMat θ).toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖(rotMat θ).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_coords, norm_sq_eq_coords]
    simp only [toEuclideanLin_apply_zero, toEuclideanLin_apply_one, rotMat_zero_zero,
      rotMat_zero_one, rotMat_one_zero, rotMat_one_one]
    calc
      (Real.cos θ * v 0 + -Real.sin θ * v 1) ^ 2 + (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 =
        (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
  nlinarith [norm_nonneg ((rotMat θ).toEuclideanLin v), norm_nonneg v]

section MatrixExp

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Matrix exponential identity `exp(θ σ₃) = R(θ)`. -/
theorem exp_smul_sigma3 (θ : ℝ) : NormedSpace.exp (θ • sigma3) = rotMat θ := by
  have hrot_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ rotMat (-s)) (-sigma3 * rotMat (-t)) t := by
    intro t
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
    have hsin : HasDerivAt (fun s : ℝ ↦ -Real.sin s) (-Real.cos t) t :=
      (Real.hasDerivAt_sin t).neg
    have hsum : HasDerivAt (fun s : ℝ ↦ Real.cos s • sigma0 + (-Real.sin s) • sigma3)
        ((-Real.sin t) • sigma0 + (-Real.cos t) • sigma3) t :=
      (hcos.smul_const sigma0).add (hsin.smul_const sigma3)
    have hfun : (fun s : ℝ ↦ rotMat (-s)) =
        fun s : ℝ ↦ Real.cos s • sigma0 + (-Real.sin s) • sigma3 := by
      funext s; simp [rotMat, neg_smul]
    have hval : (-Real.sin t) • sigma0 + (-Real.cos t) • sigma3 = -sigma3 * rotMat (-t) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hfun, ← hval]
    exact hsum
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ NormedSpace.exp (t • sigma3) * rotMat (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hexp : HasDerivAt (fun s ↦ NormedSpace.exp (s • sigma3))
        (NormedSpace.exp (t • sigma3) * sigma3) t := by
      simpa [mul_comm] using hasDerivAt_exp_smul_const sigma3 t
    have hmul := hexp.mul (hrot_deriv t)
    convert hmul using 1
    simp [mul_assoc]
  have hf_const : f θ = f 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hf_deriv t).differentiableAt)
      (fun t ↦ (hf_deriv t).deriv) θ 0
  have hf0 : f 0 = 1 := by simp [f]
  have hmul_eq : NormedSpace.exp (θ • sigma3) * rotMat (-θ) = 1 := hf_const.trans hf0
  calc
    NormedSpace.exp (θ • sigma3) = NormedSpace.exp (θ • sigma3) * (rotMat (-θ) * rotMat θ) := by
      rw [← rotMat_add, neg_add_cancel, rotMat_zero, mul_one]
    _ = (NormedSpace.exp (θ • sigma3) * rotMat (-θ)) * rotMat θ := (mul_assoc _ _ _).symm
    _ = rotMat θ := by rw [hmul_eq, one_mul]

end MatrixExp

/-- Orthogonal conjugation of `rebitDensity v` by `rotMat θ` rotates the Bloch vector by `2θ`. -/
theorem rotMat_conj_rebitDensity (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotMat θ * rebitDensity v * (rotMat θ)ᵀ =
      rebitDensity ((rotMat (2 * θ)).toEuclideanLin v) := by
  have hc2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hs1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      rotMat_transpose, rotMat_zero_zero, rotMat_zero_one, rotMat_one_zero, rotMat_one_one,
      Real.cos_neg, Real.sin_neg, neg_neg, rebitDensity_zero_zero, rebitDensity_zero_one,
      rebitDensity_one_zero, rebitDensity_one_one, toEuclideanLin_apply_zero,
      toEuclideanLin_apply_one, hc2, hs2]
  · linear_combination (norm := ring) (1 / 2 : ℝ) * hs1
  · ring
  · ring
  · linear_combination (norm := ring) (1 / 2 : ℝ) * hs1

/-- Diagonal scaling matrix `D(λ₁, λ₂) = diag(λ₁, λ₂)`. -/
def scaleMat (lam₁ lam₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![lam₁, lam₂]

/-- Definitional unfolding of `scaleMat`. -/
theorem scaleMat_def (lam₁ lam₂ : ℝ) :
    scaleMat lam₁ lam₂ = Matrix.diagonal ![lam₁, lam₂] := by rfl

@[simp] theorem scaleMat_apply_zero_zero (lam₁ lam₂ : ℝ) : scaleMat lam₁ lam₂ 0 0 = lam₁ := by rfl
@[simp] theorem scaleMat_apply_zero_one (lam₁ lam₂ : ℝ) : scaleMat lam₁ lam₂ 0 1 = 0 := by rfl
@[simp] theorem scaleMat_apply_one_zero (lam₁ lam₂ : ℝ) : scaleMat lam₁ lam₂ 1 0 = 0 := by rfl
@[simp] theorem scaleMat_apply_one_one (lam₁ lam₂ : ℝ) : scaleMat lam₁ lam₂ 1 1 = lam₂ := by rfl

/-- Decomposition of `scaleMat lam₁ lam₂` in `(sigma0, sigma1)`. -/
theorem scaleMat_eq_pauli (lam₁ lam₂ : ℝ) :
    scaleMat lam₁ lam₂ = ((lam₁ + lam₂) / 2) • sigma0 + ((lam₁ - lam₂) / 2) • sigma1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp] theorem scaleMat_one_one : scaleMat 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem scaleMat_zero_zero : scaleMat 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem scaleMat_mul (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    scaleMat lam₁ lam₂ * scaleMat μ₁ μ₂ = scaleMat (lam₁ * μ₁) (lam₂ * μ₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem scaleMat_transpose (lam₁ lam₂ : ℝ) :
    (scaleMat lam₁ lam₂)ᵀ = scaleMat lam₁ lam₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem det_scaleMat (lam₁ lam₂ : ℝ) : (scaleMat lam₁ lam₂).det = lam₁ * lam₂ := by
  rw [Matrix.det_fin_two]; simp

/-- Affine Bloch-vector map `𝒞_𝔸(v) = D(λ₁, λ₂) v + w`. -/
def affineAction (lam₁ lam₂ : ℝ) (w v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (scaleMat lam₁ lam₂).toEuclideanLin v + w

/-- Definitional unfolding of `affineAction`. -/
theorem affineAction_def (lam₁ lam₂ : ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    affineAction lam₁ lam₂ w v = (scaleMat lam₁ lam₂).toEuclideanLin v + w := by rfl

@[simp] theorem affineAction_zero (lam₁ lam₂ : ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    affineAction lam₁ lam₂ w v 0 = lam₁ * v 0 + w 0 := by simp [affineAction]
@[simp] theorem affineAction_one (lam₁ lam₂ : ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    affineAction lam₁ lam₂ w v 1 = lam₂ * v 1 + w 1 := by simp [affineAction]
@[simp] theorem affineAction_apply_zero (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    affineAction lam₁ lam₂ w 0 = w := by simp [affineAction]

/-- General rebit channel action `𝒞(v) = R(θ₁)(D(λ₁, λ₂) R(θ₂) v + w)` on Bloch vectors. -/
def rebitChannelAction (θ₁ lam₁ lam₂ θ₂ : ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (rotMat θ₁).toEuclideanLin (affineAction lam₁ lam₂ w ((rotMat θ₂).toEuclideanLin v))

/-- Definitional unfolding of `rebitChannelAction`. -/
theorem rebitChannelAction_def (θ₁ lam₁ lam₂ θ₂ : ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    rebitChannelAction θ₁ lam₁ lam₂ θ₂ w v =
      (rotMat θ₁).toEuclideanLin (affineAction lam₁ lam₂ w ((rotMat θ₂).toEuclideanLin v)) := by
  rfl

/-- Decomposition `𝒞(v) = (R(θ₁) D(λ₁, λ₂) R(θ₂)) v + R(θ₁) w`. -/
theorem rebitChannelAction_eq_linear_add_shift (θ₁ lam₁ lam₂ θ₂ : ℝ)
    (w v : EuclideanSpace ℝ (Fin 2)) :
    rebitChannelAction θ₁ lam₁ lam₂ θ₂ w v =
      (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂).toEuclideanLin v +
        (rotMat θ₁).toEuclideanLin w := by
  apply ext_blochVec <;> · simp [rebitChannelAction]; ring

/-- Predicate that a map `f : ℝ² → ℝ²` maps the Bloch disk `blochDisk` into itself. -/
def PreservesBlochDisk (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ v ∈ blochDisk, f v ∈ blochDisk

theorem preservesBlochDisk_def (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    PreservesBlochDisk f = ∀ v ∈ blochDisk, f v ∈ blochDisk := by rfl
@[simp] theorem preservesBlochDisk_iff
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    PreservesBlochDisk f ↔ ∀ v ∈ blochDisk, f v ∈ blochDisk := by rfl
theorem PreservesBlochDisk.comp {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : PreservesBlochDisk f) (hg : PreservesBlochDisk g) :
    PreservesBlochDisk (f ∘ g) := by exact fun v hv ↦ hf (g v) (hg v hv)
theorem preservesBlochDisk_id : PreservesBlochDisk id := by exact fun _ hv ↦ hv
theorem preservesBlochDisk_rotMat (θ : ℝ) : PreservesBlochDisk (rotMat θ).toEuclideanLin := by
  intro v hv; simpa using hv

theorem preservesBlochDisk_rebitChannelAction_iff (θ₁ lam₁ lam₂ θ₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    PreservesBlochDisk (rebitChannelAction θ₁ lam₁ lam₂ θ₂ w) ↔
      PreservesBlochDisk (affineAction lam₁ lam₂ w) := by
  constructor
  · intro h v hv
    have hv' : (rotMat (-θ₂)).toEuclideanLin v ∈ blochDisk := preservesBlochDisk_rotMat (-θ₂) v hv
    have himg := h _ hv'
    have hrot := preservesBlochDisk_rotMat (-θ₁) _ himg
    rwa [rebitChannelAction_def, rotMat_neg_toEuclideanLin, toEuclideanLin_rotMat_neg] at hrot
  · intro h v hv; exact preservesBlochDisk_rotMat θ₁ _ (h _ (preservesBlochDisk_rotMat θ₂ v hv))

/-- Quadratic scaling-and-shift bounds implied by `PreservesBlochDisk (affineAction lam₁ lam₂ w)`.
-/
theorem sq_add_norm_sq_le_one_of_preservesBlochDisk_affineAction {lam₁ lam₂ : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (h : PreservesBlochDisk (affineAction lam₁ lam₂ w)) :
    lam₁ ^ 2 + w 0 ^ 2 + w 1 ^ 2 ≤ 1 ∧ lam₂ ^ 2 + w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by
  have he1p : blochVec 1 0 ∈ blochDisk := by rw [blochVec_mem_blochDisk_iff]; norm_num
  have he1m : blochVec (-1) 0 ∈ blochDisk := by rw [blochVec_mem_blochDisk_iff]; norm_num
  have he2p : blochVec 0 1 ∈ blochDisk := by rw [blochVec_mem_blochDisk_iff]; norm_num
  have he2m : blochVec 0 (-1) ∈ blochDisk := by rw [blochVec_mem_blochDisk_iff]; norm_num
  have h1p := (mem_blochDisk_iff_coords.mp (h _ he1p))
  have h1m := (mem_blochDisk_iff_coords.mp (h _ he1m))
  have h2p := (mem_blochDisk_iff_coords.mp (h _ he2p))
  have h2m := (mem_blochDisk_iff_coords.mp (h _ he2m))
  simp only [affineAction_zero, affineAction_one, blochVec_zero, blochVec_one, mul_one,
    mul_zero, mul_neg, zero_add] at h1p h1m h2p h2m
  exact ⟨by nlinarith, by nlinarith⟩

/-- Necessary parameter bounds from Bloch-disk preservation of `affineAction lam₁ lam₂ w`,
including the boundary condition `max lam₁ lam₂ = 1 → w = 0`. -/
theorem bounds_of_preservesBlochDisk_affineAction {lam₁ lam₂ : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (h : PreservesBlochDisk (affineAction lam₁ lam₂ w)) :
    |lam₁| ≤ 1 ∧ |lam₂| ≤ 1 ∧ w ∈ blochDisk ∧ (max lam₁ lam₂ = 1 → w = 0) := by
  obtain ⟨h1, h2⟩ := sq_add_norm_sq_le_one_of_preservesBlochDisk_affineAction h
  refine ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    mem_blochDisk_iff_coords.mpr (by nlinarith), fun hmax ↦ ?_⟩
  rcases max_choice lam₁ lam₂ with hm | hm <;> rw [hm] at hmax
  · apply ext_blochVec <;> · simp only [PiLp.zero_apply]; nlinarith
  · apply ext_blochVec <;> · simp only [PiLp.zero_apply]; nlinarith

/-- The admissibility region `𝒜 ⊆ [-1, 1]²` for scaling parameters `(λ₁, λ₂)`. -/
def admissibilityRegion : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ 0 ≤ 1 + p.1 + p.2 ∧ 0 ≤ 1 + p.1 - p.2 ∧ 0 ≤ 1 - p.1 + p.2}

theorem admissibilityRegion_def :
    admissibilityRegion = {p : ℝ × ℝ |
      |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ 0 ≤ 1 + p.1 + p.2 ∧ 0 ≤ 1 + p.1 - p.2 ∧ 0 ≤ 1 - p.1 + p.2} := by rfl
@[simp] theorem mem_admissibilityRegion_iff {p : ℝ × ℝ} :
    p ∈ admissibilityRegion ↔
      |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ 0 ≤ 1 + p.1 + p.2 ∧ 0 ≤ 1 + p.1 - p.2 ∧ 0 ≤ 1 - p.1 + p.2 := by rfl

/-- The admissibility region `𝒜 ⊆ [-1, 1]²` is convex (Figure 1, `fig:adm_region`,
`MarkovRebit.tex:248-254`). -/
theorem convex_admissibilityRegion : Convex ℝ admissibilityRegion := by
  rw [convex_iff_forall_pos]
  rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy a b ha hb hab
  simp only [mem_admissibilityRegion_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul, abs_le] at hx hy ⊢
  obtain ⟨⟨hx1l, hx1r⟩, ⟨hx2l, hx2r⟩, hxpp, hxpm, hxmp⟩ := hx
  obtain ⟨⟨hy1l, hy1r⟩, ⟨hy2l, hy2r⟩, hypp, hypm, hymp⟩ := hy
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> nlinarith

/-- The five polygon vertices `(1, 1)`, `(1, 0)`, `(0, -1)`, `(-1, 0)`, and `(0, 1)` belong to
`admissibilityRegion` (Figure 1, `fig:adm_region`, `MarkovRebit.tex:248-254`). -/
theorem vertices_mem_admissibilityRegion :
    ((1 : ℝ), (1 : ℝ)) ∈ admissibilityRegion ∧ ((1 : ℝ), (0 : ℝ)) ∈ admissibilityRegion ∧
      ((0 : ℝ), (-1 : ℝ)) ∈ admissibilityRegion ∧ ((-1 : ℝ), (0 : ℝ)) ∈ admissibilityRegion ∧
      ((0 : ℝ), (1 : ℝ)) ∈ admissibilityRegion := by
  simp only [mem_admissibilityRegion_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Symmetric `3 × 3` Choi block governing the rebit CP inequality. -/
def symmChoiMatrix (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 + lam₁ + lam₂, w 0, w 1], ![w 0, 1 + lam₁ - lam₂, 0],
    ![w 1, 0, 1 - lam₁ + lam₂]]

theorem symmChoiMatrix_def (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmChoiMatrix lam₁ lam₂ w =
      Matrix.of ![![1 + lam₁ + lam₂, w 0, w 1], ![w 0, 1 + lam₁ - lam₂, 0],
        ![w 1, 0, 1 - lam₁ + lam₂]] := by rfl

@[simp] theorem symmChoiMatrix_zero_zero (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmChoiMatrix lam₁ lam₂ w 0 0 = 1 + lam₁ + lam₂ := by rfl
@[simp] theorem symmChoiMatrix_zero_one (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmChoiMatrix lam₁ lam₂ w 0 1 = w 0 := by rfl
@[simp] theorem symmChoiMatrix_zero_two (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmChoiMatrix lam₁ lam₂ w 0 2 = w 1 := by rfl
@[simp] theorem symmChoiMatrix_one_zero (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmChoiMatrix lam₁ lam₂ w 1 0 = w 0 := by rfl
@[simp] theorem symmChoiMatrix_one_one (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmChoiMatrix lam₁ lam₂ w 1 1 = 1 + lam₁ - lam₂ := by rfl
@[simp] theorem symmChoiMatrix_one_two (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmChoiMatrix lam₁ lam₂ w 1 2 = 0 := by rfl
@[simp] theorem symmChoiMatrix_two_zero (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmChoiMatrix lam₁ lam₂ w 2 0 = w 1 := by rfl
@[simp] theorem symmChoiMatrix_two_one (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmChoiMatrix lam₁ lam₂ w 2 1 = 0 := by rfl
@[simp] theorem symmChoiMatrix_two_two (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmChoiMatrix lam₁ lam₂ w 2 2 = 1 - lam₁ + lam₂ := by rfl

theorem isHermitian_symmChoiMatrix (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (symmChoiMatrix lam₁ lam₂ w).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Diagonal nonnegativity from `(symmChoiMatrix lam₁ lam₂ w).PosSemidef`. -/
theorem diag_nonneg_of_posSemidef_symmChoiMatrix {lam₁ lam₂ : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (h : (symmChoiMatrix lam₁ lam₂ w).PosSemidef) :
    0 ≤ 1 + lam₁ + lam₂ ∧ 0 ≤ 1 + lam₁ - lam₂ ∧ 0 ≤ 1 - lam₁ + lam₂ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h
  have h0 := h.2 ![1, 0, 0]; have h1 := h.2 ![0, 1, 0]; have h2 := h.2 ![0, 0, 1]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩

/-- Complete positivity and Bloch-disk preservation constraints for a rebit channel's scaling
and shift parameters `(λ₁, λ₂, w)`. -/
def SatisfiesChannelConstraints (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (symmChoiMatrix lam₁ lam₂ w).PosSemidef ∧ |lam₁| ≤ 1 ∧ |lam₂| ≤ 1 ∧ w ∈ blochDisk ∧
    (max lam₁ lam₂ = 1 → w = 0)

theorem satisfiesChannelConstraints_def (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesChannelConstraints lam₁ lam₂ w =
      ((symmChoiMatrix lam₁ lam₂ w).PosSemidef ∧ |lam₁| ≤ 1 ∧ |lam₂| ≤ 1 ∧ w ∈ blochDisk ∧
        (max lam₁ lam₂ = 1 → w = 0)) := by rfl

@[simp] theorem satisfiesChannelConstraints_iff {lam₁ lam₂ : ℝ} {w : EuclideanSpace ℝ (Fin 2)} :
    SatisfiesChannelConstraints lam₁ lam₂ w ↔
      (symmChoiMatrix lam₁ lam₂ w).PosSemidef ∧ |lam₁| ≤ 1 ∧ |lam₂| ≤ 1 ∧ w ∈ blochDisk ∧
        (max lam₁ lam₂ = 1 → w = 0) := by rfl

theorem SatisfiesChannelConstraints.mem_admissibilityRegion {lam₁ lam₂ : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (h : SatisfiesChannelConstraints lam₁ lam₂ w) :
    (lam₁, lam₂) ∈ admissibilityRegion := by
  obtain ⟨hpos, h1, h2, _, _⟩ := h
  obtain ⟨d0, d1, d2⟩ := diag_nonneg_of_posSemidef_symmChoiMatrix hpos
  exact ⟨h1, h2, d0, d1, d2⟩

/-- Equivalence between `(symmChoiMatrix lam₁ lam₂ w).PosSemidef` and the rational quadratic
inequality when all three diagonal denominators are strictly positive. -/
theorem posSemidef_symmChoiMatrix_iff_div {lam₁ lam₂ : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < 1 + lam₁ + lam₂) (hb : 0 < 1 + lam₁ - lam₂) (hc : 0 < 1 - lam₁ + lam₂) :
    (symmChoiMatrix lam₁ lam₂ w).PosSemidef ↔
      w 0 ^ 2 / ((1 + lam₁ + lam₂) * (1 + lam₁ - lam₂)) +
        w 1 ^ 2 / ((1 + lam₁ + lam₂) * (1 - lam₁ + lam₂)) ≤ 1 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  set a := 1 + lam₁ + lam₂; set b := 1 + lam₁ - lam₂; set c := 1 - lam₁ + lam₂
  have hquad : ∀ x : Fin 3 → ℝ, star x ⬝ᵥ (symmChoiMatrix lam₁ lam₂ w) *ᵥ x =
      b * (x 1 + w 0 / b * x 0) ^ 2 + c * (x 2 + w 1 / c * x 0) ^ 2 +
        a * (1 - w 0 ^ 2 / (a * b) - w 1 ^ 2 / (a * c)) * x 0 ^ 2 := by
    intro x
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, star_trivial,
      Pi.star_apply, symmChoiMatrix_zero_zero, symmChoiMatrix_zero_one, symmChoiMatrix_zero_two,
      symmChoiMatrix_one_zero, symmChoiMatrix_one_one, symmChoiMatrix_one_two,
      symmChoiMatrix_two_zero, symmChoiMatrix_two_one, symmChoiMatrix_two_two]
    have ha0 := ha.ne'; have hb0 := hb.ne'; have hc0 := hc.ne'; field_simp; ring
  constructor
  · rintro ⟨_, hform⟩
    have hx := hform ![1, -(w 0 / b), -(w 1 / c)]
    rw [hquad] at hx
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, one_pow] at hx
    have hnonneg : 0 ≤ 1 - w 0 ^ 2 / (a * b) - w 1 ^ 2 / (a * c) :=
      nonneg_of_mul_nonneg_right
        (by linarith : 0 ≤ a * (1 - w 0 ^ 2 / (a * b) - w 1 ^ 2 / (a * c))) ha
    linarith
  · intro hle
    refine ⟨isHermitian_symmChoiMatrix lam₁ lam₂ w, fun x ↦ ?_⟩
    rw [hquad x]
    have hrem : 0 ≤ 1 - w 0 ^ 2 / (a * b) - w 1 ^ 2 / (a * c) := by linarith
    positivity

/-- Equivalence between `SatisfiesChannelConstraints` and the fractional channel inequality
whenever `1 + lam₁ + lam₂`, `1 + lam₁ - lam₂`, and `1 - lam₁ + lam₂` are strictly positive. -/
theorem satisfiesChannelConstraints_iff_div {lam₁ lam₂ : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < 1 + lam₁ + lam₂) (hb : 0 < 1 + lam₁ - lam₂) (hc : 0 < 1 - lam₁ + lam₂) :
    SatisfiesChannelConstraints lam₁ lam₂ w ↔
      |lam₁| ≤ 1 ∧ |lam₂| ≤ 1 ∧ w ∈ blochDisk ∧ (max lam₁ lam₂ = 1 → w = 0) ∧
        w 0 ^ 2 / ((1 + lam₁ + lam₂) * (1 + lam₁ - lam₂)) +
          w 1 ^ 2 / ((1 + lam₁ + lam₂) * (1 - lam₁ + lam₂)) ≤ 1 := by
  rw [satisfiesChannelConstraints_iff, posSemidef_symmChoiMatrix_iff_div ha hb hc]; tauto

/-- Counterexample witnessing why `|λ₁| ≤ 1` and `|λ₂| ≤ 1` cannot be omitted from
`SatisfiesChannelConstraints` (`MarkovRebit.tex:236-248`, `eq:channelconstraints`): at
`(lam₁, lam₂, w) = (2, 2, 0)`, all three linear inequalities and the rational inequality of
`eq:channelconstraints` hold alongside `symmChoiMatrix.PosSemidef`, `w ∈ blochDisk`, and
`max lam₁ lam₂ = 1 → w = 0`, yet `|lam₁| ≤ 1`, `|lam₂| ≤ 1`, and `PreservesBlochDisk` fail. -/
theorem exists_literal_channelConstraints_not_abs_le_one :
    ∃ (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      0 ≤ 1 + lam₁ + lam₂ ∧ 0 ≤ 1 + lam₁ - lam₂ ∧ 0 ≤ 1 - lam₁ + lam₂ ∧
      w 0 ^ 2 / ((1 + lam₁ + lam₂) * (1 + lam₁ - lam₂)) +
        w 1 ^ 2 / ((1 + lam₁ + lam₂) * (1 - lam₁ + lam₂)) ≤ 1 ∧
      (symmChoiMatrix lam₁ lam₂ w).PosSemidef ∧ w ∈ blochDisk ∧ (max lam₁ lam₂ = 1 → w = 0) ∧
      ¬|lam₁| ≤ 1 ∧ ¬|lam₂| ≤ 1 ∧ ¬PreservesBlochDisk (affineAction lam₁ lam₂ w) := by
  refine ⟨2, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    zero_mem_blochDisk, fun _ ↦ rfl, by norm_num, by norm_num, ?_⟩
  · exact (posSemidef_symmChoiMatrix_iff_div (by norm_num) (by norm_num) (by norm_num)).mpr
      (by norm_num)
  · intro hpres
    have hbd := (bounds_of_preservesBlochDisk_affineAction hpres).1
    norm_num at hbd

/-- Even with `|λ₁| ≤ 1`, `|λ₂| ≤ 1`, `w ∈ blochDisk`, `max λ₁ λ₂ = 1 → w = 0`, and
`(symmChoiMatrix lam₁ lam₂ w).PosSemidef` (`SatisfiesChannelConstraints`), the channel
constraints `eq:channelconstraints` (`MarkovRebit.tex:236-248`) do not imply
`PreservesBlochDisk (affineAction lam₁ lam₂ w)`: at `λ₁ = 1 / 2`, `λ₂ = 9 / 10`, and
`w = blochVec (1 / 2) 0`, `SatisfiesChannelConstraints` holds while `v = blochVec (1 / 2) (√3 / 2)`
is mapped outside `blochDisk` (squared norm `468 / 400 > 1`). -/
theorem exists_satisfiesChannelConstraints_not_preservesBlochDisk :
    ∃ (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      SatisfiesChannelConstraints lam₁ lam₂ w ∧ ¬PreservesBlochDisk (affineAction lam₁ lam₂ w) := by
  refine ⟨1 / 2, 9 / 10, blochVec (1 / 2) 0, ?_, ?_⟩
  · rw [satisfiesChannelConstraints_iff_div (by norm_num) (by norm_num) (by norm_num)]
    refine ⟨by norm_num, by norm_num, ?_, fun hmax ↦ by norm_num at hmax, ?_⟩
    · rw [blochVec_mem_blochDisk_iff]; norm_num
    · simp only [blochVec_zero, blochVec_one]; norm_num
  · intro hpres
    have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hv : blochVec (1 / 2) (√3 / 2) ∈ blochDisk := by
      rw [blochVec_mem_blochDisk_iff]
      have heq : (1 / 2 : ℝ) ^ 2 + (√3 / 2) ^ 2 = 1 := by
        linear_combination (norm := ring) (1 / 4 : ℝ) * hsq
      linarith
    have himg := mem_blochDisk_iff_coords.mp (hpres _ hv)
    simp only [affineAction_zero, affineAction_one, blochVec_zero, blochVec_one, add_zero] at himg
    have hgt : (1 / 2 * (1 / 2 : ℝ) + 1 / 2) ^ 2 + (9 / 10 * (√3 / 2)) ^ 2 = 468 / 400 := by
      linear_combination (norm := ring) (81 / 400 : ℝ) * hsq
    linarith

/-! ### Part 5: Section 1 real vs. complex state-space contrasts -/

/-- For `d ≥ 2` and `n ≥ 2`, the dimension `d ^ n * (d ^ n + 1) / 2` of `d ^ n × d ^ n` real
symmetric matrices strictly exceeds the `n`-th power `(d * (d + 1) / 2) ^ n` of the single-system
real symmetric matrix dimension (`MarkovRebit.tex:176`, citing Caves, Fuchs, and Rungta 2002). -/
theorem real_symm_dim_gt_qubit_pow {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    (d * (d + 1) / 2) ^ n < d ^ n * (d ^ n + 1) / 2 := by
  have hpow : ∀ m : ℕ, 2 ≤ m → (d + 1) ^ m < 2 ^ (m - 1) * (d ^ m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hd2 : 2 * d ≤ d ^ 2 := by
        calc 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
          _ = d ^ 2 := (sq d).symm
      calc (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
        _ < 2 ^ (2 - 1) * (d ^ 2 + 1) := by omega
    | succ k hk ih =>
      have hksub : k - 1 + 1 = k := Nat.sub_add_cancel (le_trans (by decide) hk)
      have hddk : 2 * d ^ k ≤ d ^ (k + 1) := by
        calc 2 * d ^ k ≤ d * d ^ k := Nat.mul_le_mul_right (d ^ k) hd
          _ = d ^ (k + 1) := (pow_succ' d k).symm
      have hd_le : d ≤ d ^ k := Nat.le_self_pow (by omega) d
      have hstep : (d + 1) * (d ^ k + 1) ≤ 2 * (d ^ (k + 1) + 1) := by
        calc (d + 1) * (d ^ k + 1) = d ^ (k + 1) + d ^ k + d + 1 := by rw [pow_succ']; ring
          _ ≤ 2 * (d ^ (k + 1) + 1) := by omega
      have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by conv_lhs => rw [← hksub, pow_succ]
      calc (d + 1) ^ (k + 1) = (d + 1) * (d + 1) ^ k := pow_succ' (d + 1) k
        _ < (d + 1) * (2 ^ (k - 1) * (d ^ k + 1)) := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 2 ^ (k - 1) * ((d + 1) * (d ^ k + 1)) := by ring
        _ ≤ 2 ^ (k - 1) * (2 * (d ^ (k + 1) + 1)) := Nat.mul_le_mul_left _ hstep
        _ = 2 ^ (k + 1 - 1) * (d ^ (k + 1) + 1) := by rw [Nat.add_sub_cancel, h2k]; ring
  have hdiv1 : 2 * (d * (d + 1) / 2) = d * (d + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have hdiv2 : 2 * (d ^ n * (d ^ n + 1) / 2) = d ^ n * (d ^ n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (d ^ n)).two_dvd
  have hnsub : n - 1 + 1 = n := Nat.sub_add_cancel (le_trans (by decide) hn)
  have h2n : 2 ^ n = 2 ^ (n - 1) * 2 := by conv_lhs => rw [← hnsub, pow_succ]
  refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ n) ?_
  calc 2 ^ n * (d * (d + 1) / 2) ^ n = (2 * (d * (d + 1) / 2)) ^ n := (Nat.mul_pow 2 _ n).symm
    _ = d ^ n * (d + 1) ^ n := by rw [hdiv1, Nat.mul_pow]
    _ < d ^ n * (2 ^ (n - 1) * (d ^ n + 1)) :=
      Nat.mul_lt_mul_of_pos_left (hpow n hn) (pow_pos (by omega : 0 < d) n)
    _ = 2 ^ (n - 1) * (2 * (d ^ n * (d ^ n + 1) / 2)) := by rw [hdiv2]; ring
    _ = 2 ^ n * (d ^ n * (d ^ n + 1) / 2) := by rw [h2n]; ring

/-- For two rebits (`d = 2, n = 2`), the dimension `10` of `4 × 4` real symmetric matrices
strictly exceeds the tensor-product dimension `3 ^ 2 = 9` (`MarkovRebit.tex:176`). -/
theorem real_symm_dim_two_rebit : (2 * (2 + 1) / 2) ^ 2 < 2 ^ 2 * (2 ^ 2 + 1) / 2 :=
  real_symm_dim_gt_qubit_pow le_rfl le_rfl

/-- In the complex setting, the real dimension `(d ^ n) ^ 2` of `d ^ n × d ^ n` complex Hermitian
matrices agrees with the `n`-th power `(d ^ 2) ^ n` of the single-system Hermitian dimension
(`MarkovRebit.tex:176`). -/
theorem complex_hermitian_dim_eq_pow (d n : ℕ) : (d ^ 2) ^ n = (d ^ n) ^ 2 := by
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- For two qubits (`d = 2, n = 2`), the complex Hermitian dimension `(2 ^ 2) ^ 2 = 16` agrees with
the tensor-product dimension `2 ^ 2 * 2 ^ 2 = 16`, contrasting with `real_symm_dim_two_rebit`
(`MarkovRebit.tex:176`). -/
theorem complex_hermitian_dim_two_rebit : (2 ^ 2) ^ 2 = 16 ∧ 2 ^ 2 * 2 ^ 2 = 16 := by
  norm_num

/-- Two-rebit Werner-like state `ρ = (I₄ + σ_y^ℂ ⊗ σ_y^ℂ) / 4` (`MarkovRebit.tex:179-185`). -/
def twoRebitWernerLikeState : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • Matrix.of ![![1, 0, 0, -1], ![0, 1, 1, 0], ![0, 1, 1, 0], ![-1, 0, 0, 1]]

theorem twoRebitWernerLikeState_def :
    twoRebitWernerLikeState =
      (1 / 4 : ℝ) • Matrix.of ![![1, 0, 0, -1], ![0, 1, 1, 0], ![0, 1, 1, 0], ![-1, 0, 0, 1]] := by
  rfl

theorem isSymm_twoRebitWernerLikeState : twoRebitWernerLikeState.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem isDensityMatrix_twoRebitWernerLikeState : twoRebitWernerLikeState.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨⟨?_, fun x ↦ ?_⟩, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_twoRebitWernerLikeState
  · have hq : star x ⬝ᵥ twoRebitWernerLikeState *ᵥ x =
        ((x 0 - x 3) ^ 2 + (x 1 + x 2) ^ 2) / 4 := by
      simp [twoRebitWernerLikeState, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    rw [hq]; positivity
  · simp [twoRebitWernerLikeState, Matrix.trace, Fin.sum_univ_four]; norm_num

/-- Kronecker-product formula `(I₂ ⊗ I₂ - σ₃ ⊗ σ₃) / 4` for `twoRebitWernerLikeState` over `ℝ`. -/
theorem twoRebitWernerLikeState_submatrix_finProdFinEquiv :
    twoRebitWernerLikeState.submatrix finProdFinEquiv finProdFinEquiv =
      (1 / 4 : ℝ) •
        (Matrix.kroneckerMap (· * ·) sigma0 sigma0 -
          Matrix.kroneckerMap (· * ·) sigma3 sigma3) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [twoRebitWernerLikeState, finProdFinEquiv, Matrix.kroneckerMap_apply]

/-- Complex Pauli matrix `σ_y^ℂ = ((0, -i), (i, 0))` (`MarkovRebit.tex:180`). -/
def pauliYComplex : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]

theorem pauliYComplex_def :
    pauliYComplex = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] := by rfl

/-- Complex Hermitian density matrix `ρ₊ = (1 / 2)(I₂ + σ_y^ℂ)` (`MarkovRebit.tex:184`). -/
def rhoPlusComplex : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + pauliYComplex)

theorem rhoPlusComplex_def : rhoPlusComplex = (1 / 2 : ℂ) • (1 + pauliYComplex) := by rfl

/-- Complex Hermitian density matrix `ρ₋ = (1 / 2)(I₂ - σ_y^ℂ)` (`MarkovRebit.tex:184`). -/
def rhoMinusComplex : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 - pauliYComplex)

theorem rhoMinusComplex_def : rhoMinusComplex = (1 / 2 : ℂ) • (1 - pauliYComplex) := by rfl

theorem isHermitian_rhoPlusComplex : rhoPlusComplex.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoPlusComplex, pauliYComplex]

theorem isHermitian_rhoMinusComplex : rhoMinusComplex.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoMinusComplex, pauliYComplex]

open scoped ComplexOrder in
theorem isDensityMatrix_rhoPlusComplex : rhoPlusComplex.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨⟨isHermitian_rhoPlusComplex, fun x ↦ ?_⟩, ?_⟩
  · have hq : star x ⬝ᵥ rhoPlusComplex *ᵥ x =
        (1 / 2 : ℂ) * (star (x 0 - Complex.I * x 1) * (x 0 - Complex.I * x 1)) := by
      simp only [rhoPlusComplex, pauliYComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Pi.star_apply, star_sub,
        star_mul, Complex.star_def, Complex.conj_I, ite_true, ite_false, zero_ne_one, one_ne_zero]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (norm := ring) ((1 / 2 : ℂ) * (starRingEnd ℂ) (x 1) * x 1) * hI2
    rw [hq]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩) (star_mul_self_nonneg _)
  · simp [rhoPlusComplex, pauliYComplex, Matrix.trace, Fin.sum_univ_two]; norm_num

open scoped ComplexOrder in
theorem isDensityMatrix_rhoMinusComplex : rhoMinusComplex.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨⟨isHermitian_rhoMinusComplex, fun x ↦ ?_⟩, ?_⟩
  · have hq : star x ⬝ᵥ rhoMinusComplex *ᵥ x =
        (1 / 2 : ℂ) * (star (x 0 + Complex.I * x 1) * (x 0 + Complex.I * x 1)) := by
      simp only [rhoMinusComplex, pauliYComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Pi.star_apply, star_add,
        star_mul, Complex.star_def, Complex.conj_I, ite_true, ite_false, zero_ne_one, one_ne_zero]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (norm := ring) ((1 / 2 : ℂ) * (starRingEnd ℂ) (x 1) * x 1) * hI2
    rw [hq]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩) (star_mul_self_nonneg _)
  · simp [rhoMinusComplex, pauliYComplex, Matrix.trace, Fin.sum_univ_two]; norm_num

/-- Complex Kronecker expression `(I₂ ⊗ I₂ + σ_y^ℂ ⊗ σ_y^ℂ) / 4` (`MarkovRebit.tex:180`). -/
theorem twoRebitWernerLikeState_complex_eq_kronecker :
    (twoRebitWernerLikeState.map Complex.ofReal).submatrix finProdFinEquiv finProdFinEquiv =
      (1 / 4 : ℂ) •
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 +
          Matrix.kroneckerMap (· * ·) pauliYComplex pauliYComplex) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [twoRebitWernerLikeState, pauliYComplex, finProdFinEquiv, Matrix.kroneckerMap_apply,
      Complex.I_mul_I]

/-- Complex separability of `twoRebitWernerLikeState` (`MarkovRebit.tex:184`):
`ρ = (1 / 2) • (ρ₊ ⊗ₖ ρ₊ + ρ₋ ⊗ₖ ρ₋)`. -/
theorem twoRebitWernerLikeState_complex_separable :
    (twoRebitWernerLikeState.map Complex.ofReal).submatrix finProdFinEquiv finProdFinEquiv =
      (1 / 2 : ℂ) •
        (Matrix.kroneckerMap (· * ·) rhoPlusComplex rhoPlusComplex +
          Matrix.kroneckerMap (· * ·) rhoMinusComplex rhoMinusComplex) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [twoRebitWernerLikeState, rhoPlusComplex, rhoMinusComplex, pauliYComplex,
      finProdFinEquiv, Matrix.kroneckerMap_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- `twoRebitWernerLikeState` cannot be expressed as a linear combination of Kronecker products
of `2 × 2` real symmetric matrices (`MarkovRebit.tex:185`). -/
theorem not_real_separable_twoRebitWernerLikeState {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (A B : ι → Matrix (Fin 2) (Fin 2) ℝ) (hB : ∀ k ∈ s, (B k).IsSymm) :
    twoRebitWernerLikeState.submatrix finProdFinEquiv finProdFinEquiv ≠
      ∑ k ∈ s, p k • Matrix.kroneckerMap (· * ·) (A k) (B k) := by
  intro heq
  have h03 := congr_fun₂ heq ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))
  have h12 := congr_fun₂ heq ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))
  have hL03 : (twoRebitWernerLikeState.submatrix finProdFinEquiv finProdFinEquiv)
      ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) = -(1 / 4 : ℝ) := by
    simp [twoRebitWernerLikeState, finProdFinEquiv]
  have hL12 : (twoRebitWernerLikeState.submatrix finProdFinEquiv finProdFinEquiv)
      ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) = (1 / 4 : ℝ) := by
    simp [twoRebitWernerLikeState, finProdFinEquiv]
  have hR : (∑ k ∈ s, p k • Matrix.kroneckerMap (· * ·) (A k) (B k))
        ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) =
      (∑ k ∈ s, p k • Matrix.kroneckerMap (· * ·) (A k) (B k))
        ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hBk : B k 1 0 = B k 0 1 := congr_fun₂ (hB k hk) 0 1
    rw [hBk]
  rw [hL03] at h03; rw [hL12] at h12; linarith

/-- Non-existence of a real symmetric product convex decomposition of `twoRebitWernerLikeState`
(`MarkovRebit.tex:185`). -/
theorem not_exists_real_separable_twoRebitWernerLikeState :
    ¬∃ (n : ℕ) (p : Fin n → ℝ) (A B : Fin n → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧ (∀ k, (A k).IsSymm) ∧ (∀ k, (B k).IsSymm) ∧
      twoRebitWernerLikeState.submatrix finProdFinEquiv finProdFinEquiv =
        ∑ k, p k • Matrix.kroneckerMap (· * ·) (A k) (B k) := by
  rintro ⟨n, p, A, B, _, _, _, hB, heq⟩
  exact not_real_separable_twoRebitWernerLikeState Finset.univ p A B (fun k _ ↦ hB k) heq

/-! ### Part 6: Homogeneous affine matrices and Markovian rebit channels -/

/-- Homogeneous `3 × 3` matrix representing the affine map `v ↦ M v + W` on `(1, v₀, v₁)ᵀ`. -/
def homogAffineMat (M : Matrix (Fin 2) (Fin 2) ℝ) (W : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![W 0, M 0 0, M 0 1], ![W 1, M 1 0, M 1 1]]

theorem homogAffineMat_def (M : Matrix (Fin 2) (Fin 2) ℝ) (W : EuclideanSpace ℝ (Fin 2)) :
    homogAffineMat M W =
      Matrix.of ![![1, 0, 0], ![W 0, M 0 0, M 0 1], ![W 1, M 1 0, M 1 1]] := by ext i j; rfl

@[simp] theorem homogAffineMat_one_zero : homogAffineMat 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem homogAffineMat_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (W₁ W₂ : EuclideanSpace ℝ (Fin 2)) :
    homogAffineMat M₁ W₁ * homogAffineMat M₂ W₂ =
      homogAffineMat (M₁ * M₂) (W₁ + M₁.toEuclideanLin W₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [homogAffineMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

/-- A continuous one-parameter Markovian semigroup of rebit quantum channels on the Bloch disk. -/
structure MarkovianRebitChannel where
  /-- Post-scaling rotation angle `θ₁(t)`. -/
  θ₁ : ℝ → ℝ
  /-- First scaling coefficient `λ₁(t)`. -/
  lam₁ : ℝ → ℝ
  /-- Second scaling coefficient `λ₂(t)`. -/
  lam₂ : ℝ → ℝ
  /-- Pre-scaling rotation angle `θ₂(t)`. -/
  θ₂ : ℝ → ℝ
  /-- Pre-rotation shift vector `w(t)`. -/
  w : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- One-parameter semigroup composition law on `blochDisk` for `t₁, t₂ ≥ 0`. -/
  semigroup : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ v ∈ blochDisk,
    rebitChannelAction (θ₁ (t₁ + t₂)) (lam₁ (t₁ + t₂)) (lam₂ (t₁ + t₂)) (θ₂ (t₁ + t₂))
      (w (t₁ + t₂)) v =
      rebitChannelAction (θ₁ t₁) (lam₁ t₁) (lam₂ t₁) (θ₂ t₁) (w t₁)
        (rebitChannelAction (θ₁ t₂) (lam₁ t₂) (lam₂ t₂) (θ₂ t₂) (w t₂) v)
  /-- Identity action at `t = 0` on `blochDisk`. -/
  zero_id : ∀ v ∈ blochDisk,
    rebitChannelAction (θ₁ 0) (lam₁ 0) (lam₂ 0) (θ₂ 0) (w 0) v = v
  /-- Continuity of `θ₁` on `[0, ∞)`. -/
  continuousOn_θ₁ : ContinuousOn θ₁ (Set.Ici 0)
  /-- Continuity of `λ₁` on `[0, ∞)`. -/
  continuousOn_lam₁ : ContinuousOn lam₁ (Set.Ici 0)
  /-- Continuity of `λ₂` on `[0, ∞)`. -/
  continuousOn_lam₂ : ContinuousOn lam₂ (Set.Ici 0)
  /-- Continuity of `θ₂` on `[0, ∞)`. -/
  continuousOn_θ₂ : ContinuousOn θ₂ (Set.Ici 0)
  /-- Continuity of `w` on `[0, ∞)`. -/
  continuousOn_w : ContinuousOn w (Set.Ici 0)
  /-- Preservation of `blochDisk` for every `t ≥ 0`. -/
  preserves_blochDisk : ∀ t : ℝ, 0 ≤ t →
    PreservesBlochDisk (rebitChannelAction (θ₁ t) (lam₁ t) (lam₂ t) (θ₂ t) (w t))
  /-- Complete positivity channel constraints for every `t ≥ 0`. -/
  channel_constraints : ∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (lam₁ t) (lam₂ t) (w t)

namespace MarkovianRebitChannel

/-- Bloch-vector action `𝒞(t)(v) = R(θ₁(t))(D(λ₁(t), λ₂(t)) R(θ₂(t)) v + w(t))`. -/
def action (C : MarkovianRebitChannel) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  rebitChannelAction (C.θ₁ t) (C.lam₁ t) (C.lam₂ t) (C.θ₂ t) (C.w t) v
theorem action_def (C : MarkovianRebitChannel) (t : ℝ) :
    C.action t =
      fun v ↦ rebitChannelAction (C.θ₁ t) (C.lam₁ t) (C.lam₂ t) (C.θ₂ t) (C.w t) v := by
  funext v; simp [action]
@[simp] theorem action_apply (C : MarkovianRebitChannel) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    C.action t v = rebitChannelAction (C.θ₁ t) (C.lam₁ t) (C.lam₂ t) (C.θ₂ t) (C.w t) v := by
  rw [action]

/-- Linear `2 × 2` component `R(θ₁(t)) D(λ₁(t), λ₂(t)) R(θ₂(t))`. -/
def linMat (C : MarkovianRebitChannel) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMat (C.θ₁ t) * scaleMat (C.lam₁ t) (C.lam₂ t) * rotMat (C.θ₂ t)
theorem linMat_def (C : MarkovianRebitChannel) (t : ℝ) :
    C.linMat t = rotMat (C.θ₁ t) * scaleMat (C.lam₁ t) (C.lam₂ t) * rotMat (C.θ₂ t) := by
  rw [linMat]

/-- Affine translation vector `R(θ₁(t)) w(t)` of `C.action t`. -/
def shiftVec (C : MarkovianRebitChannel) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (rotMat (C.θ₁ t)).toEuclideanLin (C.w t)
theorem shiftVec_def (C : MarkovianRebitChannel) (t : ℝ) :
    C.shiftVec t = (rotMat (C.θ₁ t)).toEuclideanLin (C.w t) := by
  rw [shiftVec]

/-- Homogeneous `3 × 3` matrix representation of `C.action t`. -/
def homogMat (C : MarkovianRebitChannel) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  homogAffineMat (C.linMat t) (C.shiftVec t)
theorem homogMat_def (C : MarkovianRebitChannel) (t : ℝ) :
    C.homogMat t = homogAffineMat (C.linMat t) (C.shiftVec t) := by
  rw [homogMat]

theorem action_eq_linMat_add_shiftVec (C : MarkovianRebitChannel) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    C.action t v = (C.linMat t).toEuclideanLin v + C.shiftVec t := by
  rw [action_apply, linMat_def, shiftVec_def, rebitChannelAction_eq_linear_add_shift]

end MarkovianRebitChannel

end Papers.arxiv_2606_08117

end
