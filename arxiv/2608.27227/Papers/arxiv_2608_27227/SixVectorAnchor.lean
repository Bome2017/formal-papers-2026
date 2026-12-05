module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Fei, Jiangying Luo, "Rank-Three
   Projections and Minimal Multiplicity Bipartitions of Path Complements", arXiv:2608.27227
   (v1), https://arxiv.org/abs/2608.27227v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27227.AnchorAbsorption
public import Papers.arxiv_2608_27227.FaithfulPathChains

/-!
# The Six-Vector Absorbing Anchor

This module formalizes Proposition 4.1 (`\label{prop:anchor}`, equations `(4.1)`–`(4.5)`) from
Section 4 of Jintao Fei and Jiangying Luo, *"Rank-Three Projections and Minimal Multiplicity
Bipartitions of Path Complements"* (`arXiv:2608.27227v1`):

1. **Explicit six-vector integral anchor and rational Parseval weights**:
   - `seedIntVector`, `seedVector` (equation `(4.1)`):
     `d₁ = (2, -1, 0)`, `d₂ = (0, 0, 1)`, `d₃ = (1, 1, 0)`,
     `d₄ = (1, -1, -2)`, `d₅ = (0, 2, -1)`, `d₆ = (2, 1, 2)`.
   - `seedIntWeight`, `seedWeight` (equation `(4.2)`):
     `(a₁, …, a₆) = (1/8, 3/8, 1/4, 1/12, 1/8, 1/24)`.
   - `seedGramIntMatrix`, `seedVector_dot_eq`, `gram_seedVector_eq` (equation `(4.3)`): exact Gram
     matrix `Matrix.gram ℝ (fun i ↦ WithLp.toLp 2 (seedVector i))` and proof of
     `isFaithfulPathChain_seedVector`.
   - `seedCrossNormSqIntMatrix`, `seedVector_cross_normSq_eq`, `isPairwiseNonparallel_seedVector`:
     exact cross-product squared norms verifying pairwise nonparallelism without approximation.
   - `sum_seedWeight_vecMulVec_seedVector` (equation `(4.4)`) and
     `isStrictlyScalable_seedVector`: exact Parseval identity `∑ a_i d_i d_iᵀ = I₃` and strict
     scalability in `EuclideanSpace ℝ (Fin 3)`.
2. **Veronese coordinates, determinant `288`, and explicit `Basis` of `𝕊³`**:
   - `veroneseVec`, `symmCoordVec`, `veroneseSeedMatrix`, `veroneseSeedMatrix_det` (equation `(4.5)`
     with exact determinant `288`), and `veroneseSeedInvMatrix`.
   - `seedOuter_linearIndependent`, `span_seedOuter_eq_symmMatrixSubmodule`,
     `seedOuterBasis : Module.Basis (Fin 6) ℝ (Matrix.symmMatrixSubmodule (Fin 3) ℝ)`: explicit
     basis witness for Proposition 4.1(iii).
   - `seedAnchor_spec` and `exists_seedVector_extension` (combining Proposition 4.1 with Corollary
     3.2 for every `n ≥ 6`).

## Source correspondence

- Section 4, Proposition 4.1, equations `(4.1)`–`(4.5)`:
  `seedVector`, `seedWeight`, `seedGramIntMatrix`, `gram_seedVector_eq`,
  `isFaithfulPathChain_seedVector`, `isPairwiseNonparallel_seedVector`,
  `sum_seedWeight_vecMulVec_seedVector`, `veroneseSeedMatrix_det`, `seedOuter_linearIndependent`,
  `span_seedOuter_eq_symmMatrixSubmodule`, `seedOuterBasis`, `seedAnchor_spec`.
- Corollary 3.2 applied to the six-vector anchor: `exists_seedVector_extension`.

## Formalization Notes

None.
-/

public section

open Matrix SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_27227

/-! ### 1. Six Anchor Vectors, Weights, Gram Matrix, and Parseval Identity -/

/-- The six integer anchor vectors `d₁, …, d₆ ∈ ℤ³`:
`d₁ = (2, -1, 0)`, `d₂ = (0, 0, 1)`, `d₃ = (1, 1, 0)`,
`d₄ = (1, -1, -2)`, `d₅ = (0, 2, -1)`, `d₆ = (2, 1, 2)`. -/
@[expose] def seedIntVector : Fin 6 → Fin 3 → ℤ :=
  ![![2, -1, 0], ![0, 0, 1], ![1, 1, 0], ![1, -1, -2], ![0, 2, -1], ![2, 1, 2]]

/-- The six real anchor vectors `d₁, …, d₆ ∈ ℝ³` obtained by casting `seedIntVector` to `ℝ`. -/
@[expose] def seedVector (i : Fin 6) : Fin 3 → ℝ :=
  fun m ↦ (seedIntVector i m : ℝ)

/-- Coordinatewise cast formula for `seedVector`. -/
@[simp, grind =]
theorem seedVector_apply (i : Fin 6) (m : Fin 3) :
    seedVector i m = (seedIntVector i m : ℝ) :=
  rfl

/-- The six integer numerators `(3, 9, 6, 2, 3, 1)` of the Parseval anchor weights over common
denominator `24`. -/
@[expose] def seedIntWeight : Fin 6 → ℤ :=
  ![3, 9, 6, 2, 3, 1]

/-- Definitional expansion of `seedIntWeight`. -/
theorem seedIntWeight_def : seedIntWeight = ![3, 9, 6, 2, 3, 1] :=
  rfl

/-- The six rational Parseval anchor weights
`(a₁, …, a₆) = (1/8, 3/8, 1/4, 1/12, 1/8, 1/24)`. -/
@[expose] noncomputable def seedWeight : Fin 6 → ℝ :=
  ![1 / 8, 3 / 8, 1 / 4, 1 / 12, 1 / 8, 1 / 24]

/-- Each of the six anchor weights `seedWeight i` equals `(seedIntWeight i : ℝ) / 24`. -/
theorem seedWeight_eq_div (i : Fin 6) :
    seedWeight i = (seedIntWeight i : ℝ) / 24 := by
  fin_cases i <;> norm_num [seedWeight, seedIntWeight]

/-- All six anchor weights `a₁, …, a₆` are strictly positive. -/
theorem seedWeight_pos (i : Fin 6) : 0 < seedWeight i := by
  fin_cases i <;> norm_num [seedWeight]

/-- All six anchor weights `a₁, …, a₆` are nonnegative. -/
theorem seedWeight_nonneg (i : Fin 6) : 0 ≤ seedWeight i :=
  (seedWeight_pos i).le

/-- The exact integer Gram matrix `[d_iᵀ d_j]_{i,j=1}^6` of the six anchor vectors. -/
@[expose] def seedGramIntMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![5, 0, 1, 3, -2, 3;
     0, 1, 0, -2, -1, 2;
     1, 0, 2, 0, 2, 3;
     3, -2, 0, 6, 0, -3;
     -2, -1, 2, 0, 5, 0;
     3, 2, 3, -3, 0, 9]

/-- Exact integer dot products of `seedIntVector`. -/
theorem seedIntVector_dot_eq (i j : Fin 6) :
    seedIntVector i ⬝ᵥ seedIntVector j = seedGramIntMatrix i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact real dot products of `seedVector`, matching `seedGramIntMatrix`. -/
theorem seedVector_dot_eq (i j : Fin 6) :
    seedVector i ⬝ᵥ seedVector j = (seedGramIntMatrix i j : ℝ) := by
  rw [← seedIntVector_dot_eq i j]
  simp [seedVector, dotProduct, Fin.sum_univ_three]

/-- Mathlib's canonical `Matrix.gram` of `seedVector` equals `seedGramIntMatrix.map Int.cast`. -/
theorem gram_seedVector_eq :
    Matrix.gram ℝ (fun i : Fin 6 ↦ WithLp.toLp 2 (seedVector i)) =
      seedGramIntMatrix.map Int.cast := by
  ext i j
  rw [gram_toLp_apply, seedVector_dot_eq]
  rfl

private lemma seedGramIntMatrix_diag_pos (i : Fin 6) :
    0 < seedGramIntMatrix i i := by
  fin_cases i <;> decide

private lemma seedGramIntMatrix_eq_zero_iff (i j : Fin 6) (hij : i ≠ j) :
    seedGramIntMatrix i j = 0 ↔ (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
  revert hij
  fin_cases i <;> fin_cases j <;> decide

private lemma vec3_dot_self_eq_zero_iff {v : Fin 3 → ℝ} : v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [vec3_dotProduct] at h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The six anchor vectors `seedVector` form a faithful path chain in `ℝ³`. -/
theorem isFaithfulPathChain_seedVector : IsFaithfulPathChain seedVector := by
  rw [isFaithfulPathChain_iff_add_one]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [ne_eq, ← vec3_dot_self_eq_zero_iff, seedVector_dot_eq]
    exact_mod_cast (seedGramIntMatrix_diag_pos i).ne'
  · rw [seedVector_dot_eq, Int.cast_eq_zero]
    exact seedGramIntMatrix_eq_zero_iff i j hij

/-- The six anchor vectors `seedVector` have integer coordinates. -/
theorem isIntegralChain_seedVector : IsIntegralChain seedVector :=
  fun i m ↦ ⟨seedIntVector i m, rfl⟩

/-- The exact matrix of cross-product squared norms `‖d_i × d_j‖²` for `1 ≤ i, j ≤ 6`, whose
strictly upper-triangular entries in lexicographic order are
`5, 9, 21, 21, 36, 2, 2, 4, 5, 12, 6, 9, 30, 45, 45`. -/
@[expose] def seedCrossNormSqIntMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 5, 9, 21, 21, 36;
     5, 0, 2, 2, 4, 5;
     9, 2, 0, 12, 6, 9;
     21, 2, 12, 0, 30, 45;
     21, 4, 6, 30, 0, 45;
     36, 5, 9, 45, 45, 0]

/-- Exact integer cross-product squared norms of `seedIntVector`. -/
theorem seedIntVector_cross_normSq_eq (i j : Fin 6) :
    crossProduct (seedIntVector i) (seedIntVector j) ⬝ᵥ
      crossProduct (seedIntVector i) (seedIntVector j) =
        seedCrossNormSqIntMatrix i j := by
  rw [vec3_dotProduct, cross_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma seedVector_crossProduct_apply (i j : Fin 6) (m : Fin 3) :
    crossProduct (seedVector i) (seedVector j) m =
      (crossProduct (seedIntVector i) (seedIntVector j) m : ℝ) := by
  fin_cases m <;> simp [cross_apply, seedVector]

/-- Exact real cross-product squared norms of `seedVector`. -/
theorem seedVector_cross_normSq_eq (i j : Fin 6) :
    crossProduct (seedVector i) (seedVector j) ⬝ᵥ
      crossProduct (seedVector i) (seedVector j) =
        (seedCrossNormSqIntMatrix i j : ℝ) := by
  rw [← seedIntVector_cross_normSq_eq i j]
  simp [dotProduct, Fin.sum_univ_three, seedVector_crossProduct_apply]

private lemma seedCrossNormSqIntMatrix_pos (i j : Fin 6) (hij : i ≠ j) :
    0 < seedCrossNormSqIntMatrix i j := by
  revert hij
  fin_cases i <;> fin_cases j <;> decide

/-- The six anchor vectors `seedVector` are pairwise nonparallel. -/
theorem isPairwiseNonparallel_seedVector : IsPairwiseNonparallel seedVector := by
  rw [isPairwiseNonparallel_iff_cross_dot_pos]
  intro i j hij
  rw [seedVector_cross_normSq_eq]
  exact_mod_cast seedCrossNormSqIntMatrix_pos i j hij

/-- The weighted sum of the six rank-one anchor outer products equals the `3 × 3` identity
matrix, `∑ i : Fin 6, a_i d_i d_iᵀ = I₃`. -/
theorem sum_seedWeight_vecMulVec_seedVector :
    ∑ i : Fin 6, seedWeight i • Matrix.vecMulVec (seedVector i) (seedVector i) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Fin.sum_univ_six, seedWeight, seedVector, seedIntVector, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply]
      norm_num

/-- In `EuclideanSpace ℝ (Fin 3)`, the six anchor vectors `seedVector` form a strictly scalable
frame (`FiniteFrame.IsStrictlyScalable ℝ`). -/
theorem isStrictlyScalable_seedVector :
    FiniteFrame.IsStrictlyScalable ℝ (fun i : Fin 6 ↦ WithLp.toLp 2 (seedVector i)) := by
  rw [← exists_pos_weights_sum_vecMulVec_eq_one_iff_isStrictlyScalable]
  exact ⟨seedWeight, seedWeight_pos, sum_seedWeight_vecMulVec_seedVector⟩

/-! ### 2. Veronese Coordinate Matrix, Determinant `288`, and `Basis` of `𝕊³` -/

/-- The quadratic Veronese coordinate map `ν(x, y, z) = (x², y², z², xy, xz, yz)ᵀ` from `R³` to
`R⁶`, giving the coordinates of `v vᵀ` in the basis
`(E₁₁, E₂₂, E₃₃, E₁₂ + E₂₁, E₁₃ + E₃₁, E₂₃ + E₃₂)` of `3 × 3` symmetric matrices. -/
@[expose] def veroneseVec {R : Type*} [CommRing R] (v : Fin 3 → R) : Fin 6 → R :=
  ![v 0 ^ 2, v 1 ^ 2, v 2 ^ 2, v 0 * v 1, v 0 * v 2, v 1 * v 2]

/-- The upper-triangular coordinate vector `(M₀₀, M₁₁, M₂₂, M₀₁, M₀₂, M₁₂)ᵀ` of a `3 × 3`
matrix `M`. -/
@[expose] def symmCoordVec {R : Type*} (M : Matrix (Fin 3) (Fin 3) R) : Fin 6 → R :=
  ![M 0 0, M 1 1, M 2 2, M 0 1, M 0 2, M 1 2]

/-- Definitional expansion of `symmCoordVec`. -/
theorem symmCoordVec_def {R : Type*} (M : Matrix (Fin 3) (Fin 3) R) :
    symmCoordVec M = ![M 0 0, M 1 1, M 2 2, M 0 1, M 0 2, M 1 2] :=
  rfl

/-- For every vector `v : Fin 3 → R`, the upper-triangular coordinate vector of the rank-one outer
product `v vᵀ` is `veroneseVec v`. -/
theorem symmCoordVec_vecMulVec {R : Type*} [CommRing R] (v : Fin 3 → R) :
    symmCoordVec (Matrix.vecMulVec v v) = veroneseVec v := by
  ext r
  fin_cases r <;> simp [symmCoordVec, veroneseVec, Matrix.vecMulVec_apply, sq]

/-- A `3 × 3` symmetric matrix `M` is uniquely determined by its six upper-triangular coordinates
`symmCoordVec M`. -/
theorem eq_of_isSymm_of_symmCoordVec_eq {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R}
    (hM : M.IsSymm) (hN : N.IsSymm) (h : symmCoordVec M = symmCoordVec N) :
    M = N := by
  have h0 : M 0 0 = N 0 0 := congrFun h 0
  have h1 : M 1 1 = N 1 1 := congrFun h 1
  have h2 : M 2 2 = N 2 2 := congrFun h 2
  have h3 : M 0 1 = N 0 1 := congrFun h 3
  have h4 : M 0 2 = N 0 2 := congrFun h 4
  have h5 : M 1 2 = N 1 2 := congrFun h 5
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h3
  · exact h4
  · exact (hM.apply 0 1).trans (h3.trans (hN.apply 0 1).symm)
  · exact h1
  · exact h5
  · exact (hM.apply 0 2).trans (h4.trans (hN.apply 0 2).symm)
  · exact (hM.apply 1 2).trans (h5.trans (hN.apply 1 2).symm)
  · exact h2

/-- The `6 × 6` integer Veronese matrix `[ν(d₁) ν(d₂) ⋯ ν(d₆)]` whose columns are the Veronese
images of `seedIntVector`. -/
@[expose] def veroneseSeedIntMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun r c ↦ veroneseVec (seedIntVector c) r

/-- The `6 × 6` real Veronese matrix `[ν(d₁) ν(d₂) ⋯ ν(d₆)]` whose columns are the Veronese
images of `seedVector`. -/
@[expose] def veroneseSeedMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r c ↦ veroneseVec (seedVector c) r

/-- Entrywise formula for `veroneseSeedMatrix`. -/
@[simp, grind =]
theorem veroneseSeedMatrix_apply (r c : Fin 6) :
    veroneseSeedMatrix r c = veroneseVec (seedVector c) r :=
  rfl

/-- `veroneseSeedMatrix` is the cast to `ℝ` of `veroneseSeedIntMatrix`. -/
theorem veroneseSeedMatrix_eq_map_intCast :
    veroneseSeedMatrix = veroneseSeedIntMatrix.map (Int.castRingHom ℝ) := by
  ext r c
  fin_cases r <;>
    simp [veroneseSeedMatrix, veroneseSeedIntMatrix, veroneseVec, seedVector]

private def veroneseElimPreUpper : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, -3, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 1]

private def veroneseElimLower : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0;
     -2, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, -1, 5, 1]

private def veroneseElimUpper : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, -2, -2, -12, 1;
     0, 1, 3, 7, 17, 4;
     0, 0, -3, -3, -16, 0;
     0, 0, 0, -2, -8, 4;
     0, 0, 0, 0, -2, 6;
     0, 0, 0, 0, 0, -24]

private lemma veroneseElim_factorization :
    veroneseElimPreUpper * veroneseSeedIntMatrix = veroneseElimLower * veroneseElimUpper := by
  decide

private lemma isUpperTriangular_veroneseElimPreUpper :
    veroneseElimPreUpper.IsUpperTriangular := by
  intro i j hij
  revert hij
  fin_cases i <;> fin_cases j <;> decide

private lemma isLowerTriangular_veroneseElimLower :
    veroneseElimLower.IsLowerTriangular := by
  intro i j hij
  revert hij
  fin_cases i <;> fin_cases j <;> decide

private lemma isUpperTriangular_veroneseElimUpper :
    veroneseElimUpper.IsUpperTriangular := by
  intro i j hij
  revert hij
  fin_cases i <;> fin_cases j <;> decide

/-- Exact determinant of the integer Veronese matrix: `det veroneseSeedIntMatrix = 288`. -/
theorem veroneseSeedIntMatrix_det : veroneseSeedIntMatrix.det = 288 := by
  have hdet := congrArg Matrix.det veroneseElim_factorization
  have hpre : veroneseElimPreUpper.det = 1 :=
    (Matrix.det_of_isUpperTriangular isUpperTriangular_veroneseElimPreUpper).trans (by decide)
  have hlow : veroneseElimLower.det = 1 :=
    (Matrix.det_of_isLowerTriangular veroneseElimLower
      isLowerTriangular_veroneseElimLower).trans (by decide)
  have hupp : veroneseElimUpper.det = 288 :=
    (Matrix.det_of_isUpperTriangular isUpperTriangular_veroneseElimUpper).trans (by decide)
  rw [Matrix.det_mul, Matrix.det_mul, hpre, hlow, hupp, one_mul, one_mul] at hdet
  exact hdet

/-- Exact determinant of the real Veronese matrix, `det [ν(d₁) ν(d₂) ⋯ ν(d₆)] = 288`. -/
theorem veroneseSeedMatrix_det : veroneseSeedMatrix.det = 288 := by
  rw [veroneseSeedMatrix_eq_map_intCast, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    veroneseSeedIntMatrix_det]
  norm_num

/-- The determinant of `veroneseSeedMatrix` is nonzero. -/
theorem veroneseSeedMatrix_det_ne_zero : veroneseSeedMatrix.det ≠ 0 := by
  rw [veroneseSeedMatrix_det]
  norm_num

/-- The explicit integer adjugate matrix `288 · (veroneseSeedIntMatrix)⁻¹`. -/
@[expose] def veroneseSeedAdjIntMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![60, -24, 0, -36, -12, -48;
     180, -360, 288, 180, -180, -576;
     120, -48, 0, 216, -168, -96;
     -24, 48, 0, -24, -24, 96;
     -36, 72, 0, -36, 36, 0;
     -12, 24, 0, -12, 60, 48]

/-- Right adjugate identity over `ℤ`:
`veroneseSeedIntMatrix * veroneseSeedAdjIntMatrix = 288 • I₆`. -/
theorem veroneseSeedIntMatrix_mul_adj :
    veroneseSeedIntMatrix * veroneseSeedAdjIntMatrix =
      (288 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide

/-- Left adjugate identity over `ℤ`:
`veroneseSeedAdjIntMatrix * veroneseSeedIntMatrix = 288 • I₆`. -/
theorem veroneseSeedAdjIntMatrix_mul :
    veroneseSeedAdjIntMatrix * veroneseSeedIntMatrix =
      (288 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide

/-- The explicit inverse matrix `(veroneseSeedMatrix)⁻¹ = (1 / 288) • veroneseSeedAdjIntMatrix`. -/
@[expose] noncomputable def veroneseSeedInvMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  ((288 : ℝ)⁻¹) • veroneseSeedAdjIntMatrix.map (Int.castRingHom ℝ)

/-- Definitional expansion of `veroneseSeedInvMatrix`. -/
theorem veroneseSeedInvMatrix_def :
    veroneseSeedInvMatrix = ((288 : ℝ)⁻¹) • veroneseSeedAdjIntMatrix.map (Int.castRingHom ℝ) :=
  rfl

/-- Right inverse identity: `veroneseSeedMatrix * veroneseSeedInvMatrix = 1`. -/
theorem veroneseSeedMatrix_mul_inv :
    veroneseSeedMatrix * veroneseSeedInvMatrix = 1 := by
  have hmul :
      (veroneseSeedIntMatrix * veroneseSeedAdjIntMatrix).map (Int.castRingHom ℝ) =
        ((288 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ)).map (Int.castRingHom ℝ) :=
    congrArg (Matrix.map · (Int.castRingHom ℝ)) veroneseSeedIntMatrix_mul_adj
  rw [Matrix.map_mul] at hmul
  rw [veroneseSeedMatrix_eq_map_intCast, veroneseSeedInvMatrix, Matrix.mul_smul, hmul]
  ext r c
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases r <;> fin_cases c <;> norm_num

/-- Left inverse identity: `veroneseSeedInvMatrix * veroneseSeedMatrix = 1`. -/
theorem veroneseSeedInvMatrix_mul :
    veroneseSeedInvMatrix * veroneseSeedMatrix = 1 := by
  have hmul :
      (veroneseSeedAdjIntMatrix * veroneseSeedIntMatrix).map (Int.castRingHom ℝ) =
        ((288 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ)).map (Int.castRingHom ℝ) :=
    congrArg (Matrix.map · (Int.castRingHom ℝ)) veroneseSeedAdjIntMatrix_mul
  rw [Matrix.map_mul] at hmul
  rw [veroneseSeedMatrix_eq_map_intCast, veroneseSeedInvMatrix, Matrix.smul_mul, hmul]
  ext r c
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases r <;> fin_cases c <;> norm_num

/-- Action of `symmCoordVec` on a linear combination of the six anchor outer products. -/
theorem symmCoordVec_sum_seedOuter (c : Fin 6 → ℝ) :
    symmCoordVec (∑ i : Fin 6, c i • Matrix.vecMulVec (seedVector i) (seedVector i)) =
      veroneseSeedMatrix *ᵥ c := by
  ext r
  fin_cases r <;>
    · simp [symmCoordVec, veroneseSeedMatrix, veroneseVec, Matrix.mulVec, dotProduct,
        Matrix.sum_apply, sq, mul_comm]
      rfl

/-- The six rank-one outer products `d_i d_iᵀ` (`i : Fin 6`) are linearly independent over `ℝ`. -/
theorem seedOuter_linearIndependent :
    LinearIndependent ℝ (fun i : Fin 6 ↦ Matrix.vecMulVec (seedVector i) (seedVector i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord : veroneseSeedMatrix *ᵥ c = 0 := by
    rw [← symmCoordVec_sum_seedOuter c, hc]
    ext r
    fin_cases r <;> rfl
  have hc_eq : c = veroneseSeedInvMatrix *ᵥ (veroneseSeedMatrix *ᵥ c) := by
    rw [Matrix.mulVec_mulVec, veroneseSeedInvMatrix_mul, Matrix.one_mulVec]
  rw [hcoord, Matrix.mulVec_zero] at hc_eq
  exact congrFun hc_eq

/-- Every `3 × 3` symmetric real matrix `M` decomposes explicitly as a linear combination of the
six rank-one anchor outer products `d_i d_iᵀ` with coefficients
`veroneseSeedInvMatrix *ᵥ symmCoordVec M`. -/
theorem sum_seedOuter_eq_of_isSymm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    ∑ i : Fin 6,
        (veroneseSeedInvMatrix *ᵥ symmCoordVec M) i •
          Matrix.vecMulVec (seedVector i) (seedVector i) = M := by
  refine eq_of_isSymm_of_symmCoordVec_eq ?_ hM ?_
  · exact sum_smul_vecMulVec_isSymm Finset.univ _ seedVector
  · rw [symmCoordVec_sum_seedOuter, Matrix.mulVec_mulVec, veroneseSeedMatrix_mul_inv,
      Matrix.one_mulVec]

/-- A `3 × 3` real matrix `M` lies in the real linear span of the six rank-one anchor outer
products `{d_i d_iᵀ | i ∈ Fin 6}` if and only if `M` is symmetric. -/
theorem mem_span_seedOuter_iff_isSymm (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ∈ Submodule.span ℝ
        (Set.range fun i : Fin 6 ↦ Matrix.vecMulVec (seedVector i) (seedVector i)) ↔
      M.IsSymm := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨?_, fun hM ↦ ⟨veroneseSeedInvMatrix *ᵥ symmCoordVec M, sum_seedOuter_eq_of_isSymm hM⟩⟩
  rintro ⟨c, rfl⟩
  exact sum_smul_vecMulVec_isSymm Finset.univ c seedVector

/-- The six anchor rank-one outer products `Matrix.vecMulVec (seedVector i) (seedVector i)` span
`Matrix.symmMatrixSubmodule (Fin 3) ℝ`. -/
theorem span_seedOuter_eq_symmMatrixSubmodule :
    Submodule.span ℝ (Set.range fun i : Fin 6 ↦ Matrix.vecMulVec (seedVector i) (seedVector i)) =
      Matrix.symmMatrixSubmodule (Fin 3) ℝ := by
  ext M
  rw [mem_span_seedOuter_iff_isSymm, Matrix.mem_symmMatrixSubmodule_iff]

/-- Explicit `Module.Basis` of `Matrix.symmMatrixSubmodule (Fin 3) ℝ` formed by the six rank-one
anchor outer products `d_i d_iᵀ` (`i : Fin 6`). -/
noncomputable def seedOuterBasis :
    Module.Basis (Fin 6) ℝ (Matrix.symmMatrixSubmodule (Fin 3) ℝ) :=
  Module.Basis.mk
    (v := fun i : Fin 6 ↦
      ⟨Matrix.vecMulVec (seedVector i) (seedVector i),
        vecMulVec_mem_symmMatrixSubmodule (seedVector i)⟩)
    (seedOuter_linearIndependent.of_comp (Matrix.symmMatrixSubmodule (Fin 3) ℝ).subtype)
    (by
      intro M _
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨veroneseSeedInvMatrix *ᵥ symmCoordVec M.1, Subtype.ext ?_⟩
      simpa using sum_seedOuter_eq_of_isSymm M.2)

/-- Each basis element `seedOuterBasis i` has underlying symmetric matrix
`Matrix.vecMulVec (seedVector i) (seedVector i)`. -/
@[simp]
theorem seedOuterBasis_apply (i : Fin 6) :
    (seedOuterBasis i : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.vecMulVec (seedVector i) (seedVector i) := by
  simp [seedOuterBasis]

/-- Coordinate representation of any symmetric matrix `M ∈ Matrix.symmMatrixSubmodule (Fin 3) ℝ`
in `seedOuterBasis`. -/
theorem seedOuterBasis_repr_apply (M : Matrix.symmMatrixSubmodule (Fin 3) ℝ) (i : Fin 6) :
    seedOuterBasis.repr M i = (veroneseSeedInvMatrix *ᵥ symmCoordVec M.1) i := by
  have hsum :
      ∑ j : Fin 6, (veroneseSeedInvMatrix *ᵥ symmCoordVec M.1) j • seedOuterBasis j = M := by
    refine Subtype.ext ?_
    simpa [seedOuterBasis_apply] using sum_seedOuter_eq_of_isSymm M.2
  have hrepr :
      ∑ j : Fin 6, seedOuterBasis.repr M j • seedOuterBasis j = M :=
    seedOuterBasis.sum_repr M
  have hzero :
      ∑ j : Fin 6,
          (seedOuterBasis.repr M j - (veroneseSeedInvMatrix *ᵥ symmCoordVec M.1) j) •
            seedOuterBasis j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hrepr, hsum, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp seedOuterBasis.linearIndependent _ hzero i)

/-- **Six-vector absorbing anchor**: the six integer vectors `seedVector` and positive weights
`seedWeight` satisfy:
(i) `seedVector` is a pairwise nonparallel faithful path chain in `ℝ³`;
(ii) `∑ i : Fin 6, seedWeight i • (seedVector i)(seedVector i)ᵀ = I₃`; and
(iii) the six rank-one outer products `(seedVector i)(seedVector i)ᵀ` are linearly independent
and span `Matrix.symmMatrixSubmodule (Fin 3) ℝ`. -/
theorem seedAnchor_spec :
    (IsFaithfulPathChain seedVector ∧ IsPairwiseNonparallel seedVector) ∧
      (∑ i : Fin 6, seedWeight i • Matrix.vecMulVec (seedVector i) (seedVector i) = 1) ∧
      (LinearIndependent ℝ (fun i : Fin 6 ↦ Matrix.vecMulVec (seedVector i) (seedVector i)) ∧
        Submodule.span ℝ
            (Set.range fun i : Fin 6 ↦ Matrix.vecMulVec (seedVector i) (seedVector i)) =
          Matrix.symmMatrixSubmodule (Fin 3) ℝ) :=
  ⟨⟨isFaithfulPathChain_seedVector, isPairwiseNonparallel_seedVector⟩,
    sum_seedWeight_vecMulVec_seedVector,
    ⟨seedOuter_linearIndependent, span_seedOuter_eq_symmMatrixSubmodule⟩⟩

/-- For every `n ≥ 6`, the six-vector anchor `seedVector` extends to an integral, pairwise
nonparallel faithful path chain `d : Fin n → Fin 3 → ℝ` whose first six vectors coincide with
`seedVector`. -/
theorem exists_seedVector_extension {n : ℕ} (hn : 6 ≤ n) :
    ∃ d : Fin n → Fin 3 → ℝ,
      IsFaithfulPathChain d ∧
        IsPairwiseNonparallel d ∧
        IsIntegralChain d ∧
        ∀ i : Fin 6, d (Fin.castLE hn i) = seedVector i :=
  exists_integral_faithfulPathChain_extension_le hn
    isFaithfulPathChain_seedVector isPairwiseNonparallel_seedVector isIntegralChain_seedVector

end Papers.arxiv_2608_27227
