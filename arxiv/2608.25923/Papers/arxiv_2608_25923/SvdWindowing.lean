module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kułakowski, Ryszard Smarzewski,
   "Efficient tensor bases for pairwise comparisons", arXiv:2608.25923 (v1),
   https://arxiv.org/abs/2608.25923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25923.SaatyWindowing
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Singular Value Decomposition Windowing of Pairwise Comparison Matrices

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
dominant singular system $(\sigma_1, u_1, v_1)$ of a strictly positive matrix, the SVD consistent
projection $\mathcal{T}_{\mathcal{C}} M = u_1 \oslash u_1$, coincidence of
$\mathcal{T}_{\mathcal{C}}$ and $\mathcal{R}_{\mathcal{C}}$ on positive normal matrices, the
doubly stochastic projection collapse and counterexamples to the unconditioned equivalence and
row-stochastic $\mathcal{T}_{\mathcal{C}}$ collapse, the positive tensor supergroup
$\mathcal{G}_n$, the Eckart–Young–Mirsky best rank-one Frobenius approximation theorem, and the
composite factorizations $\mathcal{T}_{\mathcal{C}} M =
\mathcal{P}_{\mathcal{C}}(\mathcal{T}_{\mathcal{G}} M) =
\mathcal{R}_{\mathcal{C}}(\mathcal{T}_{\mathcal{G}} M)$ from Section 9 of Konrad Kułakowski and
Ryszard Smarzewski, *"Efficient tensor bases for pairwise comparisons"*, `arXiv:2608.25923v1`
(2026).

## Source correspondence

Corresponds to `smarzewski_tensor_art_v1.1_arxiv.tex`, Section 9:
- Equations `\label{eq:eq-8-1}`–`\label{eq:eq-8-2}` and Definition 9.1:
  `topSingularValue`, `topLeftSingularVec`, `topRightSingularVec`,
  `mulVec_topRightSingularVec`, `transpose_mulVec_topLeftSingularVec`,
  `mul_transpose_mulVec_topLeftSingularVec`, `transpose_mul_mulVec_topRightSingularVec`,
  `singularValues_one_lt_topSingularValue`, `svdProj`, `isConsistentMatrix_svdProj`,
  `IsPCMatrix.isConsistentMatrix_svdProj`.
- Example 9.1: `isStarNormal_iff_mul_transpose_eq`,
  `transpose_mulVec_eq_smul_of_isStarNormal`, `mul_transpose_mulVec_eq_sq_smul_of_isStarNormal`,
  `topLeftSingularVec_and_topSingularValue_of_isStarNormal`,
  `svdProj_eq_saatyProj_of_isStarNormal`, `IsPCMatrix.svdProj_eq_saatyProj_of_isStarNormal`.
- Example 9.2: `IsDoublyStochasticPos`,
  `saatyProj_and_svdProj_eq_ones_of_isDoublyStochasticPos`,
  `saatyProj_and_svdProj_eq_smul_ones_of_isDoublyStochasticPos`,
  `saatyProj_and_svdProj_transpose_ne_ones_of_not_isDoublyStochasticPos`,
  `errata_ex_8_3_iff_counterexample`, `errata_ex_8_3_svdProj_stochastic_ne_ones`.
- Supergroup $\mathcal{G}_n$ and Theorem 9.1 (Eckart–Young–Mirsky, lines 1695–1720):
  `IsPosTensorMatrix`, `tensorProd_mul_tensorProd`, `svdRankOneApprox`,
  `eckart_young_frobNormSq_isLeast`, `eckart_young_frobNorm_isLeast`, `tensorProj`,
  `frobNormSq_sub_tensorProj_eq_sum_singularValues_sq`,
  `frobNorm_sub_tensorProj_eq_sqrt_sum_singularValues_sq`,
  `frobNorm_sub_tensorProj_eq_sInf_posTensor`,
  `errata_thm_8_1_unsquared_frobNorm_counterexample`.
- Theorem 9.2, Lemma 9.1, Theorem 9.3: `pcProj_tensorProd_eq`, `svdProj_eq_pcProj_tensorProj`,
  `charpoly_tensorProd`, `det_tensorProd_sub_smul_one`, `saatyProj_tensorProd_eq`,
  `svdProj_tensorProd_eq`, `svdProj_tensorProd_eq_saatyProj_tensorProd`,
  `svdProj_eq_saatyProj_tensorProj`, `svdProj_eq_saatyProj_tensorProj_and_pcProj`.

## Formalization Notes

- Example 9.2 (`\label{exa:ex-8-3}`, lines 1673–1683): both sentences overstate the equivalence;
  $\mathcal{R}_{\mathcal{C}} M = \mathcal{R}_{\mathcal{C}}(M^T) = \mathcal{T}_{\mathcal{C}} M =
  \mathcal{T}_{\mathcal{C}}(M^T)$ holds on symmetric positive matrices without equaling
  $\alpha e \oslash e$ (`errata_ex_8_3_iff_counterexample`), while on positive row-stochastic
  non-doubly-stochastic $P$, $\mathcal{R}_{\mathcal{C}} P = e \oslash e$ holds without
  $\mathcal{T}_{\mathcal{C}} P = e \oslash e$ (`errata_ex_8_3_svdProj_stochastic_ne_ones`).
- Theorem 9.1 (line 1718): the residual formula omits the square root (or left-hand square),
  writing $\|M - \mathcal{T}_{\mathcal{G}} M\|_F = \sum_{k=2}^n \sigma_k^2$
  (`errata_thm_8_1_unsquared_frobNorm_counterexample`).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2608_25923

/-! ### Section 1: Dominant Singular System and SVD Projection $\mathcal{T}_{\mathcal{C}}$ -/

private lemma star_eq_transpose_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    star M = Mᵀ := by ext i j; simp

private lemma conjTranspose_eq_transpose_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Mᴴ = Mᵀ := by ext i j; simp

private lemma dotProduct_transpose_mulVec' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v w : Fin n → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ w) = (A *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_self_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext i
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp h
      i (Finset.mem_univ i))

private lemma isHermitian_transpose_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Mᵀ * M).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- For a strictly positive matrix $M > 0$ in a nonempty dimension $n$, $M M^T > 0$. -/
theorem isPosMatrix_mul_transpose {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsPosMatrix (M * Mᵀ) :=
  isPosMatrix_mul hM (isPosMatrix_transpose hM)

/-- For a strictly positive matrix $M > 0$ in a nonempty dimension $n$, $M^T M > 0$. -/
theorem isPosMatrix_transpose_mul {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsPosMatrix (Mᵀ * M) :=
  isPosMatrix_mul (isPosMatrix_transpose hM) hM

/-- The dominant singular value $\sigma_1(M) = \sqrt{\lambda_{\max}(M M^T)}$ of $M$. -/
noncomputable def topSingularValue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (Matrix.perronRoot (M * Mᵀ))

/-- Unfolded definition of `topSingularValue`. -/
theorem topSingularValue_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    topSingularValue M = Real.sqrt (Matrix.perronRoot (M * Mᵀ)) := by rfl

/-- The dominant unit left singular vector $u_1 = \mathrm{perronVec}(M M^T)$ of $M$. -/
noncomputable def topLeftSingularVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  Matrix.perronVec (M * Mᵀ)

/-- Unfolded definition of `topLeftSingularVec`. -/
theorem topLeftSingularVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    topLeftSingularVec M = Matrix.perronVec (M * Mᵀ) := by rfl

/-- Coordinate evaluation of `topLeftSingularVec`. -/
@[simp, grind =] theorem topLeftSingularVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    topLeftSingularVec M i = Matrix.perronVec (M * Mᵀ) i := by rfl

/-- The dominant unit right singular vector $v_1 = \sigma_1(M)^{-1} M^T u_1$ of $M$. -/
noncomputable def topRightSingularVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  (topSingularValue M)⁻¹ • (Mᵀ *ᵥ topLeftSingularVec M)

/-- Unfolded definition of `topRightSingularVec`. -/
theorem topRightSingularVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    topRightSingularVec M = (topSingularValue M)⁻¹ • (Mᵀ *ᵥ topLeftSingularVec M) := by rfl

/-- Coordinate evaluation of `topRightSingularVec`. -/
@[simp, grind =] theorem topRightSingularVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    topRightSingularVec M i = (topSingularValue M)⁻¹ * (Mᵀ *ᵥ topLeftSingularVec M) i := by rfl

/-- Nonnegativity of `topSingularValue`. -/
theorem topSingularValue_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ topSingularValue M := Real.sqrt_nonneg _

/-- For any strictly positive matrix $M > 0$ in a nonempty dimension $n$, $\sigma_1(M) > 0$. -/
theorem topSingularValue_pos {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : 0 < topSingularValue M :=
  Real.sqrt_pos.mpr (perronRoot_pos_of_isPosMatrix (isPosMatrix_mul_transpose hM))

/-- Squaring `topSingularValue` recovers $\mathrm{perronRoot}(M M^T)$. -/
theorem topSingularValue_sq {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : topSingularValue M ^ 2 = Matrix.perronRoot (M * Mᵀ) :=
  Real.sq_sqrt (perronRoot_pos_of_isPosMatrix (isPosMatrix_mul_transpose hM)).le

/-- For any strictly positive matrix $M > 0$ in a nonempty dimension $n$, $u_1 > 0$. -/
theorem isPosVec_topLeftSingularVec {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsPosVec (topLeftSingularVec M) :=
  isPosVec_perronVec (isPosMatrix_mul_transpose hM)

/-- The dominant left singular vector $u_1$ has unit norm: $\langle u_1, u_1 \rangle = 1$. -/
theorem topLeftSingularVec_dotProduct_self {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : topLeftSingularVec M ⬝ᵥ topLeftSingularVec M = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  exact Matrix.perronVec_dotProduct_self
    (isIrreducible_of_isPosMatrix (isPosMatrix_mul_transpose hM))

/-- For any strictly positive matrix $M > 0$ in a nonempty dimension $n$, $v_1 > 0$. -/
theorem isPosVec_topRightSingularVec {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsPosVec (topRightSingularVec M) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hMt := isPosMatrix_iff.mp (isPosMatrix_transpose hM)
  have hu := isPosVec_iff.mp (isPosVec_topLeftSingularVec hM)
  exact isPosVec_iff.mpr fun i ↦ mul_pos (inv_pos.mpr (topSingularValue_pos hM))
    (Finset.sum_pos (fun j _ ↦ mul_pos (hMt i j) (hu j)) Finset.univ_nonempty)

/-- First Gram eigenvector relation: $(M M^T) u_1 = \sigma_1^2 u_1$. -/
theorem mul_transpose_mulVec_topLeftSingularVec {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) :
    (M * Mᵀ) *ᵥ topLeftSingularVec M = topSingularValue M ^ 2 • topLeftSingularVec M := by
  rw [topLeftSingularVec_def, topSingularValue_sq hM]
  exact Matrix.mulVec_perronVec (isIrreducible_of_isPosMatrix (isPosMatrix_mul_transpose hM))

/-- Second singular vector relation: $M^T u_1 = \sigma_1 v_1$. -/
theorem transpose_mulVec_topLeftSingularVec {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) :
    Mᵀ *ᵥ topLeftSingularVec M = topSingularValue M • topRightSingularVec M := by
  rw [topRightSingularVec_def, smul_smul, mul_inv_cancel₀ (topSingularValue_pos hM).ne', one_smul]

/-- First singular vector relation: $M v_1 = \sigma_1 u_1$. -/
theorem mulVec_topRightSingularVec {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) :
    M *ᵥ topRightSingularVec M = topSingularValue M • topLeftSingularVec M := by
  have hσ := (topSingularValue_pos hM).ne'
  rw [topRightSingularVec_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    mul_transpose_mulVec_topLeftSingularVec hM, smul_smul]
  congr 1; field_simp [hσ]

/-- Second Gram eigenvector relation: $(M^T M) v_1 = \sigma_1^2 v_1$. -/
theorem transpose_mul_mulVec_topRightSingularVec {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) :
    (Mᵀ * M) *ᵥ topRightSingularVec M = topSingularValue M ^ 2 • topRightSingularVec M := by
  rw [← Matrix.mulVec_mulVec, mulVec_topRightSingularVec hM, Matrix.mulVec_smul,
    transpose_mulVec_topLeftSingularVec hM, smul_smul, ← sq]

/-- The dominant right singular vector $v_1$ has unit norm: $\langle v_1, v_1 \rangle = 1$. -/
theorem topRightSingularVec_dotProduct_self {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : topRightSingularVec M ⬝ᵥ topRightSingularVec M = 1 := by
  have hσ := (topSingularValue_pos hM).ne'
  have h1 : (Mᵀ *ᵥ topLeftSingularVec M) ⬝ᵥ (Mᵀ *ᵥ topLeftSingularVec M) =
      topSingularValue M ^ 2 := by
    rw [dotProduct_transpose_mulVec', Matrix.mulVec_mulVec,
      mul_transpose_mulVec_topLeftSingularVec hM, smul_dotProduct,
      topLeftSingularVec_dotProduct_self hM, smul_eq_mul, mul_one]
  rw [topRightSingularVec_def, dotProduct_smul, smul_dotProduct, h1, smul_eq_mul, smul_eq_mul]
  field_simp [hσ]

/-- For a strictly positive matrix $M > 0$, $M^T M$ and $M M^T$ have the same Perron root. -/
theorem perronRoot_transpose_mul_eq {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : Matrix.perronRoot (Mᵀ * M) = Matrix.perronRoot (M * Mᵀ) := by
  have hpair : IsPerronPair (Mᵀ * M) (topSingularValue M ^ 2) (topRightSingularVec M) :=
    (isPerronPair_def _ _ _).mpr ⟨sq_pos_of_pos (topSingularValue_pos hM),
      isPosVec_topRightSingularVec hM, transpose_mul_mulVec_topRightSingularVec hM⟩
  rw [← (eq_perronRoot_and_exists_pos_smul_of_isPerronPair (isPosMatrix_transpose_mul hM) hpair).1,
    topSingularValue_sq hM]

/-- The dominant right singular vector $v_1$ coincides with $\mathrm{perronVec}(M^T M)$. -/
theorem topRightSingularVec_eq_perronVec {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : topRightSingularVec M = Matrix.perronVec (Mᵀ * M) := by
  have heig : (Mᵀ * M) *ᵥ topRightSingularVec M =
      Matrix.perronRoot (Mᵀ * M) • topRightSingularVec M := by
    rw [perronRoot_transpose_mul_eq hM, ← topSingularValue_sq hM]
    exact transpose_mul_mulVec_topRightSingularVec hM
  exact Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm
    (isIrreducible_of_isPosMatrix (isPosMatrix_transpose_mul hM))
    (fun i ↦ (isPosVec_iff.mp (isPosVec_topRightSingularVec hM) i).le)
    (topRightSingularVec_dotProduct_self hM) heig

private lemma sq_singularValues_eq_eigenvalues₀_transpose_mul {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin (Fintype.card (Fin n))) :
    (Matrix.toEuclideanLin M).singularValues (k : ℕ) ^ 2 =
      (isHermitian_transpose_mul M).eigenvalues₀ k := by
  let hH := isHermitian_transpose_mul M
  let hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hsym.eigenvectorBasis finrank_euclideanSpace
  have he : ∀ i : Fin (Fintype.card (Fin n)),
      (LinearMap.adjoint (Matrix.toEuclideanLin M) ∘ₗ Matrix.toEuclideanLin M) (b i) =
        (hH.eigenvalues₀ i : ℝ) • b i := by
    intro i
    have hadj : LinearMap.adjoint (Matrix.toEuclideanLin M) ∘ₗ Matrix.toEuclideanLin M =
        Matrix.toEuclideanLin (Mᵀ * M) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_real]
      ext x j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hadj]
    exact hsym.apply_eigenvectorBasis finrank_euclideanSpace i
  exact LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (Matrix.toEuclideanLin M) b hH.eigenvalues₀_antitone he k

/-- Bridge identifying `topSingularValue M` with `(Matrix.toEuclideanLin M).singularValues 0`. -/
theorem topSingularValue_eq_singularValues_zero {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    topSingularValue M = (Matrix.toEuclideanLin M).singularValues 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  let hH := isHermitian_transpose_mul M
  have hsq : (Matrix.toEuclideanLin M).singularValues 0 ^ 2 = topSingularValue M ^ 2 := by
    have h0 := sq_singularValues_eq_eigenvalues₀_transpose_mul M ⟨0, Fintype.card_pos⟩
    rw [h0, hH.eigenvalues₀_zero_eq_perronRoot
      (fun i j ↦ (isPosMatrix_iff.mp (isPosMatrix_transpose_mul hM) i j).le),
      perronRoot_transpose_mul_eq hM, topSingularValue_sq hM]
  have h1 := topSingularValue_nonneg M
  have h2 := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin M) 0
  nlinarith

/-- Bridge identifying `topSingularValue M` with `Matrix.OrderedSVD.singVal M 0`. -/
theorem topSingularValue_eq_singVal_zero {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    topSingularValue M = Matrix.OrderedSVD.singVal M ⟨0, by simp [NeZero.pos n]⟩ := by
  rw [Matrix.OrderedSVD.singVal_def]; exact topSingularValue_eq_singularValues_zero hM

/-- Strict spectral gap $\sigma_1(M) > \sigma_2(M)$ for every strictly positive matrix $M > 0$ of
order $n = m + 2 \ge 2$, following from Perron's theorem applied to $M^T M > 0$. -/
theorem singularValues_one_lt_topSingularValue {m : ℕ}
    {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hM : IsPosMatrix M) :
    (Matrix.toEuclideanLin M).singularValues 1 < topSingularValue M := by
  let hH := isHermitian_transpose_mul M
  have hsq1 := sq_singularValues_eq_eigenvalues₀_transpose_mul M ⟨1, by simp⟩
  have hlt : (Matrix.toEuclideanLin M).singularValues 1 ^ 2 < topSingularValue M ^ 2 := by
    rw [hsq1, topSingularValue_sq hM, ← perronRoot_transpose_mul_eq hM]
    exact hH.eigenvalues₀_lt_perronRoot_of_isIrreducible
      (isIrreducible_of_isPosMatrix (isPosMatrix_transpose_mul hM)) (by simp)
  have h1 := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin M) 1
  have h2 := topSingularValue_nonneg M
  nlinarith

/-- The SVD consistent projection $\mathcal{T}_{\mathcal{C}} M = u_1 \oslash u_1$ onto
$\mathcal{C}_n$. -/
noncomputable def svdProj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  tensorQuot (topLeftSingularVec M)

/-- Unfolded definition of `svdProj`. -/
theorem svdProj_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    svdProj M = tensorQuot (topLeftSingularVec M) := by rfl

/-- Entrywise evaluation of `svdProj`. -/
@[simp, grind =] theorem svdProj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    svdProj M i j = topLeftSingularVec M i / topLeftSingularVec M j := by
  rw [svdProj_def, tensorQuot_apply]

/-- The SVD projection $\mathcal{T}_{\mathcal{C}} M$ equals $\mathcal{R}_{\mathcal{C}}(M M^T)$. -/
theorem svdProj_eq_saatyProj_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    svdProj M = saatyProj (M * Mᵀ) := by
  rw [svdProj_def, saatyProj_def, topLeftSingularVec_def]

/-- The SVD projection $\mathcal{T}_{\mathcal{C}} M$ equals $u \oslash u$ for any Perron pair
$(\lambda, u)$ of $M M^T$. -/
theorem svdProj_eq_tensorQuot_of_mul_transpose_eigenvector {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) {lam : ℝ} {u : Fin n → ℝ}
    (h : IsPerronPair (M * Mᵀ) lam u) :
    svdProj M = tensorQuot u := by
  rw [svdProj_eq_saatyProj_mul_transpose]
  exact saatyProj_eq_tensorQuot_of_isPerronPair (isPosMatrix_mul_transpose hM) h

/-- For every strictly positive matrix $M > 0$, $\mathcal{T}_{\mathcal{C}} M \in \mathcal{C}_n$. -/
theorem isConsistentMatrix_svdProj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsConsistentMatrix (svdProj M) := by
  have hMMt : IsPosMatrix (M * Mᵀ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact isPosMatrix_iff.mpr fun i ↦ Fin.elim0 i
    · have : NeZero n := ⟨hn.ne'⟩; exact isPosMatrix_mul_transpose hM
  rw [svdProj_eq_saatyProj_mul_transpose]
  exact isConsistentMatrix_saatyProj hMMt

/-- For every PC matrix $M \in \mathcal{M}_n$, $\mathcal{T}_{\mathcal{C}} M \in \mathcal{C}_n$. -/
theorem IsPCMatrix.isConsistentMatrix_svdProj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPCMatrix M) : IsConsistentMatrix (svdProj M) :=
  Papers.arxiv_2608_25923.isConsistentMatrix_svdProj hM.isPosMatrix

/-! ### Section 2: Normal Positive Matrices (Example 9.1) -/

/-- A real square matrix $M$ satisfies `IsStarNormal M` if and only if $M M^T = M^T M$. -/
theorem isStarNormal_iff_mul_transpose_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsStarNormal M ↔ M * Mᵀ = Mᵀ * M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_⟩⟩
  · have hc := h.star_comm_self
    rw [Commute, SemiconjBy, star_eq_transpose_real] at hc; exact hc.symm
  · rw [Commute, SemiconjBy, star_eq_transpose_real]; exact h.symm

/-- For a real normal matrix $M$, any real eigenvector $u$ with $M u = \lambda u$ satisfies
$M^T u = \lambda u$. -/
theorem transpose_mulVec_eq_smul_of_isStarNormal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    [IsStarNormal M] {lam : ℝ} {u : Fin n → ℝ} (hu : M *ᵥ u = lam • u) :
    Mᵀ *ᵥ u = lam • u := by
  have hnorm : M * Mᵀ = Mᵀ * M := (isStarNormal_iff_mul_transpose_eq M).mp ‹_›
  have h1 : (Mᵀ *ᵥ u) ⬝ᵥ (Mᵀ *ᵥ u) = lam ^ 2 * (u ⬝ᵥ u) := by
    rw [dotProduct_transpose_mulVec', Matrix.mulVec_mulVec, hnorm, ← Matrix.mulVec_mulVec, hu,
      ← dotProduct_transpose_mulVec', Matrix.transpose_transpose, hu, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have h2 : (Mᵀ *ᵥ u) ⬝ᵥ u = lam * (u ⬝ᵥ u) := by
    rw [dotProduct_comm, dotProduct_transpose_mulVec', hu, smul_dotProduct, smul_eq_mul,
      dotProduct_comm]
  have hdiff : (Mᵀ *ᵥ u - lam • u) ⬝ᵥ (Mᵀ *ᵥ u - lam • u) = 0 := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm u (Mᵀ *ᵥ u), h1, h2]; ring
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp hdiff)

/-- For a real normal matrix $M$, any real eigenvector $u$ with $M u = \lambda u$ satisfies
$(M M^T) u = \lambda^2 u$. -/
theorem mul_transpose_mulVec_eq_sq_smul_of_isStarNormal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    [IsStarNormal M] {lam : ℝ} {u : Fin n → ℝ} (hu : M *ᵥ u = lam • u) :
    (M * Mᵀ) *ᵥ u = lam ^ 2 • u := by
  rw [← Matrix.mulVec_mulVec, transpose_mulVec_eq_smul_of_isStarNormal hu, Matrix.mulVec_smul, hu,
    smul_smul, ← sq]

/-- On a strictly positive normal matrix $M$, $u_1$ and $\sigma_1$ coincide with the Perron
eigenvector and Perron root of $M$. -/
theorem topLeftSingularVec_and_topSingularValue_of_isStarNormal {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) [IsStarNormal M] :
    topLeftSingularVec M = Matrix.perronVec M ∧ topSingularValue M = Matrix.perronRoot M := by
  obtain ⟨hlam, hx_pos, heig⟩ := (isPerronPair_def _ _ _).mp (isPerronPair_perronRoot_perronVec hM)
  have hpair : IsPerronPair (M * Mᵀ) (Matrix.perronRoot M ^ 2) (Matrix.perronVec M) :=
    (isPerronPair_def _ _ _).mpr ⟨sq_pos_of_pos hlam, hx_pos,
      mul_transpose_mulVec_eq_sq_smul_of_isStarNormal heig⟩
  obtain ⟨hroot_eq, c, hc_pos, hvec_eq⟩ :=
    eq_perronRoot_and_exists_pos_smul_of_isPerronPair (isPosMatrix_mul_transpose hM) hpair
  have hσ : topSingularValue M = Matrix.perronRoot M := by
    rw [topSingularValue_def, ← hroot_eq, Real.sqrt_sq hlam.le]
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hnorm1 := Matrix.perronVec_dotProduct_self (isIrreducible_of_isPosMatrix hM)
  have hnorm2 := topLeftSingularVec_dotProduct_self hM
  rw [← topLeftSingularVec_def] at hvec_eq
  have hc_sq : c ^ 2 = 1 := by
    have hdot := congrArg (fun v ↦ v ⬝ᵥ v) hvec_eq
    rw [hnorm1, dotProduct_smul, smul_dotProduct, hnorm2, smul_eq_mul, smul_eq_mul] at hdot
    linarith
  have hc1 : c = 1 := by nlinarith
  exact ⟨by rw [hvec_eq, hc1, one_smul], hσ⟩

/-- For every strictly positive normal matrix $M$, $\mathcal{T}_{\mathcal{C}} M =
\mathcal{R}_{\mathcal{C}} M$. -/
theorem svdProj_eq_saatyProj_of_isStarNormal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) [IsStarNormal M] : svdProj M = saatyProj M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    rw [svdProj_def, saatyProj_def, (topLeftSingularVec_and_topSingularValue_of_isStarNormal hM).1]

/-- For every normal PC matrix $M \in \mathcal{M}_n$, $\mathcal{T}_{\mathcal{C}} M =
\mathcal{R}_{\mathcal{C}} M$. -/
theorem IsPCMatrix.svdProj_eq_saatyProj_of_isStarNormal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPCMatrix M) [IsStarNormal M] : svdProj M = saatyProj M :=
  Papers.arxiv_2608_25923.svdProj_eq_saatyProj_of_isStarNormal hM.isPosMatrix

/-! ### Section 3: Doubly Stochastic Positive Matrices (Example 9.2) and Errata #5 -/

/-- A matrix $P \in \mathbb{R}^{n \times n}$ is strictly positive doubly stochastic if $P > 0$ and
$P \in \mathrm{doublyStochastic}\ \mathbb{R}\ (\mathrm{Fin}\ n)$. -/
def IsDoublyStochasticPos {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPosMatrix P ∧ P ∈ doublyStochastic ℝ (Fin n)

/-- Unfolded definition of `IsDoublyStochasticPos`. -/
theorem isDoublyStochasticPos_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    IsDoublyStochasticPos P ↔ IsPosMatrix P ∧ P ∈ doublyStochastic ℝ (Fin n) := Iff.rfl

/-- Characterization of `IsDoublyStochasticPos` via positivity and unit row/column sums. -/
@[simp, grind =] theorem isDoublyStochasticPos_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    IsDoublyStochasticPos P ↔
      IsPosMatrix P ∧ (∀ i, ∑ j, P i j = 1) ∧ ∀ j, ∑ i, P i j = 1 := by
  rw [isDoublyStochasticPos_def, mem_doublyStochastic_iff_sum]
  exact ⟨fun ⟨hpos, _, hr, hc⟩ ↦ ⟨hpos, hr, hc⟩,
    fun ⟨hpos, hr, hc⟩ ↦ ⟨hpos, fun i j ↦ (isPosMatrix_iff.mp hpos i j).le, hr, hc⟩⟩

/-- Every strictly positive doubly stochastic matrix is entrywise strictly positive. -/
theorem IsDoublyStochasticPos.isPosMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDoublyStochasticPos P) : IsPosMatrix P :=
  ((isDoublyStochasticPos_def P).mp hP).1

/-- Every strictly positive doubly stochastic matrix belongs to `doublyStochastic`. -/
theorem IsDoublyStochasticPos.mem_doublyStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDoublyStochasticPos P) : P ∈ doublyStochastic ℝ (Fin n) :=
  ((isDoublyStochasticPos_def P).mp hP).2

/-- Every strictly positive doubly stochastic matrix is strictly positive row-stochastic. -/
theorem IsDoublyStochasticPos.isRowStochasticPos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDoublyStochasticPos P) : IsRowStochasticPos P :=
  (isRowStochasticPos_def P).mpr
    ⟨hP.isPosMatrix,
      (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
        hP.mem_doublyStochastic).1⟩

/-- The transpose of a strictly positive doubly stochastic matrix is doubly stochastic. -/
theorem IsDoublyStochasticPos.transpose {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDoublyStochasticPos P) : IsDoublyStochasticPos Pᵀ :=
  (isDoublyStochasticPos_def _).mpr
    ⟨isPosMatrix_transpose hP.isPosMatrix,
      transpose_mem_doublyStochastic_iff.mpr hP.mem_doublyStochastic⟩

/-- Every strictly positive doubly stochastic matrix $P$ satisfies $P e = e$. -/
theorem IsDoublyStochasticPos.mulVec_onesVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDoublyStochasticPos P) : P *ᵥ onesVec n = onesVec n :=
  mulVec_onesVec_of_isRowStochasticPos hP.isRowStochasticPos

/-- The transpose of a strictly positive doubly stochastic matrix $P$ satisfies $P^T e = e$. -/
theorem IsDoublyStochasticPos.transpose_mulVec_onesVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDoublyStochasticPos P) : Pᵀ *ᵥ onesVec n = onesVec n :=
  hP.transpose.mulVec_onesVec

/-- On every strictly positive doubly stochastic matrix $P$ ($n \ge 1$), all four projections
$\mathcal{R}_{\mathcal{C}} P$, $\mathcal{R}_{\mathcal{C}}(P^T)$, $\mathcal{T}_{\mathcal{C}} P$,
and $\mathcal{T}_{\mathcal{C}}(P^T)$ equal $e \oslash e$. -/
theorem saatyProj_and_svdProj_eq_ones_of_isDoublyStochasticPos {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsDoublyStochasticPos P) :
    saatyProj P = tensorQuot (onesVec n) ∧
      saatyProj Pᵀ = tensorQuot (onesVec n) ∧
      svdProj P = tensorQuot (onesVec n) ∧
      svdProj Pᵀ = tensorQuot (onesVec n) := by
  have hPe := hP.mulVec_onesVec
  have hPte := hP.transpose_mulVec_onesVec
  have hPPt : IsPerronPair (P * Pᵀ) 1 (onesVec n) :=
    (isPerronPair_def _ _ _).mpr ⟨zero_lt_one, isPosVec_onesVec n, by
      rw [← Matrix.mulVec_mulVec, hPte, hPe, one_smul]⟩
  have hPtP : IsPerronPair (Pᵀ * P) 1 (onesVec n) :=
    (isPerronPair_def _ _ _).mpr ⟨zero_lt_one, isPosVec_onesVec n, by
      rw [← Matrix.mulVec_mulVec, hPe, hPte, one_smul]⟩
  refine ⟨saatyProj_eq_ones_of_isRowStochasticPos hP.isRowStochasticPos,
    saatyProj_eq_ones_of_isRowStochasticPos hP.transpose.isRowStochasticPos,
    svdProj_eq_tensorQuot_of_mul_transpose_eigenvector hP.isPosMatrix hPPt, ?_⟩
  have hPt_eq : svdProj Pᵀ = saatyProj (Pᵀ * P) := by
    rw [svdProj_eq_saatyProj_mul_transpose, Matrix.transpose_transpose]
  rw [hPt_eq]
  exact saatyProj_eq_tensorQuot_of_isPerronPair (isPosMatrix_transpose_mul hP.isPosMatrix) hPtP

/-- Scaled version with $(\alpha e) \oslash (\alpha e)$ for any $\alpha > 0$. -/
theorem saatyProj_and_svdProj_eq_smul_ones_of_isDoublyStochasticPos {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsDoublyStochasticPos P) {α : ℝ} (hα : 0 < α) :
    saatyProj P = tensorQuot (α • onesVec n) ∧
      saatyProj Pᵀ = tensorQuot (α • onesVec n) ∧
      svdProj P = tensorQuot (α • onesVec n) ∧
      svdProj Pᵀ = tensorQuot (α • onesVec n) := by
  rw [tensorQuot_smul hα.ne']
  exact saatyProj_and_svdProj_eq_ones_of_isDoublyStochasticPos hP

/-- If $P > 0$ is row-stochastic but not doubly stochastic, then $\mathcal{R}_{\mathcal{C}} P =
e \oslash e$ while $\mathcal{R}_{\mathcal{C}}(P^T) \neq (\alpha e) \oslash (\alpha e)$ and
$\mathcal{T}_{\mathcal{C}}(P^T) \neq (\alpha e) \oslash (\alpha e)$ for every $\alpha > 0$. -/
theorem saatyProj_and_svdProj_transpose_ne_ones_of_not_isDoublyStochasticPos {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsRowStochasticPos P)
    (hnot : ¬ IsDoublyStochasticPos P) :
    saatyProj P = tensorQuot (onesVec n) ∧
      ∀ α : ℝ, 0 < α →
        saatyProj Pᵀ ≠ tensorQuot (α • onesVec n) ∧
          svdProj Pᵀ ≠ tensorQuot (α • onesVec n) := by
  have hPe : P *ᵥ onesVec n = onesVec n := mulVec_onesVec_of_isRowStochasticPos hP
  have hPte_ne : Pᵀ *ᵥ onesVec n ≠ onesVec n := by
    intro hPte
    apply hnot
    rw [isDoublyStochasticPos_iff]
    refine ⟨hP.isPosMatrix, (isRowStochasticPos_iff.mp hP).2, fun j ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct, onesVec_apply] using congrFun hPte j
  refine ⟨saatyProj_eq_ones_of_isRowStochasticPos hP, fun α hα ↦ ?_⟩
  rw [tensorQuot_smul hα.ne']
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [saatyProj_def] at h1
    obtain ⟨c, hc, hvec⟩ := exists_pos_smul_eq_of_tensorQuot_eq
      (isPosVec_onesVec n) (isPosVec_perronVec (isPosMatrix_transpose hP.isPosMatrix)) h1.symm
    have hvec' : Matrix.perronVec Pᵀ = c • onesVec n := funext hvec
    have hroot : Matrix.perronRoot Pᵀ = 1 := by
      rw [perronRoot_transpose_eq_of_isPosMatrix hP.isPosMatrix,
        perronRoot_eq_one_of_isRowStochasticPos hP]
    have heig := Matrix.mulVec_perronVec
      (isIrreducible_of_isPosMatrix (isPosMatrix_transpose hP.isPosMatrix))
    rw [hvec', hroot, one_smul, Matrix.mulVec_smul] at heig
    exact hPte_ne (smul_right_injective _ hc.ne' heig)
  · rw [svdProj_def] at h2
    obtain ⟨c, hc, hvec⟩ := exists_pos_smul_eq_of_tensorQuot_eq
      (isPosVec_onesVec n) (isPosVec_topLeftSingularVec (isPosMatrix_transpose hP.isPosMatrix))
      h2.symm
    have hvec' : topLeftSingularVec Pᵀ = c • onesVec n := funext hvec
    have heig := mul_transpose_mulVec_topLeftSingularVec (isPosMatrix_transpose hP.isPosMatrix)
    rw [Matrix.transpose_transpose, hvec', Matrix.mulVec_smul,
      smul_comm (topSingularValue Pᵀ ^ 2) c] at heig
    have heig' : (Pᵀ * P) *ᵥ onesVec n = topSingularValue Pᵀ ^ 2 • onesVec n :=
      smul_right_injective _ hc.ne' heig
    have hPte_eq : (Pᵀ * P) *ᵥ onesVec n = Pᵀ *ᵥ onesVec n := by
      rw [← Matrix.mulVec_mulVec, hPe]
    have hdot := congrArg (fun v ↦ onesVec n ⬝ᵥ v) heig'
    rw [hPte_eq, dotProduct_transpose_mulVec', hPe, dotProduct_smul, smul_eq_mul] at hdot
    have he_pos := dotProduct_pos_of_isPosVec (isPosVec_onesVec n) (isPosVec_onesVec n)
    have hσ1 : topSingularValue Pᵀ ^ 2 = 1 := mul_left_cancel₀ he_pos.ne' (by linarith)
    rw [hPte_eq, hσ1, one_smul] at heig'
    exact hPte_ne heig'

/-- Errata #5a counterexample (`\label{exa:ex-8-3}`, first sentence): the symmetric positive matrix
$M = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$ satisfies
$\mathcal{R}_{\mathcal{C}} M = \mathcal{R}_{\mathcal{C}}(M^T) = \mathcal{T}_{\mathcal{C}} M =
\mathcal{T}_{\mathcal{C}}(M^T)$,
  yet none equals $(\alpha e) \oslash (\alpha e)$ for $\alpha > 0$. -/
theorem errata_ex_8_3_iff_counterexample :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      IsPosMatrix M ∧ IsStarNormal M ∧
      saatyProj M = saatyProj Mᵀ ∧
      saatyProj Mᵀ = svdProj M ∧
      svdProj M = svdProj Mᵀ ∧
      ∀ α : ℝ, 0 < α → saatyProj M ≠ tensorQuot (α • onesVec 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 1]
  have hM_pos : IsPosMatrix M :=
    isPosMatrix_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M]
  have hMt : Mᵀ = M := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
  have hnorm : IsStarNormal M := (isStarNormal_iff_mul_transpose_eq M).mpr (by rw [hMt])
  have hsvd : svdProj M = saatyProj M := svdProj_eq_saatyProj_of_isStarNormal hM_pos
  refine ⟨M, hM_pos, hnorm, by rw [hMt], by rw [hMt, hsvd], by rw [hMt], fun α hα heq ↦ ?_⟩
  rw [tensorQuot_smul hα.ne', saatyProj_def] at heq
  obtain ⟨c, hc, hvec⟩ := exists_pos_smul_eq_of_tensorQuot_eq
    (isPosVec_onesVec 2) (isPosVec_perronVec hM_pos) heq.symm
  have hvec' : Matrix.perronVec M = c • onesVec 2 := funext hvec
  have heig := Matrix.mulVec_perronVec (isIrreducible_of_isPosMatrix hM_pos)
  rw [hvec', Matrix.mulVec_smul, smul_comm (Matrix.perronRoot M) c] at heig
  have heig' : M *ᵥ onesVec 2 = Matrix.perronRoot M • onesVec 2 :=
    smul_right_injective _ hc.ne' heig
  have h0 := congrFun heig' 0; have h1 := congrFun heig' 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, onesVec_apply, Pi.smul_apply,
    smul_eq_mul] at h0 h1
  norm_num [M] at h0 h1; linarith

/-- Errata #5b counterexample (`\label{exa:ex-8-3}`, second sentence): for
$P = \bigl(\begin{smallmatrix} 1/2 & 1/2 \\ 1/4 & 3/4 \end{smallmatrix}\bigr)$, $P$ is positive
row-stochastic and not doubly stochastic, $\mathcal{R}_{\mathcal{C}} P = e \oslash e$, and
$\mathcal{T}_{\mathcal{C}} P \neq e \oslash e$. -/
theorem errata_ex_8_3_svdProj_stochastic_ne_ones :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      IsRowStochasticPos P ∧ ¬ IsDoublyStochasticPos P ∧
      saatyProj P = tensorQuot (onesVec 2) ∧
      svdProj P ≠ tensorQuot (onesVec 2) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), (1 / 2 : ℝ); (1 / 4 : ℝ), (3 / 4 : ℝ)]
  have hP_row : IsRowStochasticPos P := by
    rw [isRowStochasticPos_iff, isPosMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P]
    · fin_cases i <;> simp only [Fin.sum_univ_two] <;> norm_num [P]
  have hP_not_ds : ¬ IsDoublyStochasticPos P := by
    intro hds
    have hcol0 := (isDoublyStochasticPos_iff.mp hds).2.2 0
    simp only [Fin.sum_univ_two] at hcol0; norm_num [P] at hcol0
  refine ⟨P, hP_row, hP_not_ds, saatyProj_eq_ones_of_isRowStochasticPos hP_row, fun heq ↦ ?_⟩
  rw [svdProj_def] at heq
  obtain ⟨c, hc, hvec⟩ := exists_pos_smul_eq_of_tensorQuot_eq
    (isPosVec_onesVec 2) (isPosVec_topLeftSingularVec hP_row.isPosMatrix) heq.symm
  have hvec' : topLeftSingularVec P = c • onesVec 2 := funext hvec
  have heig := mul_transpose_mulVec_topLeftSingularVec hP_row.isPosMatrix
  rw [hvec', Matrix.mulVec_smul, smul_comm (topSingularValue P ^ 2) c] at heig
  have heig' : (P * Pᵀ) *ᵥ onesVec 2 = topSingularValue P ^ 2 • onesVec 2 :=
    smul_right_injective _ hc.ne' heig
  have h0 := congrFun heig' 0; have h1 := congrFun heig' 1
  simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Fin.sum_univ_two, onesVec_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
  norm_num [P] at h0 h1; linarith

/-! ### Section 4: Positive Tensor Supergroup $\mathcal{G}_n$, Eckart–Young–Mirsky, and Errata #6 -/

/-- A matrix $G \in \mathbb{R}^{n \times n}$ belongs to the positive tensor supergroup
$\mathcal{G}_n$ if $G = x \otimes y = x y^T$ for some strictly positive vectors $x, y > 0$. -/
def IsPosTensorMatrix {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ x y : Fin n → ℝ, IsPosVec x ∧ IsPosVec y ∧ G = tensorProd x y

/-- Unfolded definition of `IsPosTensorMatrix`. -/
theorem isPosTensorMatrix_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    IsPosTensorMatrix G ↔ ∃ x y : Fin n → ℝ, IsPosVec x ∧ IsPosVec y ∧ G = tensorProd x y :=
  Iff.rfl

/-- Characterization of `IsPosTensorMatrix`. -/
@[simp, grind =] theorem isPosTensorMatrix_iff {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} :
    IsPosTensorMatrix G ↔ ∃ x y : Fin n → ℝ, IsPosVec x ∧ IsPosVec y ∧ G = tensorProd x y :=
  Iff.rfl

/-- The tensor product $x \otimes y$ of two strictly positive vectors is strictly positive. -/
theorem isPosMatrix_tensorProd {n : ℕ} {x y : Fin n → ℝ} (hx : IsPosVec x) (hy : IsPosVec y) :
    IsPosMatrix (tensorProd x y) := by
  rw [isPosMatrix_iff]
  intro i j
  rw [tensorProd_apply]
  exact mul_pos (isPosVec_iff.mp hx i) (isPosVec_iff.mp hy j)

/-- Every matrix in $\mathcal{G}_n$ is entrywise strictly positive. -/
theorem IsPosTensorMatrix.isPosMatrix {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsPosTensorMatrix G) : IsPosMatrix G := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hG; exact isPosMatrix_tensorProd hx hy

/-- Every consistent matrix $C \in \mathcal{C}_n$ belongs to $\mathcal{G}_n$. -/
theorem isPosTensorMatrix_of_isConsistentMatrix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsConsistentMatrix C) : IsPosTensorMatrix C := by
  obtain ⟨x, hx, rfl⟩ := isConsistentMatrix_iff_exists_tensorQuot.mp hC
  refine ⟨x, vecHadamardInv x, hx, isPosVec_iff.mpr fun i ↦ ?_,
    tensorQuot_eq_tensorProd_vecHadamardInv x⟩
  rw [vecHadamardInv_apply]
  exact inv_pos.mpr (isPosVec_iff.mp hx i)

/-- Matrix multiplication law on tensor products: $(x \otimes y)(z \otimes w) =
\langle y, z \rangle (x \otimes w)$. -/
theorem tensorProd_mul_tensorProd {n : ℕ} (x y z w : Fin n → ℝ) :
    tensorProd x y * tensorProd z w = (y ⬝ᵥ z) • tensorProd x w := by
  ext i j
  simp only [Matrix.mul_apply, tensorProd_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Transposition law on tensor products: $(x \otimes y)^T = y \otimes x$. -/
theorem transpose_tensorProd {n : ℕ} (x y : Fin n → ℝ) :
    (tensorProd x y)ᵀ = tensorProd y x := by ext i j; simp [mul_comm]

/-- Hadamard product law on tensor products: $(x \otimes y) \cdot (z \otimes w) =
(x \cdot z) \otimes (y \cdot w)$. -/
theorem hadamardMul_tensorProd {n : ℕ} (x y z w : Fin n → ℝ) :
    hadamardMul (tensorProd x y) (tensorProd z w) =
      tensorProd (fun i ↦ x i * z i) (fun j ↦ y j * w j) := by
  ext i j; simp only [hadamardMul_apply, tensorProd_apply]; ring

/-- The supergroup $\mathcal{G}_n$ is closed under the Hadamard product. -/
theorem IsPosTensorMatrix.hadamardMul {n : ℕ} {G H : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsPosTensorMatrix G) (hH : IsPosTensorMatrix H) :
    IsPosTensorMatrix (hadamardMul G H) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hG; obtain ⟨z, w, hz, hw, rfl⟩ := hH
  exact ⟨fun i ↦ x i * z i, fun j ↦ y j * w j,
    isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp hx i) (isPosVec_iff.mp hz i),
    isPosVec_iff.mpr fun j ↦ mul_pos (isPosVec_iff.mp hy j) (isPosVec_iff.mp hw j),
    hadamardMul_tensorProd x y z w⟩

/-- The supergroup $\mathcal{G}_n$ is closed under the Hadamard inverse. -/
theorem IsPosTensorMatrix.hadamardInv {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsPosTensorMatrix G) : IsPosTensorMatrix (hadamardInv G) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hG
  refine ⟨vecHadamardInv x, vecHadamardInv y,
    isPosVec_iff.mpr fun i ↦ ?_, isPosVec_iff.mpr fun j ↦ ?_, ?_⟩
  · rw [vecHadamardInv_apply]; exact inv_pos.mpr (isPosVec_iff.mp hx i)
  · rw [vecHadamardInv_apply]; exact inv_pos.mpr (isPosVec_iff.mp hy j)
  · ext i j; simp only [hadamardInv_apply, tensorProd_apply, vecHadamardInv_apply, mul_inv]

/-- Rank-one truncated SVD approximation $\mathrm{truncSVD}\ M\ 1$ for an arbitrary matrix
$M \in \mathbb{R}^{(m + 1) \times (m + 1)}$. -/
noncomputable def svdRankOneApprox {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.OrderedSVD.truncSVD M 1

/-- Unfolded definition of `svdRankOneApprox`. -/
theorem svdRankOneApprox_def {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    svdRankOneApprox M = Matrix.OrderedSVD.truncSVD M 1 := by rfl

/-- The rank of `svdRankOneApprox M` is at most $1$. -/
theorem rank_svdRankOneApprox_le {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (svdRankOneApprox M).rank ≤ 1 :=
  Matrix.OrderedSVD.rank_truncSVD_le M 1

private lemma frobNormSq_eq_frobenius_norm_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq X = (open scoped Matrix.Norms.Frobenius in ‖X‖ ^ 2) := by
  have hsq : frobNormSq X = frobNorm X ^ 2 := by
    rw [frobNorm_def, Real.sq_sqrt]
    rw [← weightedFrobNormSq_onesVec]
    exact weightedFrobNormSq_nonneg (isPosVec_onesVec n) X
  rw [hsq, frobNorm_eq_frobenius_norm]

private lemma tail_sum_singVal_sq_eq {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (∑ k : Fin (min (m + 1) (m + 1)),
        if 1 ≤ (k : ℕ) then Matrix.OrderedSVD.singVal M k ^ 2 else 0) =
      ∑ k : Fin m, Matrix.OrderedSVD.singVal M ⟨k.1 + 1, by simp⟩ ^ 2 := by
  let e : Fin (m + 1) ≃ Fin (min (m + 1) (m + 1)) := finCongr (Nat.min_self (m + 1)).symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, nonpos_iff_eq_zero, one_ne_zero,
    ↓reduceIte, Fin.val_succ, le_add_iff_nonneg_left, zero_le, zero_add]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma rank_tensorProd_le_one {n : ℕ} (x y : Fin n → ℝ) :
    (tensorProd x y).rank ≤ 1 := by
  rw [tensorProd_def]; exact Matrix.rank_vecMulVec_le x y

/-- Squared Frobenius residual of the rank-one truncated SVD for arbitrary
$M \in \mathbb{R}^{(m + 1) \times (m + 1)}$. -/
theorem frobNormSq_sub_svdRankOneApprox_eq_sum_singVal_sq {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    frobNormSq (M - svdRankOneApprox M) =
      ∑ k : Fin m, Matrix.OrderedSVD.singVal M ⟨k.1 + 1, by simp⟩ ^ 2 := by
  rw [svdRankOneApprox_def, frobNormSq_eq_frobenius_norm_sq,
    Matrix.OrderedSVD.frobenius_norm_sub_truncSVD_sq M 1, tail_sum_singVal_sq_eq]

/-- Unsquared Frobenius residual of the rank-one truncated SVD for arbitrary
$M \in \mathbb{R}^{(m + 1) \times (m + 1)}$. -/
theorem frobNorm_sub_svdRankOneApprox_eq_sqrt_sum_singVal_sq {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    frobNorm (M - svdRankOneApprox M) =
      Real.sqrt (∑ k : Fin m, Matrix.OrderedSVD.singVal M ⟨k.1 + 1, by simp⟩ ^ 2) := by
  rw [frobNorm_def, frobNormSq_sub_svdRankOneApprox_eq_sum_singVal_sq]

/-- Eckart–Young–Mirsky theorem in squared Frobenius norm for arbitrary matrices
$M \in \mathbb{R}^{(m + 1) \times (m + 1)}$. -/
theorem eckart_young_frobNormSq_isLeast {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsLeast
      {r : ℝ | ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        B.rank ≤ 1 ∧ r = frobNormSq (M - B)}
      (∑ k : Fin m, Matrix.OrderedSVD.singVal M ⟨k.1 + 1, by simp⟩ ^ 2) := by
  have h := Matrix.OrderedSVD.eckart_young_frobenius M 1
  rw [tail_sum_singVal_sq_eq] at h
  have hset :
      {r : ℝ | ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, B.rank ≤ 1 ∧ r = frobNormSq (M - B)} =
        {t : ℝ | ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, B.rank ≤ 1 ∧
          t = (open scoped Matrix.Norms.Frobenius in ‖M - B‖ ^ 2)} := by
    ext r; simp only [Set.mem_ofPred_eq, frobNormSq_eq_frobenius_norm_sq]
  rwa [hset]

/-- Eckart–Young–Mirsky theorem in unsquared Frobenius norm for arbitrary matrices
$M \in \mathbb{R}^{(m + 1) \times (m + 1)}$. -/
theorem eckart_young_frobNorm_isLeast {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsLeast
      {r : ℝ | ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        B.rank ≤ 1 ∧ r = frobNorm (M - B)}
      (Real.sqrt (∑ k : Fin m, Matrix.OrderedSVD.singVal M ⟨k.1 + 1, by simp⟩ ^ 2)) := by
  have h := Matrix.OrderedSVD.eckart_young_frobenius_norm M 1
  rw [tail_sum_singVal_sq_eq] at h
  have hset :
      {r : ℝ | ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, B.rank ≤ 1 ∧ r = frobNorm (M - B)} =
        {t : ℝ | ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, B.rank ≤ 1 ∧
          t = (open scoped Matrix.Norms.Frobenius in ‖M - B‖)} := by
    ext r; simp only [Set.mem_ofPred_eq, frobNorm_eq_frobenius_norm]
  rwa [hset]

/-- Every rank-one tensor product $x \otimes y$ has Frobenius error at least
$\|M - \mathrm{svdRankOneApprox}\ M\|_F$. -/
theorem frobNorm_sub_svdRankOneApprox_le_frobNorm_sub_tensorProd {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : Fin (m + 1) → ℝ) :
    frobNorm (M - svdRankOneApprox M) ≤ frobNorm (M - tensorProd x y) := by
  rw [frobNorm_sub_svdRankOneApprox_eq_sqrt_sum_singVal_sq]
  exact (eckart_young_frobNorm_isLeast M).2 ⟨tensorProd x y, rank_tensorProd_le_one x y, rfl⟩

/-- The dominant rank-one tensor projection $\mathcal{T}_{\mathcal{G}} M = \sigma_1 u_1 \otimes v_1$
onto the positive tensor supergroup $\mathcal{G}_n$. -/
noncomputable def tensorProj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  topSingularValue M • tensorProd (topLeftSingularVec M) (topRightSingularVec M)

/-- Unfolded definition of `tensorProj`. -/
theorem tensorProj_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    tensorProj M =
      topSingularValue M • tensorProd (topLeftSingularVec M) (topRightSingularVec M) := by
  rfl

/-- Entrywise evaluation of `tensorProj`. -/
@[simp, grind =] theorem tensorProj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    tensorProj M i j =
      topSingularValue M * (topLeftSingularVec M i * topRightSingularVec M j) := by
  rw [tensorProj_def, Matrix.smul_apply, tensorProd_apply, smul_eq_mul]

/-- Symmetric square-root factorization $\mathcal{T}_{\mathcal{G}} M =
(\sqrt{\sigma_1} u_1) \otimes (\sqrt{\sigma_1} v_1)$. -/
theorem tensorProj_eq_tensorProd_sqrt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    tensorProj M =
      tensorProd (Real.sqrt (topSingularValue M) • topLeftSingularVec M)
        (Real.sqrt (topSingularValue M) • topRightSingularVec M) := by
  ext i j
  simp only [tensorProj_apply, tensorProd_apply, Pi.smul_apply, smul_eq_mul]
  have hsq := Real.mul_self_sqrt (topSingularValue_nonneg M)
  calc topSingularValue M * (topLeftSingularVec M i * topRightSingularVec M j)
      = (Real.sqrt (topSingularValue M) * Real.sqrt (topSingularValue M)) *
          (topLeftSingularVec M i * topRightSingularVec M j) := by rw [hsq]
    _ = (Real.sqrt (topSingularValue M) * topLeftSingularVec M i) *
          (Real.sqrt (topSingularValue M) * topRightSingularVec M j) := by ring

/-- For every strictly positive matrix $M > 0$ ($n \ge 1$),
$\mathcal{T}_{\mathcal{G}} M \in \mathcal{G}_n$. -/
theorem isPosTensorMatrix_tensorProj {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsPosTensorMatrix (tensorProj M) := by
  have hrt := Real.sqrt_pos.mpr (topSingularValue_pos hM)
  refine ⟨Real.sqrt (topSingularValue M) • topLeftSingularVec M,
    Real.sqrt (topSingularValue M) • topRightSingularVec M,
    isPosVec_iff.mpr fun i ↦ mul_pos hrt (isPosVec_iff.mp (isPosVec_topLeftSingularVec hM) i),
    isPosVec_iff.mpr fun j ↦ mul_pos hrt (isPosVec_iff.mp (isPosVec_topRightSingularVec hM) j),
    tensorProj_eq_tensorProd_sqrt M⟩

/-- Frobenius inner product with a rank-one tensor product: $\langle M, x \otimes y \rangle_F =
\langle x, M y \rangle$. -/
theorem frobInner_tensorProd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    frobInner M (tensorProd x y) = x ⬝ᵥ (M *ᵥ y) := by
  simp only [frobInner_def, tensorProd_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Squared Frobenius norm of a rank-one tensor product: $\|x \otimes y\|_F^2 =
\langle x, x \rangle \langle y, y \rangle$. -/
theorem frobNormSq_tensorProd {n : ℕ} (x y : Fin n → ℝ) :
    frobNormSq (tensorProd x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [frobNormSq_def, frobInner_tensorProd, tensorProd_mulVec, dotProduct_smul, smul_eq_mul,
    mul_comm]

/-- Expansion of the squared Frobenius distance $\|M - x \otimes y\|_F^2$. -/
theorem frobNormSq_sub_tensorProd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    frobNormSq (M - tensorProd x y) =
      frobNormSq M - 2 * (x ⬝ᵥ (M *ᵥ y)) + (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have hexp : frobNormSq (M - tensorProd x y) =
      frobNormSq M - 2 * frobInner M (tensorProd x y) + frobNormSq (tensorProd x y) := by
    simp only [frobNormSq_def, frobInner_def, Matrix.sub_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, frobInner_tensorProd, frobNormSq_tensorProd]

/-- Pythagoras identity $\|M - \mathcal{T}_{\mathcal{G}} M\|_F^2 = \|M\|_F^2 - \sigma_1(M)^2$. -/
theorem frobNormSq_sub_tensorProj_eq {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) :
    frobNormSq (M - tensorProj M) = frobNormSq M - topSingularValue M ^ 2 := by
  have htp : tensorProj M =
      tensorProd (topSingularValue M • topLeftSingularVec M) (topRightSingularVec M) := by
    ext i j; simp only [tensorProj_apply, tensorProd_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [htp, frobNormSq_sub_tensorProd, mulVec_topRightSingularVec hM, dotProduct_smul,
    smul_dotProduct, topLeftSingularVec_dotProduct_self hM,
    topRightSingularVec_dotProduct_self hM, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  ring

/-- Total squared Frobenius norm as the sum of all squared singular values. -/
theorem frobNormSq_eq_sum_singularValues_sq {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    frobNormSq M = ∑ k : Fin (m + 1), (Matrix.toEuclideanLin M).singularValues k ^ 2 := by
  have h := Matrix.OrderedSVD.sum_sq_singVal_eq_frobenius_norm_sq M
  let e : Fin (m + 1) ≃ Fin (min (m + 1) (m + 1)) := finCongr (Nat.min_self (m + 1)).symm
  rw [frobNormSq_eq_frobenius_norm_sq, ← h, ← Equiv.sum_comp e]
  simp [Matrix.OrderedSVD.singVal_def, e]

/-- Squared Frobenius residual $\|M - \mathcal{T}_{\mathcal{G}} M\|_F^2 =
\sum_{k=2}^n \sigma_k^2$ for every strictly positive matrix $M > 0$. -/
theorem frobNormSq_sub_tensorProj_eq_sum_singularValues_sq {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsPosMatrix M) :
    frobNormSq (M - tensorProj M) =
      ∑ k : Fin m, (Matrix.toEuclideanLin M).singularValues (k.1 + 1) ^ 2 := by
  rw [frobNormSq_sub_tensorProj_eq hM, frobNormSq_eq_sum_singularValues_sq,
    topSingularValue_eq_singularValues_zero hM, Fin.sum_univ_succ]
  simp

/-- Unsquared Frobenius residual $\|M - \mathcal{T}_{\mathcal{G}} M\|_F =
\sqrt{\sum_{k=2}^n \sigma_k^2}$ for every strictly positive matrix $M > 0$. -/
theorem frobNorm_sub_tensorProj_eq_sqrt_sum_singularValues_sq {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsPosMatrix M) :
    frobNorm (M - tensorProj M) =
      Real.sqrt (∑ k : Fin m, (Matrix.toEuclideanLin M).singularValues (k.1 + 1) ^ 2) := by
  rw [frobNorm_def, frobNormSq_sub_tensorProj_eq_sum_singularValues_sq hM]

/-- Squared Frobenius optimality of $\mathcal{T}_{\mathcal{G}} M$ among all $x \otimes y$. -/
theorem frobNormSq_sub_tensorProj_le_frobNormSq_sub_tensorProd {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsPosMatrix M)
    (x y : Fin (m + 1) → ℝ) :
    frobNormSq (M - tensorProj M) ≤ frobNormSq (M - tensorProd x y) := by
  rw [frobNormSq_sub_tensorProj_eq_sum_singularValues_sq hM]
  have hle := (eckart_young_frobNormSq_isLeast M).2 ⟨tensorProd x y, rank_tensorProd_le_one x y,
    rfl⟩
  simpa only [Matrix.OrderedSVD.singVal_def] using hle

/-- Unsquared Frobenius optimality of $\mathcal{T}_{\mathcal{G}} M$ among all $x \otimes y$. -/
theorem frobNorm_sub_tensorProj_le_frobNorm_sub_tensorProd {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsPosMatrix M)
    (x y : Fin (m + 1) → ℝ) :
    frobNorm (M - tensorProj M) ≤ frobNorm (M - tensorProd x y) := by
  rw [frobNorm_def, frobNorm_def]
  exact Real.sqrt_le_sqrt (frobNormSq_sub_tensorProj_le_frobNormSq_sub_tensorProd hM x y)

/-- Attainment of the best Frobenius approximation over $\mathcal{G}_n$:
$\|M - \mathcal{T}_{\mathcal{G}} M\|_F = \inf_{x > 0, y > 0} \|M - x \otimes y\|_F$. -/
theorem frobNorm_sub_tensorProj_eq_sInf_posTensor {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsPosMatrix M) :
    frobNorm (M - tensorProj M) =
      sInf {r : ℝ | ∃ x y : Fin (m + 1) → ℝ,
        IsPosVec x ∧ IsPosVec y ∧ r = frobNorm (M - tensorProd x y)} := by
  obtain ⟨x₀, y₀, hx₀, hy₀, hG₀⟩ := isPosTensorMatrix_tensorProj hM
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨frobNorm (M - tensorProd x₀ y₀), x₀, y₀, hx₀, hy₀, rfl⟩ ?_
    rintro _ ⟨x, y, _, _, rfl⟩
    exact frobNorm_sub_tensorProj_le_frobNorm_sub_tensorProd hM x y
  · refine csInf_le ⟨0, ?_⟩ ⟨x₀, y₀, hx₀, hy₀, by rw [← hG₀]⟩
    rintro _ ⟨x, y, _, _, rfl⟩
    rw [← weightedFrobNorm_onesVec]; exact weightedFrobNorm_nonneg _ _

/-- Errata #6 counterexample (Theorem 9.1, line 1718): on the $3 \times 3$ circulant PC matrix $M$
with first row $(1, 2, 1/2)$, $\|M - \mathcal{T}_{\mathcal{G}} M\|_F^2 = \sum_{k=2}^3 \sigma_k^2 =
7/2$, whereas $\|M - \mathcal{T}_{\mathcal{G}} M\|_F \neq \sum_{k=2}^3 \sigma_k^2$. -/
theorem errata_thm_8_1_unsquared_frobNorm_counterexample :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      IsPCMatrix M ∧
      frobNormSq (M - tensorProj M) =
        ∑ k : Fin 2, (Matrix.toEuclideanLin M).singularValues (k.1 + 1) ^ 2 ∧
      frobNorm (M - tensorProj M) ≠
        ∑ k : Fin 2, (Matrix.toEuclideanLin M).singularValues (k.1 + 1) ^ 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(1 : ℝ), 2, (1 / 2 : ℝ); (1 / 2 : ℝ), 1, 2; 2, (1 / 2 : ℝ), 1]
  have hM_pc : IsPCMatrix M := isPCMatrix_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hpair : IsPerronPair (M * Mᵀ) (49 / 4 : ℝ) (onesVec 3) := by
    rw [isPerronPair_def]; refine ⟨by norm_num, isPosVec_onesVec 3, ?_⟩
    ext i; fin_cases i <;>
      simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
        Fin.sum_univ_three, onesVec_apply, Pi.smul_apply, smul_eq_mul] <;>
      norm_num [M]
  have hroot : Matrix.perronRoot (M * Mᵀ) = 49 / 4 :=
    (eq_perronRoot_and_exists_pos_smul_of_isPerronPair
      (isPosMatrix_mul_transpose hM_pc.isPosMatrix) hpair).1.symm
  have hres_sq : frobNormSq (M - tensorProj M) = 7 / 2 := by
    have hfrobM : frobNormSq M = 63 / 4 := by
      simp only [frobNormSq_def, frobInner_def, Fin.sum_univ_three]; norm_num [M]
    rw [frobNormSq_sub_tensorProj_eq hM_pc.isPosMatrix, hfrobM,
      topSingularValue_sq hM_pc.isPosMatrix, hroot]
    norm_num
  have hsum_eq := frobNormSq_sub_tensorProj_eq_sum_singularValues_sq hM_pc.isPosMatrix
  refine ⟨M, hM_pc, hsum_eq, fun hne ↦ ?_⟩
  rw [frobNorm_def, ← hsum_eq, hres_sq] at hne
  have hsq_eq := congrArg (fun t : ℝ ↦ t ^ 2) hne
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2)] at hsq_eq
  norm_num at hsq_eq

/-! ### Section 5: Composite Factorizations (Theorem 9.2, Lemma 9.1, Theorem 9.3) and Non-Vacuity -/

/-- Action of $\mathcal{P}_{\mathcal{C}}$ on scaled positive rank-one tensor products:
$\mathcal{P}_{\mathcal{C}}(c (x \otimes y)) = x \oslash x$. -/
theorem pcProj_tensorProd_eq {n : ℕ} [NeZero n] {ρ x y : Fin n → ℝ}
    (hρ : IsPosVec ρ) (hx : IsPosVec x) (hy : IsPosVec y) {c : ℝ} (hc : 0 < c) :
    pcProj ρ (c • tensorProd x y) = tensorQuot x := by
  have hx' := isPosVec_iff.mp hx
  have hy' := isPosVec_iff.mp hy
  ext i j
  simp only [pcProj_apply, Matrix.smul_apply, tensorProd_apply, smul_eq_mul, tensorQuot_apply]
  have hratio : ∀ k : Fin n, (c * (x i * y k)) / (c * (x j * y k)) = x i / x j := fun k ↦ by
    have hc0 := hc.ne'; have hyk := (hy' k).ne'; have hxj := (hx' j).ne'
    field_simp [hc0, hyk, hxj]
  simp_rw [hratio]
  have hpos_ij := div_pos (hx' i) (hx' j)
  rw [← Real.rpow_sum_of_pos hpos_ij, ← weightSum_def,
    Real.rpow_rpow_inv hpos_ij.le (weightSum_pos hρ).ne']

/-- Theorem 9.2: for $\varrho > 0$ and $M > 0$,
$\mathcal{T}_{\mathcal{C}} M = \mathcal{P}_{\mathcal{C}}(\mathcal{T}_{\mathcal{G}} M)$. -/
theorem svdProj_eq_pcProj_tensorProj {n : ℕ} [NeZero n] {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    svdProj M = pcProj ρ (tensorProj M) := by
  rw [tensorProj_def,
    pcProj_tensorProd_eq hρ (isPosVec_topLeftSingularVec hM)
      (isPosVec_topRightSingularVec hM) (topSingularValue_pos hM),
    svdProj_def]

/-- Theorem 9.2 for PC matrices $M \in \mathcal{M}_n$. -/
theorem IsPCMatrix.svdProj_eq_pcProj_tensorProj {n : ℕ} [NeZero n] {ρ : Fin n → ℝ}
    (hρ : IsPosVec ρ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPCMatrix M) :
    svdProj M = pcProj ρ (tensorProj M) :=
  Papers.arxiv_2608_25923.svdProj_eq_pcProj_tensorProj hρ hM.isPosMatrix

/-- Theorem 9.2 for the unweighted logarithmic PC projection ($\varrho = e$). -/
theorem svdProj_eq_unweightedPcProj_tensorProj {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    svdProj M = unweightedPcProj (tensorProj M) := by
  rw [unweightedPcProj_def]
  exact svdProj_eq_pcProj_tensorProj (isPosVec_onesVec n) hM

/-- Characteristic polynomial of a rank-one outer product:
$\chi_{a \otimes b}(X) = X^m (X - \langle a, b \rangle)$ in dimension $n = m + 1$. -/
theorem charpoly_tensorProd {m : ℕ} (a b : Fin (m + 1) → ℝ) :
    (tensorProd a b).charpoly =
      Polynomial.X ^ m * (Polynomial.X - Polynomial.C (a ⬝ᵥ b)) := by
  rw [tensorProd_def, Matrix.charpoly_vecMulVec]
  simp only [Fintype.card_fin, Nat.add_sub_cancel, Polynomial.smul_eq_C_mul]
  ring

/-- Determinant identity from Lemma 9.1:
$\det(a \otimes b - \lambda I) = (-\lambda)^{m + 1} + \langle a, b \rangle (-\lambda)^m$. -/
theorem det_tensorProd_sub_smul_one {m : ℕ} (a b : Fin (m + 1) → ℝ) (lam : ℝ) :
    Matrix.det (tensorProd a b - lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) =
      (-lam) ^ (m + 1) + (a ⬝ᵥ b) * (-lam) ^ m := by
  have hsub : tensorProd a b - lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      -(Matrix.scalar (Fin (m + 1)) lam - tensorProd a b) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hsub, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly, charpoly_tensorProd,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, pow_succ]
  ring

/-- Saaty projection on positive rank-one tensor products:
$\mathcal{R}_{\mathcal{C}}(a \otimes b) = a \oslash a$ for $a, b > 0$. -/
theorem saatyProj_tensorProd_eq {n : ℕ} [NeZero n] {a b : Fin n → ℝ}
    (ha : IsPosVec a) (hb : IsPosVec b) :
    saatyProj (tensorProd a b) = tensorQuot a := by
  have hpair : IsPerronPair (tensorProd a b) (a ⬝ᵥ b) a :=
    (isPerronPair_def _ _ _).mpr ⟨dotProduct_pos_of_isPosVec ha hb, ha, by
      rw [tensorProd_mulVec, dotProduct_comm]⟩
  exact saatyProj_eq_tensorQuot_of_isPerronPair (isPosMatrix_tensorProd ha hb) hpair

/-- SVD projection on positive rank-one tensor products:
$\mathcal{T}_{\mathcal{C}}(a \otimes b) = a \oslash a$ for $a, b > 0$. -/
theorem svdProj_tensorProd_eq {n : ℕ} [NeZero n] {a b : Fin n → ℝ}
    (ha : IsPosVec a) (hb : IsPosVec b) :
    svdProj (tensorProd a b) = tensorQuot a := by
  have hprod : tensorProd a b * (tensorProd a b)ᵀ = (b ⬝ᵥ b) • tensorProd a a := by
    rw [transpose_tensorProd, tensorProd_mul_tensorProd]
  have heig : (tensorProd a b * (tensorProd a b)ᵀ) *ᵥ a =
      ((b ⬝ᵥ b) * (a ⬝ᵥ a)) • a := by
    rw [hprod, Matrix.smul_mulVec, tensorProd_mulVec, smul_smul]
  have hpair : IsPerronPair (tensorProd a b * (tensorProd a b)ᵀ) ((b ⬝ᵥ b) * (a ⬝ᵥ a)) a :=
    (isPerronPair_def _ _ _).mpr
      ⟨mul_pos (dotProduct_pos_of_isPosVec hb hb) (dotProduct_pos_of_isPosVec ha ha), ha, heig⟩
  exact svdProj_eq_tensorQuot_of_mul_transpose_eigenvector (isPosMatrix_tensorProd ha hb) hpair

/-- Lemma 9.1: for $a, b > 0$,
$\mathcal{T}_{\mathcal{C}}(a \otimes b) = \mathcal{R}_{\mathcal{C}}(a \otimes b) = a \oslash a$. -/
theorem svdProj_tensorProd_eq_saatyProj_tensorProd {n : ℕ} [NeZero n] {a b : Fin n → ℝ}
    (ha : IsPosVec a) (hb : IsPosVec b) :
    svdProj (tensorProd a b) = saatyProj (tensorProd a b) ∧
      saatyProj (tensorProd a b) = tensorQuot a :=
  ⟨(svdProj_tensorProd_eq ha hb).trans (saatyProj_tensorProd_eq ha hb).symm,
    saatyProj_tensorProd_eq ha hb⟩

/-- Theorem 9.3: for every strictly positive matrix $M > 0$,
$\mathcal{T}_{\mathcal{C}} M = \mathcal{R}_{\mathcal{C}}(\mathcal{T}_{\mathcal{G}} M)$. -/
theorem svdProj_eq_saatyProj_tensorProj {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    svdProj M = saatyProj (tensorProj M) := by
  have hrt := Real.sqrt_pos.mpr (topSingularValue_pos hM)
  have hu' : IsPosVec (Real.sqrt (topSingularValue M) • topLeftSingularVec M) :=
    isPosVec_iff.mpr fun i ↦ mul_pos hrt (isPosVec_iff.mp (isPosVec_topLeftSingularVec hM) i)
  have hv' : IsPosVec (Real.sqrt (topSingularValue M) • topRightSingularVec M) :=
    isPosVec_iff.mpr fun j ↦ mul_pos hrt (isPosVec_iff.mp (isPosVec_topRightSingularVec hM) j)
  rw [tensorProj_eq_tensorProd_sqrt M, saatyProj_tensorProd_eq hu' hv',
    tensorQuot_smul hrt.ne', svdProj_def]

/-- Theorem 9.3 for PC matrices $M \in \mathcal{M}_n$. -/
theorem IsPCMatrix.svdProj_eq_saatyProj_tensorProj {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPCMatrix M) :
    svdProj M = saatyProj (tensorProj M) :=
  Papers.arxiv_2608_25923.svdProj_eq_saatyProj_tensorProj hM.isPosMatrix

/-- Combined composite factorization of $\mathcal{T}_{\mathcal{C}} M$ through both
$\mathcal{R}_{\mathcal{C}} \circ \mathcal{T}_{\mathcal{G}}$ and
$\mathcal{P}_{\mathcal{C}} \circ \mathcal{T}_{\mathcal{G}}$. -/
theorem svdProj_eq_saatyProj_tensorProj_and_pcProj {n : ℕ} [NeZero n] {ρ : Fin n → ℝ}
    (hρ : IsPosVec ρ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    svdProj M = saatyProj (tensorProj M) ∧ svdProj M = pcProj ρ (tensorProj M) :=
  ⟨svdProj_eq_saatyProj_tensorProj hM, svdProj_eq_pcProj_tensorProj hρ hM⟩

/-! ### Section 6: Non-Vacuity Witnesses -/

/-- Concrete non-trivial witnesses showing joint satisfiability of the matrix classes studied in
this module: a non-constant $2 \times 2$ strictly positive normal matrix, a non-constant
$2 \times 2$ strictly positive doubly stochastic matrix, and a non-consistent $2 \times 2$
matrix in $\mathcal{G}_2$. -/
theorem svdWindowing_nonvacuous_witnesses :
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ, IsPosMatrix M ∧ IsStarNormal M ∧ M 0 0 ≠ M 0 1) ∧
    (∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsDoublyStochasticPos P ∧
      P 0 0 ≠ P 0 1 ∧ P 0 0 ≠ P 1 0) ∧
    (∃ G : Matrix (Fin 2) (Fin 2) ℝ, IsPosTensorMatrix G ∧ ¬ IsConsistentMatrix G) := by
  refine ⟨?_, ?_, ?_⟩
  · let M : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
    refine ⟨M, isPosMatrix_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M],
      (isStarNormal_iff_mul_transpose_eq M).mpr ?_, by norm_num [M]⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;> norm_num [M]
  · let P : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 3 : ℝ), (2 / 3 : ℝ); (2 / 3 : ℝ), (1 / 3 : ℝ)]
    refine ⟨P, ?_, by norm_num [P], by norm_num [P]⟩
    rw [isDoublyStochasticPos_iff, isPosMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P]
    · fin_cases i <;> simp only [Fin.sum_univ_two] <;> norm_num [P]
    · fin_cases j <;> simp only [Fin.sum_univ_two] <;> norm_num [P]
  · let G : Matrix (Fin 2) (Fin 2) ℝ := tensorProd ![(2 : ℝ), 1] ![(1 : ℝ), 1]
    refine ⟨G, ⟨![(2 : ℝ), 1], ![(1 : ℝ), 1],
      isPosVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      isPosVec_iff.mpr fun j ↦ by fin_cases j <;> norm_num, rfl⟩, fun hC ↦ ?_⟩
    have hdiag := (isConsistentMatrix_iff.mp hC).isPositiveReciprocal.diag_eq_one 0
    simp only [G, tensorProd_apply, Matrix.cons_val_zero] at hdiag
    norm_num at hdiag

end Papers.arxiv_2608_25923
