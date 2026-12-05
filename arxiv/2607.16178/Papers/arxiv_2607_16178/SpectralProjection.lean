module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Samberg, YoonHaeng Hur, Yuehaw
   Khoo, Nir Sharon, "Cluster-Aware Matching via Laplacian Optimal Transport", arXiv:2607.16178
   (v1), https://arxiv.org/abs/2607.16178. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16178.GraphPartitions
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Spectral Projections, Rayleigh Tail Bounds, and Block-Averaging Identities

Ascending orthogonal eigendecompositions, spectral projections, Rayleigh tail inequalities,
spectral clustering trace minimization, and the connected-component kernel / spectral
block-averaging identity from Sections 2.1 and 3 of Samberg, Hur, Khoo, and Sharon,
`arXiv:2607.16178v1`, under standard Lean axioms.

## Main declarations

- **Spectral projections**: `exists_isAscendingEigenDecomp`, `isSymm_spectralProj`,
  `spectralProj_mul_self`, `posSemidef_spectralProj`, `posSemidef_one_sub_spectralProj`,
  `inner_spectralProj_mul_left`, `inner_mul_spectralProj_left`,
  `frobenius_norm_spectralProj_mul_le`, `frobenius_norm_mul_spectralProj_le`.
- **Rayleigh & spectral clustering**: `rowLaplacianQuad_eq_sum_eig`,
  `norm_sq_sub_spectralProj_mul_eq`, `rayleigh_tail_le_rowLaplacianQuad`,
  `rayleigh_tail_le_colLaplacianQuad`, `sum_eigenvalues_le_rowLaplacianQuad_of_orthonormal`,
  `rowLaplacianQuad_spectralSubmatrix`.
- **Connected-component kernel & block averaging**: `IsIndexPartition.card_le`,
  `IsComponentPartition.le_card`, `outLaplacian_mulVec_eq_zero_iff_isBlockConstant`,
  `partitionIndicatorMatrix_mul_transpose`, `outLaplacian_mul_partitionIndicatorMatrix`,
  `eigenvalue_eq_zero_iff_lt`, `eigenvalue_pos_of_le`, `eigenvalue_pos_of_lt`,
  `eigenvalue_one_pos_of_connected`, `outLaplacian_mul_spectralSubmatrix_eq_zero`,
  `outLaplacian_mul_spectralProj_eq_zero`, `spectralProj_eq_blockAvgMatrix`,
  `spectralProj_mul_eq_rowBlockAvg`, `mul_spectralProj_eq_colBlockAvg`.

## Source correspondence

- `\ref{sec:preliminaries}` (`main.tex` L204–208):
  `sum_eigenvalues_le_rowLaplacianQuad_of_orthonormal`, `rowLaplacianQuad_spectralSubmatrix`.
- `\ref{sec:theory}`, Theorem `\ref{thm:optimal_coupling_projection_bound}` (`main.tex` L300–308,
  L344–364) and Proposition `\ref{prop:proj_second_bound}` (`main.tex` L493–504): kernel,
  spectral block-averaging, quadratic-form expansion, and Rayleigh tail inequalities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16178

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

private lemma orthogonalGroup_mul_transpose {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Φ * Φᵀ = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff] at hΦ; exact hΦ

private lemma orthogonalGroup_transpose_mul {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Φᵀ * Φ = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hΦ; exact hΦ

/-! ### 1. Ascending Eigendecompositions and Spectral Projections -/

/-- Every real symmetric `n × n` matrix admits an ascending orthogonal eigendecomposition. -/
theorem exists_isAscendingEigenDecomp {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsSymm) :
    ∃ Φ μ, IsAscendingEigenDecomp L Φ μ := by
  have hH : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hL
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let σ : Equiv.Perm (Fin n) := Tuple.sort hH.eigenvalues
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  refine ⟨U.submatrix id σ, hH.eigenvalues ∘ σ, ?_, Tuple.monotone_sort hH.eigenvalues, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]; exact hU
  · have hspec : L = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
    have hdiag : Matrix.diagonal (hH.eigenvalues ∘ σ) =
        (Matrix.diagonal hH.eigenvalues).submatrix σ σ := by
      ext i j; simp [Matrix.diagonal_apply, σ.injective.eq_iff]
    rw [hdiag, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, ← hspec]

/-- Any matrix admitting an `IsAscendingEigenDecomp` is symmetric. -/
theorem IsAscendingEigenDecomp.isSymm {n : ℕ} {L Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hEig : IsAscendingEigenDecomp L Φ μ) : L.IsSymm := by
  rw [Matrix.IsSymm, hEig.eq_mul_diagonal, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]; simp [Matrix.mul_assoc]

/-- Diagonalization identity `Φᵀ * L * Φ = diagonal μ` for an ascending eigendecomposition. -/
theorem IsAscendingEigenDecomp.transpose_mul_mul {n : ℕ} {L Φ : Matrix (Fin n) (Fin n) ℝ}
    {μ : Fin n → ℝ} (hEig : IsAscendingEigenDecomp L Φ μ) :
    Φᵀ * L * Φ = Matrix.diagonal μ := by
  have hΦ := orthogonalGroup_transpose_mul hEig.orth
  rw [hEig.eq_mul_diagonal]; simp only [← Matrix.mul_assoc]
  rw [hΦ, Matrix.one_mul, Matrix.mul_assoc, hΦ, Matrix.mul_one]

/-- Column eigenvector relation `L * Φ = Φ * diagonal μ` for an ascending eigendecomposition. -/
theorem IsAscendingEigenDecomp.mul_eq_mul_diagonal {n : ℕ} {L Φ : Matrix (Fin n) (Fin n) ℝ}
    {μ : Fin n → ℝ} (hEig : IsAscendingEigenDecomp L Φ μ) : L * Φ = Φ * Matrix.diagonal μ := by
  rw [hEig.eq_mul_diagonal, Matrix.mul_assoc, orthogonalGroup_transpose_mul hEig.orth,
    Matrix.mul_one]

/-- Each column of `Φ` is an eigenvector of `L` with eigenvalue `μ k`. -/
theorem IsAscendingEigenDecomp.mulVec_col {n : ℕ} {L Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hEig : IsAscendingEigenDecomp L Φ μ) (k : Fin n) :
    L *ᵥ (fun i ↦ Φ i k) = μ k • (fun i ↦ Φ i k) := by
  ext i; have h := congrFun (congrFun hEig.mul_eq_mul_diagonal i) k
  rw [Matrix.mul_diagonal] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h

/-- All eigenvalues of a positive semidefinite matrix are nonnegative. -/
theorem IsAscendingEigenDecomp.eigenvalues_nonneg {n : ℕ} {L Φ : Matrix (Fin n) (Fin n) ℝ}
    {μ : Fin n → ℝ} (hEig : IsAscendingEigenDecomp L Φ μ) (hL : L.PosSemidef) (k : Fin n) :
    0 ≤ μ k := by
  have hnn : 0 ≤ (fun i ↦ Φ i k) ⬝ᵥ (L *ᵥ fun i ↦ Φ i k) := by
    simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg (fun i ↦ Φ i k)
  have hcol : (fun i ↦ Φ i k) ⬝ᵥ (fun i ↦ Φ i k) = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using
      congrFun (congrFun (orthogonalGroup_transpose_mul hEig.orth) k) k
  rwa [hEig.mulVec_col k, dotProduct_smul, smul_eq_mul, hcol, mul_one] at hnn

/-- Orthonormality `(spectralSubmatrix Φ hℓ)ᵀ * spectralSubmatrix Φ hℓ = 1`. -/
theorem transpose_mul_spectralSubmatrix {n ℓ : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hℓ : ℓ ≤ n) :
    (spectralSubmatrix Φ hℓ)ᵀ * spectralSubmatrix Φ hℓ = 1 := by
  ext a b; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congrFun (congrFun (orthogonalGroup_transpose_mul hΦ) (Fin.castLE hℓ a)) (Fin.castLE hℓ b)

/-- When `ℓ = n`, `spectralProj Φ (le_refl n)` for an orthogonal matrix `Φ` is the identity. -/
@[simp]
theorem spectralProj_self {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ) : spectralProj Φ (le_refl n) = 1 := by
  have hsub : spectralSubmatrix Φ (le_refl n) = Φ := by ext i j; simp [spectralSubmatrix_apply]
  rw [spectralProj_def, hsub]; exact orthogonalGroup_mul_transpose hΦ

/-- `spectralProj Φ hℓ` is symmetric for any `Φ` and `hℓ : ℓ ≤ n`. -/
theorem isSymm_spectralProj {n ℓ : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (hℓ : ℓ ≤ n) :
    (spectralProj Φ hℓ).IsSymm := by
  rw [Matrix.IsSymm, spectralProj_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Idempotence `P_ℓ * P_ℓ = P_ℓ` of `spectralProj Φ hℓ` when `Φ` is orthogonal. -/
theorem spectralProj_mul_self {n ℓ : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hℓ : ℓ ≤ n) :
    spectralProj Φ hℓ * spectralProj Φ hℓ = spectralProj Φ hℓ := by
  rw [spectralProj_def, Matrix.mul_assoc, ← Matrix.mul_assoc (spectralSubmatrix Φ hℓ)ᵀ,
    transpose_mul_spectralSubmatrix hΦ hℓ, Matrix.one_mul]

/-- `spectralProj Φ hℓ` is positive semidefinite. -/
theorem posSemidef_spectralProj {n ℓ : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (hℓ : ℓ ≤ n) :
    (spectralProj Φ hℓ).PosSemidef := by
  rw [spectralProj_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose (spectralSubmatrix Φ hℓ)

/-- The complementary orthogonal projector `1 - spectralProj Φ hℓ` is positive semidefinite. -/
theorem posSemidef_one_sub_spectralProj {n ℓ : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hℓ : ℓ ≤ n) :
    (1 - spectralProj Φ hℓ).PosSemidef := by
  have hsq : (1 - spectralProj Φ hℓ)ᴴ * (1 - spectralProj Φ hℓ) = 1 - spectralProj Φ hℓ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      (isSymm_spectralProj Φ hℓ).eq, sub_mul, one_mul, mul_sub, mul_one,
      spectralProj_mul_self hΦ hℓ, sub_self, sub_zero]
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - spectralProj Φ hℓ)

/-- Self-adjointness of left multiplication by `spectralProj Φ hℓ`. -/
theorem inner_spectralProj_mul_left {n ℓ : ℕ} {κ : Type*} [Fintype κ]
    (Φ : Matrix (Fin n) (Fin n) ℝ) (hℓ : ℓ ≤ n) (M N : Matrix (Fin n) κ ℝ) :
    ⟪spectralProj Φ hℓ * M, N⟫ = ⟪M, spectralProj Φ hℓ * N⟫ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, (isSymm_spectralProj Φ hℓ).eq, Matrix.mul_assoc]

/-- Self-adjointness of right multiplication by `spectralProj Φ hℓ`. -/
theorem inner_mul_spectralProj_left {ι : Type*} [Fintype ι] {m ℓ : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ) (hℓ : ℓ ≤ m) (M N : Matrix ι (Fin m) ℝ) :
    ⟪M * spectralProj Φ hℓ, N⟫ = ⟪M, N * spectralProj Φ hℓ⟫ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, (isSymm_spectralProj Φ hℓ).eq,
    ← Matrix.trace_mul_cycle Mᵀ N (spectralProj Φ hℓ), Matrix.mul_assoc]

private lemma frobenius_norm_sq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ‖A‖ ^ 2 = ∑ i : ι, ∑ j : κ, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]

private lemma frobenius_norm_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; simp [Matrix.transpose_apply]

/-- Contraction of Frobenius norm under left multiplication by `spectralProj Φ hℓ`. -/
theorem frobenius_norm_spectralProj_mul_le {n ℓ : ℕ} {κ : Type*} [Fintype κ]
    {Φ : Matrix (Fin n) (Fin n) ℝ} (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hℓ : ℓ ≤ n) (M : Matrix (Fin n) κ ℝ) : ‖spectralProj Φ hℓ * M‖ ≤ ‖M‖ := by
  let P := spectralProj Φ hℓ
  have horth : ⟪P * M, M - P * M⟫ = 0 := by
    rw [inner_spectralProj_mul_left Φ hℓ M (M - P * M), Matrix.mul_sub, ← Matrix.mul_assoc,
      spectralProj_mul_self hΦ hℓ, sub_self, inner_zero_right]
  have hpyth := norm_add_sq_real (P * M) (M - P * M)
  rw [add_sub_cancel, horth, mul_zero, add_zero] at hpyth
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖M - P * M‖])

/-- Contraction of Frobenius norm under right multiplication by `spectralProj Φ hℓ`. -/
theorem frobenius_norm_mul_spectralProj_le {ι : Type*} [Fintype ι] {m ℓ : ℕ}
    {Φ : Matrix (Fin m) (Fin m) ℝ} (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hℓ : ℓ ≤ m) (M : Matrix ι (Fin m) ℝ) : ‖M * spectralProj Φ hℓ‖ ≤ ‖M‖ := by
  rw [← frobenius_norm_transpose (M * spectralProj Φ hℓ), Matrix.transpose_mul,
    (isSymm_spectralProj Φ hℓ).eq, ← frobenius_norm_transpose M]
  exact frobenius_norm_spectralProj_mul_le hΦ hℓ Mᵀ

/-! ### 2. Eigenbasis Quadratic Forms, Rayleigh Tail Bounds, and Spectral Clustering -/

/-- Spectral expansion of `rowLaplacianQuad L M` in an ascending eigenbasis `Φ` of `L`. -/
theorem rowLaplacianQuad_eq_sum_eig {n : ℕ} {κ : Type*} [Fintype κ]
    {L Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hEig : IsAscendingEigenDecomp L Φ μ) (M : Matrix (Fin n) κ ℝ) :
    rowLaplacianQuad L M = ∑ i : Fin n, ∑ j : κ, μ i * (Φᵀ * M) i j ^ 2 := by
  let Q := Φᵀ * M
  have htr : Mᵀ * L * M = Qᵀ * (Matrix.diagonal μ * Q) := by
    rw [hEig.eq_mul_diagonal]; simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
  have hcol : ∀ j : κ, (Qᵀ * (Matrix.diagonal μ * Q)) j j = ∑ i : Fin n, μ i * Q i j ^ 2 :=
    fun j ↦ by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd : ∑ x : Fin n, Matrix.diagonal μ i x * Q x j = μ i * Q i j := by
        simp [Matrix.diagonal_apply]
      rw [Matrix.transpose_apply, Matrix.mul_apply, hd]; ring
  rw [rowLaplacianQuad_eq_trace, htr, Matrix.trace]
  simp_rw [Matrix.diag_apply, hcol]; exact Finset.sum_comm

private lemma transpose_mul_spectralSubmatrix_apply {n ℓ : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hℓ : ℓ ≤ n) (i : Fin n) (k : Fin ℓ) :
    (Φᵀ * spectralSubmatrix Φ hℓ) i k = if i = Fin.castLE hℓ k then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, spectralSubmatrix_apply] using
    congrFun (congrFun (orthogonalGroup_transpose_mul hΦ) i) (Fin.castLE hℓ k)

private lemma transpose_mul_spectralProj_mul_apply {n ℓ : ℕ} {κ : Type*}
    {Φ : Matrix (Fin n) (Fin n) ℝ} (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hℓ : ℓ ≤ n)
    (M : Matrix (Fin n) κ ℝ) (i : Fin n) (j : κ) :
    (Φᵀ * (spectralProj Φ hℓ * M)) i j = if i.1 < ℓ then (Φᵀ * M) i j else 0 := by
  have hmul : Φᵀ * (spectralProj Φ hℓ * M) =
      (Φᵀ * spectralSubmatrix Φ hℓ) * ((spectralSubmatrix Φ hℓ)ᵀ * M) := by
    simp [spectralProj_def, Matrix.mul_assoc]
  rw [hmul, Matrix.mul_apply]
  by_cases hi : i.1 < ℓ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.sum_eq_single (⟨i.1, hi⟩ : Fin ℓ)]
    · simp [transpose_mul_spectralSubmatrix_apply hΦ hℓ i ⟨i.1, hi⟩,
        Matrix.mul_apply, Matrix.transpose_apply, spectralSubmatrix_apply]
    · intro k _ hk; rw [transpose_mul_spectralSubmatrix_apply hΦ hℓ i k]
      simp [show i ≠ Fin.castLE hℓ k from fun h ↦ hk (Fin.ext (congrArg Fin.val h).symm)]
    · intro habs; exact absurd (Finset.mem_univ (⟨i.1, hi⟩ : Fin ℓ)) habs
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [transpose_mul_spectralSubmatrix_apply hΦ hℓ i k]
      simp [show i ≠ Fin.castLE hℓ k from fun h ↦ hi (h ▸ k.2)]

/-- Spectral tail formula `‖M - P_ℓ M‖_F^2 = ∑_{i ≥ ℓ} ∑_j (Φᵀ M)_{ij}^2` from Section 3. -/
theorem norm_sq_sub_spectralProj_mul_eq {n ℓ : ℕ} {κ : Type*} [Fintype κ]
    {Φ : Matrix (Fin n) (Fin n) ℝ} (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hℓ : ℓ ≤ n) (M : Matrix (Fin n) κ ℝ) :
    ‖M - spectralProj Φ hℓ * M‖ ^ 2 =
      ∑ i : Fin n, if ℓ ≤ i.1 then ∑ j : κ, (Φᵀ * M) i j ^ 2 else 0 := by
  let R := M - spectralProj Φ hℓ * M
  have htr : Rᵀ * R = (Φᵀ * R)ᵀ * (Φᵀ * R) := by
    rw [← Matrix.mul_one Rᵀ, ← orthogonalGroup_mul_transpose hΦ]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hnorm : ‖R‖ ^ 2 = ‖Φᵀ * R‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, htr]
  rw [hnorm, frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : ∀ j : κ, (Φᵀ * R) i j = if ℓ ≤ i.1 then (Φᵀ * M) i j else 0 := fun j ↦ by
    dsimp [R]; rw [Matrix.mul_sub, Matrix.sub_apply, transpose_mul_spectralProj_mul_apply hΦ hℓ M]
    split_ifs <;> first | omega | simp
  simp_rw [hentry]; split_ifs <;> simp

/-- Rayleigh tail lower bound `μ_ℓ ‖M - P_ℓ M‖_F^2 ≤ ⟪M, L M⟫` for `ℓ < n`. -/
theorem rayleigh_tail_le_rowLaplacianQuad {n ℓ : ℕ} {κ : Type*} [Fintype κ]
    {L Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hEig : IsAscendingEigenDecomp L Φ μ) (hL : L.PosSemidef) (hℓ : ℓ < n)
    (M : Matrix (Fin n) κ ℝ) :
    μ ⟨ℓ, hℓ⟩ * ‖M - spectralProj Φ hℓ.le * M‖ ^ 2 ≤ rowLaplacianQuad L M := by
  rw [norm_sq_sub_spectralProj_mul_eq hEig.orth hℓ.le M, Finset.mul_sum,
    rowLaplacianQuad_eq_sum_eig hEig M]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦
      mul_le_mul_of_nonneg_right (hEig.mono (Fin.mk_le_mk.mpr hi)) (sq_nonneg _)
  · rw [mul_zero]; exact Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hEig.eigenvalues_nonneg hL i) (sq_nonneg _)

/-- Rayleigh tail lower bound `μ_h ‖M - M P_h‖_F^2 ≤ ⟪M, M L⟫` for `h < m`. -/
theorem rayleigh_tail_le_colLaplacianQuad {ι : Type*} [Fintype ι] {m h : ℕ}
    {L Φ : Matrix (Fin m) (Fin m) ℝ} {μ : Fin m → ℝ}
    (hEig : IsAscendingEigenDecomp L Φ μ) (hL : L.PosSemidef) (hh : h < m)
    (M : Matrix ι (Fin m) ℝ) :
    μ ⟨h, hh⟩ * ‖M - M * spectralProj Φ hh.le‖ ^ 2 ≤ colLaplacianQuad L M := by
  rw [← frobenius_norm_transpose (M - M * spectralProj Φ hh.le), Matrix.transpose_sub,
    Matrix.transpose_mul, (isSymm_spectralProj Φ hh.le).eq,
    colLaplacianQuad_eq_rowLaplacianQuad_transpose hEig.isSymm M]
  exact rayleigh_tail_le_rowLaplacianQuad hEig hL hh Mᵀ

private lemma sum_ite_lt_eq_sum_castLE {n k : ℕ} (hk : k ≤ n) (g : Fin n → ℝ) :
    ∑ i : Fin n, (if i.1 < k then g i else 0) = ∑ j : Fin k, g (Fin.castLE hk j) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun j _ ↦ Fin.castLE hk j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Spectral clustering trace minimization relaxation from Section 2.1: for any matrix
`P : Matrix (Fin n) (Fin k) ℝ` with orthonormal columns (`Pᵀ * P = 1`), `⟪P, L P⟫` is at least
the sum of the `k` smallest eigenvalues of `L`. -/
theorem sum_eigenvalues_le_rowLaplacianQuad_of_orthonormal {n k : ℕ}
    {L Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hEig : IsAscendingEigenDecomp L Φ μ) (hk : k ≤ n)
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) :
    ∑ j : Fin k, μ (Fin.castLE hk j) ≤ rowLaplacianQuad L P := by
  let Q := Φᵀ * P
  have hQ : Qᵀ * Q = 1 := by
    rw [show Qᵀ * Q = Pᵀ * (Φ * Φᵀ) * P by simp [Q, Matrix.transpose_mul, Matrix.mul_assoc],
      orthogonalGroup_mul_transpose hEig.orth, Matrix.mul_one, hP]
  let w : Fin n → ℝ := fun i ↦ ∑ j : Fin k, Q i j ^ 2
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_sum : ∑ i : Fin n, w i = (k : ℝ) := by
    rw [show ∑ i : Fin n, w i = ∑ j : Fin k, (Qᵀ * Q) j j from
      Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply, sq])]
    simp [hQ]
  have hw_le_one : ∀ i : Fin n, w i ≤ 1 := fun i ↦ by
    let e : Fin n → ℝ := Pi.single i 1
    let v : Fin k → ℝ := Qᵀ *ᵥ e
    have hv_eq : v ⬝ᵥ v = w i := by simp [dotProduct, w, v, e, sq]
    have hQv : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hQ, Matrix.one_mulVec]
    have heQv : e ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hsq : 0 ≤ (e - Q *ᵥ v) ⬝ᵥ (e - Q *ᵥ v) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm (Q *ᵥ v) e, hQv,
      heQv, hv_eq, show e ⬝ᵥ e = 1 by simp [e]] at hsq
    linarith
  have hquad : rowLaplacianQuad L P = ∑ i : Fin n, μ i * w i := by
    rw [rowLaplacianQuad_eq_sum_eig hEig P]; simp [Q, w, Finset.mul_sum]
  rw [hquad]
  by_cases hkn : k = n
  · subst hkn
    have hsub : ∑ i : Fin k, (1 - w i) = 0 := by simp [Finset.sum_sub_distrib, hw_sum]
    have h1 : ∀ i : Fin k, w i = 1 := fun i ↦ by
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
        sub_nonneg.mpr (hw_le_one t)).mp hsub i (Finset.mem_univ i)]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [h1 i, mul_one]; rfl)
  · have hk_lt : k < n := lt_of_le_of_ne hk hkn
    let c := μ ⟨k, hk_lt⟩
    let chi : Fin n → ℝ := fun i ↦ if i.1 < k then 1 else 0
    have hchi_sum : ∑ i : Fin n, chi i = (k : ℝ) := by
      simpa [chi] using sum_ite_lt_eq_sum_castLE hk (fun _ ↦ (1 : ℝ))
    have hchi_eig : ∑ i : Fin n, μ i * chi i = ∑ j : Fin k, μ (Fin.castLE hk j) := by
      simpa [chi] using sum_ite_lt_eq_sum_castLE hk μ
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (μ i - c) * (w i - chi i) :=
      Finset.sum_nonneg fun i _ ↦ by
        by_cases hi : i.1 < k
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (hEig.mono (Fin.mk_le_mk.mpr hi.le)))
            (by simpa [chi, hi] using hw_le_one i)
        · exact mul_nonneg (sub_nonneg.mpr (hEig.mono (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hi))))
            (by simpa [chi, hi] using hw_nn i)
    have hexp : ∑ i : Fin n, (μ i - c) * (w i - chi i) =
        ∑ i : Fin n, μ i * w i - ∑ i : Fin n, μ i * chi i := by
      simp_rw [show ∀ i, (μ i - c) * (w i - chi i) =
          μ i * w i - μ i * chi i - c * w i + c * chi i from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hchi_sum]
      ring
    linarith

/-- `spectralSubmatrix Φ hk` achieves the spectral clustering trace minimum. -/
theorem rowLaplacianQuad_spectralSubmatrix {n k : ℕ}
    {L Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hEig : IsAscendingEigenDecomp L Φ μ) (hk : k ≤ n) :
    rowLaplacianQuad L (spectralSubmatrix Φ hk) = ∑ j : Fin k, μ (Fin.castLE hk j) := by
  rw [rowLaplacianQuad_eq_sum_eig hEig (spectralSubmatrix Φ hk)]
  have hterm : ∀ i : Fin n, ∑ j : Fin k, μ i * (Φᵀ * spectralSubmatrix Φ hk) i j ^ 2 =
      if i.1 < k then μ i else 0 := fun i ↦ by
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceIte]
      refine (Finset.sum_eq_single (⟨i.1, hi⟩ : Fin k) ?_ ?_).trans ?_
      · intro j _ hj; rw [transpose_mul_spectralSubmatrix_apply hEig.orth hk i j]
        simp [show i ≠ Fin.castLE hk j from fun h ↦ hj (Fin.ext (congrArg Fin.val h).symm)]
      · intro habs; exact absurd (Finset.mem_univ (⟨i.1, hi⟩ : Fin k)) habs
      · simp [transpose_mul_spectralSubmatrix_apply hEig.orth hk i ⟨i.1, hi⟩]
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [transpose_mul_spectralSubmatrix_apply hEig.orth hk i j]
        simp [show i ≠ Fin.castLE hk j from fun h ↦ hi (h ▸ j.2)]
  simp_rw [hterm]; exact sum_ite_lt_eq_sum_castLE hk μ

/-! ### 3. Connected-Component Kernel and Spectral Block-Averaging Identity -/

/-- Any index partition of `Fin n` into `r` nonempty disjoint blocks satisfies `r ≤ n`. -/
theorem IsIndexPartition.card_le {n r : ℕ} {A : Fin r → Finset (Fin n)}
    (hA : IsIndexPartition A) : r ≤ n := by
  have ⟨hAne, _, _⟩ := isIndexPartition_iff.mp hA
  refine (Fintype.card_fin r).symm.trans_le ((Fintype.card_le_of_injective
    (fun α ↦ (hAne α).choose) fun α β h ↦ by
      dsimp only at h
      exact hA.eq_of_mem_of_mem (hAne α).choose_spec (h ▸ (hAne β).choose_spec)).trans_eq
    (Fintype.card_fin n))

/-- Any connected-component partition of a nonempty graph has at least one block (`1 ≤ r`). -/
theorem IsComponentPartition.le_card {ι : Type*} {G : SimpleGraph ι} {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsComponentPartition G A) (hι : Nonempty ι) : 1 ≤ r := by
  obtain ⟨i⟩ := hι; rcases (isIndexPartition_iff.mp hA.isIndexPartition).2.2 i with ⟨α, _⟩
  exact Nat.succ_le_of_lt (Fin.pos α)

/-- Any connected-component partition of `Fin n` has at most `n` blocks (`r ≤ n`). -/
theorem IsComponentPartition.card_le {n r : ℕ} {G : SimpleGraph (Fin n)}
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition G A) : r ≤ n :=
  hA.isIndexPartition.card_le

/-- Kernel characterization of `K.outLaplacian`: `K.outLaplacian *ᵥ v = 0 ↔ IsBlockConstant A v`
when `A` is the connected-component partition of `similarityGraph K`. -/
theorem outLaplacian_mulVec_eq_zero_iff_isBlockConstant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix)
    {r : ℕ} {A : Fin r → Finset ι} (hA : IsComponentPartition (similarityGraph K) A)
    (v : ι → ℝ) :
    K.outLaplacian *ᵥ v = 0 ↔ IsBlockConstant A v := by
  rw [hA.isBlockConstant_iff_reachable v]
  constructor
  · intro hv i i' hreach
    have hquad : v ⬝ᵥ (K.outLaplacian *ᵥ v) = 0 := by simp [hv]
    rw [Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hKsym.isWeightBalanced v] at hquad
    have hsum : ∑ x : ι, ∑ y : ι, K x y * (v x - v y) ^ 2 = 0 := by linarith
    have hterm : ∀ x y : ι, K x y * (v x - v y) ^ 2 = 0 := fun x y ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_nonneg (hKnn x b) (sq_nonneg _)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ mul_nonneg (hKnn a b) (sq_nonneg _)).mp hsum x
          (Finset.mem_univ x)) y (Finset.mem_univ y)
    have hr := (SimpleGraph.reachable_iff_reflTransGen i i').mp hreach; clear hreach
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih =>
      have hpos := ((similarityGraph_adj_of_isSymm hKsym b c).mp hbc).2
      exact ih.trans (sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (hterm b c)).resolve_left hpos.ne')))
  · intro hreach; ext i; rw [Matrix.outLaplacian_mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · by_cases hKij : K i j = 0
      · simp [hKij]
      · have hadj := (similarityGraph_adj_of_isSymm hKsym i j).mpr
          ⟨hij, lt_of_le_of_ne (hKnn i j) (Ne.symm hKij)⟩
        rw [hreach i j hadj.reachable, sub_self, mul_zero]

/-- Outer-product identity `P * Pᵀ = blockAvgMatrix A` for `P = partitionIndicatorMatrix A`. -/
theorem partitionIndicatorMatrix_mul_transpose {ι : Type*} {r : ℕ} (A : Fin r → Finset ι) :
    partitionIndicatorMatrix A * (partitionIndicatorMatrix A)ᵀ = blockAvgMatrix A := by
  classical
  ext i i'; rw [Matrix.mul_apply, blockAvgMatrix_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hi : i ∈ A α <;> by_cases hi' : i' ∈ A α <;>
    simp [Matrix.transpose_apply, hi, hi', ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Every column of `partitionIndicatorMatrix A` lies in `ker K.outLaplacian`. -/
theorem outLaplacian_mul_partitionIndicatorMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix)
    {r : ℕ} {A : Fin r → Finset ι} (hA : IsComponentPartition (similarityGraph K) A) :
    K.outLaplacian * partitionIndicatorMatrix A = 0 := by
  ext i α; change (K.outLaplacian *ᵥ fun i' ↦ partitionIndicatorMatrix A i' α) i = 0
  have hdisj := (isIndexPartition_iff.mp hA.isIndexPartition).2.1
  have hbc : IsBlockConstant A (fun i' ↦ partitionIndicatorMatrix A i' α) :=
    isBlockConstant_iff.mpr fun γ i' hi' i'' hi'' ↦ by
      by_cases hγα : γ = α
      · subst hγα
        rw [partitionIndicatorMatrix_apply_of_mem hi', partitionIndicatorMatrix_apply_of_mem hi'']
      · rw [partitionIndicatorMatrix_apply_of_notMem (Finset.disjoint_left.mp (hdisj hγα) hi'),
          partitionIndicatorMatrix_apply_of_notMem (Finset.disjoint_left.mp (hdisj hγα) hi'')]
  exact congrFun ((outLaplacian_mulVec_eq_zero_iff_isBlockConstant hKsym hKnn hA _).mpr hbc) i

private lemma blockAvgMatrix_mul_eq_self_of_outLaplacian_mul_eq_zero {n r k : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K) A)
    {M : Matrix (Fin n) (Fin k) ℝ} (hLM : K.outLaplacian * M = 0) :
    blockAvgMatrix A * M = M := by
  have ⟨hAne, _, hAcov⟩ := isIndexPartition_iff.mp hA.isIndexPartition
  ext i j
  have hbc : IsBlockConstant A (fun i' ↦ M i' j) :=
    (outLaplacian_mulVec_eq_zero_iff_isBlockConstant hKsym hKnn hA _).mp
      (funext fun i' ↦ congrFun (congrFun hLM i') j)
  rcases hAcov i with ⟨α, hiα⟩
  rw [← rowBlockAvg_def, rowBlockAvg_apply_of_mem hA.isIndexPartition hiα M j]
  have hsum : ∑ i' ∈ A α, M i' j = ((A α).card : ℝ) * M i j := by
    simpa using Finset.sum_congr rfl fun i' hi' ↦ (isBlockConstant_iff.mp hbc) α i' hi' i hiα
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hAne α).card_pos.ne')]

/-- Zero-eigenvalue multiplicity (Proposition 2 of von Luxburg 2007): `μ i = 0 ↔ i.1 < r`. -/
theorem eigenvalue_eq_zero_iff_lt {n r : ℕ} {K Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K) A)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) (i : Fin n) :
    μ i = 0 ↔ i.1 < r := by
  have hnn : ∀ t : Fin n, 0 ≤ μ t := hEig.eigenvalues_nonneg (posSemidef_outLaplacian hKsym hKnn)
  have hr : r ≤ n := hA.isIndexPartition.card_le
  have hlt : ∀ j : Fin r, μ (Fin.castLE hr j) = 0 := by
    have hsum := sum_eigenvalues_le_rowLaplacianQuad_of_orthonormal hEig hr
      (transpose_mul_partitionIndicatorMatrix hA.isIndexPartition)
    rw [rowLaplacianQuad_def, outLaplacian_mul_partitionIndicatorMatrix hKsym hKnn hA,
      inner_zero_right] at hsum
    have heq0 := le_antisymm hsum (Finset.sum_nonneg fun j _ ↦ hnn _)
    exact fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ hnn _).mp heq0 j (Finset.mem_univ j)
  refine ⟨fun hμ ↦ ?_, fun hi ↦ hlt ⟨i.1, hi⟩⟩
  by_contra hnot
  have hri : r ≤ i.1 := Nat.le_of_not_lt hnot
  have hr1 : r + 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt hri i.2)
  let Φ₁ := spectralSubmatrix Φ hr1
  have hLΦ : K.outLaplacian * Φ₁ = 0 := by
    ext a b
    have hμb : μ (Fin.castLE hr1 b) = 0 := le_antisymm
      (hμ ▸ hEig.mono (Fin.mk_le_mk.mpr (le_trans (Nat.le_of_lt_succ b.2) hri))) (hnn _)
    simpa [Φ₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, hμb] using
      congrFun (hEig.mulVec_col (Fin.castLE hr1 b)) a
  have hfactor : partitionIndicatorMatrix A * ((partitionIndicatorMatrix A)ᵀ * Φ₁) = Φ₁ := by
    rw [← Matrix.mul_assoc, partitionIndicatorMatrix_mul_transpose A]
    exact blockAvgMatrix_mul_eq_self_of_outLaplacian_mul_eq_zero hKsym hKnn hA hLΦ
  let C : Matrix (Fin r) (Fin (r + 1)) ℝ := (partitionIndicatorMatrix A)ᵀ * Φ₁
  have hCC : Cᵀ * C = 1 := by
    rw [show Cᵀ * C = Φ₁ᵀ * (partitionIndicatorMatrix A * C) by
        simp [C, Matrix.transpose_mul, Matrix.mul_assoc],
      hfactor, transpose_mul_spectralSubmatrix hEig.orth hr1]
  have hrank1 : (Cᵀ * C).rank = r + 1 := by simp [hCC, Matrix.rank_one]
  have hrank2 : (Cᵀ * C).rank ≤ r := (Matrix.rank_mul_le_left Cᵀ C).trans (Matrix.rank_le_width Cᵀ)
  omega

/-- Strict positivity `0 < μ i` for all eigenvalues indexed at or above `r ≤ i.1`. -/
theorem eigenvalue_pos_of_le {n r : ℕ} {K Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K) A)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) {i : Fin n} (hi : r ≤ i.1) :
    0 < μ i :=
  lt_of_le_of_ne (hEig.eigenvalues_nonneg (posSemidef_outLaplacian hKsym hKnn) i)
    (Ne.symm (mt (eigenvalue_eq_zero_iff_lt hKsym hKnn hA hEig i).mp (by omega)))

/-- Spectral gap positivity `0 < μ r` whenever `r < n`. -/
theorem eigenvalue_pos_of_lt {n r : ℕ} {K Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix) {A : Fin r → Finset (Fin n)}
    (hA : IsComponentPartition (similarityGraph K) A)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) (hr : r < n) : 0 < μ ⟨r, hr⟩ :=
  eigenvalue_pos_of_le hKsym hKnn hA hEig le_rfl

/-- Algebraic connectivity `0 < μ 1` when `similarityGraph K` is connected and `1 < n`. -/
theorem eigenvalue_one_pos_of_connected {n : ℕ} {K Φ : Matrix (Fin n) (Fin n) ℝ}
    {μ : Fin n → ℝ} (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix)
    (hconn : (similarityGraph K).Connected)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) (hn : 1 < n) : 0 < μ ⟨1, hn⟩ := by
  let c₀ := (similarityGraph K).connectedComponentMk ⟨0, Nat.zero_lt_of_lt hn⟩
  let e : Fin 1 ≃ (similarityGraph K).ConnectedComponent :=
    { toFun := fun _ ↦ c₀, invFun := fun _ ↦ 0,
      left_inv := fun _ ↦ Subsingleton.elim _ _,
      right_inv := SimpleGraph.ConnectedComponent.ind fun v ↦
        SimpleGraph.ConnectedComponent.eq.mpr (hconn _ v) }
  have hA : IsComponentPartition (similarityGraph K) (fun _ ↦ Finset.univ) :=
    isComponentPartition_iff.mpr ⟨e, fun _ ↦ Set.ext fun i ↦ by
      rw [Finset.mem_coe, SimpleGraph.ConnectedComponent.mem_supp_iff]
      simpa [e, c₀] using SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected _ _)⟩
  exact eigenvalue_pos_of_lt hKsym hKnn hA hEig hn

/-- Nullspace annihilation `K.outLaplacian * spectralSubmatrix Φ hℓn = 0` for `ℓ ≤ r`. -/
theorem outLaplacian_mul_spectralSubmatrix_eq_zero {n r ℓ : ℕ} {K Φ : Matrix (Fin n) (Fin n) ℝ}
    {μ : Fin n → ℝ} (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K) A)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) (hℓr : ℓ ≤ r) (hℓn : ℓ ≤ n) :
    K.outLaplacian * spectralSubmatrix Φ hℓn = 0 := by
  ext i k
  have hμ : μ (Fin.castLE hℓn k) = 0 :=
    (eigenvalue_eq_zero_iff_lt hKsym hKnn hA hEig _).mpr (lt_of_lt_of_le k.2 hℓr)
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hμ] using
    congrFun (hEig.mulVec_col (Fin.castLE hℓn k)) i

/-- Nullspace annihilation `K.outLaplacian * spectralProj Φ hℓn = 0` for `ℓ ≤ r`. -/
theorem outLaplacian_mul_spectralProj_eq_zero {n r ℓ : ℕ} {K Φ : Matrix (Fin n) (Fin n) ℝ}
    {μ : Fin n → ℝ} (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K) A)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) (hℓr : ℓ ≤ r) (hℓn : ℓ ≤ n) :
    K.outLaplacian * spectralProj Φ hℓn = 0 := by
  rw [spectralProj_def, ← Matrix.mul_assoc,
    outLaplacian_mul_spectralSubmatrix_eq_zero hKsym hKnn hA hEig hℓr hℓn, Matrix.zero_mul]

/-- Spectral block-averaging identity: `spectralProj Φ hr = blockAvgMatrix A`. -/
theorem spectralProj_eq_blockAvgMatrix {n r : ℕ} {K Φ : Matrix (Fin n) (Fin n) ℝ}
    {μ : Fin n → ℝ} (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K) A)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) (hr : r ≤ n) :
    spectralProj Φ hr = blockAvgMatrix A := by
  let P := partitionIndicatorMatrix A
  let Φr := spectralSubmatrix Φ hr
  have hblock := blockAvgMatrix_mul_eq_self_of_outLaplacian_mul_eq_zero hKsym hKnn hA
    (outLaplacian_mul_spectralSubmatrix_eq_zero hKsym hKnn hA hEig le_rfl hr)
  let C : Matrix (Fin r) (Fin r) ℝ := Pᵀ * Φr
  have hPC : P * C = Φr := by
    rw [show P * C = (P * Pᵀ) * Φr by simp [C, Matrix.mul_assoc],
      partitionIndicatorMatrix_mul_transpose A, hblock]
  have hCC : Cᵀ * C = 1 := by
    rw [show Cᵀ * C = Φrᵀ * (P * C) by simp [C, Matrix.transpose_mul, Matrix.mul_assoc], hPC,
      transpose_mul_spectralSubmatrix hEig.orth hr]
  have hCorth : C ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; exact hCC
  rw [spectralProj_def, show spectralSubmatrix Φ hr = P * C from hPC.symm, Matrix.transpose_mul,
    ← Matrix.mul_assoc (P * C), Matrix.mul_assoc P C Cᵀ, orthogonalGroup_mul_transpose hCorth,
    Matrix.mul_one, partitionIndicatorMatrix_mul_transpose A]

/-- Left multiplication by `spectralProj Φ hr` performs row-wise block averaging `rowBlockAvg A`. -/
theorem spectralProj_mul_eq_rowBlockAvg {n r : ℕ} {κ : Type*}
    {K Φ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix)
    {A : Fin r → Finset (Fin n)} (hA : IsComponentPartition (similarityGraph K) A)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) (hr : r ≤ n) (M : Matrix (Fin n) κ ℝ) :
    spectralProj Φ hr * M = rowBlockAvg A M := by
  rw [spectralProj_eq_blockAvgMatrix hKsym hKnn hA hEig hr, rowBlockAvg_def]

/-- Right multiplication by `spectralProj Φ hs` performs column-wise block averaging
`colBlockAvg B`. -/
theorem mul_spectralProj_eq_colBlockAvg {ι : Type*} {m s : ℕ}
    {K Φ : Matrix (Fin m) (Fin m) ℝ} {μ : Fin m → ℝ}
    (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix)
    {B : Fin s → Finset (Fin m)} (hB : IsComponentPartition (similarityGraph K) B)
    (hEig : IsAscendingEigenDecomp K.outLaplacian Φ μ) (hs : s ≤ m) (M : Matrix ι (Fin m) ℝ) :
    M * spectralProj Φ hs = colBlockAvg B M := by
  rw [spectralProj_eq_blockAvgMatrix hKsym hKnn hB hEig hs, colBlockAvg_def]

end Papers.arxiv_2607_16178
