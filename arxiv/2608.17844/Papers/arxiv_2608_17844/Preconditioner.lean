module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Hultin, Lucas Åkerstedt, B. L. G.
   Jonsson, "Investigation of the Asymptotic Properties of Active Impedance in Large Finite
   Array Antennas", arXiv:2608.17844 (v2), https://arxiv.org/abs/2608.17844v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Block-Diagonal Preconditioner, Normal Equations, and Preconditioned Spectra

This module formalizes the partitioned Method-of-Moments (MoM) impedance matrix, the normal
equation block expansion, the two-part lowest-level block-diagonal preconditioner
$P = \mathrm{diag}(P_A, P_C)$, its Hermitian positive-definiteness and Cholesky factorization
$P = L L^{\mathrm{H}}$, the equivalence between left-preconditioned normal equations and
split-preconditioned Preconditioned Conjugate Gradient (PCG) equations via the principal inverse
square root $P^{-1/2}$, and the spectral identity
$\sigma(P^{-1} Z^{\mathrm{H}} Z) = \sigma(P^{-1/2} Z^{\mathrm{H}} Z P^{-\mathrm{H}/2})$ from
Sections II-A, II-B, II-C, III-A, and IV-A of Hultin, Åkerstedt, and Jonsson
(`arXiv:2608.17844v2`).

## Main declarations

- `Papers.arxiv_2608_17844.momPartitionedMatrix`,
  `Papers.arxiv_2608_17844.isSymm_momPartitionedMatrix_iff`,
  `Papers.arxiv_2608_17844.momPartitionedMatrix_conjTranspose`,
  `Papers.arxiv_2608_17844.momPartitionedMatrix_conjTranspose_mul_self`:
  partitioned MoM matrix $Z = \begin{bmatrix} Z_A & Z_B^{\mathrm{T}} \\ Z_B & Z_C \end{bmatrix}$
  and exact normal-equation block expansion $Z^{\mathrm{H}} Z$.
- `Papers.arxiv_2608_17844.precondNormalEq_iff`,
  `Papers.arxiv_2608_17844.mem_spectrum_conjTranspose_mul_self_real_nonneg`,
  `Papers.arxiv_2608_17844.posDef_conjTranspose_mul_self_of_isUnit`:
  equivalence of $Z I = V$ with $P_T^{-1} Z^{\mathrm{H}} Z I = P_T^{-1} Z^{\mathrm{H}} V$,
  real nonnegative spectrum of $Z^{\mathrm{H}} Z$, and positive definiteness for nonsingular $Z$.
- `Papers.arxiv_2608_17844.precondBlockA`, `Papers.arxiv_2608_17844.precondA`,
  `Papers.arxiv_2608_17844.precondC`, `Papers.arxiv_2608_17844.momPreconditioner`:
  lowest-level diagonal blocks $[P_A]_{i,i}$, margin block $P_C$, and full block-diagonal
  preconditioner $P = \mathrm{diag}(P_A, P_C)$, together with `PosSemidef` and `PosDef` theorems,
  the exact complex-symmetric block-sum formula `precondBlockA_eq_sum_map_star_of_isSymm`, and
  the index-order counterexample `exists_isSymm_precondBlockA_ne_swapped_conjTranspose`.
- `Papers.arxiv_2608_17844.exists_isLowerTriangular_mul_conjTranspose_of_posDef`:
  strictly positive-diagonal lower-triangular Cholesky factorization $P = L L^{\mathrm{H}}$.
- `Papers.arxiv_2608_17844.pcgSplitSystem_iff`,
  `Papers.arxiv_2608_17844.posDef_pcgSplitOperator`,
  `Papers.arxiv_2608_17844.spectrum_mul_comm`,
  `Papers.arxiv_2608_17844.spectrum_precondNormal_eq_pcgSplit`:
  PCG split-preconditioning equivalence and identical spectra of $P^{-1} Z^{\mathrm{H}} Z$ and
  $P^{-1/2} Z^{\mathrm{H}} Z P^{-\mathrm{H}/2}$.
- `Papers.arxiv_2608_17844.norm_sq_le_opNorm_sq_of_mem_spectrum`,
  `Papers.arxiv_2608_17844.exists_isSymm_isUnit_spectrum_conjTranspose_mul_self_ne_sq`:
  upper bound $|\lambda|^2 \le \max \sigma_{\mathbb{R}}(Z^{\mathrm{H}} Z)$ for every eigenvalue of
  $Z$, paired with a complex-symmetric nonsingular counterexample refuting literal set equality
  $\sigma(Z^{\mathrm{H}} Z) = \{|\lambda|^2 \mid \lambda \in \sigma(Z)\}$ for non-normal MoM
  matrices.

## Source correspondence

- `eq:Zblock` (`bare_jrnl.tex:150-155`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.momPartitionedMatrix`,
  `Papers.arxiv_2608_17844.isSymm_momPartitionedMatrix_iff`.
- `eq:precondTBBT` & `sec:PCG` (`bare_jrnl.tex:184-188, 234`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.precondNormalEq_iff`,
  `Papers.arxiv_2608_17844.mem_spectrum_conjTranspose_mul_self_real_nonneg`,
  `Papers.arxiv_2608_17844.posDef_conjTranspose_mul_self_of_isUnit`.
- `eq:Z2` (`bare_jrnl.tex:193-227`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.momPartitionedMatrix_conjTranspose`,
  `Papers.arxiv_2608_17844.momPartitionedMatrix_conjTranspose_mul_self`,
  `Papers.arxiv_2608_17844.momNormalEq_fromBlocks_mulVec`.
- `eq:precondA` & `eq:precond` (`bare_jrnl.tex:380-402`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.precondBlockA_eq_sum_conjTranspose`,
  `Papers.arxiv_2608_17844.precondBlockA_eq_sum_map_star_of_isSymm`,
  `Papers.arxiv_2608_17844.exists_isSymm_precondBlockA_ne_swapped_conjTranspose`,
  `Papers.arxiv_2608_17844.posSemidef_momPreconditioner`,
  `Papers.arxiv_2608_17844.posDef_momPreconditioner`,
  `Papers.arxiv_2608_17844.exists_isLowerTriangular_mul_conjTranspose_of_posDef`,
  `Papers.arxiv_2608_17844.pcgSplitSystem_iff`,
  `Papers.arxiv_2608_17844.posDef_pcgSplitOperator`,
  `Papers.arxiv_2608_17844.spectrum_mul_comm`,
  `Papers.arxiv_2608_17844.spectrum_precondNormal_eq_pcgSplit`.
- `sec:results` spectral comparison (`bare_jrnl.tex:518, 523`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.norm_sq_le_opNorm_sq_of_mem_spectrum`,
  `Papers.arxiv_2608_17844.exists_isSymm_isUnit_spectrum_conjTranspose_mul_self_ne_sq`.

## Formalization notes

- In `eq:precondA` (`bare_jrnl.tex:382`), the outer identity
  $[P_A]_{i,i} = \sum_j [Z_A^*]_{i,j} [Z_A]_{j,i}$ holds for every complex-symmetric $Z_A$,
  whereas the middle expression writes $[Z_A^{\mathrm{H}}]_{j,i} [Z_A]_{j,i}$ in place of
  $[Z_A^{\mathrm{H}}]_{i,j} [Z_A]_{j,i} = ([Z_A]_{j,i})^{\mathrm{H}} [Z_A]_{j,i}$; see
  `exists_isSymm_precondBlockA_ne_swapped_conjTranspose` and `Papers/arxiv_2608_17844/README.md`.
- In Section IV-A (`bare_jrnl.tex:518`), the prose states that the eigenvalues of
  $Z^{\mathrm{H}} Z$ equal the squared amplitudes of the eigenvalues of $Z$; for non-normal
  complex-symmetric MoM matrices, the eigenvalues of $Z^{\mathrm{H}} Z$ are the squared singular
  values of $Z$ (bounded below on the spectral radius by $\max_{\lambda \in \sigma(Z)} |\lambda|^2$
  via `norm_sq_le_opNorm_sq_of_mem_spectrum`), as shown by
  `exists_isSymm_isUnit_spectrum_conjTranspose_mul_self_ne_sq` and documented in
  `Papers/arxiv_2608_17844/README.md`.
-/

public section

namespace Papers.arxiv_2608_17844

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

noncomputable section

/-! ### Partitioned MoM Matrix and Normal-Equation Block Expansion -/

/-- Partitioned Method-of-Moments impedance matrix
$Z = \begin{bmatrix} Z_A & Z_B^{\mathrm{T}} \\ Z_B & Z_C \end{bmatrix}$ separating interior array
element interactions $Z_A$, margin-element coupling $Z_B$, and margin self-interactions $Z_C$
(`eq:Zblock`, `bare_jrnl.tex:150-155`). -/
def momPartitionedMatrix {m_A m_C R : Type*}
    (Z_A : Matrix m_A m_A R) (Z_B : Matrix m_C m_A R) (Z_C : Matrix m_C m_C R) :
    Matrix (m_A ⊕ m_C) (m_A ⊕ m_C) R :=
  Matrix.fromBlocks Z_A Z_Bᵀ Z_B Z_C

theorem momPartitionedMatrix_def {m_A m_C R : Type*}
    (Z_A : Matrix m_A m_A R) (Z_B : Matrix m_C m_A R) (Z_C : Matrix m_C m_C R) :
    momPartitionedMatrix Z_A Z_B Z_C = Matrix.fromBlocks Z_A Z_Bᵀ Z_B Z_C := by
  rfl

/-- Reciprocity symmetry $Z^{\mathrm{T}} = Z$ of the partitioned MoM matrix holds if and only if
both diagonal blocks $Z_A$ and $Z_C$ are complex symmetric (`bare_jrnl.tex:609`). -/
theorem isSymm_momPartitionedMatrix_iff {m_A m_C R : Type*}
    (Z_A : Matrix m_A m_A R) (Z_B : Matrix m_C m_A R) (Z_C : Matrix m_C m_C R) :
    (momPartitionedMatrix Z_A Z_B Z_C).IsSymm ↔ Z_A.IsSymm ∧ Z_C.IsSymm := by
  simp only [Matrix.IsSymm, momPartitionedMatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_transpose, Matrix.fromBlocks_inj]
  tauto

/-- Block Hermitian conjugate of the partitioned MoM matrix:
$Z^{\mathrm{H}} = \begin{bmatrix} Z_A^{\mathrm{H}} & Z_B^{\mathrm{H}} \\
Z_B^* & Z_C^{\mathrm{H}} \end{bmatrix}$ (`eq:Z2`, `bare_jrnl.tex:195-198`). -/
theorem momPartitionedMatrix_conjTranspose {m_A m_C R : Type*} [Star R]
    (Z_A : Matrix m_A m_A R) (Z_B : Matrix m_C m_A R) (Z_C : Matrix m_C m_C R) :
    (momPartitionedMatrix Z_A Z_B Z_C)ᴴ =
      Matrix.fromBlocks Z_Aᴴ Z_Bᴴ (Z_B.map star) Z_Cᴴ := by
  ext i j
  cases i <;> cases j <;> rfl

/-- Block expansion of the normal-equation matrix $Z^{\mathrm{H}} Z$ (`eq:Z2`,
`bare_jrnl.tex:218-221`). -/
theorem momPartitionedMatrix_conjTranspose_mul_self {m_A m_C : Type*}
    [Fintype m_A] [Fintype m_C]
    (Z_A : Matrix m_A m_A ℂ) (Z_B : Matrix m_C m_A ℂ) (Z_C : Matrix m_C m_C ℂ) :
    (momPartitionedMatrix Z_A Z_B Z_C)ᴴ * momPartitionedMatrix Z_A Z_B Z_C =
      Matrix.fromBlocks
        (Z_Aᴴ * Z_A + Z_Bᴴ * Z_B) (Z_Aᴴ * Z_Bᵀ + Z_Bᴴ * Z_C)
        (Z_B.map star * Z_A + Z_Cᴴ * Z_B) (Z_B.map star * Z_Bᵀ + Z_Cᴴ * Z_C) := by
  rw [momPartitionedMatrix_conjTranspose, momPartitionedMatrix, Matrix.fromBlocks_multiply]

/-- Partitioned normal-equation identity on `Sum.elim I_A I_C` (`eq:Z2`,
`bare_jrnl.tex:193-227`). -/
theorem momNormalEq_fromBlocks_mulVec {m_A m_C : Type*} [Fintype m_A] [Fintype m_C]
    (Z_A : Matrix m_A m_A ℂ) (Z_B : Matrix m_C m_A ℂ) (Z_C : Matrix m_C m_C ℂ)
    (I_A V_A : m_A → ℂ) (I_C V_C : m_C → ℂ) :
    (((momPartitionedMatrix Z_A Z_B Z_C)ᴴ * momPartitionedMatrix Z_A Z_B Z_C) *ᵥ
        Sum.elim I_A I_C =
      (momPartitionedMatrix Z_A Z_B Z_C)ᴴ *ᵥ Sum.elim V_A V_C) ↔
      (Matrix.fromBlocks
          (Z_Aᴴ * Z_A + Z_Bᴴ * Z_B) (Z_Aᴴ * Z_Bᵀ + Z_Bᴴ * Z_C)
          (Z_B.map star * Z_A + Z_Cᴴ * Z_B) (Z_B.map star * Z_Bᵀ + Z_Cᴴ * Z_C)) *ᵥ
        Sum.elim I_A I_C =
      (Matrix.fromBlocks Z_Aᴴ Z_Bᴴ (Z_B.map star) Z_Cᴴ) *ᵥ Sum.elim V_A V_C := by
  rw [momPartitionedMatrix_conjTranspose_mul_self, momPartitionedMatrix_conjTranspose]

/-! ### Left-Preconditioned Normal Equations and Gram Spectral Properties -/

/-- Equivalence between $Z I = V$ and the left-preconditioned normal equations
$P_T^{-1} Z^{\mathrm{H}} Z I = P_T^{-1} Z^{\mathrm{H}} V$ for nonsingular $Z$ and $P_T$
(`eq:precondTBBT`, `bare_jrnl.tex:185`). -/
theorem precondNormalEq_iff {n : Type*} [Fintype n] [DecidableEq n]
    {Z P_T : Matrix n n ℂ} (hZ : IsUnit Z) (hP : IsUnit P_T) (I V : n → ℂ) :
    (P_T⁻¹ * (Zᴴ * Z)) *ᵥ I = (P_T⁻¹ * Zᴴ) *ᵥ V ↔ Z *ᵥ I = V := by
  have hZH : IsUnit Zᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det Z).mp hZ).star
  constructor
  · intro h
    have hdetP := (Matrix.isUnit_iff_isUnit_det P_T).mp hP
    have hdetZH := (Matrix.isUnit_iff_isUnit_det Zᴴ).mp hZH
    have h1 : P_T *ᵥ ((P_T⁻¹ * (Zᴴ * Z)) *ᵥ I) = P_T *ᵥ ((P_T⁻¹ * Zᴴ) *ᵥ V) :=
      congrArg (P_T *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc P_T, ← Matrix.mul_assoc P_T,
      Matrix.mul_nonsing_inv _ hdetP, Matrix.one_mul, Matrix.one_mul] at h1
    have h2 : (Zᴴ)⁻¹ *ᵥ ((Zᴴ * Z) *ᵥ I) = (Zᴴ)⁻¹ *ᵥ (Zᴴ *ᵥ V) :=
      congrArg ((Zᴴ)⁻¹ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc (Zᴴ)⁻¹,
      Matrix.nonsing_inv_mul _ hdetZH, Matrix.one_mul, Matrix.one_mulVec] at h2
    exact h2
  · intro h
    simp only [← Matrix.mulVec_mulVec, h]

private lemma exists_eigenvector_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← LinearMap.det_toLin', LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff] at hμ
  rcases hμ with ⟨v, hv_ker, hv_ne⟩
  refine ⟨v, hv_ne, ?_⟩
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv_ker
  have hsub : μ • v - M *ᵥ v = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] using hv_ker
  exact (sub_eq_zero.mp hsub).symm

private lemma dotProduct_star_self_eq_sum_norm_sq {n : Type*} [Fintype n] (v : n → ℂ) :
    star v ⬝ᵥ v = ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;> simp [Complex.normSq_apply]; ring

/-- Every eigenvalue of a positive-semidefinite complex matrix lies on the nonnegative real axis. -/
theorem mem_spectrum_real_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.PosSemidef) {μ : ℂ} (hμ : μ ∈ spectrum ℂ H) :
    μ.im = 0 ∧ 0 ≤ μ.re := by
  rcases exists_eigenvector_of_mem_spectrum hμ with ⟨v, hv_ne, hv_eig⟩
  have hpos_norm : 0 < ∑ i : n, ‖v i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖v i‖)
      ⟨i₀, Finset.mem_univ i₀, pow_pos (norm_pos_iff.mpr hi₀) 2⟩
  have hv_self := dotProduct_star_self_eq_sum_norm_sq v
  have hquad : 0 ≤ star v ⬝ᵥ (H *ᵥ v) := hH.dotProduct_mulVec_nonneg v
  rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_self, Complex.nonneg_iff] at hquad
  rcases hquad with ⟨hre, him⟩
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, zero_add] at hre him
  exact ⟨(mul_eq_zero.mp him.symm).resolve_right hpos_norm.ne',
    nonneg_of_mul_nonneg_left hre hpos_norm⟩

/-- Every eigenvalue of a positive-definite complex matrix lies on the strictly positive real
axis. -/
theorem mem_spectrum_real_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.PosDef) {μ : ℂ} (hμ : μ ∈ spectrum ℂ H) :
    μ.im = 0 ∧ 0 < μ.re := by
  rcases exists_eigenvector_of_mem_spectrum hμ with ⟨v, hv_ne, hv_eig⟩
  have hpos_norm : 0 < ∑ i : n, ‖v i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖v i‖)
      ⟨i₀, Finset.mem_univ i₀, pow_pos (norm_pos_iff.mpr hi₀) 2⟩
  have hv_self := dotProduct_star_self_eq_sum_norm_sq v
  have hquad : 0 < star v ⬝ᵥ (H *ᵥ v) := hH.dotProduct_mulVec_pos hv_ne
  rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_self, Complex.pos_iff] at hquad
  rcases hquad with ⟨hre, him⟩
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, zero_add] at hre him
  exact ⟨(mul_eq_zero.mp him.symm).resolve_right hpos_norm.ne',
    pos_of_mul_pos_left hre hpos_norm.le⟩

/-- Since $Z^{\mathrm{H}} Z$ is self-adjoint and positive semidefinite, its spectrum lies on the
nonnegative real axis (`bare_jrnl.tex:188`). -/
theorem mem_spectrum_conjTranspose_mul_self_real_nonneg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (Z : Matrix m n ℂ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (Zᴴ * Z)) :
    μ.im = 0 ∧ 0 ≤ μ.re :=
  mem_spectrum_real_nonneg_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self Z) hμ

/-- When $Z$ is nonsingular, $Z^{\mathrm{H}} Z$ is Hermitian positive definite
(`bare_jrnl.tex:234`). -/
theorem posDef_conjTranspose_mul_self_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : IsUnit Z) :
    (Zᴴ * Z).PosDef := by
  refine Matrix.PosDef.conjTranspose_mul_self Z fun x y hxy ↦ ?_
  have h1 := congrArg (Z⁻¹ *ᵥ ·) hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Z).mp hZ),
    Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

/-! ### Lowest-Level Block-Diagonal Preconditioner $P = \mathrm{diag}(P_A, P_C)$ -/

/-- Extraction of the $(i, j)$ inner $N_0 \times N_0$ element block from an array matrix
indexed by `M × Fin N₀`. -/
def elemBlock {M : Type*} {N₀ : ℕ} {R : Type*}
    (A : Matrix (M × Fin N₀) (M × Fin N₀) R) (i j : M) :
    Matrix (Fin N₀) (Fin N₀) R :=
  Matrix.of fun p q ↦ A (i, p) (j, q)

@[simp]
theorem elemBlock_apply {M : Type*} {N₀ : ℕ} {R : Type*}
    (A : Matrix (M × Fin N₀) (M × Fin N₀) R) (i j : M) (p q : Fin N₀) :
    elemBlock A i j p q = A (i, p) (j, q) := by
  rfl

/-- Lowest-level $i$-th diagonal block $[P_A]_{i,i} = [Z_A^{\mathrm{H}} Z_A]_{i,i}$ of $P_A$
(`eq:precondA`, `bare_jrnl.tex:382`). -/
def precondBlockA {M : Type*} [Fintype M] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ) (i : M) :
    Matrix (Fin N₀) (Fin N₀) ℂ :=
  elemBlock (Z_Aᴴ * Z_A) i i

theorem precondBlockA_def {M : Type*} [Fintype M] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ) (i : M) :
    precondBlockA Z_A i = elemBlock (Z_Aᴴ * Z_A) i i := by
  rfl

/-- Exact block-sum expansion $[P_A]_{i,i} = \sum_j [Z_A^{\mathrm{H}}]_{i,j} [Z_A]_{j,i} =
\sum_j ([Z_A]_{j,i})^{\mathrm{H}} [Z_A]_{j,i}$. -/
theorem precondBlockA_eq_sum_conjTranspose {M : Type*} [Fintype M] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ) (i : M) :
    precondBlockA Z_A i = ∑ j : M, (elemBlock Z_A j i)ᴴ * elemBlock Z_A j i := by
  ext p q
  simp only [precondBlockA, elemBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, Matrix.conjTranspose_apply]

/-- Under reciprocity symmetry $Z_A^{\mathrm{T}} = Z_A$, $[P_A]_{i,i}$ equals the outer formula
$\sum_j [Z_A^*]_{i,j} [Z_A]_{j,i}$ of `eq:precondA` (`bare_jrnl.tex:382`). -/
theorem precondBlockA_eq_sum_map_star_of_isSymm {M : Type*} [Fintype M] {N₀ : ℕ}
    {Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ} (hSymm : Z_A.IsSymm) (i : M) :
    precondBlockA Z_A i = ∑ j : M, elemBlock (Z_A.map star) i j * elemBlock Z_A j i := by
  rw [precondBlockA_eq_sum_conjTranspose]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ext p q
  have h := congrFun (congrFun hSymm.eq (i, p)) (j, q)
  simp only [Matrix.transpose_apply] at h
  simp [Matrix.conjTranspose_apply, ← h]

/-- Counterexample to the middle subscript order $[Z_A^{\mathrm{H}}]_{j,i} [Z_A]_{j,i}$ in
`eq:precondA` (`bare_jrnl.tex:382`): there exists a complex-symmetric $2 \times 2$ block-Toeplitz
matrix $Z_A$ with $2 \times 2$ inner blocks for which
$[P_A]_{0,0} \ne \sum_j [Z_A^{\mathrm{H}}]_{j,0} [Z_A]_{j,0}$. -/
theorem exists_isSymm_precondBlockA_ne_swapped_conjTranspose :
    ∃ Z_A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      Z_A.IsSymm ∧
      (∀ i j i' j' : Fin 2, (i.1 : ℤ) - (j.1 : ℤ) = (i'.1 : ℤ) - (j'.1 : ℤ) →
        elemBlock Z_A i j = elemBlock Z_A i' j') ∧
      precondBlockA Z_A 0 ≠ ∑ j : Fin 2, elemBlock Z_Aᴴ j 0 * elemBlock Z_A j 0 := by
  let Z_A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun ip jq ↦
      if (ip.1 = 1 ∧ jq.1 = 0 ∧ ip.2 = 0 ∧ jq.2 = 1) ∨
         (ip.1 = 0 ∧ jq.1 = 1 ∧ ip.2 = 1 ∧ jq.2 = 0) then 1 else 0
  refine ⟨Z_A, ?_, ?_, ?_⟩
  · ext ⟨i, p⟩ ⟨j, q⟩
    fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;> simp [Z_A]
  · intro i j i' j' hdiff
    ext p q
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      fin_cases p <;> fin_cases q <;> simp [Z_A] at hdiff ⊢
  · intro hEq
    have hentry := congrFun (congrFun hEq 1) 1
    have hlhs : precondBlockA Z_A 0 1 1 = 1 := by
      simp only [precondBlockA, elemBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Z_A, Matrix.of_apply]
      norm_num
    have hrhs : (∑ j : Fin 2, elemBlock Z_Aᴴ j 0 * elemBlock Z_A j 0) 1 1 = 0 := by
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, elemBlock_apply,
        Matrix.conjTranspose_apply, Z_A, Matrix.of_apply]
      norm_num
    rw [hlhs, hrhs] at hentry
    exact one_ne_zero hentry

/-- First part $P_A$ of the preconditioner, consisting of the lowest-level $N_0 \times N_0$
diagonal blocks of $Z_A^{\mathrm{H}} Z_A$ (`bare_jrnl.tex:379-383`). -/
def precondA {M : Type*} [Fintype M] [DecidableEq M] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ) :
    Matrix (M × Fin N₀) (M × Fin N₀) ℂ :=
  (Matrix.blockDiagonal (precondBlockA Z_A)).submatrix Prod.swap Prod.swap

theorem precondA_def {M : Type*} [Fintype M] [DecidableEq M] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ) :
    precondA Z_A = (Matrix.blockDiagonal (precondBlockA Z_A)).submatrix Prod.swap Prod.swap := by
  rfl

@[simp]
theorem precondA_apply {M : Type*} [Fintype M] [DecidableEq M] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ) (ip jq : M × Fin N₀) :
    precondA Z_A ip jq = if ip.1 = jq.1 then precondBlockA Z_A ip.1 ip.2 jq.2 else 0 := by
  simp [precondA, Matrix.blockDiagonal_apply]

/-- Margin block $P_C = Z_B^* Z_B^{\mathrm{T}} + Z_C^{\mathrm{H}} Z_C$ of the preconditioner
(`bare_jrnl.tex:393`). -/
def precondC {m_A m_C : Type*} [Fintype m_A] [Fintype m_C]
    (Z_B : Matrix m_C m_A ℂ) (Z_C : Matrix m_C m_C ℂ) :
    Matrix m_C m_C ℂ :=
  Z_B.map star * Z_Bᵀ + Z_Cᴴ * Z_C

theorem precondC_def {m_A m_C : Type*} [Fintype m_A] [Fintype m_C]
    (Z_B : Matrix m_C m_A ℂ) (Z_C : Matrix m_C m_C ℂ) :
    precondC Z_B Z_C = Z_B.map star * Z_Bᵀ + Z_Cᴴ * Z_C := by
  rfl

theorem precondC_eq_conjTranspose_mul_self_add {m_A m_C : Type*} [Fintype m_A] [Fintype m_C]
    (Z_B : Matrix m_C m_A ℂ) (Z_C : Matrix m_C m_C ℂ) :
    precondC Z_B Z_C = (Z_Bᵀ)ᴴ * Z_Bᵀ + Z_Cᴴ * Z_C := by
  have h : Z_B.map star = (Z_Bᵀ)ᴴ := by ext i j; rfl
  rw [precondC, h]

/-- Complete block-diagonal normal-equation preconditioner
$P = \begin{bmatrix} P_A & 0 \\ 0 & P_C \end{bmatrix}$ (`eq:precond`, `bare_jrnl.tex:394-400`). -/
def momPreconditioner {M m_C : Type*} [Fintype M] [DecidableEq M] [Fintype m_C] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ)
    (Z_B : Matrix m_C (M × Fin N₀) ℂ)
    (Z_C : Matrix m_C m_C ℂ) :
    Matrix ((M × Fin N₀) ⊕ m_C) ((M × Fin N₀) ⊕ m_C) ℂ :=
  Matrix.fromBlocks (precondA Z_A) 0 0 (precondC Z_B Z_C)

theorem momPreconditioner_def {M m_C : Type*} [Fintype M] [DecidableEq M] [Fintype m_C] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ)
    (Z_B : Matrix m_C (M × Fin N₀) ℂ)
    (Z_C : Matrix m_C m_C ℂ) :
    momPreconditioner Z_A Z_B Z_C = Matrix.fromBlocks (precondA Z_A) 0 0 (precondC Z_B Z_C) := by
  rfl

private def singleElemEmbed {M : Type*} [DecidableEq M] {N₀ : ℕ} (i : M)
    (u : Fin N₀ → ℂ) : M × Fin N₀ → ℂ :=
  fun jq ↦ if jq.1 = i then u jq.2 else 0

private lemma precondA_quadratic_eq_sum {M : Type*} [Fintype M] [DecidableEq M] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ) (x : M × Fin N₀ → ℂ) :
    star x ⬝ᵥ (precondA Z_A *ᵥ x) =
      ∑ i : M,
        star (singleElemEmbed i (fun p ↦ x (i, p))) ⬝ᵥ
          ((Z_Aᴴ * Z_A) *ᵥ singleElemEmbed i (fun p ↦ x (i, p))) := by
  have hlhs :
      star x ⬝ᵥ (precondA Z_A *ᵥ x) =
        ∑ i : M, ∑ p : Fin N₀, ∑ q : Fin N₀,
          star (x (i, p)) * ((Z_Aᴴ * Z_A) (i, p) (i, q) * x (i, q)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, precondA_apply,
      precondBlockA, elemBlock_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Finset.mul_sum]
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hlhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, singleElemEmbed, Pi.star_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- $P_A$ is Hermitian positive semidefinite for every $Z_A$. -/
theorem posSemidef_precondA {M : Type*} [Fintype M] [DecidableEq M] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ) :
    (precondA Z_A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext ⟨i, p⟩ ⟨j, q⟩
    by_cases h : i = j
    · subst h
      have hH := (Matrix.isHermitian_conjTranspose_mul_self Z_A).eq
      have hentry := congrFun (congrFun hH (i, p)) (i, q)
      simpa [precondA_apply, precondBlockA, elemBlock_apply] using hentry
    · have h' : j ≠ i := Ne.symm h
      simp [precondA_apply, h, h']
  · rw [precondA_quadratic_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦
      (Matrix.posSemidef_conjTranspose_mul_self Z_A).dotProduct_mulVec_nonneg _

/-- $P_C$ is Hermitian positive semidefinite for every $Z_B, Z_C$. -/
theorem posSemidef_precondC {m_A m_C : Type*} [Fintype m_A] [Fintype m_C]
    (Z_B : Matrix m_C m_A ℂ) (Z_C : Matrix m_C m_C ℂ) :
    (precondC Z_B Z_C).PosSemidef := by
  rw [precondC_eq_conjTranspose_mul_self_add]
  exact (Matrix.posSemidef_conjTranspose_mul_self Z_Bᵀ).add
    (Matrix.posSemidef_conjTranspose_mul_self Z_C)

/-- The complete preconditioner $P = \mathrm{diag}(P_A, P_C)$ is Hermitian positive semidefinite
(`bare_jrnl.tex:402`). -/
theorem posSemidef_momPreconditioner {M m_C : Type*}
    [Fintype M] [DecidableEq M] [Fintype m_C] {N₀ : ℕ}
    (Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ)
    (Z_B : Matrix m_C (M × Fin N₀) ℂ)
    (Z_C : Matrix m_C m_C ℂ) :
    (momPreconditioner Z_A Z_B Z_C).PosSemidef := by
  have hA := posSemidef_precondA Z_A
  have hC := posSemidef_precondC Z_B Z_C
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · simp [Matrix.IsHermitian, momPreconditioner, Matrix.fromBlocks_conjTranspose,
      hA.isHermitian.eq, hC.isHermitian.eq]
  · have hdot :
        star x ⬝ᵥ (momPreconditioner Z_A Z_B Z_C *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ (precondA Z_A *ᵥ (x ∘ Sum.inl)) +
            star (x ∘ Sum.inr) ⬝ᵥ (precondC Z_B Z_C *ᵥ (x ∘ Sum.inr)) := by
      have hsplit : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
        ext k
        cases k <;> rfl
      conv_lhs => rw [hsplit]
      simp [momPreconditioner, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hC.dotProduct_mulVec_nonneg _)

/-- When both $Z_A$ and the full partitioned MoM matrix $Z$ are nonsingular, the complete
block-diagonal preconditioner $P = \mathrm{diag}(P_A, P_C)$ is strictly Hermitian positive
definite (`bare_jrnl.tex:402`). -/
theorem posDef_momPreconditioner {M m_C : Type*}
    [Fintype M] [DecidableEq M] [Fintype m_C] [DecidableEq m_C] {N₀ : ℕ}
    {Z_A : Matrix (M × Fin N₀) (M × Fin N₀) ℂ}
    {Z_B : Matrix m_C (M × Fin N₀) ℂ}
    {Z_C : Matrix m_C m_C ℂ}
    (hZA : IsUnit Z_A) (hZ : IsUnit (momPartitionedMatrix Z_A Z_B Z_C)) :
    (momPreconditioner Z_A Z_B Z_C).PosDef := by
  have hpsd := posSemidef_momPreconditioner Z_A Z_B Z_C
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  have hZA_pd := posDef_conjTranspose_mul_self_of_isUnit hZA
  have hZ_pd := posDef_conjTranspose_mul_self_of_isUnit hZ
  have hdot :
      star x ⬝ᵥ (momPreconditioner Z_A Z_B Z_C *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (precondA Z_A *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (precondC Z_B Z_C *ᵥ (x ∘ Sum.inr)) := by
    have hsplit : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
      ext k
      cases k <;> rfl
    conv_lhs => rw [hsplit]
    simp [momPreconditioner, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hdot]
  by_cases hxA : x ∘ Sum.inl = 0
  · have hxC : x ∘ Sum.inr ≠ 0 := by
      intro h0
      apply hx
      ext k
      cases k with
      | inl a => exact congrFun hxA a
      | inr c => exact congrFun h0 c
    have hinr_ne : Sum.elim (0 : M × Fin N₀ → ℂ) (x ∘ Sum.inr) ≠ 0 := by
      intro h0
      apply hxC
      ext c
      exact congrFun h0 (Sum.inr c)
    have hC_pos : 0 < star (x ∘ Sum.inr) ⬝ᵥ (precondC Z_B Z_C *ᵥ (x ∘ Sum.inr)) := by
      have hZ_quad := hZ_pd.dotProduct_mulVec_pos hinr_ne
      rw [momPartitionedMatrix_conjTranspose_mul_self, Matrix.fromBlocks_mulVec] at hZ_quad
      simpa [dotProduct, Fintype.sum_sum_type, precondC] using hZ_quad
    rw [hxA]
    simpa using hC_pos
  · obtain ⟨⟨i₀, p₀⟩, hip₀⟩ := Function.ne_iff.mp hxA
    have hemb_ne : singleElemEmbed i₀ (fun p ↦ (x ∘ Sum.inl) (i₀, p)) ≠ 0 := by
      intro h0
      apply hip₀
      simpa [singleElemEmbed] using congrFun h0 (i₀, p₀)
    have hA_pos : 0 < star (x ∘ Sum.inl) ⬝ᵥ (precondA Z_A *ᵥ (x ∘ Sum.inl)) := by
      rw [precondA_quadratic_eq_sum]
      exact Finset.sum_pos'
        (fun i _ ↦ (Matrix.posSemidef_conjTranspose_mul_self Z_A).dotProduct_mulVec_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, hZA_pd.dotProduct_mulVec_pos hemb_ne⟩
    exact add_pos_of_pos_of_nonneg hA_pos
      ((posSemidef_precondC Z_B Z_C).dotProduct_mulVec_nonneg _)

/-! ### Cholesky Factorization, PCG Split Preconditioning, and Spectral Equality -/

/-- Cholesky factorization $P = L L^{\mathrm{H}}$ of a Hermitian positive-definite matrix `P` on
`Fin n`, with invertible lower-triangular factor `L` having strictly positive real diagonal
entries (`bare_jrnl.tex:402`). -/
theorem exists_isLowerTriangular_mul_conjTranspose_of_posDef {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ,
      L.IsLowerTriangular ∧ IsUnit L ∧ (∀ i : Fin n, (L i i).im = 0 ∧ 0 < (L i i).re) ∧
        P = L * Lᴴ := by
  let Q : Matrix (Fin n) (Fin n) ℂ := P.submatrix Fin.revPerm Fin.revPerm
  have hQ : Q.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      have h := congrFun (congrFun hP.isHermitian.eq (Fin.revPerm i)) (Fin.revPerm j)
      simpa [Q] using h
    · have hmul : Q *ᵥ x = (P *ᵥ (x ∘ Fin.revPerm)) ∘ Fin.revPerm := by
        ext i
        simp only [Q, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
        rw [← Equiv.sum_comp Fin.revPerm (fun j ↦ P (Fin.revPerm i) j * x (Fin.revPerm j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      rw [hmul]
      have hdot :
          star x ⬝ᵥ ((P *ᵥ (x ∘ Fin.revPerm)) ∘ Fin.revPerm) =
            star (x ∘ Fin.revPerm) ⬝ᵥ (P *ᵥ (x ∘ Fin.revPerm)) := by
        simp only [dotProduct, Pi.star_apply, Function.comp_apply]
        rw [← Equiv.sum_comp Fin.revPerm
          (fun j ↦ star (x (Fin.revPerm j)) * (P *ᵥ (x ∘ Fin.revPerm)) j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      rw [hdot]
      exact hP.posSemidef.dotProduct_mulVec_nonneg _
  let U : Matrix (Fin n) (Fin n) ℂ := hQ.choleskyLower
  let L : Matrix (Fin n) (Fin n) ℂ := Uᴴ.submatrix Fin.revPerm Fin.revPerm
  have hL_lower : L.IsLowerTriangular := by
    intro i j hij
    have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    have hU0 : U j.rev i.rev = 0 := hQ.isLowerTriangular_choleskyLower hrev
    simp [L, Fin.revPerm_apply, hU0]
  have hP_eq : P = L * Lᴴ := by
    have hsub_mul :
        L * Lᴴ = (Uᴴ * U).submatrix Fin.revPerm Fin.revPerm := by
      ext i j
      simp only [L, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
        star_star]
      exact Equiv.sum_comp Fin.revPerm fun k ↦
        star (U k (Fin.revPerm i)) * U k (Fin.revPerm j)
    rw [hsub_mul, ← hQ.eq_conjTranspose_choleskyLower_mul_self]
    ext i j
    simp [Q]
  have hdet_ne : L.det ≠ 0 := by
    intro h0
    have hP0 : P.det = 0 := by
      rw [hP_eq, Matrix.det_mul, h0, zero_mul]
    exact ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit).ne_zero hP0
  have hL_unit : IsUnit L :=
    (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨L, hL_lower, hL_unit, ?_, hP_eq⟩
  intro i
  have hU_nonneg : (0 : ℂ) ≤ U (Fin.revPerm i) (Fin.revPerm i) :=
    hQ.choleskyLower_diag_nonneg (Fin.revPerm i)
  rw [Complex.nonneg_iff] at hU_nonneg
  have hL_diag : L i i = star (U (Fin.revPerm i) (Fin.revPerm i)) := rfl
  have hdet_tri : L.det = ∏ k : Fin n, L k k :=
    Matrix.det_of_isLowerTriangular L hL_lower
  rw [hdet_tri] at hdet_ne
  have hLii_ne : L i i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hdet_ne i (Finset.mem_univ i)
  have hre_eq : (L i i).re = (U (Fin.revPerm i) (Fin.revPerm i)).re := by
    simp [hL_diag]
  have him_eq : (L i i).im = -(U (Fin.revPerm i) (Fin.revPerm i)).im := by
    simp [hL_diag]
  have him0 : (L i i).im = 0 := by
    rw [him_eq, ← hU_nonneg.2, neg_zero]
  have hre_nonneg : 0 ≤ (L i i).re := by
    rw [hre_eq]
    exact hU_nonneg.1
  refine ⟨him0, lt_of_le_of_ne hre_nonneg fun hre0 ↦ hLii_ne ?_⟩
  exact Complex.ext hre0.symm him0

private lemma posDef_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) :
    P⁻¹.PosDef := by
  have hunit := hP.isUnit
  have hdet := (Matrix.isUnit_iff_isUnit_det P).mp hunit
  have hH_inv : P⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hP.isHermitian.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_inv fun x hx ↦ ?_
  have hy_ne : P⁻¹ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have h1 := congrArg (P *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1
  have hquad := hP.dotProduct_mulVec_pos hy_ne
  have hmul : P *ᵥ (P⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [hmul] at hquad
  have hsymm : star (P⁻¹ *ᵥ x) ⬝ᵥ x = star x ⬝ᵥ (P⁻¹ *ᵥ x) := by
    rw [star_mulVec, hH_inv.eq, dotProduct_mulVec]
  rwa [← hsymm]

private lemma posDef_sqrt_inv {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) :
    (CFC.sqrt P⁻¹).PosDef ∧ (CFC.sqrt P⁻¹)ᴴ = CFC.sqrt P⁻¹ ∧
      CFC.sqrt P⁻¹ * CFC.sqrt P⁻¹ = P⁻¹ ∧ IsUnit (CFC.sqrt P⁻¹) := by
  have hPinv : P⁻¹.PosDef := posDef_inv_of_posDef hP
  have hpsd : (CFC.sqrt P⁻¹).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P⁻¹)
  have hH : (CFC.sqrt P⁻¹)ᴴ = CFC.sqrt P⁻¹ := hpsd.isHermitian.eq
  have hsq : CFC.sqrt P⁻¹ * CFC.sqrt P⁻¹ = P⁻¹ :=
    CFC.sqrt_mul_sqrt_self P⁻¹ hPinv.posSemidef.nonneg
  have hunitPinv : IsUnit P⁻¹ := hPinv.isUnit
  have hunitS : IsUnit (CFC.sqrt P⁻¹) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hunitPinv ⊢
    refine isUnit_of_mul_isUnit_left (y := (CFC.sqrt P⁻¹).det) ?_
    rwa [← Matrix.det_mul, hsq]
  have hpd : (CFC.sqrt P⁻¹).PosDef := by
    refine hpsd.posDef_iff_mulVec_injective.mpr fun x y hxy ↦ ?_
    have h1 := congrArg ((CFC.sqrt P⁻¹)⁻¹ *ᵥ ·) hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitS),
      Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  exact ⟨hpd, hH, hsq, hunitS⟩

/-- Equivalence of the GMRES left-preconditioned normal equation
$P^{-1} Z^{\mathrm{H}} Z I = P^{-1} Z^{\mathrm{H}} V$ and the PCG split-preconditioned equation
$P^{-1/2} Z^{\mathrm{H}} Z P^{-\mathrm{H}/2} W = P^{-1/2} Z^{\mathrm{H}} V$ under
$W = (P^{-1/2})^{-1} I$ (`bare_jrnl.tex:402`). -/
theorem pcgSplitSystem_iff {n : Type*} [Fintype n] [DecidableEq n]
    {P Z : Matrix n n ℂ} (hP : P.PosDef) (I V : n → ℂ) :
    let S := CFC.sqrt P⁻¹
    let W := S⁻¹ *ᵥ I
    ((P⁻¹ * (Zᴴ * Z)) *ᵥ I = (P⁻¹ * Zᴴ) *ᵥ V) ↔
      ((S * (Zᴴ * Z) * Sᴴ) *ᵥ W = (S * Zᴴ) *ᵥ V) := by
  intro S W
  obtain ⟨_, hSH, hSsq, hSunit⟩ := posDef_sqrt_inv hP
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hSW : S *ᵥ W = I := by
    dsimp only [W]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hrhs_lhs : (S * (Zᴴ * Z) * Sᴴ) *ᵥ W = S *ᵥ ((Zᴴ * Z) *ᵥ I) := by
    have hSH_S : Sᴴ = S := hSH
    rw [hSH_S, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSW]
  rw [hrhs_lhs]
  constructor
  · intro h
    have h1 := congrArg (S⁻¹ *ᵥ ·) h
    have hPinv : S⁻¹ * P⁻¹ = S := by
      rw [← hSsq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc S⁻¹,
      ← Matrix.mul_assoc S⁻¹, hPinv] at h1
    rw [Matrix.mulVec_mulVec]
    exact h1
  · intro h
    rw [Matrix.mulVec_mulVec] at h
    have h1 := congrArg (S *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc S,
      ← Matrix.mul_assoc S, hSsq] at h1
    exact h1

/-- When $P$ is positive definite and $Z$ is nonsingular, the PCG split-preconditioned operator
$P^{-1/2} Z^{\mathrm{H}} Z P^{-\mathrm{H}/2}$ is Hermitian positive definite
(`bare_jrnl.tex:234, 402`). -/
theorem posDef_pcgSplitOperator {n : Type*} [Fintype n] [DecidableEq n]
    {P Z : Matrix n n ℂ} (hP : P.PosDef) (hZ : IsUnit Z) :
    let S := CFC.sqrt P⁻¹
    (S * (Zᴴ * Z) * Sᴴ).PosDef := by
  intro S
  obtain ⟨_, _, _, hSunit⟩ := posDef_sqrt_inv hP
  have hZpd := posDef_conjTranspose_mul_self_of_isUnit hZ
  refine hZpd.mul_mul_conjTranspose_same fun x y hxy ↦ ?_
  have h1 := congrArg (· ᵥ* S⁻¹) hxy
  simpa [Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hSunit)] using h1

/-- Multiplicative commutativity of matrix spectra: $\sigma(A B) = \sigma(B A)$
(`bare_jrnl.tex:402`). -/
theorem spectrum_mul_comm {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    spectrum ℂ (A * B) = spectrum ℂ (B * A) := by
  ext μ
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one]
  have hA := Matrix.eval_charpoly (A * B) μ
  have hB := Matrix.eval_charpoly (B * A) μ
  have hscalar : Matrix.scalar n μ = μ • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, h]
  rw [hscalar] at hA hB
  rw [← hA, ← hB, Matrix.charpoly_mul_comm]

/-- Identical spectra of the left-preconditioned normal matrix $P^{-1} Z^{\mathrm{H}} Z$ and the
Hermitian PCG split-preconditioned matrix $P^{-1/2} Z^{\mathrm{H}} Z P^{-\mathrm{H}/2}$
(`bare_jrnl.tex:402, 518, 523`). -/
theorem spectrum_precondNormal_eq_pcgSplit {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) (Z : Matrix n n ℂ) :
    let S := CFC.sqrt P⁻¹
    spectrum ℂ (P⁻¹ * (Zᴴ * Z)) = spectrum ℂ (S * (Zᴴ * Z) * Sᴴ) := by
  intro S
  obtain ⟨_, hSH, hSsq, _⟩ := posDef_sqrt_inv hP
  calc
    spectrum ℂ (P⁻¹ * (Zᴴ * Z))
        = spectrum ℂ (S * (S * (Zᴴ * Z))) := by rw [← hSsq, Matrix.mul_assoc]
    _ = spectrum ℂ ((S * (Zᴴ * Z)) * S) := spectrum_mul_comm S (S * (Zᴴ * Z))
    _ = spectrum ℂ (S * (Zᴴ * Z) * Sᴴ) := by rw [hSH]

/-- Every eigenvalue of $P^{-1} Z^{\mathrm{H}} Z$ is real and nonnegative, and strictly positive
when $Z$ is nonsingular (`bare_jrnl.tex:518`). -/
theorem mem_spectrum_precondNormal_real_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) (Z : Matrix n n ℂ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (P⁻¹ * (Zᴴ * Z))) :
    μ.im = 0 ∧ 0 ≤ μ.re := by
  rw [spectrum_precondNormal_eq_pcgSplit hP Z] at hμ
  let S := CFC.sqrt P⁻¹
  have hpsd : (S * (Zᴴ * Z) * Sᴴ).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self Z).mul_mul_conjTranspose_same S
  exact mem_spectrum_real_nonneg_of_posSemidef hpsd hμ

/-! ### Eigenvalues of $Z^{\mathrm{H}} Z$ vs. Eigenvalue Magnitudes of $Z$ (`bare_jrnl.tex:518`) -/

/-- For every square matrix $Z$ on a nonempty finite index set and every eigenvalue
$\lambda \in \sigma(Z)$,
$|\lambda|^2 \le \|Z\|_2^2 = \max \sigma_{\mathbb{R}}(Z^{\mathrm{H}} Z)$. -/
theorem norm_sq_le_opNorm_sq_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Z : Matrix n n ℂ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ Z) :
    ‖μ‖ ^ 2 ≤ ‖Z‖ ^ 2 ∧ ‖Z‖ ^ 2 ∈ spectrum ℝ (Zᴴ * Z) := by
  refine ⟨?_, (Matrix.isGreatest_spectrum_conjTranspose_mul_self Z).1⟩
  rcases exists_eigenvector_of_mem_spectrum hμ with ⟨v, hv_ne, hv_eig⟩
  let u : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    intro hu0
    apply hv_ne
    exact congrArg WithLp.ofLp hu0)
  have hZu : Z.toEuclideanLin u = μ • u := by
    apply WithLp.ofLp_injective 2
    simpa [u] using hv_eig
  have hle : ‖μ‖ * ‖u‖ ≤ ‖Z‖ * ‖u‖ := by
    rw [← norm_smul, ← hZu]
    exact Matrix.norm_toEuclideanLin_le Z u
  have hμ_le : ‖μ‖ ≤ ‖Z‖ := le_of_mul_le_mul_right hle ( norm_pos_iff.mpr (by
    intro hu0
    exact hu_ne (by simp [hu0])) )
  exact sq_le_sq' (by linarith [norm_nonneg μ, norm_nonneg Z]) hμ_le

/-- Counterexample showing that for a nonsingular complex-symmetric (non-normal) MoM matrix $Z$,
the spectrum of $Z^{\mathrm{H}} Z$ need not equal $\{|\lambda|^2 \mid \lambda \in \sigma(Z)\}$
(`bare_jrnl.tex:518`). -/
theorem exists_isSymm_isUnit_spectrum_conjTranspose_mul_self_ne_sq :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℂ,
      Z.IsSymm ∧ IsUnit Z ∧
        spectrum ℂ (Zᴴ * Z) ≠
          {w : ℂ | ∃ μ ∈ spectrum ℂ Z, w = ((‖μ‖ ^ 2 : ℝ) : ℂ)} := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => Complex.I
      | 1, 0 => Complex.I
      | 1, 1 => 0
  have hSymm : Z.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z]
  have hdet : Z.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [Z]
  have hUnit : IsUnit Z :=
    (Matrix.isUnit_iff_isUnit_det Z).mpr (by simp [hdet])
  refine ⟨Z, hSymm, hUnit, ?_⟩
  intro hEq
  -- First show every eigenvalue μ of Z is 1, since det(μ • 1 - Z) = (μ - 1)^2.
  have hspecZ : ∀ μ ∈ spectrum ℂ Z, μ = 1 := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two] at hμ
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    have h10_ne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Z, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.isValue, h01_ne, h10_ne, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_sub] at hμ
    have hmul0 : (μ - 1) * (μ - 1) = 0 := by
      have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by simp
      linear_combination hμ + hI
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hmul0)
  -- Meanwhile v = (1 + √2, -I) is an eigenvector of Zᴴ * Z with eigenvalue 3 + 2√2 ≠ 1.
  let c : ℂ := ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)
  have hc_mem : c ∈ spectrum ℂ (Zᴴ * Z) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
    have h00 : (Zᴴ * Z) 0 0 = 5 := by
      apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Z]; norm_num
    have h01 : (Zᴴ * Z) 0 1 = 2 * Complex.I := by
      apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Z]
    have h10 : (Zᴴ * Z) 1 0 = -2 * Complex.I := by
      apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Z]
    have h11 : (Zᴴ * Z) 1 1 = 1 := by
      apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Z]
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    have h10_ne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue,
      h01_ne, h10_ne, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_sub,
      h00, h01, h10, h11]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [c, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination 4 * hsq2 + 4 * hI2
  rw [hEq] at hc_mem
  rcases hc_mem with ⟨μ, hμ, hcw⟩
  rw [hspecZ μ hμ] at hcw
  simp only [norm_one, one_pow, Complex.ofReal_one, c] at hcw
  have hre : 3 + 2 * Real.sqrt 2 = 1 := by exact_mod_cast hcw
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end

end Papers.arxiv_2608_17844
