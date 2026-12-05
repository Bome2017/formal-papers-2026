module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pietro Benedusi, Simone Riva, Luca Belluzzi,
and Stefano Serra-Capizzano, "Analysis of eigenvalue clustering leads to optimal scaling in
numerical radiative transfer", arXiv:2602.21958 (v1), https://arxiv.org/abs/2602.21958.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.MatrixSequence.Defs

import PaperLib.Analysis.Matrix.OperatorNormSchur

/-!
# Discrete Scattering Operator, Multi-Dimensional Long-Characteristics, and Global Operator Bounds

This module formalizes the discrete scattering operator assembly, multi-dimensional
long-characteristics interpolation operators, global radiative transfer matrix assembly, and
quantitative Schatten `2`-norm and Euclidean `ℓ²` operator-norm bounds for `arXiv:2602.21958v1`:

1. **Scattering operator assembly (Section 3.3)**:
   the scattering-to-extinction coefficient `gammaCoeff` (`γ = σ / (2χ)`), single-node `N_r × N_r`
   blocks `scatteringKernelBlock` (`Ψ_{[i]}`), `scatteringCoeffBlock` (`Γ_{[i]}`),
   `quadratureWeightBlock` (`W_r`), and `scatteringBlock` (`Γ_{[i]} Ψ_{[i]} W_r`), together with
   space-ordered `(N_s * N_r) × (N_s * N_r)` operators `gammaMatrix` (`Γ_N`), `psiMatrix` (`Ψ_N`),
   `weightMatrix` (`W_N`), and `sigmaScattering` (`Σ_N = Γ_N Ψ_N W_N`). We establish the reindexed
   block-diagonal factorization `sigmaScattering_eq_blockDiagonal`, explicit entry formula
   `sigmaScattering_apply`, exact symmetry under ray-constant `γ` and `w`, diagonal similarity to a
   Hermitian (real symmetric) matrix `isHermitian_conj_sigmaScattering` for arbitrary positive
   `γ > 0` and `w > 0` (implying purely real spectrum), and uniform Schatten `2`-norm and spectral
   `ℓ²` operator-norm bounds (`schattenNorm_two_sq_scatteringBlock_le`,
   `schattenNorm_two_sq_psi_mul_weight_le`, `schattenNorm_two_sq_sigmaScattering_le`, and
   `l2_opNorm_sigmaScattering_le`).
2. **Multi-dimensional long-characteristics and Schur interpolation bounds (Section 3.4)**:
dependent block-diagonal ray-transfer assembly
   `longCharRayMatrix`, interpolated ray-block transfer `multiDimRayBlock`
   (`T_{RC,k} Λ_{R,k} T_{CR,k}`), node-count verification for the `5`-ray
   (`4 + 7 + 10 + 7 + 4 = 32` ray nodes) versus `4 × 4 = 16` Cartesian discretization of
   `\label{fig:grids}` (including `card_fig1RayNodes_ne_card_fig1CartesianNodes`), Schur's test
   `l2_opNorm_le_sqrt_rowSum_mul_colSum` and its row-stochastic interpolation specializations, and
   rectangular Hilbert–Schmidt ideal bounds `schattenNorm_two_mul_le_left`,
   `schattenNorm_two_mul_le_right`, and `schattenNorm_two_multiDimRayBlock_le`.
3. **Global radiative transfer operator and cross-block Hilbert–Schmidt bound (Section 3.1
   `\label{eq:RT_sys_algebraic}`, Section 3.5 `\label{eq:A_N-1}`)**:
   `globalRTOperator` (`A_N = I_N - Λ_N Σ_N`), linear-system and permutation factorizations, exact
   single-term cross-block product entry identity `transfer_mul_sigmaScattering_apply`, and the
   dimensionally balanced Hilbert–Schmidt product bound
   `schattenNorm_two_sq_transfer_mul_sigmaScattering_le`.

## Main declarations

- `gammaCoeff`, `scatteringKernelBlock`, `isSymm_scatteringKernelBlock`, `scatteringCoeffBlock`,
  `quadratureWeightBlock`, `scatteringBlock`.
- `gammaMatrix`, `psiMatrix`, `weightMatrix`, `sigmaScattering`,
  `sigmaScattering_eq_blockDiagonal`, `sigmaScattering_apply`,
  `isSymm_sigmaScattering_of_const_ray`, `sigmaSymmetrizer`,
  `isHermitian_conj_sigmaScattering`, `not_isSymm_sigmaScattering_witness`.
- `schattenNorm_two_mul_le_left`, `schattenNorm_two_mul_le_right`,
  `schattenNorm_two_sq_scatteringBlock_le`, `schattenNorm_two_sq_psi_mul_weight_le`,
  `schattenNorm_two_sq_sigmaScattering_le`, `l2_opNorm_sigmaScattering_le`.
- `longCharRayMatrix`, `multiDimRayBlock`, `fig1RayNodeCounts`, `sum_fig1RayNodeCounts`,
  `card_fig1RayNodes`, `card_fig1CartesianNodes`,
  `card_fig1RayNodes_ne_card_fig1CartesianNodes`, `l2_opNorm_le_sqrt_rowSum_mul_colSum`,
  `l2_opNorm_le_sqrt_colSum_of_rowSum_le_one`,
  `l2_opNorm_le_sqrt_colSum_of_nonneg_rowSum_eq_one`, `schattenNorm_two_multiDimRayBlock_le`.
- `globalRTOperator`, `globalRTOperator_sigmaScattering`, `transfer_mul_sigmaScattering_apply`,
  `schattenNorm_two_sq_transfer_mul_sigmaScattering_le`,
  `schattenNorm_two_sq_globalRTOperator_sub_one_le`.

## Source correspondence

- `main.tex` (`arXiv:2602.21958v1`):
  - Section 3.3: `gammaCoeff`,
    `scatteringKernelBlock`, `isSymm_scatteringKernelBlock`, `scatteringCoeffBlock`,
    `quadratureWeightBlock`, `scatteringBlock`, `gammaMatrix`, `psiMatrix`, `weightMatrix`,
    `sigmaScattering`, `sigmaScattering_eq_blockDiagonal`, `sigmaScattering_apply`,
    `isSymm_sigmaScattering_of_const_ray`, `sigmaSymmetrizer`, `isHermitian_conj_sigmaScattering`,
    `not_isSymm_sigmaScattering_witness`, `schattenNorm_two_sq_scatteringBlock_le`,
    `schattenNorm_two_sq_psi_mul_weight_le`, `schattenNorm_two_sq_sigmaScattering_le`,
    `l2_opNorm_sigmaScattering_le`.
  - Section 3.4: `longCharRayMatrix`, `multiDimRayBlock`,
    `fig1RayNodeCounts`, `sum_fig1RayNodeCounts`, `card_fig1RayNodes`, `card_fig1CartesianNodes`,
    `card_fig1RayNodes_ne_card_fig1CartesianNodes`, `l2_opNorm_le_sqrt_rowSum_mul_colSum`,
    `l2_opNorm_le_sqrt_colSum_of_rowSum_le_one`,
    `l2_opNorm_le_sqrt_colSum_of_nonneg_rowSum_eq_one`, `schattenNorm_two_mul_le_left`,
    `schattenNorm_two_mul_le_right`, `schattenNorm_two_multiDimRayBlock_le`.
  - Section 3.1 and Section 3.5: `globalRTOperator`, `globalRTOperator_mulVec_eq_iff`,
    `globalRTOperator_perm`, `globalRTOperator_sigmaScattering`,
    `transfer_mul_sigmaScattering_apply`, `schattenNorm_two_sq_transfer_mul_sigmaScattering_le`,
    `schattenNorm_two_sq_globalRTOperator_sub_one_le`.

## Formalization Notes

1. **Symmetry vs. diagonal symmetrizability of `Σ_N` (`arXiv:2602.21958v1`, Section 3.3
   `\label{sec:S}`, following `\label{eq:Sigma}`)**: The text remarks that `Σ_N = Γ_N Ψ_N W_N` is
   block diagonal and symmetric when `Φ` is symmetric. When `γ(τ_i, r_k)` varies across rays `k` or
   the quadrature weights `w_k` are non-constant, `Σ_N` need not equal its transpose
   (`not_isSymm_sigmaScattering_witness`); literal symmetry holds when `γ` is ray-independent at
   each spatial node and `w` is constant (`isSymm_sigmaScattering_of_const_ray`), while for general
   positive `γ > 0` and `w > 0`, `Σ_N` is diagonally similar via `sigmaSymmetrizer` to a real
   symmetric (Hermitian) matrix (`isHermitian_conj_sigmaScattering`), ensuring real eigenvalues.
2. **Factor order in multi-dimensional interpolated ray transfer (`arXiv:2602.21958v1`, Section 3.4
   `\label{sec:3D}` and Section 3.5)**: With `T_{RC,k}` of size `N_s × N_{k,s}` mapping ray values
   to Cartesian nodes and `T_{CR,k}` of size `N_{k,s} × N_s` mapping Cartesian values to ray nodes,
   the `N_s × N_s` Cartesian ray-transfer block is `T_{RC,k} Λ_{R,k} T_{CR,k}` (`multiDimRayBlock`)
   rather than `T_{CR,k} Λ_{R,k} T_{RC,k}` (`card_fig1RayNodes_ne_card_fig1CartesianNodes`).
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_21958

/-! ### 1. Single-Node Scattering Blocks (Section 3.3) -/

section SingleNodeScattering

/-- Dimensionless scattering-to-extinction coefficient `γ = σ / (2 * χ)` scaling the angular and
frequency scattering integral in the radiative source function. -/
def gammaCoeff (σ χ : ℝ) : ℝ :=
  σ / (2 * χ)

/-- Definitional expansion of `gammaCoeff`. -/
theorem gammaCoeff_def (σ χ : ℝ) : gammaCoeff σ χ = σ / (2 * χ) :=
  rfl

/-- Nonnegativity of `gammaCoeff σ χ` for nonnegative scattering `0 ≤ σ` and positive extinction
`0 < χ`. -/
theorem gammaCoeff_nonneg {σ χ : ℝ} (hσ : 0 ≤ σ) (hχ : 0 < χ) : 0 ≤ gammaCoeff σ χ :=
  div_nonneg hσ (by positivity)

/-- Strict positivity of `gammaCoeff σ χ` when `0 < σ` and `0 < χ`. -/
theorem gammaCoeff_pos {σ χ : ℝ} (hσ : 0 < σ) (hχ : 0 < χ) : 0 < gammaCoeff σ χ :=
  div_pos hσ (by positivity)

/-- Physical upper bound `gammaCoeff σ χ ≤ 1 / 2` whenever `0 < χ` and `σ ≤ χ` (i.e., total
extinction `χ = κ + σ` dominates scattering `σ` with nonnegative thermal absorption `κ ≥ 0`). -/
theorem gammaCoeff_le_half {σ χ : ℝ} (hχ : 0 < χ) (hσχ : σ ≤ χ) : gammaCoeff σ χ ≤ 1 / 2 := by
  rw [gammaCoeff_def, div_le_div_iff₀ (by positivity) two_pos]
  linarith

/-- Discrete `N_r × N_r` scattering kernel matrix `Ψ_{[i]}` at a single spatial node, with
`(k, k')` entry `Φ_i k k'`. -/
def scatteringKernelBlock {N_r : ℕ} (Φ_i : Fin N_r → Fin N_r → ℝ) :
    Matrix (Fin N_r) (Fin N_r) ℝ :=
  Matrix.of Φ_i

/-- Definitional expansion of `scatteringKernelBlock`. -/
theorem scatteringKernelBlock_def {N_r : ℕ} (Φ_i : Fin N_r → Fin N_r → ℝ) :
    scatteringKernelBlock Φ_i = Matrix.of Φ_i :=
  rfl

@[simp, grind =]
theorem scatteringKernelBlock_apply {N_r : ℕ} (Φ_i : Fin N_r → Fin N_r → ℝ)
    (k k' : Fin N_r) :
    scatteringKernelBlock Φ_i k k' = Φ_i k k' :=
  rfl

/-- The discrete scattering kernel block `Ψ_{[i]}` is symmetric whenever the underlying kernel
satisfies reciprocity `Φ_i k k' = Φ_i k' k` for all rays `k, k'`. -/
theorem isSymm_scatteringKernelBlock {N_r : ℕ} {Φ_i : Fin N_r → Fin N_r → ℝ}
    (hΦ : ∀ k k', Φ_i k k' = Φ_i k' k) :
    (scatteringKernelBlock Φ_i).IsSymm := by
  ext k k'
  simp [hΦ k' k]

@[simp, grind =]
theorem isSymm_scatteringKernelBlock_iff {N_r : ℕ} {Φ_i : Fin N_r → Fin N_r → ℝ} :
    (scatteringKernelBlock Φ_i).IsSymm ↔ ∀ k k', Φ_i k k' = Φ_i k' k := by
  refine ⟨fun h k k' ↦ ?_, isSymm_scatteringKernelBlock⟩
  simpa using (congrArg (fun M ↦ M k k') h).symm

/-- Diagonal `N_r × N_r` scattering coefficient block `Γ_{[i]} = diag(γ_i(1), …, γ_i(N_r))` at a
single spatial node. -/
def scatteringCoeffBlock {N_r : ℕ} (γ_i : Fin N_r → ℝ) : Matrix (Fin N_r) (Fin N_r) ℝ :=
  Matrix.diagonal γ_i

/-- Definitional expansion of `scatteringCoeffBlock`. -/
theorem scatteringCoeffBlock_def {N_r : ℕ} (γ_i : Fin N_r → ℝ) :
    scatteringCoeffBlock γ_i = Matrix.diagonal γ_i :=
  rfl

theorem scatteringCoeffBlock_apply {N_r : ℕ} (γ_i : Fin N_r → ℝ) (k k' : Fin N_r) :
    scatteringCoeffBlock γ_i k k' = if k = k' then γ_i k else 0 := by
  simp [scatteringCoeffBlock_def, Matrix.diagonal_apply]

@[simp, grind =]
theorem scatteringCoeffBlock_apply_same {N_r : ℕ} (γ_i : Fin N_r → ℝ) (k : Fin N_r) :
    scatteringCoeffBlock γ_i k k = γ_i k := by
  simp [scatteringCoeffBlock_def]

theorem scatteringCoeffBlock_apply_of_ne {N_r : ℕ} (γ_i : Fin N_r → ℝ) {k k' : Fin N_r}
    (h : k ≠ k') :
    scatteringCoeffBlock γ_i k k' = 0 := by
  simp [scatteringCoeffBlock_def, h]

/-- Every diagonal scattering coefficient block `Γ_{[i]}` is symmetric. -/
theorem isSymm_scatteringCoeffBlock {N_r : ℕ} (γ_i : Fin N_r → ℝ) :
    (scatteringCoeffBlock γ_i).IsSymm :=
  Matrix.isSymm_diagonal γ_i

/-- Normalized `N_r × N_r` diagonal quadrature weight matrix `W_r = (1 / N_r) • diag(w)`. -/
def quadratureWeightBlock {N_r : ℕ} (w : Fin N_r → ℝ) : Matrix (Fin N_r) (Fin N_r) ℝ :=
  (1 / (N_r : ℝ)) • Matrix.diagonal w

/-- Definitional expansion of `quadratureWeightBlock`. -/
theorem quadratureWeightBlock_def {N_r : ℕ} (w : Fin N_r → ℝ) :
    quadratureWeightBlock w = (1 / (N_r : ℝ)) • Matrix.diagonal w :=
  rfl

/-- Diagonal representation of `quadratureWeightBlock`. -/
theorem quadratureWeightBlock_eq_diagonal {N_r : ℕ} (w : Fin N_r → ℝ) :
    quadratureWeightBlock w = Matrix.diagonal fun k ↦ (1 / (N_r : ℝ)) * w k := by
  ext k k'
  by_cases h : k = k' <;> simp [quadratureWeightBlock_def, h]

theorem quadratureWeightBlock_apply {N_r : ℕ} (w : Fin N_r → ℝ) (k k' : Fin N_r) :
    quadratureWeightBlock w k k' = if k = k' then (1 / (N_r : ℝ)) * w k else 0 := by
  by_cases h : k = k' <;> simp [quadratureWeightBlock_def, h]

@[simp, grind =]
theorem quadratureWeightBlock_apply_same {N_r : ℕ} (w : Fin N_r → ℝ) (k : Fin N_r) :
    quadratureWeightBlock w k k = (1 / (N_r : ℝ)) * w k := by
  simp [quadratureWeightBlock_def]

theorem quadratureWeightBlock_apply_of_ne {N_r : ℕ} (w : Fin N_r → ℝ) {k k' : Fin N_r}
    (h : k ≠ k') :
    quadratureWeightBlock w k k' = 0 := by
  simp [quadratureWeightBlock_def, h]

/-- Every diagonal quadrature weight block `W_r` is symmetric. -/
theorem isSymm_quadratureWeightBlock {N_r : ℕ} (w : Fin N_r → ℝ) :
    (quadratureWeightBlock w).IsSymm := by
  rw [quadratureWeightBlock_eq_diagonal]
  exact Matrix.isSymm_diagonal _

/-- Single-node `N_r × N_r` scattering operator block `Σ_{[i]} = Γ_{[i]} * Ψ_{[i]} * W_r`. -/
def scatteringBlock {N_r : ℕ} (γ_i : Fin N_r → ℝ) (Φ_i : Fin N_r → Fin N_r → ℝ)
    (w : Fin N_r → ℝ) : Matrix (Fin N_r) (Fin N_r) ℝ :=
  scatteringCoeffBlock γ_i * scatteringKernelBlock Φ_i * quadratureWeightBlock w

/-- Definitional expansion of `scatteringBlock`. -/
theorem scatteringBlock_def {N_r : ℕ} (γ_i : Fin N_r → ℝ) (Φ_i : Fin N_r → Fin N_r → ℝ)
    (w : Fin N_r → ℝ) :
    scatteringBlock γ_i Φ_i w =
      scatteringCoeffBlock γ_i * scatteringKernelBlock Φ_i * quadratureWeightBlock w :=
  rfl

@[simp, grind =]
theorem scatteringBlock_apply {N_r : ℕ} (γ_i : Fin N_r → ℝ) (Φ_i : Fin N_r → Fin N_r → ℝ)
    (w : Fin N_r → ℝ) (k k' : Fin N_r) :
    scatteringBlock γ_i Φ_i w k k' = (1 / (N_r : ℝ)) * (γ_i k * Φ_i k k' * w k') := by
  rw [scatteringBlock_def, scatteringCoeffBlock_def, quadratureWeightBlock_eq_diagonal,
    Matrix.mul_diagonal, Matrix.diagonal_mul, scatteringKernelBlock_apply]
  ring

/-- Exact symmetry of a single-node scattering block `Σ_{[i]}` when the kernel `Φ_i` is symmetric
and both `γ_i` and `w` are constant across rays. -/
theorem isSymm_scatteringBlock_of_const_ray {N_r : ℕ} {γ_i : Fin N_r → ℝ}
    {Φ_i : Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    (hΦ : ∀ k k', Φ_i k k' = Φ_i k' k)
    (hγ : ∀ k k', γ_i k = γ_i k') (hw : ∀ k k', w k = w k') :
    (scatteringBlock γ_i Φ_i w).IsSymm := by
  ext k k'
  simp only [Matrix.transpose_apply, scatteringBlock_apply, hΦ k' k, hγ k' k, hw k k']

end SingleNodeScattering

/-! ### 2. Global Scattering Operator `Σ_N = Γ_N Ψ_N W_N` (Section 3.3) -/

section GlobalScattering

/-- Private helper equivalence `(k, i) ↦ finProdFinEquiv (i, k)` reindexing
`Matrix.blockDiagonal (B : Fin N_s → Matrix (Fin N_r) (Fin N_r) ℝ)` into space-based lexicographic
ordering `(i, k) ↦ finProdFinEquiv (i, k) : Fin (N_s * N_r)`. -/
private abbrev spaceBlockEquiv (N_s N_r : ℕ) : Fin N_r × Fin N_s ≃ Fin (N_s * N_r) :=
  (Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv

private lemma spaceBlockEquiv_symm_finProdFinEquiv {N_s N_r : ℕ} (i : Fin N_s) (k : Fin N_r) :
    (spaceBlockEquiv N_s N_r).symm (finProdFinEquiv (i, k)) = (k, i) := by
  simp [spaceBlockEquiv]

private lemma finProdFinEquiv_eq_iff {N_s N_r : ℕ} (i j : Fin N_s) (k k' : Fin N_r) :
    finProdFinEquiv (i, k) = finProdFinEquiv (j, k') ↔ i = j ∧ k = k' := by
  rw [finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]

/-- Space-ordered diagonal `(N_s * N_r) × (N_s * N_r)` scattering coefficient matrix `Γ_N`. -/
def gammaMatrix {N_s N_r : ℕ} (γ : Fin N_s → Fin N_r → ℝ) :
    Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ :=
  Matrix.diagonal fun p ↦ γ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Definitional expansion of `gammaMatrix`. -/
theorem gammaMatrix_def {N_s N_r : ℕ} (γ : Fin N_s → Fin N_r → ℝ) :
    gammaMatrix γ =
      Matrix.diagonal fun p ↦ γ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 :=
  rfl

@[simp, grind =]
theorem gammaMatrix_apply {N_s N_r : ℕ} (γ : Fin N_s → Fin N_r → ℝ)
    (i j : Fin N_s) (k k' : Fin N_r) :
    gammaMatrix γ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
      if i = j ∧ k = k' then γ i k else 0 := by
  simp only [gammaMatrix_def, Matrix.diagonal_apply, finProdFinEquiv_eq_iff]
  split_ifs with h <;> simp [h]

/-- Space-ordered `gammaMatrix` coincides with the reindexed spatial block diagonal of
`scatteringCoeffBlock (γ i)`. -/
theorem gammaMatrix_eq_blockDiagonal {N_s N_r : ℕ} (γ : Fin N_s → Fin N_r → ℝ) :
    gammaMatrix γ =
      Matrix.reindex ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
        (Matrix.blockDiagonal fun i ↦ scatteringCoeffBlock (γ i)) := by
  ext p q
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [gammaMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    spaceBlockEquiv_symm_finProdFinEquiv, spaceBlockEquiv_symm_finProdFinEquiv]
  by_cases hij : i = j
  · subst hij
    by_cases hkk' : k = k' <;>
      simp [Matrix.blockDiagonal_apply_eq, scatteringCoeffBlock_apply, hkk']
  · simp [hij, Matrix.blockDiagonal_apply_ne _ _ _ hij]

/-- Space-ordered block-diagonal `(N_s * N_r) × (N_s * N_r)` scattering kernel matrix `Ψ_N`, with
spatial block `i` equal to `scatteringKernelBlock (Φ i)`. -/
def psiMatrix {N_s N_r : ℕ} (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) :
    Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ :=
  Matrix.reindex ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
    ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
    (Matrix.blockDiagonal fun i ↦ scatteringKernelBlock (Φ i))

/-- Definitional expansion of `psiMatrix`. -/
theorem psiMatrix_def {N_s N_r : ℕ} (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) :
    psiMatrix Φ =
      Matrix.reindex ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
        (Matrix.blockDiagonal fun i ↦ scatteringKernelBlock (Φ i)) :=
  rfl

@[simp, grind =]
theorem psiMatrix_apply {N_s N_r : ℕ} (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ)
    (i j : Fin N_s) (k k' : Fin N_r) :
    psiMatrix Φ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
      if i = j then Φ i k k' else 0 := by
  rw [psiMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    spaceBlockEquiv_symm_finProdFinEquiv, spaceBlockEquiv_symm_finProdFinEquiv]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.blockDiagonal_apply_eq]
  · simp [hij, Matrix.blockDiagonal_apply_ne _ _ _ hij]

/-- Symmetry of the global scattering kernel matrix `Ψ_N` when each local kernel block is
symmetric. -/
theorem isSymm_psiMatrix {N_s N_r : ℕ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ}
    (hΦ : ∀ i k k', Φ i k k' = Φ i k' k) :
    (psiMatrix Φ).IsSymm := by
  ext p q
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [Matrix.transpose_apply, psiMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp [hΦ i k' k]
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- Space-ordered diagonal `(N_s * N_r) × (N_s * N_r)` quadrature weight matrix
`W_N = I_{N_s} ⊗ W_r`. -/
def weightMatrix (N_s : ℕ) {N_r : ℕ} (w : Fin N_r → ℝ) :
    Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ :=
  Matrix.diagonal fun p ↦ (1 / (N_r : ℝ)) * w (finProdFinEquiv.symm p).2

/-- Definitional expansion of `weightMatrix`. -/
theorem weightMatrix_def (N_s : ℕ) {N_r : ℕ} (w : Fin N_r → ℝ) :
    weightMatrix N_s w =
      Matrix.diagonal fun p ↦ (1 / (N_r : ℝ)) * w (finProdFinEquiv.symm p).2 :=
  rfl

@[simp, grind =]
theorem weightMatrix_apply (N_s : ℕ) {N_r : ℕ} (w : Fin N_r → ℝ)
    (i j : Fin N_s) (k k' : Fin N_r) :
    weightMatrix N_s w (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
      if i = j ∧ k = k' then (1 / (N_r : ℝ)) * w k else 0 := by
  simp only [weightMatrix_def, Matrix.diagonal_apply, finProdFinEquiv_eq_iff]
  split_ifs with h <;> simp [h]

/-- Space-ordered `weightMatrix` coincides with the reindexed spatial block diagonal repeating
`quadratureWeightBlock w` (`I_{N_s} ⊗ W_r`). -/
theorem weightMatrix_eq_blockDiagonal (N_s : ℕ) {N_r : ℕ} (w : Fin N_r → ℝ) :
    weightMatrix N_s w =
      Matrix.reindex ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
        (Matrix.blockDiagonal fun _ : Fin N_s ↦ quadratureWeightBlock w) := by
  ext p q
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [weightMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    spaceBlockEquiv_symm_finProdFinEquiv, spaceBlockEquiv_symm_finProdFinEquiv]
  by_cases hij : i = j
  · subst hij
    by_cases hkk' : k = k' <;>
      simp [Matrix.blockDiagonal_apply_eq, quadratureWeightBlock_apply, hkk']
  · simp [hij, Matrix.blockDiagonal_apply_ne _ _ _ hij]

/-- Space-ordered global `(N_s * N_r) × (N_s * N_r)` scattering operator
`Σ_N = Γ_N * Ψ_N * W_N`. -/
def sigmaScattering {N_s N_r : ℕ} (γ : Fin N_s → Fin N_r → ℝ)
    (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ) :
    Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ :=
  gammaMatrix γ * psiMatrix Φ * weightMatrix N_s w

/-- Definitional expansion of `sigmaScattering`. -/
theorem sigmaScattering_def {N_s N_r : ℕ} (γ : Fin N_s → Fin N_r → ℝ)
    (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ) :
    sigmaScattering γ Φ w = gammaMatrix γ * psiMatrix Φ * weightMatrix N_s w :=
  rfl

/-- Right-associated factorization `Σ_N = Γ_N * (Ψ_N * W_N)` separating the diagonal sampling
matrix `Γ_N` from the quadrature integral operator `Ψ_N * W_N`. -/
theorem sigmaScattering_eq_gammaMatrix_mul {N_s N_r : ℕ} (γ : Fin N_s → Fin N_r → ℝ)
    (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ) :
    sigmaScattering γ Φ w = gammaMatrix γ * (psiMatrix Φ * weightMatrix N_s w) := by
  rw [sigmaScattering_def, Matrix.mul_assoc]

/-- Reindexed spatial block-diagonal decomposition of `Ψ_N * W_N`. -/
theorem psiMatrix_mul_weightMatrix_eq_blockDiagonal {N_s N_r : ℕ}
    (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ) :
    psiMatrix Φ * weightMatrix N_s w =
      Matrix.reindex ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
        (Matrix.blockDiagonal fun i ↦ scatteringKernelBlock (Φ i) * quadratureWeightBlock w) := by
  rw [psiMatrix_def, weightMatrix_eq_blockDiagonal]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul]

@[simp, grind =]
theorem psiMatrix_mul_weightMatrix_apply {N_s N_r : ℕ}
    (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ)
    (i j : Fin N_s) (k k' : Fin N_r) :
    (psiMatrix Φ * weightMatrix N_s w) (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
      if i = j then (1 / (N_r : ℝ)) * (Φ i k k' * w k') else 0 := by
  rw [weightMatrix_def, Matrix.mul_diagonal, psiMatrix_apply, Equiv.symm_apply_apply]
  split_ifs with hij
  · ring
  · ring

/-- **Spatial block-diagonal factorization of `Σ_N`**: `sigmaScattering γ Φ w` equals the
space-ordered block-diagonal matrix with `i`-th diagonal block `scatteringBlock (γ i) (Φ i) w`. -/
theorem sigmaScattering_eq_blockDiagonal {N_s N_r : ℕ}
    (γ : Fin N_s → Fin N_r → ℝ) (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ) :
    sigmaScattering γ Φ w =
      Matrix.reindex ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin N_r) (Fin N_s)).trans finProdFinEquiv)
        (Matrix.blockDiagonal fun i ↦ scatteringBlock (γ i) (Φ i) w) := by
  rw [sigmaScattering_def, gammaMatrix_eq_blockDiagonal, psiMatrix_def,
    weightMatrix_eq_blockDiagonal]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul,
    scatteringBlock_def]

/-- **Explicit entry formula for `sigmaScattering`** in space-based lexicographic coordinates. -/
@[simp, grind =]
theorem sigmaScattering_apply {N_s N_r : ℕ}
    (γ : Fin N_s → Fin N_r → ℝ) (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ)
    (i j : Fin N_s) (k k' : Fin N_r) :
    sigmaScattering γ Φ w (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
      if i = j then (1 / (N_r : ℝ)) * (γ i k * Φ i k k' * w k') else 0 := by
  rw [sigmaScattering_eq_blockDiagonal, Matrix.reindex_apply, Matrix.submatrix_apply,
    spaceBlockEquiv_symm_finProdFinEquiv, spaceBlockEquiv_symm_finProdFinEquiv]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.blockDiagonal_apply_eq]
  · simp [hij, Matrix.blockDiagonal_apply_ne _ _ _ hij]

/-- Exact symmetry of the global scattering matrix `Σ_N` when the scattering kernel `Φ` is
symmetric in the ray arguments, `γ` is ray-independent at each spatial node, and `w` is constant
across rays. -/
theorem isSymm_sigmaScattering_of_const_ray {N_s N_r : ℕ}
    {γ : Fin N_s → Fin N_r → ℝ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    (hΦ : ∀ i k k', Φ i k k' = Φ i k' k)
    (hγ : ∀ i k k', γ i k = γ i k') (hw : ∀ k k', w k = w k') :
    (sigmaScattering γ Φ w).IsSymm := by
  ext p q
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [Matrix.transpose_apply, sigmaScattering_apply]
  by_cases hij : i = j
  · subst hij
    simp [hΦ i k' k, hγ i k' k, hw k k']
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- Hermitianness of `sigmaScattering γ Φ w` under ray-constant `γ` and `w` and symmetric `Φ`. -/
theorem isHermitian_sigmaScattering_of_const_ray {N_s N_r : ℕ}
    {γ : Fin N_s → Fin N_r → ℝ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    (hΦ : ∀ i k k', Φ i k k' = Φ i k' k)
    (hγ : ∀ i k k', γ i k = γ i k') (hw : ∀ k k', w k = w k') :
    (sigmaScattering γ Φ w).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_sigmaScattering_of_const_ray hΦ hγ hw

/-- Invertible diagonal scaling matrix `D_N ∈ GL (Fin (N_s * N_r)) ℝ` with diagonal entries
`√(w k / γ i k)` that conjugates `sigmaScattering γ Φ w` into a real symmetric matrix whenever
`γ > 0` and `w > 0`. -/
def sigmaSymmetrizer {N_s N_r : ℕ} {γ : Fin N_s → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    (hγ : ∀ i k, 0 < γ i k) (hw : ∀ k, 0 < w k) :
    GL (Fin (N_s * N_r)) ℝ where
  val := Matrix.diagonal fun p ↦
    Real.sqrt (w (finProdFinEquiv.symm p).2 /
      γ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
  inv := Matrix.diagonal fun p ↦
    Real.sqrt (γ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 /
      w (finProdFinEquiv.symm p).2)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext p
    have hγp := hγ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    have hwp := hw (finProdFinEquiv.symm p).2
    rw [← Real.sqrt_mul (div_nonneg hwp.le hγp.le), div_mul_div_cancel₀ hγp.ne',
      div_self hwp.ne', Real.sqrt_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext p
    have hγp := hγ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    have hwp := hw (finProdFinEquiv.symm p).2
    rw [← Real.sqrt_mul (div_nonneg hγp.le hwp.le), div_mul_div_cancel₀ hwp.ne',
      div_self hγp.ne', Real.sqrt_one]

/-- Diagonal entries of `sigmaSymmetrizer` in space-based coordinates. -/
theorem sigmaSymmetrizer_coe {N_s N_r : ℕ} {γ : Fin N_s → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    (hγ : ∀ i k, 0 < γ i k) (hw : ∀ k, 0 < w k) :
    ((sigmaSymmetrizer hγ hw : GL (Fin (N_s * N_r)) ℝ) :
        Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) =
      Matrix.diagonal fun p ↦
        Real.sqrt (w (finProdFinEquiv.symm p).2 /
          γ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) :=
  rfl

/-- Diagonal entries of `(sigmaSymmetrizer hγ hw)⁻¹`. -/
theorem sigmaSymmetrizer_inv_coe {N_s N_r : ℕ} {γ : Fin N_s → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    (hγ : ∀ i k, 0 < γ i k) (hw : ∀ k, 0 < w k) :
    (((sigmaSymmetrizer hγ hw)⁻¹ : GL (Fin (N_s * N_r)) ℝ) :
        Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) =
      Matrix.diagonal fun p ↦
        Real.sqrt (γ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 /
          w (finProdFinEquiv.symm p).2) :=
  rfl

/-- **Diagonal similarity of `Σ_N` to a Hermitian (real symmetric) matrix**: whenever the
scattering kernel `Φ` is symmetric and `γ > 0`, `w > 0`, conjugating `sigmaScattering γ Φ w` by
`sigmaSymmetrizer hγ hw` yields a Hermitian matrix with `(i, k; i, k')` entry
`(1 / N_r) √(γ_{i,k} w_k) Φ_{i,k,k'} √(γ_{i,k'} w_{k'})`. -/
theorem isHermitian_conj_sigmaScattering {N_s N_r : ℕ}
    {γ : Fin N_s → Fin N_r → ℝ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    (hΦ : ∀ i k k', Φ i k k' = Φ i k' k)
    (hγ : ∀ i k, 0 < γ i k) (hw : ∀ k, 0 < w k) :
    (((sigmaSymmetrizer hγ hw : GL (Fin (N_s * N_r)) ℝ) :
        Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) *
      sigmaScattering γ Φ w *
      (((sigmaSymmetrizer hγ hw)⁻¹ : GL (Fin (N_s * N_r)) ℝ) :
        Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext p q
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.transpose_apply, sigmaSymmetrizer_coe, sigmaSymmetrizer_inv_coe]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Equiv.symm_apply_apply,
    sigmaScattering_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hγk : 0 < γ i k := hγ i k
    have hγk' : 0 < γ i k' := hγ i k'
    have hwk : 0 < w k := hw k
    have hwk' : 0 < w k' := hw k'
    have hsq_γk : Real.sqrt (γ i k) ≠ 0 := Real.sqrt_ne_zero'.mpr hγk
    have hsq_γk' : Real.sqrt (γ i k') ≠ 0 := Real.sqrt_ne_zero'.mpr hγk'
    have hsq_wk : Real.sqrt (w k) ≠ 0 := Real.sqrt_ne_zero'.mpr hwk
    have hsq_wk' : Real.sqrt (w k') ≠ 0 := Real.sqrt_ne_zero'.mpr hwk'
    have h1 : Real.sqrt (w k / γ i k) = Real.sqrt (w k) / Real.sqrt (γ i k) :=
      Real.sqrt_div hwk.le _
    have h2 : Real.sqrt (γ i k' / w k') = Real.sqrt (γ i k') / Real.sqrt (w k') :=
      Real.sqrt_div hγk'.le _
    have h3 : Real.sqrt (w k' / γ i k') = Real.sqrt (w k') / Real.sqrt (γ i k') :=
      Real.sqrt_div hwk'.le _
    have h4 : Real.sqrt (γ i k / w k) = Real.sqrt (γ i k) / Real.sqrt (w k) :=
      Real.sqrt_div hγk.le _
    rw [h1, h2, h3, h4, hΦ i k' k]
    set g1 := Real.sqrt (γ i k)
    set g2 := Real.sqrt (γ i k')
    set u1 := Real.sqrt (w k)
    set u2 := Real.sqrt (w k')
    have hg1_sq : γ i k = g1 * g1 := (Real.mul_self_sqrt hγk.le).symm
    have hg2_sq : γ i k' = g2 * g2 := (Real.mul_self_sqrt hγk'.le).symm
    have hu1_sq : w k = u1 * u1 := (Real.mul_self_sqrt hwk.le).symm
    have hu2_sq : w k' = u2 * u2 := (Real.mul_self_sqrt hwk'.le).symm
    rw [hg1_sq, hg2_sq, hu1_sq, hu2_sq]
    field_simp [hsq_γk, hsq_γk', hsq_wk, hsq_wk']
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- Every complex eigenvalue of `sigmaScattering γ Φ w` is real whenever `Φ` is symmetric and
`γ > 0`, `w > 0`. -/
theorem im_eq_zero_of_mem_eigenvalueMultiset_sigmaScattering {N_s N_r : ℕ}
    {γ : Fin N_s → Fin N_r → ℝ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    (hΦ : ∀ i k k', Φ i k k' = Φ i k' k)
    (hγ : ∀ i k, 0 < γ i k) (hw : ∀ k, 0 < w k)
    {z : ℂ} (hz : z ∈ Matrix.eigenvalueMultiset (sigmaScattering γ Φ w)) :
    z.im = 0 := by
  have hH := isHermitian_conj_sigmaScattering hΦ hγ hw
  rw [← Matrix.eigenvalueMultiset_conj (sigmaSymmetrizer hγ hw),
    Matrix.eigenvalueMultiset_isHermitian hH] at hz
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hz
  exact Complex.ofReal_im _

/-- Concrete `N_s = 2`, even `N_r = 4` witness with constant subcritical scattering ratio
`γ = fun _ _ ↦ gammaCoeff 1 2` (`= 1 / 4 ∈ (0, 1 / 2]`), symmetric constant kernel `Φ ≡ 1`, and
positive quadrature weights `w` satisfying `(1 / 4) * ∑ k, w k = 2` for which
`sigmaScattering γ Φ w` is not literally symmetric, illustrating why diagonal similarity
(`isHermitian_conj_sigmaScattering`) is required when quadrature weights are non-uniform. -/
theorem not_isSymm_sigmaScattering_witness :
    ∃ (γ : Fin 2 → Fin 4 → ℝ) (Φ : Fin 2 → Fin 4 → Fin 4 → ℝ) (w : Fin 4 → ℝ),
      (∀ i k k', Φ i k k' = Φ i k' k) ∧
      (∀ i k, 0 < γ i k ∧ γ i k ≤ 1 / 2) ∧
      (∀ k, 0 < w k) ∧
      (1 / 4 : ℝ) * ∑ k : Fin 4, w k = 2 ∧
      ¬ (sigmaScattering γ Φ w).IsSymm := by
  refine ⟨fun _ _ ↦ gammaCoeff 1 2, fun _ _ _ ↦ 1, fun k ↦ if (k : ℕ) % 2 = 0 then 1 else 3,
    fun _ _ _ ↦ rfl,
    fun _ _ ↦ ⟨gammaCoeff_pos zero_lt_one two_pos, gammaCoeff_le_half two_pos (by norm_num)⟩,
    ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · rw [Fin.sum_univ_four]
    norm_num
  · intro hsymm
    have h01 := congrArg
      (fun M ↦ M (finProdFinEquiv (0, 0)) (finProdFinEquiv (0, 1))) hsymm
    simp only [Matrix.transpose_apply, sigmaScattering_apply, ↓reduceIte, gammaCoeff_def] at h01
    norm_num at h01

end GlobalScattering

/-! ### 3. Rectangular Schatten `2`-Ideal Bounds and Scattering Norm Estimates -/

section NormBounds

private lemma schattenNorm_two_sq_eq_sum_norm_sq {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    Matrix.schattenNorm 2 A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma schattenNorm_two_sq_eq_sum_sq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    Matrix.schattenNorm 2 A ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [schattenNorm_two_sq_eq_sum_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma l2_opNorm_reindex {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι 𝕜) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    Matrix.singularValues_toEuclideanLin_reindex]

/-- **Left Schatten `2`-norm ideal inequality** for rectangular matrices:
`‖A * B‖_{S,2} ≤ ‖A‖ * ‖B‖_{S,2}`. -/
theorem schattenNorm_two_mul_le_left {𝕜 l m n : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    Matrix.schattenNorm 2 (A * B) ≤ ‖A‖ * Matrix.schattenNorm 2 B := by
  refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 (A * B))
    (mul_nonneg (norm_nonneg A) (Matrix.schattenNorm_nonneg 2 B))).mp ?_
  rw [mul_pow, schattenNorm_two_sq_eq_sum_norm_sq, schattenNorm_two_sq_eq_sum_norm_sq]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let bj : EuclideanSpace 𝕜 m := WithLp.toLp 2 fun k ↦ B k j
  have hcol_AB : ∑ i : l, ‖(A * B) i j‖ ^ 2 =
      ‖(EuclideanSpace.equiv l 𝕜).symm (A *ᵥ bj.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  have hcol_B : ∑ k : m, ‖B k j‖ ^ 2 = ‖bj‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [hcol_AB, hcol_B, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec bj) 2

/-- **Right Schatten `2`-norm ideal inequality** for rectangular matrices:
`‖A * B‖_{S,2} ≤ ‖A‖_{S,2} * ‖B‖`. -/
theorem schattenNorm_two_mul_le_right {𝕜 l m n : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    Matrix.schattenNorm 2 (A * B) ≤ Matrix.schattenNorm 2 A * ‖B‖ := by
  classical
  have h := schattenNorm_two_mul_le_left Bᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul, Matrix.schattenNorm_conjTranspose two_pos,
    Matrix.schattenNorm_conjTranspose two_pos, Matrix.l2_opNorm_conjTranspose, mul_comm] at h
  exact h

/-- Euclidean `ℓ²` operator-norm bound for `gammaMatrix γ` under a uniform bound `|γ i k| ≤ M_γ`. -/
theorem l2_opNorm_gammaMatrix_le {N_s N_r : ℕ} {γ : Fin N_s → Fin N_r → ℝ} {M_γ : ℝ}
    (hM_γ : 0 ≤ M_γ) (hγ : ∀ i k, |γ i k| ≤ M_γ) :
    ‖gammaMatrix γ‖ ≤ M_γ := by
  rw [gammaMatrix_def, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hM_γ).mpr fun p ↦ ?_
  rw [Real.norm_eq_abs]
  exact hγ _ _

/-- Euclidean `ℓ²` operator-norm bound for `scatteringCoeffBlock γ_i`. -/
theorem l2_opNorm_scatteringCoeffBlock_le {N_r : ℕ} {γ_i : Fin N_r → ℝ} {M_γ : ℝ}
    (hM_γ : 0 ≤ M_γ) (hγ : ∀ k, |γ_i k| ≤ M_γ) :
    ‖scatteringCoeffBlock γ_i‖ ≤ M_γ := by
  rw [scatteringCoeffBlock_def, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hM_γ).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs]
  exact hγ k

/-- Euclidean `ℓ²` operator-norm bound for `quadratureWeightBlock w`. -/
theorem l2_opNorm_quadratureWeightBlock_le {N_r : ℕ} {w : Fin N_r → ℝ} {M_w : ℝ}
    (hM_w : 0 ≤ M_w) (hw : ∀ k, |w k| ≤ M_w) :
    ‖quadratureWeightBlock w‖ ≤ (1 / (N_r : ℝ)) * M_w := by
  rw [quadratureWeightBlock_def, norm_smul, Real.norm_of_nonneg (by positivity),
    Matrix.l2_opNorm_diagonal]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hM_w).mpr fun k ↦ ?_) (by positivity)
  rw [Real.norm_eq_abs]
  exact hw k

/-- Schatten `2`-norm bound for a single-node scattering block `Σ_{[i]} = Γ_{[i]} Ψ_{[i]} W_r`. -/
theorem schattenNorm_two_scatteringBlock_le {N_r : ℕ}
    {γ_i : Fin N_r → ℝ} {Φ_i : Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {M_γ M_Φ M_w : ℝ} (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ k, |γ_i k| ≤ M_γ) (hΦ : ∀ k k', |Φ_i k k'| ≤ M_Φ)
    (hw : ∀ k, |w k| ≤ M_w) :
    Matrix.schattenNorm 2 (scatteringBlock γ_i Φ_i w) ≤ M_γ * M_Φ * M_w := by
  have hker : Matrix.schattenNorm 2 (scatteringKernelBlock Φ_i) ≤ (N_r : ℝ) * M_Φ := by
    refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _) (mul_nonneg (Nat.cast_nonneg _) hM_Φ)).mp ?_
    rw [schattenNorm_two_sq_eq_sum_sq]
    calc ∑ k : Fin N_r, ∑ k' : Fin N_r, (scatteringKernelBlock Φ_i k k') ^ 2
        ≤ ∑ _k : Fin N_r, ∑ _k' : Fin N_r, M_Φ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun k' _ ↦ by
            rw [scatteringKernelBlock_apply, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hΦ k k') 2
      _ = ((N_r : ℝ) * M_Φ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc Matrix.schattenNorm 2 (scatteringBlock γ_i Φ_i w)
      ≤ Matrix.schattenNorm 2 (scatteringCoeffBlock γ_i * scatteringKernelBlock Φ_i) *
          ‖quadratureWeightBlock w‖ :=
        schattenNorm_two_mul_le_right _ _
    _ ≤ (‖scatteringCoeffBlock γ_i‖ * Matrix.schattenNorm 2 (scatteringKernelBlock Φ_i)) *
          ‖quadratureWeightBlock w‖ :=
        mul_le_mul_of_nonneg_right (schattenNorm_two_mul_le_left _ _) (norm_nonneg _)
    _ ≤ (M_γ * ((N_r : ℝ) * M_Φ)) * ((1 / (N_r : ℝ)) * M_w) := by
        refine mul_le_mul
          (mul_le_mul (l2_opNorm_scatteringCoeffBlock_le hM_γ hγ) hker
            (Matrix.schattenNorm_nonneg 2 _) hM_γ)
          (l2_opNorm_quadratureWeightBlock_le hM_w hw)
          (norm_nonneg _)
          (mul_nonneg hM_γ (mul_nonneg (Nat.cast_nonneg _) hM_Φ))
    _ ≤ M_γ * M_Φ * M_w := by
        rcases eq_or_ne N_r 0 with rfl | hNr
        · simp only [Nat.cast_zero, zero_mul, mul_zero]
          exact mul_nonneg (mul_nonneg hM_γ hM_Φ) hM_w
        · have hNr' : (N_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNr
          field_simp [hNr']
          exact le_rfl

/-- **Squared Schatten `2`-norm bound for `scatteringBlock`**: each `N_r × N_r` spatial block has
squared Frobenius norm at most `(M_γ * M_Φ * M_w) ^ 2`, uniformly in `N_r`. -/
theorem schattenNorm_two_sq_scatteringBlock_le {N_r : ℕ}
    {γ_i : Fin N_r → ℝ} {Φ_i : Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {M_γ M_Φ M_w : ℝ} (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ k, |γ_i k| ≤ M_γ) (hΦ : ∀ k k', |Φ_i k k'| ≤ M_Φ)
    (hw : ∀ k, |w k| ≤ M_w) :
    Matrix.schattenNorm 2 (scatteringBlock γ_i Φ_i w) ^ 2 ≤ (M_γ * M_Φ * M_w) ^ 2 :=
  pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 _)
    (schattenNorm_two_scatteringBlock_le hM_γ hM_Φ hM_w hγ hΦ hw) 2

/-- Euclidean `ℓ²` operator-norm bound for a single-node scattering block `Σ_{[i]}`. -/
theorem l2_opNorm_scatteringBlock_le {N_r : ℕ}
    {γ_i : Fin N_r → ℝ} {Φ_i : Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {M_γ M_Φ M_w : ℝ} (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ k, |γ_i k| ≤ M_γ) (hΦ : ∀ k k', |Φ_i k k'| ≤ M_Φ)
    (hw : ∀ k, |w k| ≤ M_w) :
    ‖scatteringBlock γ_i Φ_i w‖ ≤ M_γ * M_Φ * M_w :=
  (Matrix.l2_opNorm_le_schattenNorm two_pos _).trans
    (schattenNorm_two_scatteringBlock_le hM_γ hM_Φ hM_w hγ hΦ hw)

/-- Exact squared Schatten `2`-norm expansion for the quadrature kernel product `Ψ_N * W_N`. -/
theorem schattenNorm_two_sq_psi_mul_weight {N_s N_r : ℕ}
    (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ) :
    Matrix.schattenNorm 2 (psiMatrix Φ * weightMatrix N_s w) ^ 2 =
      ∑ i : Fin N_s, ∑ k : Fin N_r, ∑ k' : Fin N_r,
        ((1 / (N_r : ℝ)) * (Φ i k k' * w k')) ^ 2 := by
  rw [psiMatrix_mul_weightMatrix_eq_blockDiagonal, Matrix.schattenNorm_reindex,
    Matrix.schattenNorm_two_sq_blockDiagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [schattenNorm_two_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [quadratureWeightBlock_eq_diagonal, Matrix.mul_diagonal, scatteringKernelBlock_apply]
  ring

/-- **Squared Schatten `2`-norm bound for `Ψ_N * W_N`** under uniform bounds `|Φ| ≤ M_Φ` and
`|w| ≤ M_w`. -/
theorem schattenNorm_two_sq_psi_mul_weight_le {N_s N_r : ℕ}
    {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {M_Φ M_w : ℝ} (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hΦ : ∀ i k k', |Φ i k k'| ≤ M_Φ) (hw : ∀ k, |w k| ≤ M_w) :
    Matrix.schattenNorm 2 (psiMatrix Φ * weightMatrix N_s w) ^ 2 ≤
      (N_s : ℝ) * (M_Φ * M_w) ^ 2 := by
  have hunit : psiMatrix Φ * weightMatrix N_s w = sigmaScattering (fun _ _ ↦ 1) Φ w := by
    rw [sigmaScattering_def, gammaMatrix_def]
    have h1 : (Matrix.diagonal fun _ : Fin (N_s * N_r) ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    rw [h1, Matrix.one_mul]
  rw [hunit, sigmaScattering_eq_blockDiagonal, Matrix.schattenNorm_reindex,
    Matrix.schattenNorm_two_sq_blockDiagonal]
  calc ∑ i : Fin N_s, Matrix.schattenNorm 2 (scatteringBlock (fun _ ↦ 1) (Φ i) w) ^ 2
      ≤ ∑ _i : Fin N_s, (1 * M_Φ * M_w) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          schattenNorm_two_sq_scatteringBlock_le zero_le_one hM_Φ hM_w
            (fun _ ↦ by simp) (hΦ i) hw
    _ = (N_s : ℝ) * (M_Φ * M_w) ^ 2 := by simp

/-- Squared Schatten `2`-norm of `sigmaScattering γ Φ w` equals the sum of squared Schatten
`2`-norms of its `N_s` spatial blocks. -/
theorem schattenNorm_two_sq_sigmaScattering {N_s N_r : ℕ}
    (γ : Fin N_s → Fin N_r → ℝ) (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ) :
    Matrix.schattenNorm 2 (sigmaScattering γ Φ w) ^ 2 =
      ∑ i : Fin N_s, Matrix.schattenNorm 2 (scatteringBlock (γ i) (Φ i) w) ^ 2 := by
  rw [sigmaScattering_eq_blockDiagonal, Matrix.schattenNorm_reindex,
    Matrix.schattenNorm_two_sq_blockDiagonal]

/-- **Squared Schatten `2`-norm bound for `sigmaScattering`**:
`‖Σ_N‖_{S,2}² ≤ N_s * (M_γ * M_Φ * M_w)²`. -/
theorem schattenNorm_two_sq_sigmaScattering_le {N_s N_r : ℕ}
    {γ : Fin N_s → Fin N_r → ℝ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {M_γ M_Φ M_w : ℝ} (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ i k, |γ i k| ≤ M_γ) (hΦ : ∀ i k k', |Φ i k k'| ≤ M_Φ)
    (hw : ∀ k, |w k| ≤ M_w) :
    Matrix.schattenNorm 2 (sigmaScattering γ Φ w) ^ 2 ≤
      (N_s : ℝ) * (M_γ * M_Φ * M_w) ^ 2 := by
  rw [schattenNorm_two_sq_sigmaScattering]
  calc ∑ i : Fin N_s, Matrix.schattenNorm 2 (scatteringBlock (γ i) (Φ i) w) ^ 2
      ≤ ∑ _i : Fin N_s, (M_γ * M_Φ * M_w) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          schattenNorm_two_sq_scatteringBlock_le hM_γ hM_Φ hM_w (hγ i) (hΦ i) hw
    _ = (N_s : ℝ) * (M_γ * M_Φ * M_w) ^ 2 := by simp

/-- **Uniform Euclidean `ℓ²` operator-norm bound for `sigmaScattering`**:
`‖Σ_N‖ ≤ M_γ * M_Φ * M_w`, independent of both spatial resolution `N_s` and ray count `N_r`. -/
theorem l2_opNorm_sigmaScattering_le {N_s N_r : ℕ}
    {γ : Fin N_s → Fin N_r → ℝ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {M_γ M_Φ M_w : ℝ} (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ i k, |γ i k| ≤ M_γ) (hΦ : ∀ i k k', |Φ i k k'| ≤ M_Φ)
    (hw : ∀ k, |w k| ≤ M_w) :
    ‖sigmaScattering γ Φ w‖ ≤ M_γ * M_Φ * M_w := by
  rw [sigmaScattering_eq_blockDiagonal, l2_opNorm_reindex]
  refine Matrix.l2_opNorm_blockDiagonal_le _ (mul_nonneg (mul_nonneg hM_γ hM_Φ) hM_w) fun i ↦ ?_
  exact l2_opNorm_scatteringBlock_le hM_γ hM_Φ hM_w (hγ i) (hΦ i) hw

/-- Uniform Euclidean `ℓ²` operator-norm bound for `psiMatrix Φ * weightMatrix N_s w`, independent
of `N_s` and `N_r`. -/
theorem l2_opNorm_psi_mul_weight_le {N_s N_r : ℕ}
    {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {M_Φ M_w : ℝ} (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hΦ : ∀ i k k', |Φ i k k'| ≤ M_Φ) (hw : ∀ k, |w k| ≤ M_w) :
    ‖psiMatrix Φ * weightMatrix N_s w‖ ≤ M_Φ * M_w := by
  have hunit : psiMatrix Φ * weightMatrix N_s w = sigmaScattering (fun _ _ ↦ 1) Φ w := by
    rw [sigmaScattering_def, gammaMatrix_def]
    have h1 : (Matrix.diagonal fun _ : Fin (N_s * N_r) ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    rw [h1, Matrix.one_mul]
  rw [hunit]
  simpa using l2_opNorm_sigmaScattering_le zero_le_one hM_Φ hM_w (fun _ _ ↦ by simp) hΦ hw

end NormBounds

/-! ### 4. Multi-Dimensional Long-Characteristics (Section 3.4) -/

section MultiDimensional

/-- Block-diagonal 1D ray-transfer matrix `Λ_{R,k}` assembling `L` decoupled one-dimensional
long-characteristic ODE blocks `Λ_{[k,ℓ]}` of variable node counts `M ℓ`. -/
def longCharRayMatrix {L : ℕ} {M : Fin L → ℕ}
    (Λ_ray : ∀ ℓ : Fin L, Matrix (Fin (M ℓ)) (Fin (M ℓ)) ℝ) :
    Matrix (Σ ℓ : Fin L, Fin (M ℓ)) (Σ ℓ : Fin L, Fin (M ℓ)) ℝ :=
  Matrix.blockDiagonal' Λ_ray

/-- Definitional expansion of `longCharRayMatrix`. -/
theorem longCharRayMatrix_def {L : ℕ} {M : Fin L → ℕ}
    (Λ_ray : ∀ ℓ : Fin L, Matrix (Fin (M ℓ)) (Fin (M ℓ)) ℝ) :
    longCharRayMatrix Λ_ray = Matrix.blockDiagonal' Λ_ray :=
  rfl

@[simp, grind =]
theorem longCharRayMatrix_apply_eq {L : ℕ} {M : Fin L → ℕ}
    (Λ_ray : ∀ ℓ : Fin L, Matrix (Fin (M ℓ)) (Fin (M ℓ)) ℝ)
    (ℓ : Fin L) (m m' : Fin (M ℓ)) :
    longCharRayMatrix Λ_ray ⟨ℓ, m⟩ ⟨ℓ, m'⟩ = Λ_ray ℓ m m' :=
  Matrix.blockDiagonal'_apply_eq Λ_ray ℓ m m'

theorem longCharRayMatrix_apply_ne {L : ℕ} {M : Fin L → ℕ}
    (Λ_ray : ∀ ℓ : Fin L, Matrix (Fin (M ℓ)) (Fin (M ℓ)) ℝ)
    {ℓ ℓ' : Fin L} (m : Fin (M ℓ)) (m' : Fin (M ℓ')) (h : ℓ ≠ ℓ') :
    longCharRayMatrix Λ_ray ⟨ℓ, m⟩ ⟨ℓ', m'⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne Λ_ray m m' h

private lemma card_longCharRayNodes (L : ℕ) (M : Fin L → ℕ) :
    Fintype.card (Σ ℓ : Fin L, Fin (M ℓ)) = ∑ ℓ : Fin L, M ℓ := by
  simp [Fintype.card_sigma]

/-- Squared Schatten `2`-norm of `longCharRayMatrix Λ_ray` equals the sum of squared Schatten
`2`-norms of the 1D ray blocks `Λ_ray ℓ`. -/
theorem schattenNorm_two_sq_longCharRayMatrix {L : ℕ} {M : Fin L → ℕ}
    (Λ_ray : ∀ ℓ : Fin L, Matrix (Fin (M ℓ)) (Fin (M ℓ)) ℝ) :
    Matrix.schattenNorm 2 (longCharRayMatrix Λ_ray) ^ 2 =
      ∑ ℓ : Fin L, Matrix.schattenNorm 2 (Λ_ray ℓ) ^ 2 := by
  rw [longCharRayMatrix_def, Matrix.schattenNorm_two_sq_blockDiagonal']

/-- Eigenvalue multiset of `longCharRayMatrix Λ_ray` equals the disjoint sum of the eigenvalue
multisets of the 1D ray blocks `Λ_ray ℓ`. -/
theorem eigenvalueMultiset_longCharRayMatrix {L : ℕ} {M : Fin L → ℕ}
    (Λ_ray : ∀ ℓ : Fin L, Matrix (Fin (M ℓ)) (Fin (M ℓ)) ℝ) :
    Matrix.eigenvalueMultiset (longCharRayMatrix Λ_ray) =
      ∑ ℓ : Fin L, Matrix.eigenvalueMultiset (Λ_ray ℓ) := by
  rw [longCharRayMatrix_def, Matrix.eigenvalueMultiset_blockDiagonal']

/-- Multi-dimensional `N_s × N_s` Cartesian ray-transfer block `Λ_{[k]} = T_{RC,k} Λ_{R,k} T_{CR,k}`
sandwiching a ray-discretized transfer operator `Λ_R` between Cartesian-to-ray interpolation `T_CR`
and ray-to-Cartesian interpolation `T_RC`. -/
def multiDimRayBlock {N_s : ℕ} {ι_k : Type*} [Fintype ι_k]
    (T_RC : Matrix (Fin N_s) ι_k ℝ) (Λ_R : Matrix ι_k ι_k ℝ)
    (T_CR : Matrix ι_k (Fin N_s) ℝ) : Matrix (Fin N_s) (Fin N_s) ℝ :=
  T_RC * Λ_R * T_CR

/-- Definitional expansion of `multiDimRayBlock`. -/
theorem multiDimRayBlock_def {N_s : ℕ} {ι_k : Type*} [Fintype ι_k]
    (T_RC : Matrix (Fin N_s) ι_k ℝ) (Λ_R : Matrix ι_k ι_k ℝ)
    (T_CR : Matrix ι_k (Fin N_s) ℝ) :
    multiDimRayBlock T_RC Λ_R T_CR = T_RC * Λ_R * T_CR :=
  rfl

@[simp, grind =]
theorem multiDimRayBlock_apply {N_s : ℕ} {ι_k : Type*} [Fintype ι_k]
    (T_RC : Matrix (Fin N_s) ι_k ℝ) (Λ_R : Matrix ι_k ι_k ℝ)
    (T_CR : Matrix ι_k (Fin N_s) ℝ) (i j : Fin N_s) :
    multiDimRayBlock T_RC Λ_R T_CR i j =
      ∑ r : ι_k, ∑ s : ι_k, T_RC i r * Λ_R r s * T_CR s j := by
  simp only [multiDimRayBlock_def, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- **Schatten `2`-norm ideal bound for `multiDimRayBlock`**:
`‖T_RC * Λ_R * T_CR‖_{S,2} ≤ ‖T_RC‖ * ‖Λ_R‖_{S,2} * ‖T_CR‖`. -/
theorem schattenNorm_two_multiDimRayBlock_le {N_s : ℕ} {ι_k : Type*} [Fintype ι_k]
    [DecidableEq ι_k] (T_RC : Matrix (Fin N_s) ι_k ℝ) (Λ_R : Matrix ι_k ι_k ℝ)
    (T_CR : Matrix ι_k (Fin N_s) ℝ) :
    Matrix.schattenNorm 2 (multiDimRayBlock T_RC Λ_R T_CR) ≤
      ‖T_RC‖ * Matrix.schattenNorm 2 Λ_R * ‖T_CR‖ := by
  rw [multiDimRayBlock_def]
  calc Matrix.schattenNorm 2 (T_RC * Λ_R * T_CR)
      ≤ Matrix.schattenNorm 2 (T_RC * Λ_R) * ‖T_CR‖ :=
        schattenNorm_two_mul_le_right (T_RC * Λ_R) T_CR
    _ ≤ (‖T_RC‖ * Matrix.schattenNorm 2 Λ_R) * ‖T_CR‖ :=
        mul_le_mul_of_nonneg_right (schattenNorm_two_mul_le_left T_RC Λ_R) (norm_nonneg T_CR)

/-- Euclidean `ℓ²` operator-norm submultiplicativity for `multiDimRayBlock`:
`‖T_RC * Λ_R * T_CR‖ ≤ ‖T_RC‖ * ‖Λ_R‖ * ‖T_CR‖`. -/
theorem l2_opNorm_multiDimRayBlock_le {N_s : ℕ} {ι_k : Type*} [Fintype ι_k]
    [DecidableEq ι_k] (T_RC : Matrix (Fin N_s) ι_k ℝ) (Λ_R : Matrix ι_k ι_k ℝ)
    (T_CR : Matrix ι_k (Fin N_s) ℝ) :
    ‖multiDimRayBlock T_RC Λ_R T_CR‖ ≤ ‖T_RC‖ * ‖Λ_R‖ * ‖T_CR‖ := by
  rw [multiDimRayBlock_def]
  exact (Matrix.l2_opNorm_mul (T_RC * Λ_R) T_CR).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul T_RC Λ_R) (norm_nonneg T_CR))

/-- Node counts `(4, 7, 10, 7, 4)` along the `L_k = 5` parallel diagonal rays of the concrete 2D
square-domain discretization, where the main diagonal ray carries `10` nodes. -/
def fig1RayNodeCounts : Fin 5 → ℕ :=
  ![4, 7, 10, 7, 4]

/-- Definitional expansion of `fig1RayNodeCounts`. -/
theorem fig1RayNodeCounts_def : fig1RayNodeCounts = ![4, 7, 10, 7, 4] :=
  rfl

/-- The `L_k = 5` parallel 2D rays carry `4 + 7 + 10 + 7 + 4 = 32` total spatial ray nodes. -/
theorem sum_fig1RayNodeCounts : ∑ ℓ : Fin 5, fig1RayNodeCounts ℓ = 32 := by
  rw [fig1RayNodeCounts_def, Fin.sum_univ_five]
  rfl

/-- Cardinality `N_{k,s} = 32` of the dependent ray-node index type for `fig1RayNodeCounts`. -/
theorem card_fig1RayNodes :
    Fintype.card (Σ ℓ : Fin 5, Fin (fig1RayNodeCounts ℓ)) = 32 := by
  rw [card_longCharRayNodes, sum_fig1RayNodeCounts]

/-- Cardinality `N_s = 16` of the `4 × 4` regular 2D Cartesian grid. -/
theorem card_fig1CartesianNodes : Fintype.card (Fin 4 × Fin 4) = 16 := by
  norm_num

/-- Distinctness `32 ≠ 16` of the total ray-node count and the `4 × 4` Cartesian node count on the
concrete 5-ray 2D square-domain discretization, witnessing the inner-dimension mismatch of the
reversed product `T_{CR,k} Λ_{R,k} T_{RC,k}`. -/
theorem card_fig1RayNodes_ne_card_fig1CartesianNodes :
    Fintype.card (Σ l : Fin 5, Fin (fig1RayNodeCounts l)) ≠
      Fintype.card (Fin 4 × Fin 4) := by
  rw [card_fig1RayNodes, card_fig1CartesianNodes]
  decide

/-- **Schur's test for rectangular interpolation matrices**: if every row `ℓ¹` sum `∑ j, |T i j|`
is bounded by `R ≥ 0` and every column `ℓ¹` sum `∑ i, |T i j|` is bounded by `C ≥ 0`, then the
Euclidean spectral operator norm satisfies `‖T‖ ≤ √(R * C)`. -/
theorem l2_opNorm_le_sqrt_rowSum_mul_colSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (T : Matrix ι κ ℝ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, |T i j| ≤ R) (hcol : ∀ j, ∑ i, |T i j| ≤ C) :
    ‖T‖ ≤ Real.sqrt (R * C) := by
  refine Matrix.l2_opNorm_le_sqrt_mul_of_rowL1_colL1 T hR hC (fun i ↦ ?_) (fun j ↦ ?_)
  · simpa only [Matrix.rowL1Norm_def, Real.norm_eq_abs] using hrow i
  · simpa only [Matrix.colL1Norm_def, Real.norm_eq_abs] using hcol j

/-- Specialization of Schur's test to normalized interpolation operators with row `ℓ¹` sums at
most `1` (`R = 1`): if every column `ℓ¹` sum is at most `C ≥ 0`, then `‖T‖ ≤ √C`. -/
theorem l2_opNorm_le_sqrt_colSum_of_rowSum_le_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (T : Matrix ι κ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, |T i j| ≤ 1) (hcol : ∀ j, ∑ i, |T i j| ≤ C) :
    ‖T‖ ≤ Real.sqrt C := by
  simpa only [one_mul] using l2_opNorm_le_sqrt_rowSum_mul_colSum T zero_le_one hC hrow hcol

/-- Specialization of Schur's test to row-stochastic linear interpolation operators (`T i j ≥ 0`
and `∑ j, T i j = 1`): if each column sum `∑ i, T i j` is bounded by `C ≥ 0` (from bounded mesh
overlap / sparsity), then `‖T‖ ≤ √C`. -/
theorem l2_opNorm_le_sqrt_colSum_of_nonneg_rowSum_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (T : Matrix ι κ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hnonneg : ∀ i j, 0 ≤ T i j) (hrow : ∀ i, ∑ j, T i j = 1)
    (hcol : ∀ j, ∑ i, T i j ≤ C) :
    ‖T‖ ≤ Real.sqrt C := by
  refine l2_opNorm_le_sqrt_colSum_of_rowSum_le_one T hC (fun i ↦ ?_) (fun j ↦ ?_)
  · simp_rw [abs_of_nonneg (hnonneg i _)]
    exact (hrow i).le
  · simp_rw [abs_of_nonneg (hnonneg _ j)]
    exact hcol j

end MultiDimensional

/-! ### 5. Global Operator and Cross-Block Bound (Section 3.5) -/

section GlobalOperator

/-- Global discrete radiative transfer operator `A_N = 1 - Λ_mat * S_mat` corresponding to the
discrete second-kind Fredholm system `(I_N - Λ_N Σ_N) I = Λ_N t + I_in`. -/
def globalRTOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ_mat S_mat : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - Λ_mat * S_mat

/-- Definitional expansion of `globalRTOperator`. -/
theorem globalRTOperator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ_mat S_mat : Matrix ι ι ℝ) :
    globalRTOperator Λ_mat S_mat = 1 - Λ_mat * S_mat :=
  rfl

@[simp, grind =]
theorem globalRTOperator_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ_mat S_mat : Matrix ι ι ℝ) :
    globalRTOperator Λ_mat S_mat - 1 = -(Λ_mat * S_mat) := by
  rw [globalRTOperator_def]
  abel

@[simp, grind =]
theorem one_sub_globalRTOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ_mat S_mat : Matrix ι ι ℝ) :
    1 - globalRTOperator Λ_mat S_mat = Λ_mat * S_mat := by
  rw [globalRTOperator_def, sub_sub_cancel]

/-- Equivalence between the coupled transfer–scattering fixed-point equations
`I = Λ (Σ I + t) + I_in` and the global linear system `A_N I = Λ t + I_in`. -/
theorem globalRTOperator_mulVec_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ_mat S_mat : Matrix ι ι ℝ) (I_vec t_vec I_in : ι → ℝ) :
    globalRTOperator Λ_mat S_mat *ᵥ I_vec = Λ_mat *ᵥ t_vec + I_in ↔
      I_vec = Λ_mat *ᵥ (S_mat *ᵥ I_vec + t_vec) + I_in := by
  rw [globalRTOperator_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, sub_eq_iff_eq_add]
  have hab : Λ_mat *ᵥ t_vec + I_in + Λ_mat *ᵥ (S_mat *ᵥ I_vec) =
      Λ_mat *ᵥ (S_mat *ᵥ I_vec) + Λ_mat *ᵥ t_vec + I_in := by abel
  rw [hab]

/-- Permutation factorization `A_N = 1 - Pᵀ * Λ_tilde * P * S_mat` for a ray-ordered transfer
matrix `Λ_tilde`. -/
theorem globalRTOperator_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Λ_tilde S_mat : Matrix ι ι ℝ) :
    globalRTOperator (Pᵀ * Λ_tilde * P) S_mat = 1 - Pᵀ * Λ_tilde * P * S_mat :=
  rfl

/-- Full global radiative transfer factorization
`A_N = 1 - Pᵀ * Λ_tilde * P * Γ_N * Ψ_N * W_N`. -/
theorem globalRTOperator_sigmaScattering {N_s N_r : ℕ}
    (P Λ_tilde : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ)
    (γ : Fin N_s → Fin N_r → ℝ) (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ) :
    globalRTOperator (Pᵀ * Λ_tilde * P) (sigmaScattering γ Φ w) =
      1 - Pᵀ * Λ_tilde * P * gammaMatrix γ * psiMatrix Φ * weightMatrix N_s w := by
  rw [globalRTOperator_def, sigmaScattering_def]
  simp only [Matrix.mul_assoc]

/-- Eigenvalue multiset of `globalRTOperator Λ_mat S_mat` is the image of the eigenvalue multiset
of `Λ_mat * S_mat` under `z ↦ 1 - z`. -/
theorem eigenvalueMultiset_globalRTOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ_mat S_mat : Matrix ι ι ℝ) :
    Matrix.eigenvalueMultiset (globalRTOperator Λ_mat S_mat) =
      (Matrix.eigenvalueMultiset (Λ_mat * S_mat)).map fun z : ℂ ↦ 1 - z := by
  rw [globalRTOperator_def, Matrix.eigenvalueMultiset_one_sub]

/-- For `p > 0`, the Schatten `p`-quasinorm of `globalRTOperator Λ_mat S_mat - 1` equals that of
`Λ_mat * S_mat`. -/
theorem schattenNorm_globalRTOperator_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (Λ_mat S_mat : Matrix ι ι ℝ) :
    Matrix.schattenNorm p (globalRTOperator Λ_mat S_mat - 1) =
      Matrix.schattenNorm p (Λ_mat * S_mat) := by
  have hneg : globalRTOperator Λ_mat S_mat - 1 = (-1 : ℝ) • (Λ_mat * S_mat) := by
    rw [globalRTOperator_sub_one, neg_one_smul]
  rw [hneg, Matrix.schattenNorm_smul hp, norm_neg, norm_one, one_mul]

/-- **Exact cross-block entry identity**: when `Λ_space` is block diagonal in the ray index `k`
(coupling spatial points along each ray) and `sigmaScattering γ Φ w` is block diagonal in the
spatial index `j` (coupling rays at each spatial point), every entry of their product collapses to
a single term without summation. -/
theorem transfer_mul_sigmaScattering_apply {N_s N_r : ℕ}
    {Λ_space : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ}
    {Λ_blocks : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ}
    (hΛ : ∀ (i j : Fin N_s) (k k' : Fin N_r),
      Λ_space (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
        if k = k' then Λ_blocks k i j else 0)
    (γ : Fin N_s → Fin N_r → ℝ) (Φ : Fin N_s → Fin N_r → Fin N_r → ℝ) (w : Fin N_r → ℝ)
    (i j : Fin N_s) (k k' : Fin N_r) :
    (Λ_space * sigmaScattering γ Φ w) (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
      Λ_blocks k i j * ((1 / (N_r : ℝ)) * (γ j k * Φ j k k' * w k')) := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
  rw [Finset.sum_eq_single (j, k)]
  · simp [hΛ i j k k, sigmaScattering_apply]
  · rintro ⟨m, ℓ⟩ _ hne
    rw [hΛ i m k ℓ, sigmaScattering_apply]
    by_cases hkℓ : k = ℓ
    · subst hkℓ
      have hmj : m ≠ j := fun hmj ↦ hne (Prod.ext hmj rfl)
      simp [hmj]
    · simp [hkℓ]
  · intro hmem
    exact absurd (Finset.mem_univ (j, k)) hmem

/-- **Cross-block Hilbert–Schmidt product bound (unsquared form)** for `Λ_space * Σ_N`. -/
theorem schattenNorm_two_transfer_mul_sigmaScattering_le {N_s N_r : ℕ}
    {Λ_space : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ}
    {Λ_blocks : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ}
    {γ : Fin N_s → Fin N_r → ℝ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {M_γ M_Φ M_w : ℝ}
    (hΛ : ∀ (i j : Fin N_s) (k k' : Fin N_r),
      Λ_space (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
        if k = k' then Λ_blocks k i j else 0)
    (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ j k, |γ j k| ≤ M_γ) (hΦ : ∀ j k k', |Φ j k k'| ≤ M_Φ)
    (hw : ∀ k', |w k'| ≤ M_w) :
    Matrix.schattenNorm 2 (Λ_space * sigmaScattering γ Φ w) ≤
      (M_γ * M_Φ * M_w) *
        Real.sqrt ((1 / (N_r : ℝ)) * ∑ k : Fin N_r, Matrix.schattenNorm 2 (Λ_blocks k) ^ 2) := by
  have hsum_nonneg :
      0 ≤ (1 / (N_r : ℝ)) * ∑ k : Fin N_r, Matrix.schattenNorm 2 (Λ_blocks k) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hM_prod : 0 ≤ M_γ * M_Φ * M_w := mul_nonneg (mul_nonneg hM_γ hM_Φ) hM_w
  refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _)
    (mul_nonneg hM_prod (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt hsum_nonneg]
  rcases eq_or_ne N_r 0 with rfl | hNr
  · simp [schattenNorm_two_sq_eq_sum_sq]
  · have hNr_real : (N_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNr
    rw [schattenNorm_two_sq_eq_sum_sq, ← finProdFinEquiv.sum_comp]
    simp_rw [← finProdFinEquiv.sum_comp]
    have hentry_sq (i j : Fin N_s) (k k' : Fin N_r) :
        ((Λ_space * sigmaScattering γ Φ w) (finProdFinEquiv (i, k))
          (finProdFinEquiv (j, k'))) ^ 2 ≤
          (Λ_blocks k i j) ^ 2 * (((1 / (N_r : ℝ)) * (M_γ * M_Φ * M_w)) ^ 2) := by
      rw [transfer_mul_sigmaScattering_apply hΛ, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N_r : ℝ)), abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul (hγ j k) (hΦ j k k') (abs_nonneg _) hM_γ) (hw k')
          (abs_nonneg _) (mul_nonneg hM_γ hM_Φ))
        (by positivity)
    calc ∑ ik : Fin N_s × Fin N_r, ∑ jk' : Fin N_s × Fin N_r,
            ((Λ_space * sigmaScattering γ Φ w) (finProdFinEquiv ik) (finProdFinEquiv jk')) ^ 2
        ≤ ∑ ik : Fin N_s × Fin N_r, ∑ jk' : Fin N_s × Fin N_r,
            (Λ_blocks ik.2 ik.1 jk'.1) ^ 2 *
              (((1 / (N_r : ℝ)) * (M_γ * M_Φ * M_w)) ^ 2) :=
          Finset.sum_le_sum fun ⟨i, k⟩ _ ↦ Finset.sum_le_sum fun ⟨j, k'⟩ _ ↦ hentry_sq i j k k'
      _ = ∑ k : Fin N_r, ∑ i : Fin N_s, ∑ j : Fin N_s, ∑ _k' : Fin N_r,
            (Λ_blocks k i j) ^ 2 * (((1 / (N_r : ℝ)) * (M_γ * M_Φ * M_w)) ^ 2) := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_prod_type]
      _ = ∑ k : Fin N_r,
            ((M_γ * M_Φ * M_w) ^ 2 * (1 / (N_r : ℝ))) *
              (∑ i : Fin N_s, ∑ j : Fin N_s, (Λ_blocks k i j) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNr_real]
      _ = (M_γ * M_Φ * M_w) ^ 2 *
            ((1 / (N_r : ℝ)) * ∑ k : Fin N_r, Matrix.schattenNorm 2 (Λ_blocks k) ^ 2) := by
          simp_rw [← schattenNorm_two_sq_eq_sum_sq, ← Finset.mul_sum, mul_assoc]

/-- **Cross-block Hilbert–Schmidt product bound**: for any space-ordered ray-block-diagonal
transfer matrix `Λ_space` with `k`-th ray block `Λ_blocks k` and any scattering operator
`sigmaScattering γ Φ w` with `|γ| ≤ M_γ`, `|Φ| ≤ M_Φ`, and `|w| ≤ M_w`,
`‖Λ_space * Σ_N‖_{S,2}² ≤ (M_γ * M_Φ * M_w)² * ((1 / N_r) ∑_k ‖Λ_blocks k‖_{S,2}²)`. -/
theorem schattenNorm_two_sq_transfer_mul_sigmaScattering_le {N_s N_r : ℕ}
    {Λ_space : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ}
    {Λ_blocks : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ}
    {γ : Fin N_s → Fin N_r → ℝ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {M_γ M_Φ M_w : ℝ}
    (hΛ : ∀ (i j : Fin N_s) (k k' : Fin N_r),
      Λ_space (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
        if k = k' then Λ_blocks k i j else 0)
    (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ j k, |γ j k| ≤ M_γ) (hΦ : ∀ j k k', |Φ j k k'| ≤ M_Φ)
    (hw : ∀ k', |w k'| ≤ M_w) :
    Matrix.schattenNorm 2 (Λ_space * sigmaScattering γ Φ w) ^ 2 ≤
      (M_γ * M_Φ * M_w) ^ 2 *
        ((1 / (N_r : ℝ)) * ∑ k : Fin N_r, Matrix.schattenNorm 2 (Λ_blocks k) ^ 2) := by
  have hsum_nonneg :
      0 ≤ (1 / (N_r : ℝ)) * ∑ k : Fin N_r, Matrix.schattenNorm 2 (Λ_blocks k) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h := pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 _)
    (schattenNorm_two_transfer_mul_sigmaScattering_le hΛ hM_γ hM_Φ hM_w hγ hΦ hw) 2
  rwa [mul_pow, Real.sq_sqrt hsum_nonneg] at h

/-- Squared Hilbert–Schmidt deviation bound `‖A_N - 1‖_{S,2}²` for the global radiative transfer
operator `globalRTOperator Λ_space (sigmaScattering γ Φ w)`. -/
theorem schattenNorm_two_sq_globalRTOperator_sub_one_le {N_s N_r : ℕ}
    {Λ_space : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ}
    {Λ_blocks : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ}
    {γ : Fin N_s → Fin N_r → ℝ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {M_γ M_Φ M_w : ℝ}
    (hΛ : ∀ (i j : Fin N_s) (k k' : Fin N_r),
      Λ_space (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
        if k = k' then Λ_blocks k i j else 0)
    (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ j k, |γ j k| ≤ M_γ) (hΦ : ∀ j k k', |Φ j k k'| ≤ M_Φ)
    (hw : ∀ k', |w k'| ≤ M_w) :
    Matrix.schattenNorm 2 (globalRTOperator Λ_space (sigmaScattering γ Φ w) - 1) ^ 2 ≤
      (M_γ * M_Φ * M_w) ^ 2 *
        ((1 / (N_r : ℝ)) * ∑ k : Fin N_r, Matrix.schattenNorm 2 (Λ_blocks k) ^ 2) := by
  rw [schattenNorm_globalRTOperator_sub_one two_pos]
  exact schattenNorm_two_sq_transfer_mul_sigmaScattering_le hΛ hM_γ hM_Φ hM_w hγ hΦ hw

end GlobalOperator

end Papers.arxiv_2602_21958

end
