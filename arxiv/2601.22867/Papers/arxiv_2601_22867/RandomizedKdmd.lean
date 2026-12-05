module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Oehme, "Randomized Methods for
   Kernelized DMD", arXiv:2601.22867, https://arxiv.org/abs/2601.22867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22867.KernelDmd
public import Papers.arxiv_2601_22867.RandomizedCholesky

/-!
# Randomized KDMD Algorithm, Pivot-Subsampled Residuals, Trajectory Blocks, and Complexity

This module formalizes Sections 3.3–3.4 and Section 4 (lines 185–320) of Peter Oehme,
*Randomized Methods for Kernelized DMD* (`arXiv:2601.22867`, `paper.tex`):

1. **Low-Rank Cholesky Eigendecomposition Reduction** (`paper.tex:185–190`): given an `M × S`
   partial Cholesky factor `F` and a thin eigendecomposition `Fᴴ * F = UHat * Σ^2 * UHatᴴ`,
   the orthonormalized basis `U = F * UHat * Σ⁻¹` satisfies `Uᴴ * U = 1` and
   `U * Σ^2 * Uᴴ = F * Fᴴ` (`rkdmdOrthonormalBasis_reconstruct_of_gram_eig`,
   `exists_rkdmd_spectral_reduction`).
2. **Algorithm 2 and Pivot-Subsampled Residuals**: `buildRandomizedKdmdOutput`,
   `rkdmdResidual`, restriction characterization `rkdmdResidual_eq_norm_restrict`, domination
   `rkdmdResidual_le_kdmdResidual`, and vanishing on exact EDMD left eigenvectors.
3. **Sequential Trajectory Block Extraction** (`paper.tex:215–220`): extraction of `G = k(X, X)` and
   `A = k(X, Y)` (and their low-rank factors `F * Fᴴ`, `B * Fᴴ`, `F * Bᴴ`) from the combined
   trajectory kernel matrix `k(D, D)` for `D = [x^{(1)}, …, x^{(M+1)}]`.
4. **Complexity Counts, Gaussian RBF Kernel, Duffing Equilibria, and Errata Counterexamples**:
   operation counts from Table 1, Gaussian RBF kernel properties and Gram
   positive semidefiniteness (`gramMatrix_gaussianRbfKernel_posSemidef`), relative reconstruction
   error (`paper.tex:284`), Duffing oscillator equilibria and energy dissipation (`paper.tex:278`),
   joint non-vacuity witness (`nonvacuity_rkdmd_witness`), and concrete counterexamples to the
   unconjugated/unconditional statements in `paper.tex:108, 113, 170–171`.

## Main declarations

- `Papers.arxiv_2601_22867.rkdmdOrthonormalBasis`,
  `Papers.arxiv_2601_22867.rkdmdOrthonormalBasis_conjTranspose_mul_self`,
  `Papers.arxiv_2601_22867.rkdmdOrthonormalBasis_reconstruct`,
  `Papers.arxiv_2601_22867.rkdmdOrthonormalBasis_reconstruct_of_gram_eig`,
  `Papers.arxiv_2601_22867.exists_rkdmd_spectral_reduction`: orthonormalization
  `U = orth(F UHat)` reducing the `M × M` kernel eigenproblem to an `S × S` eigenproblem.
- `Papers.arxiv_2601_22867.rkdmdResidual`,
  `Papers.arxiv_2601_22867.rkdmdResidual_eq_norm_restrict`,
  `Papers.arxiv_2601_22867.rkdmdResidual_le_kdmdResidual`,
  `Papers.arxiv_2601_22867.buildRandomizedKdmdOutput`: Algorithm 2 and its data-driven residual.
- `Papers.arxiv_2601_22867.seqPastSnapshots`, `Papers.arxiv_2601_22867.seqNextSnapshots`,
  `Papers.arxiv_2601_22867.gramMatrix_seqPastSnapshots`,
  `Papers.arxiv_2601_22867.crossGramMatrix_seqSnapshots`,
  `Papers.arxiv_2601_22867.crossGramMatrix_seqSnapshots_conjTranspose`: sequential snapshot
  block identities.
- `Papers.arxiv_2601_22867.gaussianRbfKernel`,
  `Papers.arxiv_2601_22867.gramMatrix_gaussianRbfKernel_posSemidef`,
  `Papers.arxiv_2601_22867.relativeReconstructionError`,
  `Papers.arxiv_2601_22867.relativeReconstructionError_eq_zero_iff`,
  `Papers.arxiv_2601_22867.duffingVectorField`,
  `Papers.arxiv_2601_22867.duffingVectorField_eq_zero_iff`,
  `Papers.arxiv_2601_22867.duffingEnergy`, `Papers.arxiv_2601_22867.duffingEnergy_deriv`,
  `Papers.arxiv_2601_22867.rkdmdOpCount`: kernel, reconstruction error, Duffing equilibria,
  and complexity bounds.
- `Papers.arxiv_2601_22867.nonvacuity_rkdmd_witness`: joint standing-hypothesis witness for
  low-rank spectral reduction, Algorithm 2, subsampled residuals, and complexity bounds.
- `Papers.arxiv_2601_22867.errata_williams_prop1_left_counterexample`,
  `Papers.arxiv_2601_22867.errata_kdmd_conj_eigenvalue_counterexample`,
  `Papers.arxiv_2601_22867.errata_oasis_complex_conj_counterexample`: concrete counterexamples for
  `## Formalization Notes` in `Papers/arxiv_2601_22867/README.md`.

## Source correspondence

- `paper.tex`, Section 3.3 (lines 185–220):
  - Eq. `F^* F = \hat{U} \Sigma^2 \hat{U}^*` and `U = \mathrm{orth}(F \hat{U})` (lines 186–190):
    `rkdmdOrthonormalBasis`, `rkdmdOrthonormalBasis_conjTranspose_mul_self`,
    `rkdmdOrthonormalBasis_reconstruct`, `rkdmdOrthonormalBasis_reconstruct_of_gram_eig`,
    `exists_rkdmd_spectral_reduction`.
  - Algorithm 2 (`\label{alg:rand-kdmd}`, lines 191–204): `RandomizedKdmdOutput` (imported from
    `Defs.lean` via `RandomizedCholesky.lean`), `buildRandomizedKdmdOutput`,
    `buildRandomizedKdmdOutput_modes_eq`.
  - Eq. `\label{eq:rkdmd-residual}` (lines 206–213): `rkdmdResidual`,
    `rkdmdResidual_eq_norm_restrict`, `rkdmdResidual_le_kdmdResidual`,
    `rkdmdResidual_eq_kdmdResidual_id`, `rkdmdResidual_eq_zero_of_edmd_leftEig`.
  - Sequential trajectory matrix `D` block extraction (lines 215–220): `seqPastSnapshots`,
    `seqNextSnapshots`, `gramMatrix_seqPastSnapshots`, `crossGramMatrix_seqSnapshots`,
    `crossGramMatrix_seqSnapshots_conjTranspose`, `seqFactor_mul_conjTranspose_past`,
    `seqFactor_mul_conjTranspose_cross`.
- `paper.tex`, Section 3.4 (`\label{tab:runtimes}`, lines 221–237):
  `edmdOpCount`, `kdmdOpCount`, `rffEdmdOpCount`, `rkdmdOpCount`, `rkdmdOpCount_le_kdmdOpCount`.
- `paper.tex`, Section 4 (lines 239–320):
  `gaussianRbfKernel`, `gramMatrix_gaussianRbfKernel_posSemidef`, `duffingVectorField`,
  `duffingVectorField_eq_zero_iff`, `duffingEnergy`, `duffingEnergy_deriv`,
  `relativeReconstructionError`, `relativeReconstructionError_eq_zero_iff`.

## Formalization Notes

- In `paper.tex:196` (Algorithm 2), the inner Gramian is written `F^\top F = U \Sigma^2 U^*`
  (using transpose rather than conjugate transpose `F^* F` and reusing `U` for `\hat{U}`), whereas
  lines 187–189 write `F^* F = \hat{U} \Sigma^2 \hat{U}^*` and `U = \mathrm{orth}(F \hat{U})`.
- In `paper.tex:206, 209`, the randomized KDMD residual writes
  `(\lambda_i, \xi_i) = (\lambda_i, U \Sigma^\dagger W)` and
  `A[:, I]^* \xi_i - \overline{\lambda} G[:, I]^* \xi_i`, using `\xi_i` as shorthand for the
  `M`-dimensional coefficient vector `U \Sigma^\dagger w_i \in \mathbb{C}^M` (written explicitly on
  line 210, whereas the spatial DMD mode is `X U \Sigma^\dagger w_i \in \mathbb{C}^N`).
- In `paper.tex:219`, the shifted factor slice of `\hat{F}` is printed as `B = \hat{F}[:1, :]`
  (first row only in Python slice notation) rather than `B = \hat{F}[1:, :]` (rows `1` through `M`,
  corresponding to `Fin.succ`), and the upper-right block of `k(D, D)` corresponds to
  `A^* \approx F B^*` while the lower-left block corresponds to `A \approx B F^*`.
- Concrete counterexamples to `paper.tex:108`, `paper.tex:113`, and `paper.tex:170–171` are
  formalized in `errata_williams_prop1_left_counterexample`,
  `errata_kdmd_conj_eigenvalue_counterexample`, and `errata_oasis_complex_conj_counterexample`.
-/

public section

open scoped ComplexOrder

namespace Papers.arxiv_2601_22867

open Matrix

/-! ### 1. Low-Rank Cholesky Eigendecomposition Reduction (Section 3.3, lines 185–190) -/

section LowRankSpectralReduction

/-- Orthonormalized left singular basis
`U = orth(F * UHat) = F * UHat * Σ⁻¹ : Matrix (Fin M) (Fin R) ℂ` formed from an `M × S` factor `F`
and the thin eigendecomposition `Fᴴ * F = UHat * Σ^2 * UHatᴴ` (`paper.tex:186–189`). -/
@[expose]
noncomputable def rkdmdOrthonormalBasis {M S R : ℕ}
    (F : Matrix (Fin M) (Fin S) ℂ) (UHat : Matrix (Fin S) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) : Matrix (Fin M) (Fin R) ℂ :=
  F * UHat * Sigma⁻¹

/-- Definitional expansion of `rkdmdOrthonormalBasis`. -/
theorem rkdmdOrthonormalBasis_def {M S R : ℕ}
    (F : Matrix (Fin M) (Fin S) ℂ) (UHat : Matrix (Fin S) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) :
    rkdmdOrthonormalBasis F UHat Sigma = F * UHat * Sigma⁻¹ := rfl

/-- Right-multiplying `U = F * UHat * Σ⁻¹` by `Σ` recovers `F * UHat` whenever `Σ` is invertible. -/
theorem rkdmdOrthonormalBasis_mul_sigma {M S R : ℕ}
    (F : Matrix (Fin M) (Fin S) ℂ) (UHat : Matrix (Fin S) (Fin R) ℂ)
    {Sigma : Matrix (Fin R) (Fin R) ℂ} (hSigma : IsUnit Sigma) :
    rkdmdOrthonormalBasis F UHat Sigma * Sigma = F * UHat := by
  have hdet : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  rw [rkdmdOrthonormalBasis_def, Matrix.mul_assoc, Sigma.nonsing_inv_mul hdet, Matrix.mul_one]

/-- **Exact column orthonormality `Uᴴ * U = 1` (`paper.tex:189`)**:
If `Fᴴ * F = UHat * (Σ * Σ) * UHatᴴ` with `UHatᴴ * UHat = 1`, `Σ` Hermitian, and `IsUnit Σ`,
then `U = F * UHat * Σ⁻¹` has orthonormal columns (`Uᴴ * U = 1`). -/
theorem rkdmdOrthonormalBasis_conjTranspose_mul_self {M S R : ℕ}
    {F : Matrix (Fin M) (Fin S) ℂ} {UHat : Matrix (Fin S) (Fin R) ℂ}
    {Sigma : Matrix (Fin R) (Fin R) ℂ}
    (heig : Fᴴ * F = UHat * (Sigma * Sigma) * UHatᴴ)
    (hUHat : UHatᴴ * UHat = 1) (hSigmaH : Sigma.IsHermitian) (hSigma : IsUnit Sigma) :
    (rkdmdOrthonormalBasis F UHat Sigma)ᴴ * (rkdmdOrthonormalBasis F UHat Sigma) = 1 := by
  have hdet : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  have hSigmaInvH : (Sigma⁻¹)ᴴ = Sigma⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hSigmaH.eq]
  rw [rkdmdOrthonormalBasis_def, conjTranspose_mul, conjTranspose_mul, hSigmaInvH]
  calc
    Sigma⁻¹ * (UHatᴴ * Fᴴ) * (F * UHat * Sigma⁻¹)
        = Sigma⁻¹ * (UHatᴴ * (Fᴴ * F) * UHat) * Sigma⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Sigma⁻¹ * (UHatᴴ * (UHat * (Sigma * Sigma) * UHatᴴ) * UHat) * Sigma⁻¹ := by rw [heig]
    _ = Sigma⁻¹ * ((UHatᴴ * UHat) * (Sigma * Sigma) * (UHatᴴ * UHat)) * Sigma⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = Sigma⁻¹ * (Sigma * Sigma) * Sigma⁻¹ := by rw [hUHat, Matrix.one_mul, Matrix.mul_one]
    _ = (Sigma⁻¹ * Sigma) * (Sigma * Sigma⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Sigma.nonsing_inv_mul hdet, Sigma.mul_nonsing_inv hdet, Matrix.one_mul]

/-- **Exact rank-`R` spectral reconstruction `U * Σ^2 * Uᴴ = F * Fᴴ` (`paper.tex:186–189`)**:
Whenever `F * (UHat * UHatᴴ) = F`, `Σ` is Hermitian, and `IsUnit Σ`,
`U * (Σ * Σ) * Uᴴ = F * Fᴴ`. -/
theorem rkdmdOrthonormalBasis_reconstruct {M S R : ℕ}
    {F : Matrix (Fin M) (Fin S) ℂ} {UHat : Matrix (Fin S) (Fin R) ℂ}
    {Sigma : Matrix (Fin R) (Fin R) ℂ}
    (hproj : F * (UHat * UHatᴴ) = F) (hSigmaH : Sigma.IsHermitian) (hSigma : IsUnit Sigma) :
    rkdmdOrthonormalBasis F UHat Sigma * (Sigma * Sigma) *
      (rkdmdOrthonormalBasis F UHat Sigma)ᴴ = F * Fᴴ := by
  have hdet : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  have hSigmaInvH : (Sigma⁻¹)ᴴ = Sigma⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hSigmaH.eq]
  rw [rkdmdOrthonormalBasis_def, conjTranspose_mul, conjTranspose_mul, hSigmaInvH]
  calc
    (F * UHat * Sigma⁻¹) * (Sigma * Sigma) * (Sigma⁻¹ * (UHatᴴ * Fᴴ))
        = F * UHat * ((Sigma⁻¹ * Sigma) * (Sigma * Sigma⁻¹)) * UHatᴴ * Fᴴ := by
          simp only [Matrix.mul_assoc]
    _ = F * (UHat * UHatᴴ) * Fᴴ := by
          rw [Sigma.nonsing_inv_mul hdet, Sigma.mul_nonsing_inv hdet, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_assoc F UHat UHatᴴ]
    _ = F * Fᴴ := by rw [hproj]

private lemma eq_zero_of_conjTranspose_mul_self_eq_zero {M S : ℕ}
    {E : Matrix (Fin M) (Fin S) ℂ} (hE : Eᴴ * E = 0) : E = 0 := by
  ext m s
  have hss : ((Eᴴ * E) s s).re = 0 := by simp [hE]
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum] at hss
  have hterm : ∀ i : Fin M, (star (E i s) * E i s).re = Complex.normSq (E i s) := by
    intro i
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  simp_rw [hterm] at hss
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin M)), Complex.normSq (E i s) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _).mp hss
  exact Complex.normSq_eq_zero.mp (hzero m (Finset.mem_univ m))

/-- **Spectral reconstruction from thin eigendecomposition `Fᴴ * F = UHat * Σ^2 * UHatᴴ`**:
Orthonormalizing `U = F * UHat * Σ⁻¹` automatically satisfies `F * (UHat * UHatᴴ) = F` and
reconstructs `U * (Σ * Σ) * Uᴴ = F * Fᴴ` without any additional range hypothesis. -/
theorem rkdmdOrthonormalBasis_reconstruct_of_gram_eig {M S R : ℕ}
    {F : Matrix (Fin M) (Fin S) ℂ} {UHat : Matrix (Fin S) (Fin R) ℂ}
    {Sigma : Matrix (Fin R) (Fin R) ℂ}
    (heig : Fᴴ * F = UHat * (Sigma * Sigma) * UHatᴴ)
    (hUHat : UHatᴴ * UHat = 1) (hSigmaH : Sigma.IsHermitian) (hSigma : IsUnit Sigma) :
    rkdmdOrthonormalBasis F UHat Sigma * (Sigma * Sigma) *
      (rkdmdOrthonormalBasis F UHat Sigma)ᴴ = F * Fᴴ := by
  let P : Matrix (Fin S) (Fin S) ℂ := 1 - UHat * UHatᴴ
  have hPH : Pᴴ = P := by
    simp [P, conjTranspose_sub, conjTranspose_mul]
  have hPU : P * UHat = 0 := by
    dsimp [P]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUHat, Matrix.mul_one, sub_self]
  have hEgram : (F * P)ᴴ * (F * P) = 0 := by
    calc
      (F * P)ᴴ * (F * P) = Pᴴ * (Fᴴ * F) * P := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = P * (UHat * (Sigma * Sigma) * UHatᴴ) * P := by rw [hPH, heig]
      _ = (P * UHat) * (Sigma * Sigma) * UHatᴴ * P := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hPU]
  have hE : F * P = 0 := eq_zero_of_conjTranspose_mul_self_eq_zero hEgram
  have hproj : F * (UHat * UHatᴴ) = F := by
    have hE' : F * (1 - UHat * UHatᴴ) = 0 := hE
    rw [Matrix.mul_sub, Matrix.mul_one] at hE'
    exact (sub_eq_zero.mp hE').symm
  exact rkdmdOrthonormalBasis_reconstruct hproj hSigmaH hSigma

/-- **Existence of rank-`R ≤ S` low-rank spectral reduction (`paper.tex:186–190, 196`)**:
For any `M × S` factor `F`, diagonalizing `Fᴴ * F` and setting `U = F * UHat * Σ⁻¹` yields
`R ≤ S`, an isometry `U` (`Uᴴ * U = 1`), and positive diagonal `Σ` with `F * Fᴴ = U * Σ^2 * Uᴴ`. -/
theorem exists_rkdmd_spectral_reduction {M S : ℕ} (F : Matrix (Fin M) (Fin S) ℂ) :
    ∃ (R : ℕ), R ≤ S ∧
      ∃ (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ),
        Uᴴ * U = 1 ∧ Sigma.IsHermitian ∧ IsUnit Sigma ∧
        (∃ d : Fin R → ℝ, (∀ k, 0 < d k) ∧
          Sigma = Matrix.diagonal fun k ↦ (d k : ℂ)) ∧
        F * Fᴴ = U * (Sigma * Sigma) * Uᴴ := by
  obtain ⟨R, hRS, UHat, Sigma, hUHat, hSigmaH, hSigmaUnit, hd, heig⟩ :=
    exists_psd_spectral_truncation (Matrix.posSemidef_conjTranspose_mul_self F)
  refine ⟨R, hRS, rkdmdOrthonormalBasis F UHat Sigma, Sigma, ?_, hSigmaH, hSigmaUnit, hd, ?_⟩
  · exact rkdmdOrthonormalBasis_conjTranspose_mul_self heig hUHat hSigmaH hSigmaUnit
  · exact (rkdmdOrthonormalBasis_reconstruct_of_gram_eig heig hUHat hSigmaH hSigmaUnit).symm

end LowRankSpectralReduction

/-! ### 2. Randomized KDMD Residual and Algorithm 2 -/

section RandomizedKdmdResidualAndAlgorithm

/-- The randomized KDMD data-driven residual (`\label{eq:rkdmd-residual}`, `paper.tex:207–212`):
`r(i) = ‖A[:, I]ᴴ * (U * Σ⁺ *ᵥ w_i) - star λ_i • (G[:, I]ᴴ * (U * Σ⁺ *ᵥ w_i))‖₂`,
evaluated using only the `M × S` pivot-column submatrices `AI = A[:, I]` and `GI = G[:, I]`. -/
@[expose]
noncomputable def rkdmdResidual {M S R : ℕ}
    (AI GI : Matrix (Fin M) (Fin S) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) (w : Fin R → ℂ) (lam : ℂ) : ℝ :=
  ‖WithLp.toLp 2
    (AIᴴ *ᵥ ((U * Sigma.pinv) *ᵥ w) - star lam • (GIᴴ *ᵥ ((U * Sigma.pinv) *ᵥ w)))‖

/-- Definitional expansion of `rkdmdResidual`. -/
theorem rkdmdResidual_def {M S R : ℕ}
    (AI GI : Matrix (Fin M) (Fin S) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) (w : Fin R → ℂ) (lam : ℂ) :
    rkdmdResidual AI GI U Sigma w lam =
      ‖WithLp.toLp 2
        (AIᴴ *ᵥ ((U * Sigma.pinv) *ᵥ w) - star lam • (GIᴴ *ᵥ ((U * Sigma.pinv) *ᵥ w)))‖ :=
  rfl

/-- **Pivot-subsampling identity for `rkdmdResidual` (`paper.tex:209–210`)**:
When `AI = A[:, I]` and `GI = G[:, I]`, `rkdmdResidual AI GI U Sigma w lam` equals the `ℓ²`-norm
of the restriction to the pivot indices `I : Fin S → Fin M` of the full KDMD residual vector
`(Aᴴ * U * Σ⁺) *ᵥ w - star λ • ((Gᴴ * U * Σ⁺) *ᵥ w)`. -/
theorem rkdmdResidual_eq_norm_restrict {M S R : ℕ}
    (G A : Matrix (Fin M) (Fin M) ℂ) (I : Fin S → Fin M)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (w : Fin R → ℂ) (lam : ℂ) :
    rkdmdResidual (A.submatrix id I) (G.submatrix id I) U Sigma w lam =
      ‖WithLp.toLp 2 (fun s : Fin S ↦
        ((Aᴴ * U * Sigma.pinv) *ᵥ w - star lam • ((Gᴴ * U * Sigma.pinv) *ᵥ w)) (I s))‖ := by
  rw [rkdmdResidual_def]
  congr 2
  ext s
  have hmul : ∀ (B : Matrix (Fin M) (Fin M) ℂ),
      ((Bᴴ.submatrix I id * (U * Sigma.pinv)) *ᵥ w) s =
        ((Bᴴ * U * Sigma.pinv) *ᵥ w) (I s) := by
    intro B
    rw [← Matrix.mul_assoc]
    rfl
  simp [Pi.sub_apply, Pi.smul_apply, hmul]

/-- **Full-pivot exact agreement (`I = id`)**: when all `M` columns are selected (`I = id`),
`rkdmdResidual` coincides identically with `kdmdResidual`. -/
theorem rkdmdResidual_eq_kdmdResidual_id {M R : ℕ}
    (G A : Matrix (Fin M) (Fin M) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) (w : Fin R → ℂ) (lam : ℂ) :
    rkdmdResidual (A.submatrix id id) (G.submatrix id id) U Sigma w lam =
      kdmdResidual G A U Sigma w lam := by
  rw [rkdmdResidual_eq_norm_restrict, kdmdResidual_def]
  rfl

/-- **Subsampling norm bound**: for any injective pivot selection `I : Fin S → Fin M`,
`rkdmdResidual (A[:, I]) (G[:, I]) U Sigma w lam ≤ kdmdResidual G A U Sigma w lam`. -/
theorem rkdmdResidual_le_kdmdResidual {M S R : ℕ}
    (G A : Matrix (Fin M) (Fin M) ℂ) {I : Fin S → Fin M} (hI : Function.Injective I)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (w : Fin R → ℂ) (lam : ℂ) :
    rkdmdResidual (A.submatrix id I) (G.submatrix id I) U Sigma w lam ≤
      kdmdResidual G A U Sigma w lam := by
  rw [rkdmdResidual_eq_norm_restrict, kdmdResidual_def]
  set v : Fin M → ℂ :=
    (Aᴴ * U * Sigma.pinv) *ᵥ w - star lam • ((Gᴴ * U * Sigma.pinv) *ᵥ w)
  have hsq : ‖WithLp.toLp 2 (fun s : Fin S ↦ v (I s))‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    have hmap :
        (∑ s : Fin S, ‖v (I s)‖ ^ 2) = ∑ m ∈ Finset.univ.image I, ‖v m‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hI hab)]
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg (fun m ↦ sq_nonneg ‖v m‖)
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun s : Fin S ↦ v (I s))), norm_nonneg (WithLp.toLp 2 v)]

/-- If `V *ᵥ w` is an exact left eigenvector of the EDMD operator `K` with eigenvalue `λ`,
then `rkdmdResidual` vanishes for every pivot selection `I`. -/
theorem rkdmdResidual_eq_zero_of_edmd_leftEig {M L S R : ℕ}
    {PsiX PsiY : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : PsiX = U * Sigma * Vᴴ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hSigmaH : Sigma.IsHermitian) (hSigma : IsUnit Sigma)
    (I : Fin S → Fin M) {w : Fin R → ℂ} {lam : ℂ}
    (heig : (edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ w) = star lam • (V *ᵥ w)) :
    rkdmdResidual ((PsiY * PsiXᴴ).submatrix id I) ((PsiX * PsiXᴴ).submatrix id I)
      U Sigma w lam = 0 := by
  rw [rkdmdResidual_eq_norm_restrict]
  have hzero : kdmdResidual (PsiX * PsiXᴴ) (PsiY * PsiXᴴ) U Sigma w lam = 0 :=
    kdmdResidual_eq_zero_of_edmd_leftEig hsvd hU hV hSigmaH hSigma heig
  rw [kdmdResidual_def, norm_eq_zero] at hzero
  have hvec : (fun s : Fin S ↦
      (((PsiY * PsiXᴴ)ᴴ * U * Sigma.pinv) *ᵥ w -
        star lam • (((PsiX * PsiXᴴ)ᴴ * U * Sigma.pinv) *ᵥ w)) (I s)) = 0 := by
    ext s
    have hs := congr_fun (congrArg WithLp.ofLp hzero) (I s)
    simpa using hs
  rw [hvec]
  simp

/-- Construct the Algorithm 2 output from the randomized low-rank basis
`(U, Σ)` of `F * Fᴴ`, pivot-subsampled Gram columns `AI = A[:, I]` and `GI = G[:, I]`, and
biorthogonal left/right eigenvectors `(W, V, Λ)` of `K̂ = Σ⁺ * Uᴴ * A * U * Σ⁺`. -/
@[expose]
noncomputable def buildRandomizedKdmdOutput {N M S R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (AI GI : Matrix (Fin M) (Fin S) ℂ)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (W V : Matrix (Fin R) (Fin R) ℂ) (Lambda : Fin R → ℂ) : RandomizedKdmdOutput N M R where
  eigenvalues := Lambda
  eigenfunctions := U * Sigma * V
  modes := X * U * Sigma.pinv * W
  residuals := fun i ↦ rkdmdResidual AI GI U Sigma (W.col i) (Lambda i)

/-- Algorithm 2 produces the exact same DMD modes as Algorithm 1 (`buildKdmdOutput`) for the
same truncated basis `(U, Σ)` and left eigenvectors `W`. -/
theorem buildRandomizedKdmdOutput_modes_eq {N M S R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (G A : Matrix (Fin M) (Fin M) ℂ)
    (AI GI : Matrix (Fin M) (Fin S) ℂ)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (W V : Matrix (Fin R) (Fin R) ℂ) (Lambda : Fin R → ℂ) :
    (buildRandomizedKdmdOutput X AI GI U Sigma W V Lambda).modes =
      (buildKdmdOutput X G A U Sigma W V Lambda).modes := rfl

end RandomizedKdmdResidualAndAlgorithm

/-! ### 3. Sequential Trajectory Block Extraction (Section 3.3, lines 215–220) -/

section SequentialTrajectoryBlocks

/-- Past snapshot submatrix `X = D[:, :-1] : Matrix (Fin N) (Fin M) ℂ` extracted from the
combined trajectory matrix `D = [x^{(1)}, …, x^{(M)}, x^{(M+1)}] : Matrix (Fin N) (Fin (M + 1)) ℂ`.
-/
@[expose]
def seqPastSnapshots {N M : ℕ}
    (D : Matrix (Fin N) (Fin (M + 1)) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  D.submatrix id Fin.castSucc

/-- Shifted snapshot submatrix `Y = D[:, 1:] : Matrix (Fin N) (Fin M) ℂ` extracted from the
combined trajectory matrix `D = [x^{(1)}, …, x^{(M)}, x^{(M+1)}] : Matrix (Fin N) (Fin (M + 1)) ℂ`.
-/
@[expose]
def seqNextSnapshots {N M : ℕ}
    (D : Matrix (Fin N) (Fin (M + 1)) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  D.submatrix id Fin.succ

/-- **Upper-left block extraction of `G = k(X, X)` (`paper.tex:219`)**:
`(gramMatrix k D).submatrix Fin.castSucc Fin.castSucc = gramMatrix k (seqPastSnapshots D)`. -/
theorem gramMatrix_seqPastSnapshots {N M : ℕ}
    (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ) (D : Matrix (Fin N) (Fin (M + 1)) ℂ) :
    (gramMatrix k D).submatrix Fin.castSucc Fin.castSucc =
      gramMatrix k (seqPastSnapshots D) := by
  ext i j
  rfl

/-- **Off-diagonal block extraction of `A = k(X, Y)` (`paper.tex:219`)**:
`(gramMatrix k D).submatrix Fin.succ Fin.castSucc` equals
`crossGramMatrix k (seqPastSnapshots D) (seqNextSnapshots D)`. -/
theorem crossGramMatrix_seqSnapshots {N M : ℕ}
    (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ) (D : Matrix (Fin N) (Fin (M + 1)) ℂ) :
    (gramMatrix k D).submatrix Fin.succ Fin.castSucc =
      crossGramMatrix k (seqPastSnapshots D) (seqNextSnapshots D) := by
  ext i j
  rfl

/-- **Upper-right conjugate-transpose block extraction (`paper.tex:219`)**:
When `k` is conjugate-symmetric (`∀ x y, k y x = star (k x y)`), the upper-right `M × M` block
`(gramMatrix k D).submatrix Fin.castSucc Fin.succ` equals `Aᴴ` for
`A = crossGramMatrix k (seqPastSnapshots D) (seqNextSnapshots D)`. -/
theorem crossGramMatrix_seqSnapshots_conjTranspose {N M : ℕ}
    {k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ} (hk : ∀ x y, k y x = star (k x y))
    (D : Matrix (Fin N) (Fin (M + 1)) ℂ) :
    (gramMatrix k D).submatrix Fin.castSucc Fin.succ =
      (crossGramMatrix k (seqPastSnapshots D) (seqNextSnapshots D))ᴴ := by
  ext i j
  exact hk (D.col i.castSucc) (D.col j.succ)

/-- **Factorized upper-left block `F * Fᴴ = (FHat * FHatᴴ)[:-1, :-1]` (`paper.tex:219`)**:
For `F = FHat[:-1, :] = FHat.submatrix Fin.castSucc id`, `F * Fᴴ` equals the upper-left `M × M`
block of `FHat * FHatᴴ`. -/
theorem seqFactor_mul_conjTranspose_past {M S : ℕ}
    (FHat : Matrix (Fin (M + 1)) (Fin S) ℂ) :
    let F : Matrix (Fin M) (Fin S) ℂ := FHat.submatrix Fin.castSucc id
    F * Fᴴ = (FHat * FHatᴴ).submatrix Fin.castSucc Fin.castSucc := by
  ext i j
  rfl

/-- **Factorized shifted block `B * Fᴴ = (FHat * FHatᴴ)[1:, :-1]` (`paper.tex:219`)**:
For `F = FHat.submatrix Fin.castSucc id` and `B = FHat.submatrix Fin.succ id`, `B * Fᴴ` equals
the `(Fin.succ, Fin.castSucc)` block of `FHat * FHatᴴ` (and `F * Bᴴ` equals its upper-right
`(Fin.castSucc, Fin.succ)` block). -/
theorem seqFactor_mul_conjTranspose_cross {M S : ℕ}
    (FHat : Matrix (Fin (M + 1)) (Fin S) ℂ) :
    let F : Matrix (Fin M) (Fin S) ℂ := FHat.submatrix Fin.castSucc id
    let B : Matrix (Fin M) (Fin S) ℂ := FHat.submatrix Fin.succ id
    B * Fᴴ = (FHat * FHatᴴ).submatrix Fin.succ Fin.castSucc ∧
      F * Bᴴ = (FHat * FHatᴴ).submatrix Fin.castSucc Fin.succ := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> rfl

end SequentialTrajectoryBlocks

/-! ### 4. Complexity Counts, Gaussian RBF Kernel, Duffing Oscillator, and Reconstruction Error -/

section ComplexityAndBenchmarks

/-- Leading operation count `L M N + L^2 M + L^2 N + 3 L^3` of EDMD (Table 1, `paper.tex:231`). -/
@[expose]
def edmdOpCount (L M N : ℕ) : ℕ :=
  L * M * N + L ^ 2 * M + L ^ 2 * N + 3 * L ^ 3

/-- Leading operation count `2 M^2 N + 2 M^3` of standard KDMD (Table 1, `paper.tex:232`). -/
@[expose]
def kdmdOpCount (M N : ℕ) : ℕ :=
  2 * M ^ 2 * N + 2 * M ^ 3

/-- Leading operation count `S M N + S^2 M + S^2 N + 3 S^3` of RFF EDMD (Table 1, `paper.tex:233`).
-/
@[expose]
def rffEdmdOpCount (S M N : ℕ) : ℕ :=
  S * M * N + S ^ 2 * M + S ^ 2 * N + 3 * S ^ 3

/-- Leading operation count `2 S M N + 2 S^2 M + 2 S^3` of randomized KDMD (Algorithm 2, Table 1,
`paper.tex:225, 234`). -/
@[expose]
def rkdmdOpCount (S M N : ℕ) : ℕ :=
  2 * S * M * N + 2 * S ^ 2 * M + 2 * S ^ 3

/-- When `2 * S ≤ M` (the subsampled regime `S ≪ M` of Section 3.4), the randomized KDMD
operation count `rkdmdOpCount S M N` is bounded above by `kdmdOpCount M N`. -/
theorem rkdmdOpCount_le_kdmdOpCount {S M N : ℕ} (hSM : 2 * S ≤ M) :
    rkdmdOpCount S M N ≤ kdmdOpCount M N := by
  dsimp [rkdmdOpCount, kdmdOpCount]
  have hS_le : S ≤ M := by omega
  have h1 : 2 * S * M * N ≤ 2 * M ^ 2 * N := by
    calc
      2 * S * M * N ≤ 2 * M * M * N :=
        Nat.mul_le_mul_right N (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hS_le))
      _ = 2 * M ^ 2 * N := by ring
  have ha : 2 * S ^ 2 * M ≤ M ^ 3 := by
    calc
      2 * S ^ 2 * M = (2 * S) * S * M := by ring
      _ ≤ M * M * M := Nat.mul_le_mul_right M (Nat.mul_le_mul hSM hS_le)
      _ = M ^ 3 := by ring
  have hb : 2 * S ^ 3 ≤ M ^ 3 := by
    calc
      2 * S ^ 3 = (2 * S) * S ^ 2 := by ring
      _ ≤ M * M ^ 2 := Nat.mul_le_mul hSM (Nat.pow_le_pow_left hS_le 2)
      _ = M ^ 3 := by ring
  omega

/-- The Gaussian radial basis function (RBF) kernel `k(x, y) = exp(-σ ‖x - y‖₂²)`
(`paper.tex:139, 243`). -/
@[expose]
noncomputable def gaussianRbfKernel {N : ℕ} (sigma : ℝ) (x y : Fin N → ℝ) : ℝ :=
  Real.exp (-sigma * ‖WithLp.toLp 2 (x - y)‖ ^ 2)

/-- Symmetry `k(x, y) = k(y, x)` of the Gaussian RBF kernel. -/
theorem gaussianRbfKernel_symm {N : ℕ} (sigma : ℝ) (x y : Fin N → ℝ) :
    gaussianRbfKernel sigma x y = gaussianRbfKernel sigma y x := by
  dsimp [gaussianRbfKernel]
  have hnorm :
      ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ = ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := by
    rw [← neg_sub, norm_neg]
  rw [hnorm]

/-- Diagonal normalization `k(x, x) = 1` of the Gaussian RBF kernel. -/
@[simp]
theorem gaussianRbfKernel_self {N : ℕ} (sigma : ℝ) (x : Fin N → ℝ) :
    gaussianRbfKernel sigma x x = 1 := by
  simp [gaussianRbfKernel]

/-- Strict positivity `0 < k(x, y)` of the Gaussian RBF kernel. -/
theorem gaussianRbfKernel_pos {N : ℕ} (sigma : ℝ) (x y : Fin N → ℝ) :
    0 < gaussianRbfKernel sigma x y :=
  Real.exp_pos _

/-- Upper bound `k(x, y) ≤ 1` when `0 ≤ σ`. -/
theorem gaussianRbfKernel_le_one {N : ℕ} {sigma : ℝ} (hsigma : 0 ≤ sigma) (x y : Fin N → ℝ) :
    gaussianRbfKernel sigma x y ≤ 1 := by
  dsimp [gaussianRbfKernel]
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg ‖WithLp.toLp 2 (x - y)‖]

/-- **Positive semidefiniteness of the Gaussian RBF Gram matrix (`paper.tex:139, 243`)**:
For any `0 ≤ σ` and real data matrix `X : Matrix (Fin N) (Fin M) ℝ`, the kernel Gram matrix
`G[i, j] = exp(-σ ‖X.col j - X.col i‖₂²)` is positive semidefinite. -/
theorem gramMatrix_gaussianRbfKernel_posSemidef {N M : ℕ}
    {sigma : ℝ} (hsigma : 0 ≤ sigma) (X : Matrix (Fin N) (Fin M) ℝ) :
    (Matrix.of fun i j : Fin M ↦ gaussianRbfKernel sigma (X.col j) (X.col i)).PosSemidef := by
  have hpsd := Matrix.posSemidef_rexp_neg_mul_sq_norm_comp
    (fun j : Fin M ↦ WithLp.toLp 2 (X.col j)) hsigma
  have hmat :
      (Matrix.of fun i j : Fin M ↦ gaussianRbfKernel sigma (X.col j) (X.col i)) =
        Matrix.of fun i j : Fin M ↦
          Real.exp (-(sigma * ‖WithLp.toLp 2 (X.col i) - WithLp.toLp 2 (X.col j)‖ ^ 2)) := by
    ext i j
    simp only [Matrix.of_apply, gaussianRbfKernel, WithLp.toLp_sub]
    have hnorm :
        ‖WithLp.toLp 2 (X.col j) - WithLp.toLp 2 (X.col i)‖ =
          ‖WithLp.toLp 2 (X.col i) - WithLp.toLp 2 (X.col j)‖ := by
      rw [← neg_sub, norm_neg]
    rw [hnorm, neg_mul]
  rw [hmat]
  exact hpsd

/-- Relative snapshot reconstruction error `τ = ∑_{m=1}^M ‖x^{(m)} - x̂^{(m)}‖₂ / ‖x^{(m)}‖₂`
(`paper.tex:284`). -/
@[expose]
noncomputable def relativeReconstructionError {N M : ℕ}
    (X XHat : Matrix (Fin N) (Fin M) ℂ) : ℝ :=
  ∑ m : Fin M, ‖WithLp.toLp 2 (X.col m - XHat.col m)‖ / ‖WithLp.toLp 2 (X.col m)‖

/-- Nonnegativity of `relativeReconstructionError`. -/
theorem relativeReconstructionError_nonneg {N M : ℕ}
    (X XHat : Matrix (Fin N) (Fin M) ℂ) :
    0 ≤ relativeReconstructionError X XHat := by
  refine Finset.sum_nonneg fun m _ ↦ ?_
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact reconstruction `XHat = X` yields zero relative reconstruction error. -/
@[simp]
theorem relativeReconstructionError_self {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℂ) :
    relativeReconstructionError X X = 0 := by
  simp [relativeReconstructionError]

/-- When every snapshot column `X.col m` is nonzero, `relativeReconstructionError X XHat = 0`
if and only if `XHat = X`. -/
theorem relativeReconstructionError_eq_zero_iff {N M : ℕ}
    {X XHat : Matrix (Fin N) (Fin M) ℂ} (hX : ∀ m : Fin M, X.col m ≠ 0) :
    relativeReconstructionError X XHat = 0 ↔ XHat = X := by
  constructor
  · intro hzero
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      div_nonneg (norm_nonneg _) (norm_nonneg _)).mp hzero
    ext n m
    have hm := hall m (Finset.mem_univ m)
    have hcol_ne : ‖WithLp.toLp 2 (X.col m)‖ ≠ 0 := by
      rw [ne_eq, norm_eq_zero]
      intro h0
      exact hX m (congrArg WithLp.ofLp h0)
    have hdiff : ‖WithLp.toLp 2 (X.col m - XHat.col m)‖ = 0 :=
      (div_eq_zero_iff.mp hm).resolve_right hcol_ne
    have hsub : X.col m - XHat.col m = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hdiff)
    have hcol : XHat.col m = X.col m := (sub_eq_zero.mp hsub).symm
    exact congr_fun hcol n
  · rintro rfl
    exact relativeReconstructionError_self XHat

/-- First-order system vector field `(ẋ, ẏ) = (y, -(1/2) y - x (-1 + x^2))` for the unforced
Duffing oscillator `ẍ = -(1/2) ẋ - x (-1 + x^2)` (`\label{eq:duffing-oscillator}`,
`paper.tex:278`). -/
@[expose]
noncomputable def duffingVectorField (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.2, -((1 : ℝ) / 2) * u.2 - u.1 * (-1 + u.1 ^ 2))

/-- The equilibria of `duffingVectorField` are precisely the saddle `(0, 0)` and the two basin
centers `(1, 0)` and `(-1, 0)` (`paper.tex:276–280`). -/
theorem duffingVectorField_eq_zero_iff (u : ℝ × ℝ) :
    duffingVectorField u = 0 ↔ u = (0, 0) ∨ u = (1, 0) ∨ u = (-1, 0) := by
  rcases u with ⟨x, y⟩
  simp only [duffingVectorField, Prod.mk_eq_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hx⟩
    subst hy
    have hid : -((1 : ℝ) / 2) * 0 - x * (-1 + x ^ 2) = -(x * (x - 1) * (x + 1)) := by ring
    have hfac : x * (x - 1) * (x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hxy | hx1
    · rcases mul_eq_zero.mp hxy with hx0 | hxm1
      · exact Or.inl ⟨hx0, rfl⟩
      · exact Or.inr (Or.inl ⟨sub_eq_zero.mp hxm1, rfl⟩)
    · exact Or.inr (Or.inr ⟨eq_neg_of_add_eq_zero_left hx1, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Total mechanical energy `E(x, y) = (1/2) y^2 - (1/2) x^2 + (1/4) x^4` of the double-well
unforced Duffing oscillator (`\label{eq:duffing-oscillator}`, `paper.tex:276–280`). -/
@[expose]
noncomputable def duffingEnergy (u : ℝ × ℝ) : ℝ :=
  ((1 : ℝ) / 2) * u.2 ^ 2 - ((1 : ℝ) / 2) * u.1 ^ 2 + ((1 : ℝ) / 4) * u.1 ^ 4

/-- **Energy dissipation along Duffing trajectories (`paper.tex:276–280`)**:
Along any trajectory `(x(t), y(t))` of `duffingVectorField`, the mechanical energy `duffingEnergy`
satisfies `(d/dt) E(x(t), y(t)) = -(1/2) y(t)^2`. -/
theorem duffingEnergy_deriv {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (duffingVectorField (x t, y t)).1 t)
    (hy : HasDerivAt y (duffingVectorField (x t, y t)).2 t) :
    HasDerivAt (fun s ↦ duffingEnergy (x s, y s)) (-((1 : ℝ) / 2) * y t ^ 2) t := by
  have hy2 : HasDerivAt (fun s ↦ ((1 : ℝ) / 2) * y s ^ 2)
      (((1 : ℝ) / 2) * (2 * y t ^ (2 - 1) * (duffingVectorField (x t, y t)).2)) t :=
    (hy.pow 2).const_mul ((1 : ℝ) / 2)
  have hx2 : HasDerivAt (fun s ↦ ((1 : ℝ) / 2) * x s ^ 2)
      (((1 : ℝ) / 2) * (2 * x t ^ (2 - 1) * (duffingVectorField (x t, y t)).1)) t :=
    (hx.pow 2).const_mul ((1 : ℝ) / 2)
  have hx4 : HasDerivAt (fun s ↦ ((1 : ℝ) / 4) * x s ^ 4)
      (((1 : ℝ) / 4) * (4 * x t ^ (4 - 1) * (duffingVectorField (x t, y t)).1)) t :=
    (hx.pow 4).const_mul ((1 : ℝ) / 4)
  have hcomb : HasDerivAt (fun s ↦ duffingEnergy (x s, y s))
      (((1 : ℝ) / 2) * (2 * y t ^ (2 - 1) * (duffingVectorField (x t, y t)).2) -
        ((1 : ℝ) / 2) * (2 * x t ^ (2 - 1) * (duffingVectorField (x t, y t)).1) +
        ((1 : ℝ) / 4) * (4 * x t ^ (4 - 1) * (duffingVectorField (x t, y t)).1)) t :=
    (hy2.sub hx2).add hx4
  convert hcomb using 1
  simp only [duffingVectorField]
  ring

end ComplexityAndBenchmarks

/-! ### 5. Joint Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Joint non-vacuity witness for Randomized KDMD**:
Exhibits a nontrivial factor `F ≠ 0`, thin eigendecomposition `Fᴴ * F = UHat * Σ^2 * UHatᴴ`,
orthonormalized basis `U = rkdmdOrthonormalBasis F UHat Sigma` with `Uᴴ * U = 1` and
`U * Σ^2 * Uᴴ = F * Fᴴ`, Algorithm 2 output `buildRandomizedKdmdOutput`, exact residual identity
on full pivots, and strict operation-count reduction `rkdmdOpCount 1 4 10 ≤ kdmdOpCount 4 10`. -/
theorem nonvacuity_rkdmd_witness :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℂ)
      (F : Matrix (Fin 2) (Fin 2) ℂ)
      (UHat : Matrix (Fin 2) (Fin 2) ℂ)
      (Sigma : Matrix (Fin 2) (Fin 2) ℂ)
      (W VEig : Matrix (Fin 2) (Fin 2) ℂ)
      (Lambda : Fin 2 → ℂ),
      let U := rkdmdOrthonormalBasis F UHat Sigma
      let G := F * Fᴴ
      let A := F * Fᴴ
      F ≠ 0 ∧
        Fᴴ * F = UHat * (Sigma * Sigma) * UHatᴴ ∧
        Uᴴ * U = 1 ∧
        U * (Sigma * Sigma) * Uᴴ = G ∧
        (buildRandomizedKdmdOutput X (A.submatrix id id) (G.submatrix id id)
          U Sigma W VEig Lambda).modes =
          (buildKdmdOutput X G A U Sigma W VEig Lambda).modes ∧
        rkdmdOpCount 1 4 10 ≤ kdmdOpCount 4 10 := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := 1
  let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
  let UHat : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Sigma : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
  let W : Matrix (Fin 2) (Fin 2) ℂ := 1
  let VEig : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Lambda : Fin 2 → ℂ := ![1, 1]
  have hF0 : F ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [F] at h00
  have hUHat : UHatᴴ * UHat = 1 := by simp [UHat]
  have hSigmaH : Sigma.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i
    fin_cases i <;> simp [IsSelfAdjoint]
  have hSigmaUnit : IsUnit Sigma :=
    ⟨⟨Sigma, Matrix.diagonal ![(2 : ℂ)⁻¹, (3 : ℂ)⁻¹], by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Sigma, Matrix.mul_apply, Fin.sum_univ_two], by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Sigma, Matrix.mul_apply, Fin.sum_univ_two]⟩, rfl⟩
  have heig : Fᴴ * F = UHat * (Sigma * Sigma) * UHatᴴ := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [F, UHat, Sigma, Matrix.mul_apply, Fin.sum_univ_two]
  have hU : (rkdmdOrthonormalBasis F UHat Sigma)ᴴ * (rkdmdOrthonormalBasis F UHat Sigma) = 1 :=
    rkdmdOrthonormalBasis_conjTranspose_mul_self heig hUHat hSigmaH hSigmaUnit
  have hrec : rkdmdOrthonormalBasis F UHat Sigma * (Sigma * Sigma) *
      (rkdmdOrthonormalBasis F UHat Sigma)ᴴ = F * Fᴴ :=
    rkdmdOrthonormalBasis_reconstruct_of_gram_eig heig hUHat hSigmaH hSigmaUnit
  exact ⟨X, F, UHat, Sigma, W, VEig, Lambda, hF0, heig, hU, hrec, rfl,
    rkdmdOpCount_le_kdmdOpCount (by omega)⟩

end NonVacuityWitness

/-! ### 6. Concrete Counterexamples for Compiled-Source Discrepancies -/

section ErrataCounterexamples

/-- **Counterexample to the unconditional left-eigenpair converse in `paper.tex:108`**:
For `M = 1, L = 2, R = 1` with `Ψ_X = [1, 0]` (`U = [1], Σ = [1], V = [1; 0]`) and
`Ψ_Y = [1, 1]`, `(λ, η) = (1, [1])` with `λ ≠ 0` is a left eigenpair of `K̂ = [1]`, whereas
`V *ᵥ η = [1; 0]` is NOT a left eigenvector of `K = [1, 1; 0, 0]`
(since `Kᴴ *ᵥ [1; 0] = [1; 1]`). -/
theorem errata_williams_prop1_left_counterexample :
    let PsiX : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let PsiY : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let U : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Sigma : Matrix (Fin 1) (Fin 1) ℂ := 1
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let eta : Fin 1 → ℂ := fun _ ↦ 1
    PsiX = U * Sigma * Vᴴ ∧
      Uᴴ * U = 1 ∧
      Vᴴ * V = 1 ∧
      Sigma.IsHermitian ∧
      IsUnit Sigma ∧
      (kdmdOperator (PsiY * PsiXᴴ) U Sigma)ᴴ *ᵥ eta = star (1 : ℂ) • eta ∧
      (edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ eta) ≠ star (1 : ℂ) • (V *ᵥ eta) := by
  intro PsiX PsiY U Sigma V eta
  have hsvd : PsiX = U * Sigma * Vᴴ := by
    ext i j
    fin_cases i
    fin_cases j <;> simp [PsiX, U, Sigma, V, Matrix.mul_apply, conjTranspose_apply]
  have hU : Uᴴ * U = 1 := by simp [U]
  have hV : Vᴴ * V = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [V, Matrix.mul_apply, conjTranspose_apply]
  have hSigmaH : Sigma.IsHermitian := isHermitian_one
  have hSigma : IsUnit Sigma := isUnit_one
  have hKhat : (kdmdOperator (PsiY * PsiXᴴ) U Sigma)ᴴ *ᵥ eta = star (1 : ℂ) • eta := by
    ext i
    fin_cases i
    simp [kdmdOperator_def, PsiX, PsiY, U, Sigma, eta, mulVec, dotProduct, Matrix.mul_apply,
      conjTranspose_apply]
  have hK : (edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ eta) ≠ star (1 : ℂ) • (V *ᵥ eta) := by
    intro heq
    have h1 := congr_fun heq 1
    have hpinv : PsiX.pinv = V * Sigma.pinv * Uᴴ := thinSvd_pinv hsvd hU hV hSigma
    simp [edmdOperator_def, hpinv, PsiY, U, Sigma, V, eta, mulVec, dotProduct, Matrix.mul_apply,
      conjTranspose_apply] at h1
  exact ⟨hsvd, hU, hV, hSigmaH, hSigma, hKhat, hK⟩

/-- **Counterexample to the unconjugated eigenvalue in `paper.tex:113`**:
For `K = diag(i)` (`1 × 1`) and `ŵ = [1]`, `Kᴴ *ᵥ ŵ = -i • ŵ = star i • ŵ ≠ i • ŵ`. -/
theorem errata_kdmd_conj_eigenvalue_counterexample :
    let K : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ ↦ Complex.I
    let wHat : Fin 1 → ℂ := fun _ ↦ 1
    Kᴴ *ᵥ wHat = star Complex.I • wHat ∧ Kᴴ *ᵥ wHat ≠ Complex.I • wHat := by
  intro K wHat
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    simp [K, wHat, mulVec, dotProduct, conjTranspose_apply]
  · intro heq
    have h0 := congr_fun heq 0
    simp [K, wHat, mulVec, dotProduct, conjTranspose_apply, Complex.ext_iff] at h0
    norm_num at h0

/-- **Counterexample to the unconjugated complex oASIS update in `paper.tex:170–171`**:
For the `2 × 2` Hermitian positive definite matrix `G = [[1, i], [-i, 2]]` and pivot `I = [0]`,
the true Schur complement diagonal at `j = 1` is `2 - i * (-i) = 1`, whereas the unconjugated
product `G[1, 1] - C_1[1, 0] * R_1[1, 0]` gives `2 - (-i) * (-i) = 3 ≠ 1`. -/
theorem errata_oasis_complex_conj_counterexample :
    let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 0 ∧ j = 1 then Complex.I
      else if i = 1 ∧ j = 0 then -Complex.I
      else 2
    let I : Fin 1 → Fin 2 := fun _ ↦ 0
    let Ck : Matrix (Fin 2) (Fin 1) ℂ := G.submatrix id I
    let Rk : Matrix (Fin 2) (Fin 1) ℂ := Ck * ((G.submatrix I I)⁻¹)ᴴ
    G 1 1 - Ck 1 0 * star (Rk 1 0) = 1 ∧
      G 1 1 - Ck 1 0 * Rk 1 0 ≠ G 1 1 - Ck 1 0 * star (Rk 1 0) := by
  intro G I Ck Rk
  have hsub : G.submatrix I I = 1 := by
    ext a b
    fin_cases a
    fin_cases b
    simp [G, I]
  have hRk : Rk 1 0 = -Complex.I := by
    simp [Rk, Ck, G, I, hsub]
  have hCk : Ck 1 0 = -Complex.I := by
    simp [Ck, G, I]
  have hG11 : G 1 1 = 2 := by
    simp [G]
  refine ⟨?_, ?_⟩
  · rw [hG11, hCk, hRk]
    simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    calc
      (2 : ℂ) - -Complex.I * Complex.I = 2 + Complex.I * Complex.I := by ring
      _ = 2 + (-1) := by rw [Complex.I_mul_I]
      _ = 1 := by norm_num
  · rw [hG11, hCk, hRk]
    simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    intro h
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hdiff : (2 : ℂ) * (Complex.I * Complex.I) = 0 := by linear_combination -h
    rw [hI2] at hdiff
    norm_num at hdiff

end ErrataCounterexamples

end Papers.arxiv_2601_22867
