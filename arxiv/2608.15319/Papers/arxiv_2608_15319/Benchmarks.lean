module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "CORAL: Constrained Oblique Rotation with Anchored Loadings for
   Fidelity-Constrained Decorrelation", arXiv:2608.15319, https://arxiv.org/abs/2608.15319.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lawrence V. Fulton, Christopher P. Fulton,
Arvind Sharma, and Aleksandar Tomić, "CORAL: Constrained Oblique Rotation with Anchored Loadings
for Fidelity-Constrained Decorrelation", arXiv:2608.15319 (v1), https://arxiv.org/abs/2608.15319.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2608.15319/README.md.
-/

public import Papers.arxiv_2608_15319.ExactTheory

/-!
# Sign-Invariant PCA Benchmarks (`arXiv:2608.15319v1`)

Lean 4 formalization of the sign-invariant PCA benchmark (Section 3.4) from Lawrence V. Fulton,
Christopher P. Fulton, Arvind Sharma, and Aleksandar Tomić, *CORAL: Constrained Oblique Rotation
with Anchored Loadings for Fidelity-Constrained Decorrelation* (`arXiv:2608.15319v1`,
`sn-article.tex`).

## Main declarations

- **PCA decorrelation transform, cross-correlation matrix, and empirical data bridge**:
  `Papers.«arxiv-2608.15319».pcaTransform` ($T_{\mathrm{PCA}} = V \Lambda^{-1/2}$),
  `Papers.«arxiv-2608.15319».pcaCorrMatrix` ($C_{\mathrm{PCA}} = V \Lambda^{1/2}$),
  `Papers.«arxiv-2608.15319».pcaTransform_transpose_mul_mul_self`,
  `Papers.«arxiv-2608.15319».pcaTransform_mem_exactDecorrelatorSet`,
  `Papers.«arxiv-2608.15319».covSqrt_of_eigenDecomp`,
  `Papers.«arxiv-2608.15319».posDefInvSqrt_of_eigenDecomp`,
  `Papers.«arxiv-2608.15319».pcaTransform_eq_posDefInvSqrt_mul`,
  `Papers.«arxiv-2608.15319».mul_pcaTransform_eq_pcaCorrMatrix`,
  `Papers.«arxiv-2608.15319».covSqrt_mul_eq_pcaCorrMatrix`, and
  `Papers.«arxiv-2608.15319».empiricalCorrelation_col_pcaTransform_eq_pcaCorrMatrix`.
- **Bottleneck and sum-optimal sign-invariant assignments and threshold comparison**:
  `Papers.«arxiv-2608.15319».pcaMatchedMin`, `Papers.«arxiv-2608.15319».pcaBottleneckFidelity`
  ($\rho_{\mathrm{PCA,min}}$), `Papers.«arxiv-2608.15319».pcaMatchedMean`,
  `Papers.«arxiv-2608.15319».pcaSumOptimalFidelity` ($\bar{\rho}_{\mathrm{PCA}}$), attainment
  (`Papers.«arxiv-2608.15319».exists_perm_pcaMatchedMin_eq_pcaBottleneckFidelity`,
  `Papers.«arxiv-2608.15319».exists_perm_pcaMatchedMean_eq_pcaSumOptimalFidelity`), ordering
  (`Papers.«arxiv-2608.15319».pcaBottleneckFidelity_le_pcaSumOptimalFidelity`), sign invariance
  (`Papers.«arxiv-2608.15319».pcaBottleneckFidelity_mul_diagonal_sign`,
  `Papers.«arxiv-2608.15319».pcaSumOptimalFidelity_mul_diagonal_sign`), permutation invariance
  (`Papers.«arxiv-2608.15319».pcaBottleneckFidelity_submatrix_perm_right`,
  `Papers.«arxiv-2608.15319».pcaSumOptimalFidelity_submatrix_perm_right`), and the unconditional
  bound `Papers.«arxiv-2608.15319».pcaBottleneckFidelity_le_rhoStar`.
- **Canonical Mathlib spectral PCA instantiation**:
  `Papers.«arxiv-2608.15319».eigenvectorUnitary_mem_orthogonalGroup`,
  `Papers.«arxiv-2608.15319».spectral_theorem_real`,
  `Papers.«arxiv-2608.15319».spectralPcaTransform`,
  `Papers.«arxiv-2608.15319».spectralPcaCorrMatrix`,
  `Papers.«arxiv-2608.15319».spectralPcaTransform_mem_exactDecorrelatorSet`,
  `Papers.«arxiv-2608.15319».spectralPcaTransform_eq_posDefInvSqrt_mul`,
  `Papers.«arxiv-2608.15319».mul_spectralPcaTransform_eq_spectralPcaCorrMatrix`,
  `Papers.«arxiv-2608.15319».covSqrt_mul_eigenvectorUnitary_eq_spectralPcaCorrMatrix`,
  `empiricalCorrelation_col_spectralPcaTransform_eq_spectralPcaCorrMatrix`,
  `Papers.«arxiv-2608.15319».pcaSumOptimalFidelity_spectralPcaCorrMatrix_le_one`,
  `Papers.«arxiv-2608.15319».pcaBottleneckFidelity_spectralPcaCorrMatrix_le_one`, and
  `Papers.«arxiv-2608.15319».pcaBottleneckFidelity_spectralPcaCorrMatrix_le_rhoStar`.

## Source correspondence

- `arXiv:2608.15319v1` (`sn-article.tex`):
  - Section 3.1 (line 620): `Papers.«arxiv-2608.15319».pcaTransform_eq_posDefInvSqrt_mul`,
    `Papers.«arxiv-2608.15319».spectralPcaTransform_eq_posDefInvSqrt_mul`.
  - Section 3.4 (`\label{sec:pca-benchmark}`): `\eqref{eq:pca-correlation}`,
    `\eqref{eq:pca-bottleneck}`, `\eqref{eq:pca-sum}`, sign/permutation invariance, and
    Mathlib spectral instantiation (`Papers.«arxiv-2608.15319».spectralPcaTransform`,
    `Papers.«arxiv-2608.15319».spectralPcaCorrMatrix`).
  - Sections 5 & 6 (`sn-article.tex:935, 1105`): `pcaBottleneckFidelity_le_rhoStar`,
    `pcaBottleneckFidelity_spectralPcaCorrMatrix_le_rhoStar`.

## Formalization notes

- `sn-article.tex:935, 1105` (prose precision note): the paper states broadly that "PCA is not
  a lower bound on $\rho_\star(R)$" and "no analogous ordering follows a priori". For the
  bottleneck PCA fidelity $\rho_{\mathrm{PCA,min}}$, the bound
  $\rho_{\mathrm{PCA,min}}(C_{\mathrm{PCA}}) \le \rho_\star(R)$ in fact holds unconditionally for
  every positive-definite $R$ (`pcaBottleneckFidelity_spectralPcaCorrMatrix_le_rhoStar`). See
  `Papers.«arxiv-2608.15319».Simulations` (`pcaSumVsRhoStarWitness`) for the sum-optimal contrast.
-/

public section

namespace Papers.arxiv_2608_15319

open Matrix
open scoped Matrix

/-! ### Section 3.4: PCA transform and correlation matrix -/

section PCACorrelation

/-- The $R$-normalized PCA decorrelating transform $T_{\mathrm{PCA}} = V \Lambda^{-1/2}$
constructed from an orthogonal eigenvector matrix `V` and eigenvalue vector `lam`. -/
noncomputable def pcaTransform {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  V * Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)

/-- Definitional equation for `Papers.«arxiv-2608.15319».pcaTransform`. -/
theorem pcaTransform_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ) :
    pcaTransform V lam = V * Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) := by
  rw [pcaTransform]

@[simp, grind =]
theorem pcaTransform_apply {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ)
    (i j : Fin p) :
    pcaTransform V lam i j = V i j * (Real.sqrt (lam j))⁻¹ := by
  rw [pcaTransform_def, Matrix.mul_diagonal]

/-- The matrix $C_{\mathrm{PCA}} = V \Lambda^{1/2}$ of correlations between standardized source
variables and unit-variance PCA coordinates. -/
noncomputable def pcaCorrMatrix {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  V * Matrix.diagonal (fun j ↦ Real.sqrt (lam j))

/-- Definitional equation for `Papers.«arxiv-2608.15319».pcaCorrMatrix`. -/
theorem pcaCorrMatrix_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ) :
    pcaCorrMatrix V lam = V * Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) := by
  rw [pcaCorrMatrix]

@[simp, grind =]
theorem pcaCorrMatrix_apply {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ)
    (i j : Fin p) :
    pcaCorrMatrix V lam i j = V i j * Real.sqrt (lam j) := by
  rw [pcaCorrMatrix_def, Matrix.mul_diagonal]

/-- The normalized PCA transform $T_{\mathrm{PCA}} = V \Lambda^{-1/2}$ is an exact decorrelator
of $R = V \Lambda V^\top$, satisfying $T_{\mathrm{PCA}}^\top R T_{\mathrm{PCA}} = I$. -/
theorem pcaTransform_transpose_mul_mul_self {p : ℕ} {R V : Matrix (Fin p) (Fin p) ℝ}
    {lam : Fin p → ℝ} (hV : V ∈ orthogonalGroup (Fin p) ℝ) (hlam : ∀ j, 0 < lam j)
    (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) :
    (pcaTransform V lam)ᵀ * R * pcaTransform V lam = 1 := by
  have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
  have hdiag : Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Matrix.diagonal lam *
      Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < lam i := hlam i
      have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq]
      calc (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹
        _ = (Real.sqrt (lam i))⁻¹ *
              (Real.sqrt (lam i) * Real.sqrt (lam i)) * (Real.sqrt (lam i))⁻¹ := by
          rw [Real.mul_self_sqrt hpos.le]
        _ = 1 := by field_simp [hne]
    · simp [hij]
  calc (pcaTransform V lam)ᵀ * R * pcaTransform V lam
    _ = Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * (Vᵀ * V) * Matrix.diagonal lam *
          (Vᵀ * V) * Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) := by
      rw [pcaTransform_def, hdecomp]
      simp [transpose_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [hVtV, mul_one, mul_one]
      simpa [Matrix.mul_assoc] using hdiag

/-- For any orthogonal eigendecomposition $R = V \Lambda V^\top$ with strictly positive
eigenvalues `lam`, `pcaTransform V lam` belongs to `exactDecorrelatorSet R`. -/
theorem pcaTransform_mem_exactDecorrelatorSet {p : ℕ} {R V : Matrix (Fin p) (Fin p) ℝ}
    {lam : Fin p → ℝ} (hV : V ∈ orthogonalGroup (Fin p) ℝ) (hlam : ∀ j, 0 < lam j)
    (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) :
    pcaTransform V lam ∈ exactDecorrelatorSet R :=
  mem_exactDecorrelatorSet_iff.mpr (pcaTransform_transpose_mul_mul_self hV hlam hdecomp)

/-- Spectral formula $R^{1/2} = V \Lambda^{1/2} V^\top$ for any orthogonal eigendecomposition
$R = V \Lambda V^\top$ with strictly positive eigenvalues `lam`. -/
theorem covSqrt_of_eigenDecomp {p : ℕ} {R V : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hV : V ∈ orthogonalGroup (Fin p) ℝ) (hlam : ∀ j, 0 < lam j)
    (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) :
    covSqrt R = V * Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) * Vᵀ := by
  have hRpsd : R.PosSemidef := by
    have hd : (Matrix.diagonal lam).PosSemidef := PosSemidef.diagonal fun j ↦ (hlam j).le
    simpa [hdecomp, conjTranspose_eq_transpose_of_trivial] using hd.mul_mul_conjTranspose_same V
  let B : Matrix (Fin p) (Fin p) ℝ := V * Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) * Vᵀ
  have hBpsd : B.PosSemidef := by
    have hd : (Matrix.diagonal fun j ↦ Real.sqrt (lam j)).PosSemidef :=
      PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _
    simpa [B, conjTranspose_eq_transpose_of_trivial] using hd.mul_mul_conjTranspose_same V
  have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
  have hBsq : B * B = R := by
    have hd2 : Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) *
        Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) = Matrix.diagonal lam := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt (hlam i).le]
      · simp [hij]
    calc B * B
      _ = V * (Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) * (Vᵀ * V) *
            Matrix.diagonal (fun j ↦ Real.sqrt (lam j))) * Vᵀ := by
        simp [B, Matrix.mul_assoc]
      _ = R := by rw [hVtV, mul_one, hd2, ← hdecomp]
  exact ((hRpsd.eq_covSqrt_iff hBpsd).mpr hBsq).symm

/-- Spectral formula $R^{-1/2} = V \Lambda^{-1/2} V^\top$ for any orthogonal eigendecomposition
$R = V \Lambda V^\top$ with strictly positive eigenvalues `lam`. -/
theorem posDefInvSqrt_of_eigenDecomp {p : ℕ} {R V : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hV : V ∈ orthogonalGroup (Fin p) ℝ) (hlam : ∀ j, 0 < lam j)
    (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) :
    posDefInvSqrt R = V * Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Vᵀ := by
  have hsqrt := covSqrt_of_eigenDecomp hV hlam hdecomp
  have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
  have hVVt : V * Vᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hV
  have hdd : Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) *
      Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(Real.sqrt_pos.mpr (hlam i)).ne']
    · simp [hij]
  have hmul : covSqrt R * (V * Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Vᵀ) = 1 := by
    rw [hsqrt]
    calc (V * Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) * Vᵀ) *
          (V * Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Vᵀ)
      _ = V * (Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) * (Vᵀ * V) *
            Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)) * Vᵀ := by
        simp [Matrix.mul_assoc]
      _ = 1 := by rw [hVtV, mul_one, hdd, mul_one, hVVt]
  rw [posDefInvSqrt_def]
  exact inv_eq_right_inv hmul

/-- The normalized PCA transform $T_{\mathrm{PCA}} = V \Lambda^{-1/2}$ belongs to the
exact-decorrelator family $R^{-1/2} O(p)$ and corresponds to the orthogonal choice $Q = V$. -/
theorem pcaTransform_eq_posDefInvSqrt_mul {p : ℕ} {R V : Matrix (Fin p) (Fin p) ℝ}
    {lam : Fin p → ℝ} (hV : V ∈ orthogonalGroup (Fin p) ℝ) (hlam : ∀ j, 0 < lam j)
    (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) :
    pcaTransform V lam = posDefInvSqrt R * V := by
  have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
  rw [posDefInvSqrt_of_eigenDecomp hV hlam hdecomp, pcaTransform_def]
  calc V * Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)
    _ = V * Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * (Vᵀ * V) := by
      rw [hVtV, mul_one]
    _ = V * Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) * Vᵀ * V := by
      simp [Matrix.mul_assoc]

/-- Source-to-component correlation matrix identity $R T_{\mathrm{PCA}} = C_{\mathrm{PCA}} =
V \Lambda^{1/2}$ for $R = V \Lambda V^\top$. -/
theorem mul_pcaTransform_eq_pcaCorrMatrix {p : ℕ} {R V : Matrix (Fin p) (Fin p) ℝ}
    {lam : Fin p → ℝ} (hV : V ∈ orthogonalGroup (Fin p) ℝ) (hlam : ∀ j, 0 < lam j)
    (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) :
    R * pcaTransform V lam = pcaCorrMatrix V lam := by
  have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
  have hdd : Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹) =
      Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < lam i := hlam i
      have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [diagonal_mul_diagonal, diagonal_apply_eq]
      calc lam i * (Real.sqrt (lam i))⁻¹
        _ = (Real.sqrt (lam i) * Real.sqrt (lam i)) * (Real.sqrt (lam i))⁻¹ := by
          rw [Real.mul_self_sqrt hpos.le]
        _ = Real.sqrt (lam i) := by field_simp [hne]
    · simp [hij]
  calc R * pcaTransform V lam
    _ = V * (Matrix.diagonal lam * (Vᵀ * V) *
          Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)) := by
      rw [hdecomp, pcaTransform_def]
      simp [Matrix.mul_assoc]
    _ = pcaCorrMatrix V lam := by rw [hVtV, mul_one, hdd, pcaCorrMatrix_def]

/-- Under an orthogonal eigendecomposition $R = V \Lambda V^\top$ with positive eigenvalues `lam`,
`covSqrt R * V` equals the PCA cross-correlation matrix `pcaCorrMatrix V lam`. -/
theorem covSqrt_mul_eq_pcaCorrMatrix {p : ℕ} {R V : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hV : V ∈ orthogonalGroup (Fin p) ℝ) (hlam : ∀ j, 0 < lam j)
    (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) :
    covSqrt R * V = pcaCorrMatrix V lam := by
  have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
  rw [covSqrt_of_eigenDecomp hV hlam hdecomp, Matrix.mul_assoc, hVtV, Matrix.mul_one,
    pcaCorrMatrix_def]

/-- Empirical correlation bridge for `\eqref{eq:pca-correlation}`: for a standardized data matrix
`X : Matrix (Fin n) (Fin p) ℝ` with sample correlation matrix `R = V * diagonal lam * Vᵀ`, the
empirical Pearson correlation between source variable `X.col i` and unit-variance PCA component
`(X * pcaTransform V lam).col j` equals `pcaCorrMatrix V lam i j`. -/
theorem empiricalCorrelation_col_pcaTransform_eq_pcaCorrMatrix {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {R V : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hmean : ∀ k : Fin p, ProbabilityTheory.sampleMean (X.col k) = 0)
    (hcov : R = Matrix.sampleCovariance Xᵀ) (hstdR : R.IsStandardized)
    (hV : V ∈ orthogonalGroup (Fin p) ℝ) (hlam : ∀ j, 0 < lam j)
    (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) (i j : Fin p) :
    ProbabilityTheory.empiricalCorrelation (X.col i) ((X * pcaTransform V lam).col j) =
      pcaCorrMatrix V lam i j := by
  have hunit : HasUnitTransformedVar R (pcaTransform V lam) :=
    hasUnitTransformedVar_of_mem_exactDecorrelatorSet
      (pcaTransform_mem_exactDecorrelatorSet hV hlam hdecomp)
  rw [ProbabilityTheory.empiricalCorrelation_comm,
    empiricalCorrelation_col_mul_source_eq_sourceCorrVec hmean hcov hstdR hunit i j,
    sourceCorrVec_apply, mul_pcaTransform_eq_pcaCorrMatrix hV hlam hdecomp]

end PCACorrelation

/-! ### Section 3.4: Bottleneck and sum-optimal sign-invariant assignments -/

section PCAAssignments

/-- The minimum absolute matched correlation $\min_j |C_{j,\sigma(j)}|$ induced by a bijection
`σ : Equiv.Perm (Fin p)` for a nonzero dimension `p`. -/
noncomputable def pcaMatchedMin {p : ℕ} [NeZero p] (C : Matrix (Fin p) (Fin p) ℝ)
    (σ : Equiv.Perm (Fin p)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦ |C j (σ j)|)

/-- Definitional equation for `Papers.«arxiv-2608.15319».pcaMatchedMin`. -/
theorem pcaMatchedMin_def {p : ℕ} [NeZero p] (C : Matrix (Fin p) (Fin p) ℝ)
    (σ : Equiv.Perm (Fin p)) :
    pcaMatchedMin C σ = Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦ |C j (σ j)|) := by
  rw [pcaMatchedMin]

/-- The bottleneck sign-invariant PCA fidelity
$\rho_{\mathrm{PCA,min}} = \max_{\sigma \in \Pi_p} \min_j |C_{j,\sigma(j)}|$. -/
noncomputable def pcaBottleneckFidelity {p : ℕ} [NeZero p] (C : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin p) ↦ pcaMatchedMin C σ)

/-- Definitional equation for `Papers.«arxiv-2608.15319».pcaBottleneckFidelity`. -/
theorem pcaBottleneckFidelity_def {p : ℕ} [NeZero p] (C : Matrix (Fin p) (Fin p) ℝ) :
    pcaBottleneckFidelity C =
      Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin p) ↦ pcaMatchedMin C σ) := by
  rw [pcaBottleneckFidelity]

/-- The mean absolute matched correlation $\frac{1}{p} \sum_j |C_{j,\sigma(j)}|$ induced by a
bijection `σ : Equiv.Perm (Fin p)`. -/
noncomputable def pcaMatchedMean {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ)
    (σ : Equiv.Perm (Fin p)) : ℝ :=
  (∑ j : Fin p, |C j (σ j)|) / (p : ℝ)

/-- Definitional equation for `Papers.«arxiv-2608.15319».pcaMatchedMean`. -/
theorem pcaMatchedMean_def {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (σ : Equiv.Perm (Fin p)) :
    pcaMatchedMean C σ = (∑ j : Fin p, |C j (σ j)|) / (p : ℝ) := by
  rw [pcaMatchedMean]

/-- The sum-optimal sign-invariant PCA fidelity
$\bar{\rho}_{\mathrm{PCA}} = \frac{1}{p} \max_{\sigma \in \Pi_p} \sum_j |C_{j,\sigma(j)}|$. -/
noncomputable def pcaSumOptimalFidelity {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin p) ↦ ∑ j : Fin p, |C j (σ j)|)) / (p : ℝ)

/-- Definitional equation for `Papers.«arxiv-2608.15319».pcaSumOptimalFidelity`. -/
theorem pcaSumOptimalFidelity_def {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    pcaSumOptimalFidelity C =
      (Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin p) ↦ ∑ j : Fin p, |C j (σ j)|)) / (p : ℝ) := by
  rw [pcaSumOptimalFidelity]

theorem pcaMatchedMin_le_abs {p : ℕ} [NeZero p] (C : Matrix (Fin p) (Fin p) ℝ)
    (σ : Equiv.Perm (Fin p)) (j : Fin p) :
    pcaMatchedMin C σ ≤ |C j (σ j)| := by
  rw [pcaMatchedMin_def]
  exact Finset.inf'_le (fun k : Fin p ↦ |C k (σ k)|) (Finset.mem_univ j)

@[simp, grind =]
theorem le_pcaMatchedMin_iff {p : ℕ} [NeZero p] {C : Matrix (Fin p) (Fin p) ℝ}
    {σ : Equiv.Perm (Fin p)} {r : ℝ} :
    r ≤ pcaMatchedMin C σ ↔ ∀ j : Fin p, r ≤ |C j (σ j)| := by
  simp [pcaMatchedMin_def]

@[simp, grind =]
theorem pcaBottleneckFidelity_le_iff {p : ℕ} [NeZero p] {C : Matrix (Fin p) (Fin p) ℝ} {r : ℝ} :
    pcaBottleneckFidelity C ≤ r ↔ ∀ σ : Equiv.Perm (Fin p), pcaMatchedMin C σ ≤ r := by
  simp [pcaBottleneckFidelity_def]

/-- The bottleneck maximum over $\Pi_p$ is attained by some permutation. -/
theorem exists_perm_pcaMatchedMin_eq_pcaBottleneckFidelity {p : ℕ} [NeZero p]
    (C : Matrix (Fin p) (Fin p) ℝ) :
    ∃ σ : Equiv.Perm (Fin p), pcaMatchedMin C σ = pcaBottleneckFidelity C := by
  rw [pcaBottleneckFidelity_def]
  obtain ⟨σ, _, hσ⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun τ : Equiv.Perm (Fin p) ↦ pcaMatchedMin C τ)
  exact ⟨σ, hσ.symm⟩

/-- The sum-optimal maximum over $\Pi_p$ is attained by some permutation. -/
theorem exists_perm_pcaMatchedMean_eq_pcaSumOptimalFidelity {p : ℕ}
    (C : Matrix (Fin p) (Fin p) ℝ) :
    ∃ σ : Equiv.Perm (Fin p), pcaMatchedMean C σ = pcaSumOptimalFidelity C := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun τ : Equiv.Perm (Fin p) ↦ ∑ j : Fin p, |C j (τ j)|)
  exact ⟨σ, by rw [pcaMatchedMean_def, pcaSumOptimalFidelity_def, hσ]⟩

theorem pcaMatchedMin_nonneg {p : ℕ} [NeZero p] (C : Matrix (Fin p) (Fin p) ℝ)
    (σ : Equiv.Perm (Fin p)) :
    0 ≤ pcaMatchedMin C σ :=
  le_pcaMatchedMin_iff.mpr fun j ↦ abs_nonneg (C j (σ j))

/-- The bottleneck PCA fidelity $\rho_{\mathrm{PCA,min}}(C)$ is nonnegative. -/
theorem pcaBottleneckFidelity_nonneg {p : ℕ} [NeZero p] (C : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ pcaBottleneckFidelity C := by
  rw [pcaBottleneckFidelity_def]
  exact le_trans (pcaMatchedMin_nonneg C 1)
    (Finset.le_sup' (fun σ : Equiv.Perm (Fin p) ↦ pcaMatchedMin C σ) (Finset.mem_univ 1))

theorem pcaMatchedMean_nonneg {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (σ : Equiv.Perm (Fin p)) :
    0 ≤ pcaMatchedMean C σ := by
  rw [pcaMatchedMean_def]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg (C j (σ j))) (Nat.cast_nonneg p)

/-- The sum-optimal PCA fidelity $\bar{\rho}_{\mathrm{PCA}}(C)$ is nonnegative. -/
theorem pcaSumOptimalFidelity_nonneg {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ pcaSumOptimalFidelity C := by
  rw [pcaSumOptimalFidelity_def]
  have h1 : 0 ≤ ∑ j : Fin p, |C j ((1 : Equiv.Perm (Fin p)) j)| :=
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  exact div_nonneg
    (le_trans h1 (Finset.le_sup' (fun σ : Equiv.Perm (Fin p) ↦ ∑ j : Fin p, |C j (σ j)|)
      (Finset.mem_univ 1)))
    (Nat.cast_nonneg p)

/-- Every permutation's matched minimum is bounded above by the bottleneck PCA fidelity. -/
theorem pcaMatchedMin_le_pcaBottleneckFidelity {p : ℕ} [NeZero p]
    (C : Matrix (Fin p) (Fin p) ℝ) (σ : Equiv.Perm (Fin p)) :
    pcaMatchedMin C σ ≤ pcaBottleneckFidelity C := by
  rw [pcaBottleneckFidelity_def]
  exact Finset.le_sup' (fun τ : Equiv.Perm (Fin p) ↦ pcaMatchedMin C τ) (Finset.mem_univ σ)

/-- Every permutation's matched mean is bounded above by the sum-optimal PCA fidelity. -/
theorem pcaMatchedMean_le_pcaSumOptimalFidelity {p : ℕ}
    (C : Matrix (Fin p) (Fin p) ℝ) (σ : Equiv.Perm (Fin p)) :
    pcaMatchedMean C σ ≤ pcaSumOptimalFidelity C := by
  rw [pcaMatchedMean_def, pcaSumOptimalFidelity_def]
  exact div_le_div_of_nonneg_right
    (Finset.le_sup' (fun τ : Equiv.Perm (Fin p) ↦ ∑ j : Fin p, |C j (τ j)|) (Finset.mem_univ σ))
    (Nat.cast_nonneg p)

/-- For every permutation `σ` and nonzero dimension `p`, the minimum matched absolute correlation
is bounded above by the mean matched absolute correlation. -/
theorem pcaMatchedMin_le_pcaMatchedMean {p : ℕ} [NeZero p]
    (C : Matrix (Fin p) (Fin p) ℝ) (σ : Equiv.Perm (Fin p)) :
    pcaMatchedMin C σ ≤ pcaMatchedMean C σ := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rw [pcaMatchedMean_def, le_div_iff₀ hp]
  calc pcaMatchedMin C σ * (p : ℝ)
    _ = ∑ _j : Fin p, pcaMatchedMin C σ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j : Fin p, |C j (σ j)| :=
      Finset.sum_le_sum fun j _ ↦ pcaMatchedMin_le_abs C σ j

/-- For any nonzero dimension `p`, the bottleneck PCA fidelity is bounded above by the sum-optimal
PCA fidelity: $\rho_{\mathrm{PCA,min}}(C) \le \bar{\rho}_{\mathrm{PCA}}(C)$. -/
theorem pcaBottleneckFidelity_le_pcaSumOptimalFidelity {p : ℕ} [NeZero p]
    (C : Matrix (Fin p) (Fin p) ℝ) :
    pcaBottleneckFidelity C ≤ pcaSumOptimalFidelity C :=
  pcaBottleneckFidelity_le_iff.mpr fun σ ↦
    le_trans (pcaMatchedMin_le_pcaMatchedMean C σ) (pcaMatchedMean_le_pcaSumOptimalFidelity C σ)

private lemma abs_mul_diagonal_sign_apply {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ)
    {s : Fin p → ℝ} (hs : ∀ j, |s j| = 1) (i j : Fin p) :
    |(C * Matrix.diagonal s) i j| = |C i j| := by
  rw [Matrix.mul_diagonal, abs_mul, hs j, mul_one]

/-- Sign invariance of the bottleneck PCA fidelity under column sign flips `C * diagonal s` with
`∀ j, |s j| = 1`. -/
theorem pcaBottleneckFidelity_mul_diagonal_sign {p : ℕ} [NeZero p]
    (C : Matrix (Fin p) (Fin p) ℝ) {s : Fin p → ℝ} (hs : ∀ j, |s j| = 1) :
    pcaBottleneckFidelity (C * Matrix.diagonal s) = pcaBottleneckFidelity C := by
  have hmin : ∀ σ : Equiv.Perm (Fin p),
      pcaMatchedMin (C * Matrix.diagonal s) σ = pcaMatchedMin C σ := fun σ ↦ by
    simp only [pcaMatchedMin_def, abs_mul_diagonal_sign_apply C hs]
  simp only [pcaBottleneckFidelity_def, hmin]

/-- Sign invariance of the sum-optimal PCA fidelity under column sign flips `C * diagonal s` with
`∀ j, |s j| = 1`. -/
theorem pcaSumOptimalFidelity_mul_diagonal_sign {p : ℕ}
    (C : Matrix (Fin p) (Fin p) ℝ) {s : Fin p → ℝ} (hs : ∀ j, |s j| = 1) :
    pcaSumOptimalFidelity (C * Matrix.diagonal s) = pcaSumOptimalFidelity C := by
  simp only [pcaSumOptimalFidelity_def, abs_mul_diagonal_sign_apply C hs]

/-- Column-permutation invariance of the bottleneck PCA fidelity under right column reindexing
`C.submatrix id τ`. -/
theorem pcaBottleneckFidelity_submatrix_perm_right {p : ℕ} [NeZero p]
    (C : Matrix (Fin p) (Fin p) ℝ) (τ : Equiv.Perm (Fin p)) :
    pcaBottleneckFidelity (C.submatrix id τ) = pcaBottleneckFidelity C := by
  have hmatch : ∀ σ : Equiv.Perm (Fin p),
      pcaMatchedMin (C.submatrix id τ) σ = pcaMatchedMin C (τ * σ) := fun σ ↦ by
    simp [pcaMatchedMin_def, submatrix_apply, Equiv.Perm.mul_apply]
  refine le_antisymm (pcaBottleneckFidelity_le_iff.mpr fun σ ↦ ?_)
    (pcaBottleneckFidelity_le_iff.mpr fun σ ↦ ?_)
  · rw [hmatch σ]
    exact pcaMatchedMin_le_pcaBottleneckFidelity C (τ * σ)
  · have hback : pcaMatchedMin C σ = pcaMatchedMin (C.submatrix id τ) (τ⁻¹ * σ) := by
      rw [hmatch (τ⁻¹ * σ), ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hback]
    exact pcaMatchedMin_le_pcaBottleneckFidelity (C.submatrix id τ) (τ⁻¹ * σ)

/-- Column-permutation invariance of the sum-optimal PCA fidelity under right column reindexing
`C.submatrix id τ`. -/
theorem pcaSumOptimalFidelity_submatrix_perm_right {p : ℕ}
    (C : Matrix (Fin p) (Fin p) ℝ) (τ : Equiv.Perm (Fin p)) :
    pcaSumOptimalFidelity (C.submatrix id τ) = pcaSumOptimalFidelity C := by
  have hsum : ∀ σ : Equiv.Perm (Fin p),
      (∑ j : Fin p, |(C.submatrix id τ) j (σ j)|) = ∑ j : Fin p, |C j ((τ * σ) j)| := fun σ ↦ by
    simp [submatrix_apply, Equiv.Perm.mul_apply]
  rw [pcaSumOptimalFidelity_def, pcaSumOptimalFidelity_def]
  refine congrArg (· / (p : ℝ)) (le_antisymm ?_ ?_)
  · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    rw [hsum σ]
    exact Finset.le_sup' (fun ρ : Equiv.Perm (Fin p) ↦ ∑ j : Fin p, |C j (ρ j)|)
      (Finset.mem_univ (τ * σ))
  · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    have hback : (∑ j : Fin p, |C j (σ j)|) =
        ∑ j : Fin p, |(C.submatrix id τ) j ((τ⁻¹ * σ) j)| := by
      rw [hsum (τ⁻¹ * σ), ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hback]
    exact Finset.le_sup' (fun ρ : Equiv.Perm (Fin p) ↦ ∑ j : Fin p, |(C.submatrix id τ) j (ρ j)|)
      (Finset.mem_univ (τ⁻¹ * σ))

/-- Eigenvector sign-flip equivariance: scaling columns of `V` by signs `s` produces
`pcaCorrMatrix (V * diagonal s) lam = pcaCorrMatrix V lam * diagonal s`. -/
theorem pcaCorrMatrix_mul_diagonal {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (lam s : Fin p → ℝ) :
    pcaCorrMatrix (V * Matrix.diagonal s) lam = pcaCorrMatrix V lam * Matrix.diagonal s := by
  ext i j
  simp only [pcaCorrMatrix_apply, Matrix.mul_diagonal]
  ring

/-- Eigenvector column-permutation equivariance: permuting columns of `V` and eigenvalues `lam` by
`τ` yields `pcaCorrMatrix (V.submatrix id τ) (lam ∘ τ) = (pcaCorrMatrix V lam).submatrix id τ`. -/
theorem pcaCorrMatrix_submatrix_perm_right {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ)
    (τ : Equiv.Perm (Fin p)) :
    pcaCorrMatrix (V.submatrix id τ) (lam ∘ τ) = (pcaCorrMatrix V lam).submatrix id τ := by
  ext i j
  simp [pcaCorrMatrix_apply, submatrix_apply]

/-- Gram identity $C_{\mathrm{PCA}} C_{\mathrm{PCA}}^\top = R$ for any orthogonal eigendecomposition
$R = V \Lambda V^\top$ with nonnegative eigenvalues `lam`. -/
theorem pcaCorrMatrix_mul_transpose {p : ℕ} {R V : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) :
    pcaCorrMatrix V lam * (pcaCorrMatrix V lam)ᵀ = R := by
  have hd2 : Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) *
      Matrix.diagonal (fun j ↦ Real.sqrt (lam j)) = Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hlam i)]
    · simp [hij]
  rw [pcaCorrMatrix_def, transpose_mul, diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal fun j ↦ Real.sqrt (lam j)), hd2,
    ← Matrix.mul_assoc, ← hdecomp]

/-- Every entry of $C_{\mathrm{PCA}} = V \Lambda^{1/2}$ lies in $[-1, 1]$ when
$R = V \Lambda V^\top$ has unit diagonal (`R.IsStandardized`) and nonnegative eigenvalues. -/
theorem abs_pcaCorrMatrix_apply_le_one {p : ℕ} {R V : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hdecomp : R = V * Matrix.diagonal lam * Vᵀ)
    (hstd : R.IsStandardized) (i j : Fin p) :
    |pcaCorrMatrix V lam i j| ≤ 1 := by
  have hgram := congrArg (fun M ↦ M i i) (pcaCorrMatrix_mul_transpose hlam hdecomp)
  rw [hstd i] at hgram
  have hrow : ∑ k : Fin p, (pcaCorrMatrix V lam i k) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, transpose_apply, sq] using hgram
  have hle : (pcaCorrMatrix V lam i j) ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (pcaCorrMatrix V lam i k)) (Finset.mem_univ j)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- When $R = V \Lambda V^\top$ is standardized (`R.IsStandardized`) with nonnegative eigenvalues,
both `pcaBottleneckFidelity (pcaCorrMatrix V lam)` and `pcaSumOptimalFidelity (pcaCorrMatrix V lam)`
are at most `1`. -/
theorem pcaSumOptimalFidelity_pcaCorrMatrix_le_one {p : ℕ} [NeZero p]
    {R V : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hdecomp : R = V * Matrix.diagonal lam * Vᵀ)
    (hstd : R.IsStandardized) :
    pcaSumOptimalFidelity (pcaCorrMatrix V lam) ≤ 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rw [pcaSumOptimalFidelity_def, div_le_one hp]
  refine Finset.sup'_le _ _ fun σ _ ↦ ?_
  calc ∑ j : Fin p, |pcaCorrMatrix V lam j (σ j)|
    _ ≤ ∑ _j : Fin p, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ abs_pcaCorrMatrix_apply_le_one hlam hdecomp hstd j (σ j)
    _ = p := by simp

/-- When $R = V \Lambda V^\top$ is standardized (`R.IsStandardized`) with nonnegative eigenvalues,
`pcaBottleneckFidelity (pcaCorrMatrix V lam)` is at most `1`. -/
theorem pcaBottleneckFidelity_pcaCorrMatrix_le_one {p : ℕ} [NeZero p]
    {R V : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hdecomp : R = V * Matrix.diagonal lam * Vᵀ)
    (hstd : R.IsStandardized) :
    pcaBottleneckFidelity (pcaCorrMatrix V lam) ≤ 1 :=
  le_trans (pcaBottleneckFidelity_le_pcaSumOptimalFidelity _)
    (pcaSumOptimalFidelity_pcaCorrMatrix_le_one hlam hdecomp hstd)

private lemma permMatrix_mem_orthogonalGroup {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    (Matrix.of fun i j : Fin p ↦ if i = σ j then (1 : ℝ) else 0) ∈
      orthogonalGroup (Fin p) ℝ := by
  rw [mem_orthogonalGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, σ.injective.ne hij]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ (σ i)) hmem

private lemma diagonal_sign_mem_orthogonalGroup {p : ℕ} {s : Fin p → ℝ}
    (hs : ∀ j, |s j| = 1) :
    Matrix.diagonal s ∈ orthogonalGroup (Fin p) ℝ := by
  rw [mem_orthogonalGroup_iff']
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsq : s i * s i = 1 := by
      have habs : (s i) ^ 2 = 1 := by rw [← sq_abs, hs i, one_pow]
      linarith [sq (s i)]
    simp [hsq]
  · simp [hij]

/-- For every permutation `σ : Equiv.Perm (Fin p)`, there exists an orthogonal factor `Q ∈ O(p)`
of the form `V * P_σ * D_s` whose minimum source fidelity equals
`pcaMatchedMin (pcaCorrMatrix V lam) σ`, yielding
`pcaMatchedMin (pcaCorrMatrix V lam) σ ≤ rhoStar R`. -/
theorem pcaMatchedMin_le_rhoStar_of_eigenDecomp {p : ℕ} [NeZero p]
    {R V : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hV : V ∈ orthogonalGroup (Fin p) ℝ) (hlam : ∀ j, 0 < lam j)
    (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) (σ : Equiv.Perm (Fin p)) :
    pcaMatchedMin (pcaCorrMatrix V lam) σ ≤ rhoStar R := by
  let P : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j : Fin p ↦ if i = σ j then (1 : ℝ) else 0
  let s : Fin p → ℝ := fun j ↦ if 0 ≤ pcaCorrMatrix V lam j (σ j) then 1 else -1
  have hs : ∀ j, |s j| = 1 := fun j ↦ by
    dsimp [s]
    split_ifs <;> norm_num
  have hQ : V * P * Matrix.diagonal s ∈ orthogonalGroup (Fin p) ℝ :=
    (orthogonalGroup (Fin p) ℝ).mul_mem
      ((orthogonalGroup (Fin p) ℝ).mul_mem hV (permMatrix_mem_orthogonalGroup σ))
      (diagonal_sign_mem_orthogonalGroup hs)
  have hdiag : ∀ j : Fin p,
      (covSqrt R * (V * P * Matrix.diagonal s)) j j = |pcaCorrMatrix V lam j (σ j)| := by
    intro j
    rw [← Matrix.mul_assoc (covSqrt R), ← Matrix.mul_assoc (covSqrt R),
      covSqrt_mul_eq_pcaCorrMatrix hV hlam hdecomp, Matrix.mul_diagonal, Matrix.mul_apply]
    have hmul : ∑ k : Fin p, pcaCorrMatrix V lam j k * P k j = pcaCorrMatrix V lam j (σ j) := by
      rw [Finset.sum_eq_single (σ j)]
      · simp [P]
      · intro k _ hk; simp [P, hk]
      · intro hmem; exact absurd (Finset.mem_univ (σ j)) hmem
    rw [hmul]
    dsimp [s]
    split_ifs with hnonneg
    · rw [mul_one, abs_of_nonneg hnonneg]
    · rw [mul_neg_one, abs_of_neg (not_le.mp hnonneg)]
  have hmin : orthMinFidelity R (V * P * Matrix.diagonal s) =
      pcaMatchedMin (pcaCorrMatrix V lam) σ := by
    rw [orthMinFidelity_eq_inf'_mul_apply, pcaMatchedMin_def]
    refine congrArg (Finset.univ.inf' Finset.univ_nonempty) ?_
    ext j
    exact hdiag j
  rw [← hmin]
  exact orthMinFidelity_le_rhoStar R hQ

/-- Unconditional ordering (`sn-article.tex:935, 1105` clarification): for any positive-definite
eigendecomposition $R = V \Lambda V^\top$, the bottleneck PCA fidelity is always bounded above by
the exact-decorrelation fidelity threshold,
$\rho_{\mathrm{PCA,min}}(V \Lambda^{1/2}) \le \rho_\star(R)$. -/
theorem pcaBottleneckFidelity_le_rhoStar {p : ℕ} [NeZero p]
    {R V : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hV : V ∈ orthogonalGroup (Fin p) ℝ) (hlam : ∀ j, 0 < lam j)
    (hdecomp : R = V * Matrix.diagonal lam * Vᵀ) :
    pcaBottleneckFidelity (pcaCorrMatrix V lam) ≤ rhoStar R :=
  pcaBottleneckFidelity_le_iff.mpr fun σ ↦
    pcaMatchedMin_le_rhoStar_of_eigenDecomp hV hlam hdecomp σ

end PCAAssignments

/-! ### Section 3.4: Canonical Mathlib spectral PCA instantiation -/

section SpectralPCA

/-- The eigenvector unitary matrix `hR.eigenvectorUnitary` of a real symmetric matrix `R`
belongs to the orthogonal group `Matrix.orthogonalGroup (Fin p) ℝ`. -/
theorem eigenvectorUnitary_mem_orthogonalGroup {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.IsHermitian) :
    (hR.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) ∈ orthogonalGroup (Fin p) ℝ := by
  rw [mem_orthogonalGroup_iff]
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hR.eigenvectorUnitary

/-- Real spectral theorem: every symmetric `p × p` matrix `R` admits the orthogonal
diagonalization `R = U * diagonal hR.eigenvalues * Uᵀ` with `U = hR.eigenvectorUnitary`. -/
theorem spectral_theorem_real {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.IsHermitian) :
    R = (hR.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal hR.eigenvalues *
      (hR.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_id,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hR.spectral_theorem

/-- Canonical Mathlib spectral PCA decorrelator $T_{\mathrm{PCA}} = U \Lambda^{-1/2}$ for any
positive-definite `R`, instantiated with `hR.1.eigenvectorUnitary` and `hR.1.eigenvalues`. -/
noncomputable def spectralPcaTransform {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    Matrix (Fin p) (Fin p) ℝ :=
  pcaTransform (hR.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) hR.1.eigenvalues

/-- Definitional equation for `Papers.«arxiv-2608.15319».spectralPcaTransform`. -/
theorem spectralPcaTransform_def {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    spectralPcaTransform hR =
      pcaTransform (hR.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) hR.1.eigenvalues := by
  rw [spectralPcaTransform]

/-- Canonical Mathlib spectral PCA cross-correlation matrix $C_{\mathrm{PCA}} = U \Lambda^{1/2}$
for any positive-definite `R`, instantiated with `hR.1.eigenvectorUnitary` and
`hR.1.eigenvalues`. -/
noncomputable def spectralPcaCorrMatrix {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    Matrix (Fin p) (Fin p) ℝ :=
  pcaCorrMatrix (hR.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) hR.1.eigenvalues

/-- Definitional equation for `Papers.«arxiv-2608.15319».spectralPcaCorrMatrix`. -/
theorem spectralPcaCorrMatrix_def {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    spectralPcaCorrMatrix hR =
      pcaCorrMatrix (hR.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) hR.1.eigenvalues := by
  rw [spectralPcaCorrMatrix]

/-- For any positive-definite `R`, the canonical spectral PCA transform
`spectralPcaTransform hR` belongs to `exactDecorrelatorSet R`. -/
theorem spectralPcaTransform_mem_exactDecorrelatorSet {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) :
    spectralPcaTransform hR ∈ exactDecorrelatorSet R := by
  rw [spectralPcaTransform_def]
  exact pcaTransform_mem_exactDecorrelatorSet (eigenvectorUnitary_mem_orthogonalGroup hR.1)
    hR.eigenvalues_pos (spectral_theorem_real hR.1)

/-- For any positive-definite `R`, the canonical spectral PCA transform factors as
`R^{-1/2} * U` where `U = hR.1.eigenvectorUnitary`. -/
theorem spectralPcaTransform_eq_posDefInvSqrt_mul {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) :
    spectralPcaTransform hR =
      posDefInvSqrt R * (hR.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) := by
  rw [spectralPcaTransform_def]
  exact pcaTransform_eq_posDefInvSqrt_mul (eigenvectorUnitary_mem_orthogonalGroup hR.1)
    hR.eigenvalues_pos (spectral_theorem_real hR.1)

/-- Source-to-component correlation matrix identity `R * spectralPcaTransform hR =
spectralPcaCorrMatrix hR` for any positive-definite `R`. -/
theorem mul_spectralPcaTransform_eq_spectralPcaCorrMatrix {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    R * spectralPcaTransform hR = spectralPcaCorrMatrix hR := by
  rw [spectralPcaTransform_def, spectralPcaCorrMatrix_def]
  exact mul_pcaTransform_eq_pcaCorrMatrix (eigenvectorUnitary_mem_orthogonalGroup hR.1)
    hR.eigenvalues_pos (spectral_theorem_real hR.1)

/-- For any positive-definite `R`, `covSqrt R * hR.1.eigenvectorUnitary =
spectralPcaCorrMatrix hR`. -/
theorem covSqrt_mul_eigenvectorUnitary_eq_spectralPcaCorrMatrix {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    covSqrt R * (hR.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) =
      spectralPcaCorrMatrix hR := by
  rw [spectralPcaCorrMatrix_def]
  exact covSqrt_mul_eq_pcaCorrMatrix (eigenvectorUnitary_mem_orthogonalGroup hR.1)
    hR.eigenvalues_pos (spectral_theorem_real hR.1)

/-- Empirical correlation bridge for `\eqref{eq:pca-correlation}` using Mathlib's canonical
spectral eigendecomposition: for a standardized data matrix `X : Matrix (Fin n) (Fin p) ℝ` with
positive-definite sample correlation matrix `R`, the empirical Pearson correlation between `X.col i`
and `(X * spectralPcaTransform hR).col j` equals `spectralPcaCorrMatrix hR i j`. -/
theorem empiricalCorrelation_col_spectralPcaTransform_eq_spectralPcaCorrMatrix {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hmean : ∀ k : Fin p, ProbabilityTheory.sampleMean (X.col k) = 0)
    (hcov : R = Matrix.sampleCovariance Xᵀ) (hstdR : R.IsStandardized) (hR : R.PosDef)
    (i j : Fin p) :
    ProbabilityTheory.empiricalCorrelation (X.col i) ((X * spectralPcaTransform hR).col j) =
      spectralPcaCorrMatrix hR i j := by
  rw [spectralPcaTransform_def, spectralPcaCorrMatrix_def]
  exact empiricalCorrelation_col_pcaTransform_eq_pcaCorrMatrix hmean hcov hstdR
    (eigenvectorUnitary_mem_orthogonalGroup hR.1) hR.eigenvalues_pos
    (spectral_theorem_real hR.1) i j

/-- For any standardized positive-definite `R` in nonzero dimension `p`, the sum-optimal
spectral PCA fidelity `pcaSumOptimalFidelity (spectralPcaCorrMatrix hR)` is at most `1`. -/
theorem pcaSumOptimalFidelity_spectralPcaCorrMatrix_le_one {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (hstd : R.IsStandardized) :
    pcaSumOptimalFidelity (spectralPcaCorrMatrix hR) ≤ 1 := by
  rw [spectralPcaCorrMatrix_def]
  exact pcaSumOptimalFidelity_pcaCorrMatrix_le_one (fun j ↦ (hR.eigenvalues_pos j).le)
    (spectral_theorem_real hR.1) hstd

/-- For any standardized positive-definite `R` in nonzero dimension `p`, the bottleneck
spectral PCA fidelity `pcaBottleneckFidelity (spectralPcaCorrMatrix hR)` is at most `1`. -/
theorem pcaBottleneckFidelity_spectralPcaCorrMatrix_le_one {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (hstd : R.IsStandardized) :
    pcaBottleneckFidelity (spectralPcaCorrMatrix hR) ≤ 1 := by
  rw [spectralPcaCorrMatrix_def]
  exact pcaBottleneckFidelity_pcaCorrMatrix_le_one (fun j ↦ (hR.eigenvalues_pos j).le)
    (spectral_theorem_real hR.1) hstd

/-- Unconditional bottleneck PCA ordering (`sn-article.tex:935, 1105` clarification): for any
positive-definite `R` in nonzero dimension `p`, the spectral bottleneck PCA fidelity never exceeds
the exact-decorrelation fidelity threshold `rhoStar R`. -/
theorem pcaBottleneckFidelity_spectralPcaCorrMatrix_le_rhoStar {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    pcaBottleneckFidelity (spectralPcaCorrMatrix hR) ≤ rhoStar R := by
  rw [spectralPcaCorrMatrix_def]
  exact pcaBottleneckFidelity_le_rhoStar (eigenvectorUnitary_mem_orthogonalGroup hR.1)
    hR.eigenvalues_pos (spectral_theorem_real hR.1)

end SpectralPCA

end Papers.arxiv_2608_15319
