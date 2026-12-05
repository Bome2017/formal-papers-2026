module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishikesh Dutta, Roberto Minerva, Reza
   Farahbakhsh, Noel Crespi, "Information Density as a Quantitative Measure for AI-enabled
   Virtual Sensing: Feasibility and Limits", arXiv:2605.08180 (v1),
   https://arxiv.org/abs/2605.08180, DOI: https://doi.org/10.1109/TSUSC.2026.3688833. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.TwoDimPCA
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Phase in Eigen Space for Information Density (`arXiv:2605.08180v1`, Sections 4 & 6)

Formalization of the principal-eigenvector phase measure of Information Density from Section 4
(, Equations (4)–(14), Theorem 1, Corollary 1, Assumptions 1–4) and Section 6.3
(Equation (23) , Table V ) of Dutta, Minerva, Farahbakhsh, and
Crespi, *Information Density as a Quantitative Measure for AI-enabled Virtual Sensing: Feasibility
and Limits* (`arXiv:2605.08180v1`):

- **Sample covariance matrix (Equation (5))**: `sampleCovMatrix`, `isHermitian_sampleCovMatrix`,
  `posSemidef_sampleCovMatrix`, and `exists_sortedEigenDecomp_sampleCovMatrix`.
- **Rayleigh quotient, principal eigenvector, and spectral-gap uniqueness (Equations (4), (8) &
  Assumption 3)**: `rayleighQuotient`, `principalEigVec`, `norm_principalEigVec`,
  `rayleighQuotient_principalEigVec`, `rayleighQuotient_le_top_eigenvalue`,
  `min_eigenvalue_le_rayleighQuotient`, and
  `eq_or_eq_neg_principalEigVec_of_rayleighQuotient_eq`.
- **Principal eigenvector angle, alignment, and variance sandwich (Theorem 1, Equations (6),
  (9)–(12), (23))**: `principalAngle`, `projectiveCosSim`, `cos_principalAngle_eq`,
  `abs_cos_principalAngle_le_one`, `principalAngle_mem_Icc`, `principalAngle_eq_zero_iff`,
  `projectiveCosSim_eq_one_iff`, `principalAngle_eq_pi_div_two_iff`,
  `rayleighQuotient_between_cos_sq`, and `frobInner_rankOneProj_sub`.
- **Sensor-ensemble phase matrix, average-angle selection, and inverse proportionality
  (Equations (7), (13)–(14) & Corollary 1)**: `principalAngleMatrix`, `eigSpacePhaseMatrix`,
  `avgPrincipalAngle`, `IsMinAvgAngleSet`, `exists_isMinAvgAngleSet`,
  `exists_isMinAvgAngleSet_of_eigSpace`, `eigenInfoDensity`, `eigenInfoDensity_strictAntiOn`,
  and `exists_three_sensor_cov_min_avg_angle_witness`.
- **Compiled-source discrepancy witnesses**: `errata_eq5_transpose_mul_transpose_not_hermitian`,
  `errata_thm1_min_angle_collinear_not_linearIndependent`, and
  `errata_eq23_cos_angle_neg_of_anti_aligned`.

## Main declarations

- `Papers.arxiv_2605_08180.sampleCovMatrix`
- `Papers.arxiv_2605_08180.rayleighQuotient`
- `Papers.arxiv_2605_08180.principalEigVec`
- `Papers.arxiv_2605_08180.principalAngle`
- `Papers.arxiv_2605_08180.projectiveCosSim`
- `Papers.arxiv_2605_08180.principalAngleMatrix`
- `Papers.arxiv_2605_08180.eigSpacePhaseMatrix`
- `Papers.arxiv_2605_08180.rayleighQuotient_le_top_eigenvalue`
- `Papers.arxiv_2605_08180.eq_or_eq_neg_principalEigVec_of_rayleighQuotient_eq`
- `Papers.arxiv_2605_08180.rayleighQuotient_between_cos_sq`
- `Papers.arxiv_2605_08180.IsMinAvgAngleSet`
- `Papers.arxiv_2605_08180.exists_isMinAvgAngleSet_of_eigSpace`
- `Papers.arxiv_2605_08180.exists_three_sensor_cov_min_avg_angle_witness`
- `Papers.arxiv_2605_08180.eigenInfoDensity`
- `Papers.arxiv_2605_08180.eigenInfoDensity_strictAntiOn`
- `Papers.arxiv_2605_08180.errata_eq5_transpose_mul_transpose_not_hermitian`
- `Papers.arxiv_2605_08180.errata_thm1_min_angle_collinear_not_linearIndependent`
- `Papers.arxiv_2605_08180.errata_eq23_cos_angle_neg_of_anti_aligned`

## Source correspondence

Source file: `main_final_submission.tex` (`arXiv:2605.08180v1`):

- Equations (4) & (8) (, lines 649–652, 743–745): `rayleighQuotient`,
  `principalEigVec`, `rayleighQuotient_principalEigVec`, `rayleighQuotient_le_top_eigenvalue`.
- Equation (5) (, lines 657–660): `sampleCovMatrix`,
  `isHermitian_sampleCovMatrix`, `posSemidef_sampleCovMatrix`,
  `errata_eq5_transpose_mul_transpose_not_hermitian`.
- Equations (6) & (9)–(12) (, lines 665–668, 748–765): `principalAngle`,
  `cos_principalAngle_eq`, `abs_cos_principalAngle_le_one`, `principalAngle_eq_zero_iff`,
  `principalAngle_eq_pi_div_two_iff`.
- Equations (7) & (13) (, lines 676–681, 767–771): `principalAngleMatrix`,
  `eigSpacePhaseMatrix`, `avgPrincipalAngle`, `IsMinAvgAngleSet`, `exists_isMinAvgAngleSet`,
  `exists_isMinAvgAngleSet_of_eigSpace`, `exists_three_sensor_cov_min_avg_angle_witness`.
- Theorem 1 and Assumptions 1–4 (lines 724–774):
  `eq_or_eq_neg_principalEigVec_of_rayleighQuotient_eq`, `rayleighQuotient_between_cos_sq`,
  `frobInner_rankOneProj_sub`.
- Corollary 1 (Equation (14), lines 776–781): `eigenInfoDensity`, `eigenInfoDensity_strictAntiOn`.
- Section 6.3 Equation (23) (, line 1351) and Table V (,
  lines 1260–1276): `projectiveCosSim`, `projectiveCosSim_mem_Icc`, `projectiveCosSim_eq_one_iff`,
  `errata_eq23_cos_angle_neg_of_anti_aligned`.

## Formalization notes

- Equation (5) (, line 658) prints
  $(\mathcal{D}_m - \mathbb{E}[\mathcal{D}_m])^T (\mathcal{D}_m - \mathbb{E}[\mathcal{D}_m])^T$ with
  a repeated transpose; `sampleCovMatrix` uses the symmetric positive-semidefinite form
  $(n - 1)^{-1} \tilde{X}^T \tilde{X}$ (witnessed by
  `errata_eq5_transpose_mul_transpose_not_hermitian`).
- Theorem 1 proof (lines 767–771) states that minimizing the average principal angle
  $\frac{1}{|\tilde{\mathcal{S}}|-1} \sum \omega_{(m,n)}$ maximizes linear independence in the
  selected set, whereas $\omega_{(m,n)} = 0$ corresponds to collinear (linearly dependent)
  principal eigenvectors (witnessed by `errata_thm1_min_angle_collinear_not_linearIndependent`).
- Equation (23) (, line 1351) writes $\tau_{m,n} = \cos(\omega_{m,n})$ with
  $0 \le \tau_{m,n} \le 1$, whereas $\cos(\omega_{m,n}) \in [-1, 1]$ can be negative under
  eigenvector sign flips (as in Table V); `projectiveCosSim` uses
  $|\cos(\omega_{m,n})| \in [0, 1]$ (witnessed by `errata_eq23_cos_angle_neg_of_anti_aligned`).
-/

@[expose] public section

open scoped Matrix MatrixOrder RealInnerProductSpace
open PaperLib

namespace Papers.arxiv_2605_08180

/-! ### Sample Covariance Matrix and Eigendecomposition -/

section SampleCovariance

/-- Unbiased sample covariance matrix $C_m = \frac{1}{n - 1} \tilde{X}^T \tilde{X}$ of an
`n × d` observation matrix `X`, where $\tilde{X} = \mathrm{centerCols}(X)$ is column-centered
and `(n - 1 : ℕ)` guards `n ≤ 1` cleanly via `0⁻¹ = 0`. -/
noncomputable def sampleCovMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (((n - 1 : ℕ) : ℝ)⁻¹) • Matrix.sampleScatterMatrix X

/-- Definitional unfolding of `sampleCovMatrix`. -/
theorem sampleCovMatrix_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    sampleCovMatrix X = (((n - 1 : ℕ) : ℝ)⁻¹) • Matrix.sampleScatterMatrix X :=
  rfl

/-- For `2 ≤ n`, `sampleCovMatrix X` equals `((n : ℝ) - 1)⁻¹ • ((centerCols X)ᵀ * centerCols X)`. -/
theorem sampleCovMatrix_eq_inv_sub_one_smul {n d : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    sampleCovMatrix X =
      (((n : ℝ) - 1)⁻¹) • ((Matrix.centerCols X)ᵀ * Matrix.centerCols X) := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  rw [sampleCovMatrix_def, Matrix.sampleScatterMatrix_def, hcast]

/-- Every sample covariance matrix `sampleCovMatrix X` is Hermitian (symmetric). -/
theorem isHermitian_sampleCovMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (sampleCovMatrix X).IsHermitian := by
  rw [sampleCovMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    (Matrix.isHermitian_sampleScatterMatrix X).eq]

/-- Every sample covariance matrix `sampleCovMatrix X` is positive semidefinite. -/
theorem posSemidef_sampleCovMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (sampleCovMatrix X).PosSemidef := by
  rw [sampleCovMatrix_def]
  exact (Matrix.posSemidef_sampleScatterMatrix X).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Every sample covariance matrix `sampleCovMatrix X` admits a sorted orthogonal
eigendecomposition $C = U \mathrm{diag}(\lambda) U^T$ with
$\lambda_0 \ge \cdots \ge \lambda_{d-1} \ge 0$. -/
theorem exists_sortedEigenDecomp_sampleCovMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    ∃ (lam : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ),
      Matrix.IsSortedEigenDecomp (sampleCovMatrix X) lam U ∧ ∀ j : Fin d, 0 ≤ lam j := by
  obtain ⟨lam, U, heig⟩ := (isHermitian_sampleCovMatrix X).exists_isSortedEigenDecomp
  exact ⟨lam, U, heig, heig.eigenvalues_nonneg_of_posSemidef (posSemidef_sampleCovMatrix X)⟩

end SampleCovariance

/-! ### Rayleigh Quotient, Principal Eigenvector, and Spectral Gap Uniqueness -/

section RayleighAndPrincipalEigenvector

/-- Quadratic form / Rayleigh numerator $v^T C v$ for a `d × d` real matrix `C` and vector
`v : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rayleighQuotient {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct v.ofLp (C *ᵥ v.ofLp)

/-- Definitional unfolding of `rayleighQuotient`. -/
theorem rayleighQuotient_def {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    rayleighQuotient C v = dotProduct v.ofLp (C *ᵥ v.ofLp) :=
  rfl

/-- Principal eigenvector $v_1 = U e_0$ extracted as the leading column of an orthogonal
eigenmatrix `U : Matrix (Fin d) (Fin d) ℝ` for `0 < d`. -/
noncomputable def principalEigVec {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ U i ⟨0, hd⟩)

/-- Definitional unfolding of `principalEigVec`. -/
theorem principalEigVec_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) :
    principalEigVec U hd = WithLp.toLp 2 (fun i : Fin d ↦ U i ⟨0, hd⟩) :=
  rfl

/-- Coordinate evaluation of `principalEigVec`. -/
@[simp, grind =]
theorem principalEigVec_apply {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) (i : Fin d) :
    (principalEigVec U hd).ofLp i = U i ⟨0, hd⟩ :=
  rfl

/-- The principal eigenvector of an orthogonal matrix has unit Euclidean norm. -/
theorem norm_principalEigVec {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hd : 0 < d) :
    ‖principalEigVec U hd‖ = 1 := by
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have h00 : ∑ i : Fin d, U i ⟨0, hd⟩ * U i ⟨0, hd⟩ = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M ⟨0, hd⟩ ⟨0, hd⟩) hUtU
  have hsq : ‖principalEigVec U hd‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs, sq] using h00
  nlinarith [norm_nonneg (principalEigVec U hd)]

/-- When `U` is orthogonal, `principalEigVec U hd` is nonzero. -/
theorem principalEigVec_ne_zero {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hd : 0 < d) :
    principalEigVec U hd ≠ 0 := by
  intro h0
  have hn := norm_principalEigVec hU hd
  rw [h0, norm_zero] at hn
  norm_num at hn

private lemma rayleighQuotient_eq_sum_eigenvalues {d : ℕ}
    {C U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp C lam U) (v : EuclideanSpace ℝ (Fin d)) :
    rayleighQuotient C v = ∑ j : Fin d, lam j * ((Uᵀ *ᵥ v.ofLp) j) ^ 2 := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heig with ⟨_, _, hdecomp⟩
  rw [rayleighQuotient_def, hdecomp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, sq]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_sq_transpose_mulVec {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, ((Uᵀ *ᵥ v.ofLp) j) ^ 2 = ‖v‖ ^ 2 := by
  have hUU : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hdot : dotProduct (Uᵀ *ᵥ v.ofLp) (Uᵀ *ᵥ v.ofLp) = dotProduct v.ofLp v.ofLp := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
      Matrix.one_mulVec]
  rw [EuclideanSpace.norm_sq_eq]
  simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hdot

private lemma transpose_mulVec_zero_eq_inner {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    (Uᵀ *ᵥ v.ofLp) ⟨0, hd⟩ = inner ℝ (principalEigVec U hd) v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- For any sorted eigendecomposition $C = U \mathrm{diag}(\lambda) U^T$, the Rayleigh
quotient satisfies $v^T C v \le \lambda_0 \|v\|^2$ for every $v \in \mathbb{R}^d$. -/
theorem rayleighQuotient_le_top_eigenvalue_mul_norm_sq {d : ℕ}
    {C U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp C lam U) (hd : 0 < d)
    (v : EuclideanSpace ℝ (Fin d)) :
    rayleighQuotient C v ≤ lam ⟨0, hd⟩ * ‖v‖ ^ 2 := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hanti : Antitone lam := (Matrix.isSortedEigenDecomp_iff.mp heig).2.1
  rw [rayleighQuotient_eq_sum_eigenvalues heig v, ← sum_sq_transpose_mulVec hU v, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (hanti (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1))) (sq_nonneg _)

/-- Rayleigh–Ritz variational upper bound: for every unit vector $v \in \mathbb{R}^d$
($\|v\| = 1$), $v^T C v \le \lambda_0$. -/
theorem rayleighQuotient_le_top_eigenvalue {d : ℕ}
    {C U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp C lam U) (hd : 0 < d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    rayleighQuotient C v ≤ lam ⟨0, hd⟩ := by
  simpa [hv] using rayleighQuotient_le_top_eigenvalue_mul_norm_sq heig hd v

/-- Lower Rayleigh–Ritz bound: for every unit vector $v \in \mathbb{R}^d$ ($\|v\| = 1$),
$\lambda_{d-1} \le v^T C v$. -/
theorem min_eigenvalue_le_rayleighQuotient {d : ℕ}
    {C U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp C lam U) (hd : 0 < d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    lam ⟨d - 1, by omega⟩ ≤ rayleighQuotient C v := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hanti : Antitone lam := (Matrix.isSortedEigenDecomp_iff.mp heig).2.1
  rw [rayleighQuotient_eq_sum_eigenvalues heig v]
  have hnorm : ∑ j : Fin d, ((Uᵀ *ᵥ v.ofLp) j) ^ 2 = 1 := by
    rw [sum_sq_transpose_mulVec hU v, hv, one_pow]
  calc
    lam ⟨d - 1, by omega⟩
      = lam ⟨d - 1, by omega⟩ * ∑ j : Fin d, ((Uᵀ *ᵥ v.ofLp) j) ^ 2 := by rw [hnorm, mul_one]
    _ = ∑ j : Fin d, lam ⟨d - 1, by omega⟩ * ((Uᵀ *ᵥ v.ofLp) j) ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin d, lam j * ((Uᵀ *ᵥ v.ofLp) j) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (hanti (Fin.le_iff_val_le_val.mpr (show j.1 ≤ d - 1 by omega))) (sq_nonneg _)

/-- Attainment of the maximum Rayleigh quotient $\lambda_0$ at `principalEigVec U hd`. -/
theorem rayleighQuotient_principalEigVec {d : ℕ}
    {C U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp C lam U) (hd : 0 < d) :
    rayleighQuotient C (principalEigVec U hd) = lam ⟨0, hd⟩ := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heig with ⟨hU, _, hdecomp⟩
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hcol : Uᵀ *ᵥ (principalEigVec U hd).ofLp = Pi.single ⟨0, hd⟩ 1 := by
    ext j
    have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j ⟨0, hd⟩) hUtU
    by_cases hj : j = ⟨0, hd⟩
    · subst hj
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using hentry
    · simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hj, Ne.symm hj]
        using hentry
  rw [rayleighQuotient_eq_sum_eigenvalues heig (principalEigVec U hd), hcol]
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Spectral-gap uniqueness up to sign: when the dominant eigenvalue $\lambda_0$ is strictly
separated from the remaining spectrum ($\lambda_j < \lambda_0$ for all $j \neq 0$), every unit
vector $v$ maximizing the Rayleigh quotient satisfies $v = v_1$ or $v = -v_1$. -/
theorem eq_or_eq_neg_principalEigVec_of_rayleighQuotient_eq {d : ℕ}
    {C U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp C lam U) (hd : 0 < d)
    (hgap : ∀ j : Fin d, j ≠ ⟨0, hd⟩ → lam j < lam ⟨0, hd⟩)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hmax : rayleighQuotient C v = lam ⟨0, hd⟩) :
    v = principalEigVec U hd ∨ v = -principalEigVec U hd := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hUU : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  let w : Fin d → ℝ := Uᵀ *ᵥ v.ofLp
  have hnorm : ∑ j : Fin d, (w j) ^ 2 = 1 := by
    simpa [w, hv] using sum_sq_transpose_mulVec hU v
  have hsum_zero : ∑ j : Fin d, (lam ⟨0, hd⟩ - lam j) * (w j) ^ 2 = 0 := by
    have h1 := rayleighQuotient_eq_sum_eigenvalues heig v
    rw [hmax] at h1
    calc
      ∑ j : Fin d, (lam ⟨0, hd⟩ - lam j) * (w j) ^ 2
        = lam ⟨0, hd⟩ * ∑ j : Fin d, (w j) ^ 2 - ∑ j : Fin d, lam j * (w j) ^ 2 := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = lam ⟨0, hd⟩ * 1 - lam ⟨0, hd⟩ := by rw [hnorm, ← h1]
      _ = 0 := by ring
  have hw_zero : ∀ j : Fin d, j ≠ ⟨0, hd⟩ → w j = 0 := by
    intro j hj
    have hanti : Antitone lam := (Matrix.isSortedEigenDecomp_iff.mp heig).2.1
    have hterm : (lam ⟨0, hd⟩ - lam j) * (w j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        mul_nonneg (sub_nonneg.mpr (hanti (Fin.le_iff_val_le_val.mpr (Nat.zero_le k.1))))
          (sq_nonneg _))).mp hsum_zero j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with hdiff | hsq
    · linarith [hgap j hj]
    · exact sq_eq_zero_iff.mp hsq
  have hw0_sq : (w ⟨0, hd⟩) ^ 2 = 1 := by
    have hsingle : ∑ j : Fin d, (w j) ^ 2 = (w ⟨0, hd⟩) ^ 2 := by
      refine Finset.sum_eq_single (⟨0, hd⟩ : Fin d) (fun j _ hj ↦ ?_)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
      simp [hw_zero j hj]
    linarith
  have hv_rec : v.ofLp = U *ᵥ w := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  rcases sq_eq_one_iff.mp hw0_sq with hpos | hneg
  · left
    ext i
    rw [principalEigVec_apply, hv_rec, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [hpos]
    · intro j _ hj
      simp [hw_zero j hj]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · right
    ext i
    rw [PiLp.neg_apply, principalEigVec_apply, hv_rec, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [hneg]
    · intro j _ hj
      simp [hw_zero j hj]
    · intro h
      exact False.elim (h (Finset.mem_univ _))

end RayleighAndPrincipalEigenvector

/-! ### Principal Eigenvector Angle, Projective Similarity, and Variance Alignment -/

section PrincipalAngle

variable {d : ℕ}

/-- Unoriented angle $\omega_{(m,n)} = \cos^{-1}\!\left(\frac{u \cdot v}{\|u\|\|v\|}\right)
\in [0, \pi]$ between two principal eigenvectors $u, v \in \mathbb{R}^d$. -/
noncomputable def principalAngle (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  InnerProductGeometry.angle u v

/-- Definitional unfolding of `principalAngle`. -/
theorem principalAngle_def (u v : EuclideanSpace ℝ (Fin d)) :
    principalAngle u v = InnerProductGeometry.angle u v :=
  rfl

/-- Unsigned projective cosine similarity $\tau_{m,n} = |\cos(\omega_{m,n})| \in [0, 1]$ between
two principal eigenvectors, invariant under eigenvector sign flips $u \mapsto \pm u$. -/
noncomputable def projectiveCosSim (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |Real.cos (principalAngle u v)|

/-- Definitional unfolding of `projectiveCosSim`. -/
theorem projectiveCosSim_def (u v : EuclideanSpace ℝ (Fin d)) :
    projectiveCosSim u v = |Real.cos (principalAngle u v)| :=
  rfl

/-- Cosine formula $\cos(\omega_{(m,n)}) = \frac{u \cdot v}{\|u\|\|v\|}$. -/
theorem cos_principalAngle_eq (u v : EuclideanSpace ℝ (Fin d)) :
    Real.cos (principalAngle u v) = inner ℝ u v / (‖u‖ * ‖v‖) :=
  InnerProductGeometry.cos_angle u v

/-- Cauchy–Schwarz bound $0 \le |\cos(\omega_{(m,n)})| \le 1$. -/
theorem abs_cos_principalAngle_le_one (u v : EuclideanSpace ℝ (Fin d)) :
    |Real.cos (principalAngle u v)| ≤ 1 := by
  rw [cos_principalAngle_eq]
  exact abs_real_inner_div_norm_mul_norm_le_one u v

/-- Range bound $\omega_{(m,n)} \in [0, \pi]$. -/
theorem principalAngle_mem_Icc (u v : EuclideanSpace ℝ (Fin d)) :
    principalAngle u v ∈ Set.Icc 0 Real.pi :=
  ⟨InnerProductGeometry.angle_nonneg u v, InnerProductGeometry.angle_le_pi u v⟩

/-- Symmetry $\omega_{(m,n)} = \omega_{(n,m)}$. -/
theorem principalAngle_comm (u v : EuclideanSpace ℝ (Fin d)) :
    principalAngle u v = principalAngle v u :=
  InnerProductGeometry.angle_comm u v

/-- Self-angle vanishing $\omega_{(m,m)} = 0$ for nonzero $u$. -/
@[simp]
theorem principalAngle_self {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    principalAngle u u = 0 :=
  InnerProductGeometry.angle_self hu

/-- Zero-angle alignment characterization: for nonzero eigenvectors $u, v$, $\omega_{(m,n)} = 0$
if and only if $u = c \cdot v$ for some $c > 0$. -/
theorem principalAngle_eq_zero_iff {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    principalAngle u v = 0 ↔ ∃ c : ℝ, 0 < c ∧ u = c • v := by
  have hnorm_pos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  constructor
  · intro h0
    have hcos : Real.cos (principalAngle u v) = 1 := by rw [h0, Real.cos_zero]
    rw [cos_principalAngle_eq, div_eq_one_iff_eq hnorm_pos.ne'] at hcos
    have hcol := inner_eq_norm_mul_iff_real.mp hcos
    refine ⟨‖u‖ / ‖v‖, div_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv), ?_⟩
    have hv_ne : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
    calc
      u = (1 : ℝ) • u := (one_smul ℝ u).symm
      _ = ((‖v‖)⁻¹ * ‖v‖) • u := by rw [inv_mul_cancel₀ hv_ne]
      _ = (‖v‖)⁻¹ • (‖v‖ • u) := mul_smul _ _ _
      _ = (‖v‖)⁻¹ • (‖u‖ • v) := by rw [hcol]
      _ = (‖u‖ / ‖v‖) • v := by rw [← mul_smul, div_eq_inv_mul]
  · rintro ⟨c, hc, rfl⟩
    rw [principalAngle_def, InnerProductGeometry.angle_smul_left_of_pos v v hc,
      InnerProductGeometry.angle_self hv]

/-- Orthogonality characterization: for nonzero eigenvectors $u, v$, $\omega_{(m,n)} = \pi / 2$
if and only if $u \perp v$ ($\langle u, v \rangle = 0$). -/
theorem principalAngle_eq_pi_div_two_iff {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    principalAngle u v = Real.pi / 2 ↔ inner ℝ u v = 0 := by
  have hnorm_ne : ‖u‖ * ‖v‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
  rw [principalAngle_def, InnerProductGeometry.angle,
    Real.arccos_eq_pi_div_two, div_eq_zero_iff, or_iff_left hnorm_ne]

/-- Projective cosine similarity lies in `[0, 1]`. -/
theorem projectiveCosSim_mem_Icc (u v : EuclideanSpace ℝ (Fin d)) :
    projectiveCosSim u v ∈ Set.Icc 0 1 :=
  ⟨abs_nonneg _, abs_cos_principalAngle_le_one u v⟩

/-- Invariance of `projectiveCosSim` under left sign flip $u \mapsto -u$. -/
@[simp]
theorem projectiveCosSim_neg_left (u v : EuclideanSpace ℝ (Fin d)) :
    projectiveCosSim (-u) v = projectiveCosSim u v := by
  rw [projectiveCosSim_def, projectiveCosSim_def, principalAngle_def, principalAngle_def,
    InnerProductGeometry.angle_neg_left, Real.cos_pi_sub, abs_neg]

/-- Invariance of `projectiveCosSim` under right sign flip $v \mapsto -v$. -/
@[simp]
theorem projectiveCosSim_neg_right (u v : EuclideanSpace ℝ (Fin d)) :
    projectiveCosSim u (-v) = projectiveCosSim u v := by
  rw [projectiveCosSim_def, projectiveCosSim_def, principalAngle_def, principalAngle_def,
    InnerProductGeometry.angle_neg_right, Real.cos_pi_sub, abs_neg]

/-- Projective collinearity characterization: for nonzero eigenvectors $u, v$,
$\tau_{m,n} = |\cos(\omega_{(m,n)})| = 1$ if and only if $u = c \cdot v$ for some $c \neq 0$. -/
theorem projectiveCosSim_eq_one_iff {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    projectiveCosSim u v = 1 ↔ ∃ c : ℝ, c ≠ 0 ∧ u = c • v := by
  rw [projectiveCosSim_def, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · rintro (hpos | hneg)
    · have hang : principalAngle u v = 0 := by
        rw [principalAngle_def, InnerProductGeometry.angle]
        rw [cos_principalAngle_eq] at hpos
        rw [hpos, Real.arccos_one]
      obtain ⟨c, hc, heq⟩ := (principalAngle_eq_zero_iff hu hv).mp hang
      exact ⟨c, hc.ne', heq⟩
    · have hang : principalAngle (-u) v = 0 := by
        rw [principalAngle_def, InnerProductGeometry.angle_neg_left, ← principalAngle_def]
        have hcos : Real.cos (principalAngle u v) = -1 := hneg
        rw [cos_principalAngle_eq] at hcos
        have harc : principalAngle u v = Real.pi := by
          rw [principalAngle_def, InnerProductGeometry.angle, hcos, Real.arccos_neg_one]
        linarith
      obtain ⟨c, hc, heq⟩ := (principalAngle_eq_zero_iff (neg_ne_zero.mpr hu) hv).mp hang
      refine ⟨-c, neg_ne_zero.mpr hc.ne', ?_⟩
      calc
        u = -(-u) := (neg_neg u).symm
        _ = -(c • v) := by rw [heq]
        _ = (-c) • v := (neg_smul c v).symm
  · rintro ⟨c, hc, rfl⟩
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · right
      rw [principalAngle_def, InnerProductGeometry.angle_smul_left_of_neg v v hlt,
        InnerProductGeometry.angle_neg_self_of_ne_zero hv, Real.cos_pi]
    · exact False.elim (hc rfl)
    · left
      rw [principalAngle_def, InnerProductGeometry.angle_smul_left_of_pos v v hgt,
        InnerProductGeometry.angle_self hv, Real.cos_zero]

/-- Spectral variance-alignment sandwich: for a sorted eigendecomposition
$C = U \mathrm{diag}(\lambda) U^T$ ($2 \le d$) with unit principal eigenvector
$u = U e_0$, any unit vector $v$ ($\|v\| = 1$) at angle $\omega = \mathrm{principalAngle}(u, v)$
satisfies $\lambda_0 \cos^2 \omega + \lambda_{d-1} \sin^2 \omega \le v^T C v \le
\lambda_0 \cos^2 \omega + \lambda_1 \sin^2 \omega$. -/
theorem rayleighQuotient_between_cos_sq {C U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp C lam U) (hd : 2 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    let u := principalEigVec U (by omega)
    let ω := principalAngle u v
    lam ⟨0, by omega⟩ * (Real.cos ω) ^ 2 + lam ⟨d - 1, by omega⟩ * (Real.sin ω) ^ 2 ≤
        rayleighQuotient C v ∧
      rayleighQuotient C v ≤
        lam ⟨0, by omega⟩ * (Real.cos ω) ^ 2 + lam ⟨1, hd⟩ * (Real.sin ω) ^ 2 := by
  intro u ω
  have hd0 : 0 < d := by omega
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hanti : Antitone lam := (Matrix.isSortedEigenDecomp_iff.mp heig).2.1
  let w : Fin d → ℝ := Uᵀ *ᵥ v.ofLp
  have hw0 : w ⟨0, hd0⟩ = Real.cos ω := by
    have hu_norm : ‖u‖ = 1 := norm_principalEigVec hU hd0
    have hcos := cos_principalAngle_eq u v
    rw [hu_norm, hv, mul_one, div_one] at hcos
    dsimp [w, ω, u]
    rw [transpose_mulVec_zero_eq_inner U hd0 v, hcos]
  have hnorm : ∑ j : Fin d, (w j) ^ 2 = 1 := by
    simpa [w, hv] using sum_sq_transpose_mulVec hU v
  have hrest_sum : ∑ j ∈ Finset.univ.erase ⟨0, hd0⟩, (w j) ^ 2 = (Real.sin ω) ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (w j) ^ 2)
      (Finset.mem_univ ⟨0, hd0⟩)
    rw [hnorm, hw0] at hsplit
    have htrig := Real.cos_sq_add_sin_sq ω
    linarith
  have hray : rayleighQuotient C v =
      lam ⟨0, hd0⟩ * (Real.cos ω) ^ 2 + ∑ j ∈ Finset.univ.erase ⟨0, hd0⟩, lam j * (w j) ^ 2 := by
    rw [rayleighQuotient_eq_sum_eigenvalues heig v]
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ lam j * (w j) ^ 2)
      (Finset.mem_univ ⟨0, hd0⟩)
    rw [← hsplit, hw0]
  rw [hray]
  constructor
  · have hlow : lam ⟨d - 1, by omega⟩ * (Real.sin ω) ^ 2 ≤
        ∑ j ∈ Finset.univ.erase ⟨0, hd0⟩, lam j * (w j) ^ 2 := by
      rw [← hrest_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_ne : j ≠ ⟨0, hd0⟩ := (Finset.mem_erase.mp hj).1
      exact mul_le_mul_of_nonneg_right
        (hanti (Fin.le_iff_val_le_val.mpr (show j.1 ≤ d - 1 by omega))) (sq_nonneg _)
    linarith
  · have hhigh : ∑ j ∈ Finset.univ.erase ⟨0, hd0⟩, lam j * (w j) ^ 2 ≤
        lam ⟨1, hd⟩ * (Real.sin ω) ^ 2 := by
      rw [← hrest_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_ne : j ≠ ⟨0, hd0⟩ := (Finset.mem_erase.mp hj).1
      have hj_ge : (⟨1, hd⟩ : Fin d) ≤ j := by
        rw [Fin.le_iff_val_le_val]
        change 1 ≤ j.1
        have : j.1 ≠ 0 := fun h0 ↦ hj_ne (Fin.ext h0)
        omega
      exact mul_le_mul_of_nonneg_right (hanti hj_ge) (sq_nonneg _)
    linarith

/-- Rank-one projector $u u^T \in \mathbb{R}^{d \times d}$ associated with a unit eigenvector `u`.
-/
def rankOneProj (u : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * u.ofLp j

/-- Definitional unfolding of `rankOneProj`. -/
theorem rankOneProj_def (u : EuclideanSpace ℝ (Fin d)) :
    rankOneProj u = Matrix.of fun i j ↦ u.ofLp i * u.ofLp j :=
  rfl

/-- Entrywise evaluation of `rankOneProj`. -/
@[simp, grind =]
theorem rankOneProj_apply (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rankOneProj u i j = u.ofLp i * u.ofLp j :=
  rfl

/-- Squared Frobenius distance between rank-one projectors of unit vectors equals
$2 \sin^2(\omega_{(m,n)})$, quantifying 1D eigenspace divergence independently of sign. -/
theorem frobInner_rankOneProj_sub {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Matrix.frobInner (rankOneProj u - rankOneProj v) (rankOneProj u - rankOneProj v) =
      2 * (Real.sin (principalAngle u v)) ^ 2 := by
  have hu_sq : ∑ i : Fin d, (u.ofLp i) ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hv_sq : ∑ i : Fin d, (v.ofLp i) ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hcos : inner ℝ u v = Real.cos (principalAngle u v) := by
    have hc := cos_principalAngle_eq u v
    rw [hu, hv, mul_one, div_one] at hc
    exact hc.symm
  have hinner_eq : ∑ i : Fin d, u.ofLp i * v.ofLp i = Real.cos (principalAngle u v) := by
    rw [← hcos, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [Matrix.frobInner_eq_sum]
  simp only [Matrix.sub_apply]
  have hexpand : ∑ i : Fin d, ∑ j : Fin d,
      (rankOneProj u i j - rankOneProj v i j) * (rankOneProj u i j - rankOneProj v i j) =
      (∑ i : Fin d, (u.ofLp i) ^ 2) * (∑ j : Fin d, (u.ofLp j) ^ 2) +
        (∑ i : Fin d, (v.ofLp i) ^ 2) * (∑ j : Fin d, (v.ofLp j) ^ 2) -
        2 * (∑ i : Fin d, u.ofLp i * v.ofLp i) ^ 2 := by
    simp only [rankOneProj_apply, Finset.sum_mul, Finset.mul_sum, sq]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand, hu_sq, hv_sq, hinner_eq]
  have htrig := Real.cos_sq_add_sin_sq (principalAngle u v)
  linarith

end PrincipalAngle

/-! ### Sensor-Ensemble Phase Matrix, Average-Angle Ranking, and Inverse Proportionality -/

section AngleRankingAndCorollary

/-- Pairwise principal angle matrix $\Omega_{m,n} = \mathrm{principalAngle}(v_m, v_n)$ of an
`N`-sensor family of vectors `v : Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def principalAngleMatrix {N d : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (m n : Fin N) : ℝ :=
  principalAngle (v m) (v n)

/-- Definitional unfolding of `principalAngleMatrix`. -/
theorem principalAngleMatrix_def {N d : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (m n : Fin N) :
    principalAngleMatrix v m n = principalAngle (v m) (v n) :=
  rfl

/-- Symmetry of `principalAngleMatrix`. -/
theorem principalAngleMatrix_comm {N d : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (m n : Fin N) :
    principalAngleMatrix v m n = principalAngleMatrix v n m :=
  principalAngle_comm (v m) (v n)

/-- Diagonal vanishing of `principalAngleMatrix` for nonzero vectors. -/
@[simp]
theorem principalAngleMatrix_self {N d : ℕ}
    {v : Fin N → EuclideanSpace ℝ (Fin d)} {m : Fin N} (hm : v m ≠ 0) :
    principalAngleMatrix v m m = 0 :=
  principalAngle_self hm

/-- Eigen-space phase matrix $\Omega_{m,n} = \omega_{(m,n)}$ formed by the pairwise principal
angles between the leading eigenvectors `principalEigVec (U m) hd` of `N` sensors. -/
noncomputable def eigSpacePhaseMatrix {N d : ℕ}
    (U : Fin N → Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) (m n : Fin N) : ℝ :=
  principalAngleMatrix (fun s ↦ principalEigVec (U s) hd) m n

/-- Definitional unfolding of `eigSpacePhaseMatrix`. -/
theorem eigSpacePhaseMatrix_def {N d : ℕ}
    (U : Fin N → Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) (m n : Fin N) :
    eigSpacePhaseMatrix U hd m n =
      principalAngle (principalEigVec (U m) hd) (principalEigVec (U n) hd) :=
  rfl

/-- Average pairwise principal eigenvector angle $\bar{\omega}_m = \frac{1}{N - 1} \sum_{n \neq m}
\omega_{(m,n)}$ of sensor `m` across an `N`-sensor network. -/
noncomputable def avgPrincipalAngle {N : ℕ} (Ω : Fin N → Fin N → ℝ) (m : Fin N) : ℝ :=
  (∑ n ∈ Finset.univ.erase m, Ω m n) / (((N - 1 : ℕ) : ℝ))

/-- Definitional unfolding of `avgPrincipalAngle`. -/
theorem avgPrincipalAngle_def {N : ℕ} (Ω : Fin N → Fin N → ℝ) (m : Fin N) :
    avgPrincipalAngle Ω m = (∑ n ∈ Finset.univ.erase m, Ω m n) / (((N - 1 : ℕ) : ℝ)) :=
  rfl

/-- Optimal $k$-sensor subset $\mathcal{S}_{\text{opt}}^k$ under the Eigen-space Phase criterion:
a subset of cardinality `k` minimizing the sum of average principal angles. -/
def IsMinAvgAngleSet {N : ℕ} (Ω : Fin N → Fin N → ℝ) (k : ℕ) (S : Finset (Fin N)) : Prop :=
  S.card = k ∧
    ∀ S' : Finset (Fin N), S'.card = k →
      ∑ m ∈ S, avgPrincipalAngle Ω m ≤ ∑ m ∈ S', avgPrincipalAngle Ω m

/-- Definitional unfolding of `IsMinAvgAngleSet`. -/
theorem isMinAvgAngleSet_def {N : ℕ} (Ω : Fin N → Fin N → ℝ) (k : ℕ) (S : Finset (Fin N)) :
    IsMinAvgAngleSet Ω k S ↔
      S.card = k ∧
        ∀ S' : Finset (Fin N), S'.card = k →
          ∑ m ∈ S, avgPrincipalAngle Ω m ≤ ∑ m ∈ S', avgPrincipalAngle Ω m :=
  Iff.rfl

/-- For every `k ≤ N`, there exists an optimal `k`-sensor subset `S` minimizing the total
average principal eigenvector angle. -/
theorem exists_isMinAvgAngleSet {N : ℕ} (Ω : Fin N → Fin N → ℝ) {k : ℕ} (hk : k ≤ N) :
    ∃ S : Finset (Fin N), IsMinAvgAngleSet Ω k S := by
  let pset := Finset.powersetCard k (Finset.univ : Finset (Fin N))
  have hne : pset.Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨S, hmem, hmin⟩ :=
    Finset.exists_min_image pset (fun T ↦ ∑ m ∈ T, avgPrincipalAngle Ω m) hne
  refine ⟨S, (Finset.mem_powersetCard.mp hmem).2, fun S' hS' ↦ ?_⟩
  exact hmin S' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S', hS'⟩)

/-- End-to-end Eigen-space Phase sensor selection from sample covariance matrices: given `N`
sensor observation matrices `X : Fin N → Matrix (Fin n) (Fin d) ℝ` (`0 < d`), each sample
covariance matrix `sampleCovMatrix (X m)` admits a sorted orthogonal eigendecomposition
`(lam m, U m)` and, for every `k ≤ N`, an optimal `k`-sensor subset `Sopt` minimizing total
average principal angle under `eigSpacePhaseMatrix U hd`. -/
theorem exists_isMinAvgAngleSet_of_eigSpace {N n d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin d) ℝ) (hd : 0 < d) {k : ℕ} (hk : k ≤ N) :
    ∃ (lam : Fin N → Fin d → ℝ) (U : Fin N → Matrix (Fin d) (Fin d) ℝ)
      (Sopt : Finset (Fin N)),
      (∀ m : Fin N, Matrix.IsSortedEigenDecomp (sampleCovMatrix (X m)) (lam m) (U m)) ∧
      IsMinAvgAngleSet (eigSpacePhaseMatrix U hd) k Sopt := by
  choose lam U heig using fun m : Fin N ↦
    (isHermitian_sampleCovMatrix (X m)).exists_isSortedEigenDecomp
  obtain ⟨Sopt, hopt⟩ := exists_isMinAvgAngleSet (eigSpacePhaseMatrix U hd) hk
  exact ⟨lam, U, Sopt, heig, hopt⟩

/-- Eigen-space Information Density $ID_{\text{angle}} = c / \bar{\omega}$ inversely proportional
to average principal angle. -/
noncomputable def eigenInfoDensity (c ωBar : ℝ) : ℝ :=
  c / ωBar

/-- Definitional unfolding of `eigenInfoDensity`. -/
theorem eigenInfoDensity_def (c ωBar : ℝ) :
    eigenInfoDensity c ωBar = c / ωBar :=
  rfl

/-- For any positive proportionality constant `c > 0`, `eigenInfoDensity c` is strictly antitone
on `(0, ∞)`: smaller average principal angle yields strictly higher Information Density. -/
theorem eigenInfoDensity_strictAntiOn {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (eigenInfoDensity c) (Set.Ioi 0) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  rw [eigenInfoDensity_def, eigenInfoDensity_def]
  exact div_lt_div_of_pos_left hc hω₁ hlt

/-- Positivity of `eigenInfoDensity c ωBar` when `0 < c` and `0 < ωBar`. -/
theorem eigenInfoDensity_pos {c ωBar : ℝ} (hc : 0 < c) (hω : 0 < ωBar) :
    0 < eigenInfoDensity c ωBar :=
  div_pos hc hω

/-- Concrete 3-sensor sample-covariance ensemble witness connecting `sampleCovMatrix`, sorted
eigendecompositions, `eigSpacePhaseMatrix`, `projectiveCosSim`, and `IsMinAvgAngleSet`: sensors `0`
and `1` share principal direction $e_0$ while sensor `2` has orthogonal principal direction $e_1$,
so `{0}` is an optimal 1-sensor subset (`IsMinAvgAngleSet`) and `{2}` is not. -/
theorem exists_three_sensor_cov_min_avg_angle_witness :
    ∃ (X : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ)
      (lam : Fin 3 → Fin 2 → ℝ)
      (U : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ m : Fin 3, Matrix.IsSortedEigenDecomp (sampleCovMatrix (X m)) (lam m) (U m)) ∧
      projectiveCosSim (principalEigVec (U 0) (by decide))
        (principalEigVec (U 1) (by decide)) = 1 ∧
      projectiveCosSim (principalEigVec (U 0) (by decide))
        (principalEigVec (U 2) (by decide)) = 0 ∧
      IsMinAvgAngleSet (eigSpacePhaseMatrix U (by decide)) 1 {0} ∧
      ¬ IsMinAvgAngleSet (eigSpacePhaseMatrix U (by decide)) 1 {2} := by
  let X₀ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![2, 0], ![-2, 0], ![1, 0], ![-1, 0]]
  let X₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![2, 0], ![-2, 0]]
  let X₂ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, -2], ![0, 1], ![0, -1]]
  let X : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ := ![X₀, X₁, X₂]
  let lam0 : Fin 2 → ℝ := ![10 / 3, 0]
  let lam : Fin 3 → Fin 2 → ℝ := ![lam0, lam0, lam0]
  let U₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let U : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![U₀, U₀, U₂]
  have hanti : Antitone lam0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam0] at hij ⊢; norm_num
  have hU₀_orth : U₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := Submonoid.one_mem _
  have hU₂_orth : U₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hcov₀ : sampleCovMatrix X₀ = U₀ * Matrix.diagonal lam0 * U₀ᵀ := by
    rw [sampleCovMatrix_eq_inv_sub_one_smul (by decide : 2 ≤ 4)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₀, U₀, lam0, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hcov₁ : sampleCovMatrix X₁ = U₀ * Matrix.diagonal lam0 * U₀ᵀ := by
    rw [sampleCovMatrix_eq_inv_sub_one_smul (by decide : 2 ≤ 4)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₁, U₀, lam0, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hcov₂ : sampleCovMatrix X₂ = U₂ * Matrix.diagonal lam0 * U₂ᵀ := by
    rw [sampleCovMatrix_eq_inv_sub_one_smul (by decide : 2 ≤ 4)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₂, U₂, lam0, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two]; norm_num
  have heig : ∀ m : Fin 3, Matrix.IsSortedEigenDecomp (sampleCovMatrix (X m)) (lam m) (U m) := by
    intro m
    fin_cases m
    · exact Matrix.isSortedEigenDecomp_iff.mpr ⟨hU₀_orth, hanti, hcov₀⟩
    · exact Matrix.isSortedEigenDecomp_iff.mpr ⟨hU₀_orth, hanti, hcov₁⟩
    · exact Matrix.isSortedEigenDecomp_iff.mpr ⟨hU₂_orth, hanti, hcov₂⟩
  have hv₀_ne : principalEigVec U₀ (by decide) ≠ 0 := principalEigVec_ne_zero hU₀_orth (by decide)
  have hv₂_ne : principalEigVec U₂ (by decide) ≠ 0 := principalEigVec_ne_zero hU₂_orth (by decide)
  have horth02 : inner ℝ (principalEigVec U₀ (by decide)) (principalEigVec U₂ (by decide)) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [principalEigVec_def, U₀, U₂, dotProduct, Fin.sum_univ_two]
  have hang02 : principalAngle (principalEigVec U₀ (by decide))
      (principalEigVec U₂ (by decide)) = Real.pi / 2 :=
    (principalAngle_eq_pi_div_two_iff hv₀_ne hv₂_ne).mpr horth02
  have hang20 : principalAngle (principalEigVec U₂ (by decide))
      (principalEigVec U₀ (by decide)) = Real.pi / 2 :=
    (principalAngle_comm _ _).trans hang02
  have hcosSim01 : projectiveCosSim (principalEigVec (U 0) (by decide))
      (principalEigVec (U 1) (by decide)) = 1 := by
    change projectiveCosSim (principalEigVec U₀ (by decide)) (principalEigVec U₀ (by decide)) = 1
    rw [projectiveCosSim_def, principalAngle_self hv₀_ne, Real.cos_zero, abs_one]
  have hcosSim02 : projectiveCosSim (principalEigVec (U 0) (by decide))
      (principalEigVec (U 2) (by decide)) = 0 := by
    change projectiveCosSim (principalEigVec U₀ (by decide)) (principalEigVec U₂ (by decide)) = 0
    rw [projectiveCosSim_def, hang02, Real.cos_pi_div_two, abs_zero]
  let Ω := eigSpacePhaseMatrix U (by decide)
  have havg0 : avgPrincipalAngle Ω 0 = Real.pi / 4 := by
    rw [avgPrincipalAngle_def]
    have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [herase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    change (principalAngle (principalEigVec U₀ (by decide)) (principalEigVec U₀ (by decide)) +
      principalAngle (principalEigVec U₀ (by decide)) (principalEigVec U₂ (by decide))) /
      ((2 : ℕ) : ℝ) = Real.pi / 4
    rw [principalAngle_self hv₀_ne, hang02]
    norm_num
    linarith
  have havg1 : avgPrincipalAngle Ω 1 = Real.pi / 4 := by
    rw [avgPrincipalAngle_def]
    have herase : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    rw [herase, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    change (principalAngle (principalEigVec U₀ (by decide)) (principalEigVec U₀ (by decide)) +
      principalAngle (principalEigVec U₀ (by decide)) (principalEigVec U₂ (by decide))) /
      ((2 : ℕ) : ℝ) = Real.pi / 4
    rw [principalAngle_self hv₀_ne, hang02]
    norm_num
    linarith
  have havg2 : avgPrincipalAngle Ω 2 = Real.pi / 2 := by
    rw [avgPrincipalAngle_def]
    have herase : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [herase, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    change (principalAngle (principalEigVec U₂ (by decide)) (principalEigVec U₀ (by decide)) +
      principalAngle (principalEigVec U₂ (by decide)) (principalEigVec U₀ (by decide))) /
      ((2 : ℕ) : ℝ) = Real.pi / 2
    rw [hang20]
    norm_num
  have hmin0 : IsMinAvgAngleSet Ω 1 {0} := by
    refine ⟨Finset.card_singleton 0, fun S' hS' ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hS'
    simp only [Finset.sum_singleton]
    fin_cases m <;> dsimp only
    · exact le_rfl
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, havg0, havg1]
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, havg0, havg2]
      linarith [Real.pi_pos]
  have hnot2 : ¬ IsMinAvgAngleSet Ω 1 {2} := by
    intro h
    have hle := h.2 {0} (Finset.card_singleton 0)
    simp only [Finset.sum_singleton] at hle
    rw [havg2, havg0] at hle
    linarith [Real.pi_pos]
  exact ⟨X, lam, U, heig, hcosSim01, hcosSim02, hmin0, hnot2⟩

end AngleRankingAndCorollary

/-! ### Compiled-Source Discrepancy Counterexamples -/

section ErrataWitnesses

/-- Discrepancy witness for the repeated-transpose covariance expression: there exists a
column-centered $2 \times 2$ real matrix `X` (`Matrix.centerCols X = X`) whose repeated-transpose
product `Xᵀ * Xᵀ` is not Hermitian (symmetric), whereas `sampleCovMatrix X` is Hermitian and
positive semidefinite. -/
theorem errata_eq5_transpose_mul_transpose_not_hermitian :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.centerCols X = X ∧
      ¬ (Xᵀ * Xᵀ).IsHermitian ∧
      (sampleCovMatrix X).IsHermitian ∧
      (sampleCovMatrix X).PosSemidef := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, -1]]
  have hcenter : Matrix.centerCols X = X := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Fin.sum_univ_two]
  have hnotHerm : ¬ (Xᵀ * Xᵀ).IsHermitian := by
    intro hherm
    have h10 := congrFun (congrFun hherm 1) 0
    simp [X, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two] at h10
  exact ⟨X, hcenter, hnotHerm, isHermitian_sampleCovMatrix X, posSemidef_sampleCovMatrix X⟩

/-- Discrepancy witness for the linear-independence remark in the variance-alignment proof:
minimizing the principal eigenvector angle to $\omega = 0$ selects collinear (linearly dependent)
unit eigenvectors (`u = v`, `¬ LinearIndependent ℝ ![u, v]`), whereas orthogonal unit eigenvectors
($\omega = \pi / 2$) are linearly independent. -/
theorem errata_thm1_min_angle_collinear_not_linearIndependent :
    ∃ (u v w : EuclideanSpace ℝ (Fin 2)),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      principalAngle u v = 0 ∧ ¬ LinearIndependent ℝ ![u, v] ∧
      principalAngle u w = Real.pi / 2 ∧ LinearIndependent ℝ ![u, w] := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, Fin.sum_univ_two]
    nlinarith [norm_nonneg u]
  have hw : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, Fin.sum_univ_two]
    nlinarith [norm_nonneg w]
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; norm_num at hw
  have hnot_li : ¬ LinearIndependent ℝ ![u, u] := by
    intro hli
    have heq := Fintype.linearIndependent_iff.mp hli ![1, -1] (by
      simp [Fin.sum_univ_two]) 0
    simp at heq
  have horth_uw : inner ℝ u w = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, w, dotProduct, Fin.sum_univ_two]
  have hli_uw : LinearIndependent ℝ ![u, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hg
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hg
    simp [u, w, Fin.sum_univ_two] at h0 h1
    intro i
    fin_cases i <;> assumption
  exact ⟨u, u, w, hu, hu, hw, principalAngle_self hu_ne, hnot_li,
    (principalAngle_eq_pi_div_two_iff hu_ne hw_ne).mpr horth_uw, hli_uw⟩

/-- Discrepancy witness for the unsigned cosine-similarity range claim: for anti-aligned unit
principal eigenvectors `u` and `v = -u` in `EuclideanSpace ℝ (Fin 2)`, $\cos(\omega_{(m,n)}) = -1 <
0$ (violating $0 \le \cos(\omega_{(m,n)}) \le 1$), whereas `projectiveCosSim u v = 1 ∈ [0, 1]`. -/
theorem errata_eq23_cos_angle_neg_of_anti_aligned :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ v = -u ∧
      Real.cos (principalAngle u v) < 0 ∧
      projectiveCosSim u v = 1 := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := -u
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, Fin.sum_univ_two]
    nlinarith [norm_nonneg u]
  have hv : ‖v‖ = 1 := by simp [v, hu]
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    norm_num at hu
  have hang : principalAngle u v = Real.pi := by
    dsimp [v]
    rw [principalAngle_def, InnerProductGeometry.angle_self_neg_of_ne_zero hu_ne]
  refine ⟨u, v, hu, hv, rfl, ?_, ?_⟩
  · rw [hang, Real.cos_pi]
    norm_num
  · rw [projectiveCosSim_def, hang, Real.cos_pi]
    norm_num

end ErrataWitnesses

end Papers.arxiv_2605_08180
