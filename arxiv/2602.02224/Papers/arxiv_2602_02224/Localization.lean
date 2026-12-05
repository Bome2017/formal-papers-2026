module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgi Ivanov, Narmeen Oozeer, Shivam
   Raval, Tasana Pejovic, Shriyash Upadhyay, Amir Abdullah, "Spectral Superposition: A Theory of
   Feature Geometry", arXiv:2602.02224 (v1), https://arxiv.org/abs/2602.02224. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2602_02224.OrbitScheme
public import Papers.arxiv_2602_02224.SpectralMeasure

/-!
# Spectral Localization, Tight-Frame Decomposition, Scheme Identification, and Perturbative Bounds

Leverage scores $\ell_i$, relative slack $\sigma_i$, spectral variance and $\mathrm{CV}_i$,
capacity-defect decomposition, spectral localization, projective linearity, tight-frame cluster
decomposition, association-scheme and simplex identification, perturbative tail-mass and Kantorovich
band bounds, near-saturation taxonomy, and `warmupWeightMatrix` non-vacuity (`arXiv:2602.02224v1`,
Section 4 and Appendices B.13–B.14).

## Main declarations
* `leverageScore`, `relativeSlack`, `spectralVariance`, `spectralCV`, `sum_leverageScore_eq_rank`,
  `featureDim_le_leverageScore`, `featureSpectralMeasure_eq_dirac_iff`,
  `featureDim_eq_leverageScore_iff`, `rank_sub_sum_featureDim_eq`, `full_rank_defect_eq`.
* `IsSpectrallyLocalized`, `spectral_localization`, `projective_linearity`, `featureCluster`,
  `clusterSubspace`, `clusterFrameMatrix`, `decomposition_into_tight_frames`,
  `spectral_identification_of_geometry`, `onesVec`, `onesSubspace`, `simplex_identification`.
* `delocalized_tail_mass_bound`, `eigenvector_residual_eq_spectralVariance`, `spectralCV_eq`,
  `spectralCV_eq_zero_iff`, `kantorovich_band_bound`, `near_saturation_taxonomy`,
  `warmupWeightMatrix_joint_nonvacuity`.

## Formalization Notes
None.
-/

@[expose] public noncomputable section
namespace Papers.arxiv_2602_02224
open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder ProbabilityTheory
private lemma toEuclideanLin_mul_apply {a b c : Type*} [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) (x : EuclideanSpace ℝ c) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by simp
private lemma inner_spectralProj_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {μ ν : ℝ} (h : μ ≠ ν) (x y : EuclideanSpace ℝ ι) :
    ⟪(spectralProj A μ).toEuclideanLin x, (spectralProj A ν).toEuclideanLin y⟫_ℝ = 0 := by
  rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_spectralProj A μ),
    ← toEuclideanLin_mul_apply, spectralProj_mul_of_ne A h, map_zero, LinearMap.zero_apply,
    inner_zero_right]
/-! ### Leverage Scores, Relative Slack, Spectral Variance, and Coefficient of Variation -/
section LeverageAndSlack
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
/-- Per-feature leverage score $\ell_i = W_i^\top F^+ W_i$ for $F = W W^\top$. -/
def leverageScore (W : Matrix m n ℝ) (i : n) : ℝ := ⟪Matrix.frameCol W i,
  (frameMatrix W).hermitianPseudoInverse.toEuclideanLin (Matrix.frameCol W i)⟫_ℝ
lemma leverageScore_def (W : Matrix m n ℝ) (i : n) : leverageScore W i = ⟪Matrix.frameCol W i,
    (frameMatrix W).hermitianPseudoInverse.toEuclideanLin (Matrix.frameCol W i)⟫_ℝ := rfl
/-- Relative capacity slack $\sigma_i = 1 - D_i / \ell_i$ of feature $i$. -/
def relativeSlack (W : Matrix m n ℝ) (i : n) : ℝ := 1 - featureDim W i / leverageScore W i
lemma relativeSlack_def (W : Matrix m n ℝ) (i : n) :
    relativeSlack W i = 1 - featureDim W i / leverageScore W i := rfl
/-- Every leverage score $\ell_i = W_i^\top F^+ W_i$ is nonnegative. -/
theorem leverageScore_nonneg (W : Matrix m n ℝ) (i : n) : 0 ≤ leverageScore W i := by
  rw [leverageScore_def, hermitianPseudoInverse_eq_sum_posEigenvalueFinset
    (posSemidef_frameMatrix W), map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_nonneg fun μ hμ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, inner_spectralProj_self]
  exact mul_nonneg (inv_nonneg.mpr (mem_posEigenvalueFinset_iff.mp hμ).2.le) (sq_nonneg _)
/-- Pointwise fractional-dimensionality upper bound $D_i \le \ell_i$ for every feature $i$. -/
theorem featureDim_le_leverageScore (W : Matrix m n ℝ) (i : n) :
    featureDim W i ≤ leverageScore W i := by
  classical
  by_cases hW : Matrix.frameCol W i = 0; · simpa [featureDim_def, hW] using leverageScore_nonneg W i
  have hcs := sq_inner_self_le (posSemidef_frameMatrix W) (frameCol_mem_range_frameMatrix W i)
  have hF : 0 < ⟪Matrix.frameCol W i, (frameMatrix W).toEuclideanLin (Matrix.frameCol W i)⟫_ℝ :=
    gramMatrix_sq_diag_eq_inner_frameMatrix W i ▸ gramMatrix_sq_diag_pos hW
  rw [featureDim_eq_gram_sq_div, gramMatrix_diag_eq_norm_sq,
    gramMatrix_sq_diag_eq_inner_frameMatrix, div_le_iff₀ hF, leverageScore_def]
  rw [real_inner_self_eq_norm_sq] at hcs; linarith
/-- Strict positivity $\ell_i > 0$ of the leverage score for any nonzero column $W_i \neq 0$. -/
theorem leverageScore_pos {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    0 < leverageScore W i := (featureDim_pos hW).trans_le (featureDim_le_leverageScore W i)
/-- Nonnegativity $\sigma_i \ge 0$ of relative slack for any nonzero column $W_i \neq 0$. -/
theorem relativeSlack_nonneg {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    0 ≤ relativeSlack W i :=
  sub_nonneg.mpr ((div_le_one (leverageScore_pos hW)).mpr (featureDim_le_leverageScore W i))
/-- Strict upper bound $\sigma_i < 1$ on relative slack for any nonzero column $W_i \neq 0$. -/
theorem relativeSlack_lt_one {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    relativeSlack W i < 1 := sub_lt_self _ (div_pos (featureDim_pos hW) (leverageScore_pos hW))
/-- Unconditional product identity $\ell_i \sigma_i = \ell_i - D_i$ for every feature $i$. -/
theorem leverageScore_mul_relativeSlack (W : Matrix m n ℝ) (i : n) :
    leverageScore W i * relativeSlack W i = leverageScore W i - featureDim W i := by
  by_cases hW : Matrix.frameCol W i = 0; · simp [leverageScore_def, featureDim_def, hW]
  rw [relativeSlack_def, mul_sub, mul_one, mul_div_cancel₀ _ (leverageScore_pos hW).ne']
/-- Relative slack vanishes for $W_i \neq 0$ if and only if $D_i = \ell_i$. -/
theorem relativeSlack_eq_zero_iff {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    relativeSlack W i = 0 ↔ featureDim W i = leverageScore W i := by
  rw [relativeSlack_def, sub_eq_zero, eq_comm, div_eq_one_iff_eq (leverageScore_pos hW).ne']
end LeverageAndSlack
section SpectralMomentsAndVariance
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
/-- Inverse-moment representation $\ell_i = \|W_i\|^2 \int \lambda^{-1} \, d\mu_i(\lambda)$. -/
theorem leverageScore_eq_norm_sq_mul_integral_inv (W : Matrix m n ℝ) (i : n) :
    leverageScore W i = ‖Matrix.frameCol W i‖ ^ 2 * ∫ x, x⁻¹ ∂(featureSpectralMeasure W i) := by
  by_cases hW : Matrix.frameCol W i = 0; · simp [leverageScore_def, hW]
  rw [integral_inv_featureSpectralMeasure hW, leverageScore_def,
    mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW))]
/-- Per-feature spectral variance $\mathrm{Var}_{\mu_i}(\lambda)$ under $\mu_i$. -/
def spectralVariance (W : Matrix m n ℝ) (i : n) : ℝ :=
  ProbabilityTheory.variance id (featureSpectralMeasure W i)
lemma spectralVariance_def (W : Matrix m n ℝ) (i : n) :
    spectralVariance W i = ProbabilityTheory.variance id (featureSpectralMeasure W i) := rfl
/-- Per-feature spectral CV $\mathrm{CV}_i = \sqrt{\mathrm{Var}_{\mu_i}(\lambda)} / \kappa_i$. -/
def spectralCV (W : Matrix m n ℝ) (i : n) : ℝ :=
  Real.sqrt (spectralVariance W i) / rayleighQuotient W i
lemma spectralCV_def (W : Matrix m n ℝ) (i : n) :
    spectralCV W i = Real.sqrt (spectralVariance W i) / rayleighQuotient W i := rfl
/-- Integral formula $\mathrm{Var}_{\mu_i}(\lambda) = \int (\lambda - \kappa_i)^2 \, d\mu_i$. -/
theorem spectralVariance_eq_integral {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    spectralVariance W i =
      ∫ lam, (lam - rayleighQuotient W i) ^ 2 ∂(featureSpectralMeasure W i) := by
  rw [spectralVariance_def, ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, rayleighQuotient_eq_integral hW]
/-- Residual identity $\|F W_i - \kappa_i W_i\|^2 / \|W_i\|^2 = \mathrm{Var}_{\mu_i}(\lambda)$. -/
theorem eigenvector_residual_eq_spectralVariance {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) : ‖(frameMatrix W).toEuclideanLin (Matrix.frameCol W i) -
      rayleighQuotient W i • Matrix.frameCol W i‖ ^ 2 / ‖Matrix.frameCol W i‖ ^ 2 =
        spectralVariance W i := by
  let F := frameMatrix W; let x := Matrix.frameCol W i; let κ := rayleighQuotient W i
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hW)
  have hdiff : F.toEuclideanLin x - κ • x =
      ∑ μ ∈ posEigenvalueFinset F, (μ - κ) • (spectralProj F μ).toEuclideanLin x := by
    have hfix := (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff
      (isHermitian_frameMatrix W) x).mpr (frameCol_mem_range_frameMatrix W i)
    rw [hermitianRangeProj_eq_sum_posEigenvalueFinset (posSemidef_frameMatrix W), map_sum,
      LinearMap.sum_apply] at hfix; change (frameMatrix W).toEuclideanLin x - κ • x = _
    conv_lhs => lhs; rw [eq_sum_posEigenvalueFinset_smul_spectralProj (posSemidef_frameMatrix W)]
    conv_lhs => rhs; rw [← hfix]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      ← Finset.sum_sub_distrib, sub_smul]; rfl
  have hnsq : ‖F.toEuclideanLin x - κ • x‖ ^ 2 =
      ∑ μ ∈ posEigenvalueFinset F, (μ - κ) ^ 2 * ‖(spectralProj F μ).toEuclideanLin x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hdiff, sum_inner]; refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single μ]
    · rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]; ring
    · intro ν _ hνμ; rw [inner_smul_left, inner_smul_right, inner_spectralProj_of_ne F hνμ.symm,
        mul_zero, mul_zero]
    · exact fun h ↦ absurd hμ h
  rw [spectralVariance_eq_integral hW, ← vectorSpectralMeasure_frameMatrix_frameCol,
    integral_vectorSpectralMeasure, hnsq, Finset.sum_div]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [vectorSpectralWeight_def]; field_simp [hnx]; ring
end SpectralMomentsAndVariance
/-! ### Capacity Budget, Pointwise Equality Characterizations, and Defect Decomposition -/
section DefectDecomposition
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
/-- Capacity budget identity $\sum_{i} \ell_i = \mathrm{rank}(W)$. -/
theorem sum_leverageScore_eq_rank (W : Matrix m n ℝ) :
    ∑ i : n, leverageScore W i = (W.rank : ℝ) := by
  let P := (frameMatrix W).hermitianPseudoInverse; let R := (frameMatrix W).hermitianRangeProj
  have hsum_tr : ∑ i : n, leverageScore W i = (P * frameMatrix W).trace := by
    have hterm : ∀ i : n, leverageScore W i = ∑ a : m, ∑ b : m, P a b * (W b i * W a i) :=
      fun i ↦ by simp only [leverageScore_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
                   Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.frameCol_apply,
                   Finset.sum_mul]
                 exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hterm]; rw [Finset.sum_comm, Matrix.trace]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; simp [Matrix.mul_apply, frameMatrix_def, Finset.mul_sum]
  have hPR : P * frameMatrix W = R := by dsimp only [P, R]; rw [Matrix.hermitianRangeProj_def,
    (Matrix.commute_hermitianPseudoInverse (frameMatrix W)).eq]
  have hproj : LinearMap.IsProj (LinearMap.range R.mulVecLin) R.mulVecLin :=
    ⟨LinearMap.mem_range_self _, fun _ ⟨w, hw⟩ ↦ by rw [← hw, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.hermitianRangeProj_mul_self]⟩
  have hrange : LinearMap.range R.mulVecLin = LinearMap.range (frameMatrix W).mulVecLin :=
    le_antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨P *ᵥ x, by
      simp [P, R, Matrix.hermitianRangeProj_def, Matrix.mulVec_mulVec]⟩)
      (by rintro _ ⟨x, rfl⟩; exact ⟨(frameMatrix W) *ᵥ x, by simp [R, Matrix.mulVec_mulVec,
        Matrix.hermitianRangeProj_mul_eq (isHermitian_frameMatrix W)]⟩)
  rw [hsum_tr, hPR, ← rank_frameMatrix_eq_rank W, Matrix.rank, ← hrange, ← hproj.trace,
    ← Matrix.trace_toLin'_eq]; rfl
/-- Exact capacity-defect identity $\mathrm{rank}(W) - \sum_i D_i = \sum_i (\ell_i - D_i)$. -/
theorem rank_sub_sum_featureDim_eq_sum_sub (W : Matrix m n ℝ) :
    (W.rank : ℝ) - ∑ i : n, featureDim W i = ∑ i : n, (leverageScore W i - featureDim W i) := by
  rw [Finset.sum_sub_distrib, sum_leverageScore_eq_rank]
/-- Slack-weighted defect identity $\mathrm{rank}(W) - \sum_i D_i = \sum_i \ell_i \sigma_i$. -/
theorem rank_sub_sum_featureDim_eq (W : Matrix m n ℝ) :
    (W.rank : ℝ) - ∑ i : n, featureDim W i = ∑ i : n, leverageScore W i * relativeSlack W i := by
  rw [rank_sub_sum_featureDim_eq_sum_sub]
  exact Finset.sum_congr rfl fun i _ ↦ (leverageScore_mul_relativeSlack W i).symm
/-- Full-row-rank specialization $|m| - \sum_i D_i = \sum_i \ell_i \sigma_i$. -/
theorem full_rank_defect_eq {W : Matrix m n ℝ} (hrank : W.rank = Fintype.card m) :
    (Fintype.card m : ℝ) - ∑ i : n, featureDim W i =
      ∑ i : n, leverageScore W i * relativeSlack W i := by rw [← hrank, rank_sub_sum_featureDim_eq]
/-- Projective linearity: $F W_i = \mu W_i$ ($W_i \neq 0$) gives $\mu > 0$, $\kappa_i = \mu$,
$D_i = \mu^{-1} \|W_i\|^2$. -/
theorem projective_linearity {W : Matrix m n ℝ} {i : n} {μ : ℝ} (hW : Matrix.frameCol W i ≠ 0)
    (heig : (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i) :
    0 < μ ∧ rayleighQuotient W i = μ ∧ featureDim W i = μ⁻¹ * ‖Matrix.frameCol W i‖ ^ 2 := by
  have hκ : rayleighQuotient W i = μ := by
    rw [rayleighQuotient_def, heig, inner_smul_right, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW))]
  exact ⟨hκ ▸ rayleighQuotient_pos hW, hκ,
    by rw [featureDim_eq_norm_sq_div_rayleighQuotient hW, hκ]⟩
private lemma mem_posEigenvalueFinset_of_eigenvector {W : Matrix m n ℝ} {i : n} {μ : ℝ}
    (hW : Matrix.frameCol W i ≠ 0)
    (heig : (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i) :
    μ ∈ posEigenvalueFinset (frameMatrix W) := by
  obtain ⟨u, hu⟩ := (mem_range_spectralProj_iff (isHermitian_frameMatrix W) μ
    (Matrix.frameCol W i)).mpr heig
  exact mem_posEigenvalueFinset_iff.mpr ⟨mem_eigenvalueFinset_iff.mp
    ((spectralProj_ne_zero_iff (isHermitian_frameMatrix W)).mp fun h0 ↦
      hW (by rw [h0, map_zero, LinearMap.zero_apply] at hu; exact hu.symm)),
    (projective_linearity hW heig).1⟩
/-- For $W_i \neq 0$, $D_i = \ell_i \iff \exists \mu \in \mathcal{E}_+(F),\; F W_i = \mu W_i$. -/
theorem featureDim_eq_leverageScore_iff_eigenvector {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) : featureDim W i = leverageScore W i ↔
      ∃ μ ∈ posEigenvalueFinset (frameMatrix W),
        (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i := by
  classical
  have hF : 0 < ⟪Matrix.frameCol W i, (frameMatrix W).toEuclideanLin (Matrix.frameCol W i)⟫_ℝ :=
    gramMatrix_sq_diag_eq_inner_frameMatrix W i ▸ gramMatrix_sq_diag_pos hW
  rw [featureDim_eq_gram_sq_div, gramMatrix_diag_eq_norm_sq,
    gramMatrix_sq_diag_eq_inner_frameMatrix, leverageScore_def, div_eq_iff hF.ne',
    ← real_inner_self_eq_norm_sq, mul_comm,
    sq_inner_self_eq_iff (posSemidef_frameMatrix W) (frameCol_mem_range_frameMatrix W i)]
  exact ⟨fun ⟨μ, heig⟩ ↦ ⟨μ, mem_posEigenvalueFinset_of_eigenvector hW heig, heig⟩,
    fun ⟨μ, _, heig⟩ ↦ ⟨μ, heig⟩⟩
end DefectDecomposition
section DiracAndMomentProduct
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
/-- For $W_i \neq 0$, $\mu_i = \delta_\mu$ holds if and only if $F W_i = \mu W_i$. -/
theorem featureSpectralMeasure_eq_dirac_iff {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) (μ : ℝ) : featureSpectralMeasure W i = Measure.dirac μ ↔
      (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i := by
  let F := frameMatrix W; let x := Matrix.frameCol W i; refine ⟨fun hdir ↦ ?_, fun heig ↦ ?_⟩
  · have hκ : rayleighQuotient W i = μ := by simp [rayleighQuotient_eq_integral hW, hdir]
    have hres := eigenvector_residual_eq_spectralVariance hW
    rw [spectralVariance_eq_integral hW, hdir, hκ, integral_dirac, sub_self, zero_pow two_ne_zero,
      div_eq_zero_iff, or_iff_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW)), sq_eq_zero_iff,
      norm_eq_zero, sub_eq_zero] at hres; exact hres
  · obtain ⟨u, hu⟩ := (mem_range_spectralProj_iff (isHermitian_frameMatrix W) μ x).mpr heig
    rw [← vectorSpectralMeasure_frameMatrix_frameCol, vectorSpectralMeasure_def,
      Finset.sum_eq_single μ]
    · have hfix : (spectralProj F μ).toEuclideanLin x = x := by
        rw [← hu, ← toEuclideanLin_mul_apply, spectralProj_mul_self]
      rw [vectorSpectralWeight_def, hfix, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW)),
        ENNReal.ofReal_one, one_smul]
    · intro ν _ hνμ; rw [vectorSpectralWeight_def, show (spectralProj F ν).toEuclideanLin x = 0 by
        rw [← hu, ← toEuclideanLin_mul_apply, spectralProj_mul_of_ne F hνμ, map_zero,
          LinearMap.zero_apply]]; simp
    · exact fun h ↦ absurd (mem_posEigenvalueFinset_of_eigenvector hW heig) h
/-- Moment-product characterization $\mathbb{E}_{\mu_i}[\lambda]\,\mathbb{E}_{\mu_i}[\lambda^{-1}]
= 1 \iff D_i = \ell_i$. -/
theorem integral_mul_integral_inv_eq_one_iff {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) :
    (∫ x, x ∂(featureSpectralMeasure W i)) * (∫ x, x⁻¹ ∂(featureSpectralMeasure W i)) = 1 ↔
      featureDim W i = leverageScore W i := by
  have hnx : ‖Matrix.frameCol W i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hW)
  have hE1 : 0 < ∫ x, x ∂(featureSpectralMeasure W i) :=
    rayleighQuotient_eq_integral hW ▸ rayleighQuotient_pos hW
  rw [featureDim_eq_norm_sq_div_integral hW, leverageScore_eq_norm_sq_mul_integral_inv,
    div_eq_iff hE1.ne']; exact ⟨fun h ↦ by linear_combination -‖Matrix.frameCol W i‖ ^ 2 * h,
    fun h ↦ mul_left_cancel₀ hnx (by linear_combination -h)⟩
/-- For $W_i \neq 0$, $D_i = \ell_i \iff \exists \mu \in \mathcal{E}_+(F),\; \mu_i = \delta_\mu$. -/
theorem featureDim_eq_leverageScore_iff {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    featureDim W i = leverageScore W i ↔ ∃ μ ∈ posEigenvalueFinset (frameMatrix W),
      featureSpectralMeasure W i = Measure.dirac μ := by
  rw [featureDim_eq_leverageScore_iff_eigenvector hW]
  exact exists_congr fun μ ↦ and_congr_right fun _ ↦ (featureSpectralMeasure_eq_dirac_iff hW μ).symm
end DiracAndMomentProduct
section CyclicBridge
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
private lemma inner_toLp_vectorSpectralMeasure (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m)
    (f g : ℝ → ℝ) : ⟪(memLp_two_vectorSpectralMeasure F x f).toLp f,
      (memLp_two_vectorSpectralMeasure F x g).toLp g⟫_ℝ =
      ∑ μ ∈ posEigenvalueFinset F, vectorSpectralWeight F x μ * (f μ * g μ) := by
  rw [L2.inner_def, ← integral_vectorSpectralMeasure]; refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_two_vectorSpectralMeasure F x f),
    MemLp.coeFn_toLp (memLp_two_vectorSpectralMeasure F x g)] with lam hf hg
  change ((memLp_two_vectorSpectralMeasure F x g).toLp g : ℝ → ℝ) lam *
    ((memLp_two_vectorSpectralMeasure F x f).toLp f : ℝ → ℝ) lam = f lam * g lam
  rw [hf, hg, mul_comm]
/-- Cyclic-isometry and $L^2(\mu_i)$ Cauchy--Schwarz bridge for $F^{1/2} W_i$ and $F^{+/2} W_i$. -/
theorem cyclicIsometry_rpow_half_and_moment_product {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) : let F := frameMatrix W; let x := Matrix.frameCol W i
    let U := cyclicIsometry (posSemidef_frameMatrix W) (frameCol_mem_range_frameMatrix W i) hW
    let hu := memLp_two_vectorSpectralMeasure F x Real.sqrt
    let hv := memLp_two_vectorSpectralMeasure F x (fun lam ↦ lam ^ (-1 / 2 : ℝ))
    (U (hu.toLp Real.sqrt) : EuclideanSpace ℝ m) =
        ‖x‖⁻¹ • (Matrix.posSemidefRpow (1 / 2) F).toEuclideanLin x ∧
      (U (hv.toLp (fun lam ↦ lam ^ (-1 / 2 : ℝ))) : EuclideanSpace ℝ m) =
        ‖x‖⁻¹ • (Matrix.posSemidefRpow (-1 / 2) F).toEuclideanLin x ∧
      (featureDim W i = leverageScore W i ↔ ∃ c : ℝ, (hu.toLp Real.sqrt : ℝ → ℝ)
        =ᵐ[vectorSpectralMeasure F x] c • (hv.toLp (fun lam ↦ lam ^ (-1 / 2 : ℝ)) : ℝ → ℝ)) := by
  classical
  intro F x U hu hv
  have hposF := posSemidef_frameMatrix W; have hrange := frameCol_mem_range_frameMatrix W i
  have hrpow : ∀ (p : ℝ) (f : ℝ → ℝ) (hf : MemLp f 2 (vectorSpectralMeasure F x)),
      (∀ μ > 0, f μ = μ ^ p) → (U (hf.toLp f) : EuclideanSpace ℝ m) =
        ‖x‖⁻¹ • (Matrix.posSemidefRpow p F).toEuclideanLin x := fun p f hf hfp ↦ by
    rw [coe_cyclicIsometry_toLp hposF hrange hW f hf, Matrix.posSemidefRpow_def,
      cfc_eq_sum_posEigenvalueFinset_smul_spectralProj hposF _ (by simp), map_sum,
      LinearMap.sum_apply]; congr 1; refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hμ0 := (mem_posEigenvalueFinset_iff.mp hμ).2; simp [hμ0.ne', hfp μ hμ0]; rfl
  refine ⟨hrpow (1 / 2) _ hu fun μ _ ↦ Real.sqrt_eq_rpow μ, hrpow (-1 / 2) _ hv fun _ _ ↦ rfl, ?_⟩
  let u := hu.toLp Real.sqrt; let v := hv.toLp (fun lam ↦ lam ^ (-1 / 2 : ℝ))
  have hinner : ⟪u, v⟫_ℝ = 1 := by
    rw [inner_toLp_vectorSpectralMeasure, Finset.sum_congr rfl fun μ hμ ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (mem_posEigenvalueFinset_iff.mp hμ).2,
        show (1 / 2 : ℝ) + (-1 / 2) = 0 by ring, Real.rpow_zero, mul_one]]
    exact sum_vectorSpectralWeight_eq_one hposF hrange hW
  have hu_n : ‖u‖ ^ 2 = ∫ lam, lam ∂(featureSpectralMeasure W i) := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_vectorSpectralMeasure,
      ← vectorSpectralMeasure_frameMatrix_frameCol, integral_vectorSpectralMeasure]
    exact Finset.sum_congr rfl fun μ hμ ↦ by
      rw [← sq, Real.sq_sqrt (mem_posEigenvalueFinset_iff.mp hμ).2.le]
  have hv_n : ‖v‖ ^ 2 = ∫ lam, lam⁻¹ ∂(featureSpectralMeasure W i) := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_vectorSpectralMeasure,
      ← vectorSpectralMeasure_frameMatrix_frameCol, integral_vectorSpectralMeasure]
    exact Finset.sum_congr rfl fun μ hμ ↦ by
      rw [← Real.rpow_add (mem_posEigenvalueFinset_iff.mp hμ).2,
        show (-1 / 2 : ℝ) + (-1 / 2) = -1 by ring, Real.rpow_neg_one]
  have hv_pos : 0 < ‖v‖ := by
    nlinarith [norm_nonneg v, show 0 < ‖v‖ ^ 2 from by
      rw [hv_n, integral_inv_featureSpectralMeasure hW, ← leverageScore_def]
      exact div_pos (leverageScore_pos hW) (pow_pos (norm_pos_iff.mpr hW) 2)]
  have hcs := sq_abs_inner_Lp_eq_iff_ae_eq (u := u) hv_pos
  rwa [hinner, abs_one, one_pow, hu_n, hv_n, eq_comm,
    integral_mul_integral_inv_eq_one_iff hW] at hcs
end CyclicBridge
/-! ### Spectral Localization, Projective Linearity, and Tight-Frame Cluster Decomposition -/
section SpectralLocalization
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
/-- Every column $W_i$ satisfies $\mu_i = \delta_\mu$ and $F W_i = \mu W_i$ ($\mu > 0$). -/
def IsSpectrallyLocalized (W : Matrix m n ℝ) : Prop := ∀ i : n,
  ∃ μ ∈ posEigenvalueFinset (frameMatrix W), featureSpectralMeasure W i = Measure.dirac μ ∧
    (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i
lemma isSpectrallyLocalized_def (W : Matrix m n ℝ) : IsSpectrallyLocalized W = (∀ i : n,
    ∃ μ ∈ posEigenvalueFinset (frameMatrix W), featureSpectralMeasure W i = Measure.dirac μ ∧
      (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i) := rfl
/-- Capacity saturation $\sum_i D_i = \mathrm{rank}(W)$ for nonzero columns forces localization. -/
theorem spectral_localization {W : Matrix m n ℝ} (hW : ∀ i : n, Matrix.frameCol W i ≠ 0)
    (hsat : ∑ i : n, featureDim W i = (W.rank : ℝ)) : IsSpectrallyLocalized W := by
  have hzero : ∑ i : n, (leverageScore W i - featureDim W i) = 0 := by
    rw [← rank_sub_sum_featureDim_eq_sum_sub, hsat, sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.mpr (featureDim_le_leverageScore W i)).mp hzero
  intro i; obtain ⟨μ, hμ, hdir⟩ := (featureDim_eq_leverageScore_iff (hW i)).mp
    (sub_eq_zero.mp (hall i (Finset.mem_univ i))).symm
  exact ⟨μ, hμ, hdir, (featureSpectralMeasure_eq_dirac_iff (hW i) μ).mp hdir⟩
/-- Full-row-rank specialization of `spectral_localization` when $\mathrm{rank}(W) = |m|$. -/
theorem spectral_localization_of_full_rank {W : Matrix m n ℝ}
    (hW : ∀ i : n, Matrix.frameCol W i ≠ 0) (hrank : W.rank = Fintype.card m)
    (hsat : ∑ i : n, featureDim W i = (Fintype.card m : ℝ)) : IsSpectrallyLocalized W :=
  spectral_localization hW (by rw [hrank, hsat])
/-- Under localization, $\kappa_i = \mu$ and $D_i = \mu^{-1} \|W_i\|^2$ for nonzero columns. -/
theorem IsSpectrallyLocalized.projective_linearity {W : Matrix m n ℝ}
    (hW : ∀ i : n, Matrix.frameCol W i ≠ 0) (hloc : IsSpectrallyLocalized W) (i : n) :
    ∃ μ ∈ posEigenvalueFinset (frameMatrix W),
      (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i ∧
        rayleighQuotient W i = μ ∧ featureDim W i = μ⁻¹ * ‖Matrix.frameCol W i‖ ^ 2 := by
  obtain ⟨μ, hμ, _, heig⟩ := hloc i
  obtain ⟨_, hκ, hD⟩ := Papers.arxiv_2602_02224.projective_linearity (hW i) heig
  exact ⟨μ, hμ, heig, hκ, hD⟩
end SpectralLocalization
section ClusterDefs
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
/-- Feature index cluster $C_\mu = \{i \mid F W_i = \mu W_i\}$ associated to scalar $\mu$. -/
def featureCluster (W : Matrix m n ℝ) (μ : ℝ) : Finset n := Finset.univ.filter
  fun i ↦ (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i
lemma featureCluster_def (W : Matrix m n ℝ) (μ : ℝ) : featureCluster W μ = Finset.univ.filter
    fun i ↦ (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i := rfl
@[simp, grind =] lemma mem_featureCluster_iff {W : Matrix m n ℝ} {μ : ℝ} {i : n} :
    i ∈ featureCluster W μ ↔
      (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i := by
  simp [featureCluster_def]
/-- Activation-space subspace $V_\mu = \mathrm{span}\{W_i \mid i \in C_\mu\}$ of a cluster. -/
def clusterSubspace (W : Matrix m n ℝ) (μ : ℝ) : Submodule ℝ (EuclideanSpace ℝ m) :=
  Submodule.span ℝ ((Matrix.frameCol W) '' (featureCluster W μ : Set n))
lemma clusterSubspace_def (W : Matrix m n ℝ) (μ : ℝ) : clusterSubspace W μ =
    Submodule.span ℝ ((Matrix.frameCol W) '' (featureCluster W μ : Set n)) := rfl
/-- Local frame matrix $F_\mu = \sum_{i \in C_\mu} W_i W_i^\top$ of a feature cluster $C_\mu$. -/
def clusterFrameMatrix (W : Matrix m n ℝ) (μ : ℝ) : Matrix m m ℝ :=
  ∑ i ∈ featureCluster W μ, Matrix.vecMulVec (fun a ↦ W a i) (fun a ↦ W a i)
lemma clusterFrameMatrix_def (W : Matrix m n ℝ) (μ : ℝ) : clusterFrameMatrix W μ =
    ∑ i ∈ featureCluster W μ, Matrix.vecMulVec (fun a ↦ W a i) (fun a ↦ W a i) := rfl
private lemma toEuclideanLin_clusterFrameMatrix_apply (W : Matrix m n ℝ) (μ : ℝ)
    (v : EuclideanSpace ℝ m) : (clusterFrameMatrix W μ).toEuclideanLin v =
      ∑ i ∈ featureCluster W μ, ⟪Matrix.frameCol W i, v⟫_ℝ • Matrix.frameCol W i := by
  refine PiLp.ext fun a ↦ ?_; simp only [clusterFrameMatrix_def, map_sum, LinearMap.sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.frameCol_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma clusterSubspace_le_range_spectralProj (W : Matrix m n ℝ) (μ : ℝ) :
    clusterSubspace W μ ≤ LinearMap.range (spectralProj (frameMatrix W) μ).toEuclideanLin := by
  rw [clusterSubspace_def, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
  exact (mem_range_spectralProj_iff (isHermitian_frameMatrix W) μ (Matrix.frameCol W i)).mpr
    (mem_featureCluster_iff.mp (Finset.mem_coe.mp hi))
/-- Cluster subspaces corresponding to distinct scalars $\mu \neq \nu$ are pairwise orthogonal. -/
theorem orthogonal_clusterSubspace (W : Matrix m n ℝ) {μ ν : ℝ} (h : μ ≠ ν) :
    Submodule.IsOrtho (clusterSubspace W μ) (clusterSubspace W ν) := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
  obtain ⟨x, rfl⟩ := clusterSubspace_le_range_spectralProj W μ hu
  obtain ⟨y, rfl⟩ := clusterSubspace_le_range_spectralProj W ν hv
  exact inner_spectralProj_of_ne (frameMatrix W) h x y
end ClusterDefs
section TightFrameDecomposition
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
/-- Theorem 3: cluster partition, projector alignment, tight frames. -/
theorem decomposition_into_tight_frames {W : Matrix m n ℝ}
    (hW : ∀ i : n, Matrix.frameCol W i ≠ 0) (hloc : IsSpectrallyLocalized W) :
    (∀ i : n, ∃! μ, μ ∈ posEigenvalueFinset (frameMatrix W) ∧ i ∈ featureCluster W μ) ∧
    (∀ μ ∈ posEigenvalueFinset (frameMatrix W), (featureCluster W μ).Nonempty) ∧
    (∀ μ ∈ posEigenvalueFinset (frameMatrix W),
      clusterSubspace W μ = LinearMap.range (spectralProj (frameMatrix W) μ).toEuclideanLin ∧
      (spectralProj (frameMatrix W) μ).toEuclideanLin = (clusterSubspace W μ).starProjection) ∧
    (∀ ⦃μ ν : ℝ⦄, μ ≠ ν → Submodule.IsOrtho (clusterSubspace W μ) (clusterSubspace W ν)) ∧
    frameMatrix W = ∑ μ ∈ posEigenvalueFinset (frameMatrix W), μ • spectralProj (frameMatrix W) μ ∧
    (∀ μ ∈ posEigenvalueFinset (frameMatrix W),
      clusterFrameMatrix W μ = μ • spectralProj (frameMatrix W) μ ∧
      (∀ v ∈ clusterSubspace W μ, (clusterFrameMatrix W μ).toEuclideanLin v = μ • v) ∧
      InnerProductSpace.IsTightFrame ℝ (fun i : featureCluster W μ ↦
        (clusterSubspace W μ).orthogonalProjectionOnto (Matrix.frameCol W i.1)) μ) := by
  let F := frameMatrix W
  have huniq : ∀ {μ ν : ℝ} {i : n}, i ∈ featureCluster W μ → i ∈ featureCluster W ν → μ = ν :=
    fun hμ hν ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, ← mem_featureCluster_iff.mp hμ, ← mem_featureCluster_iff.mp hν,
        sub_self])).resolve_right (hW _))
  have hpart : ∀ i : n, ∃! μ, μ ∈ posEigenvalueFinset F ∧ i ∈ featureCluster W μ := fun i ↦
    let ⟨μ, hμ, _, heig⟩ := hloc i; ⟨μ, ⟨hμ, mem_featureCluster_iff.mpr heig⟩,
      fun _ ⟨_, hν⟩ ↦ huniq hν (mem_featureCluster_iff.mpr heig)⟩
  have hproj_col : ∀ (μ : ℝ) (i : n), (spectralProj F μ).toEuclideanLin (Matrix.frameCol W i) =
      if i ∈ featureCluster W μ then Matrix.frameCol W i else 0 := fun μ i ↦ by
    obtain ⟨ν, ⟨_, hν⟩, _⟩ := hpart i
    obtain ⟨u, hu⟩ := (mem_range_spectralProj_iff (isHermitian_frameMatrix W) ν
      (Matrix.frameCol W i)).mpr (mem_featureCluster_iff.mp hν); by_cases hμν : ν = μ
    · subst hμν; simp only [hν, ↓reduceIte]
      rw [← hu, ← toEuclideanLin_mul_apply, spectralProj_mul_self]
    · simp only [show i ∉ featureCluster W μ from fun hi ↦ hμν (huniq hν hi), ↓reduceIte]
      rw [← hu, ← toEuclideanLin_mul_apply, spectralProj_mul_of_ne F (Ne.symm hμν), map_zero,
        LinearMap.zero_apply]
  have hsub_eq : ∀ μ ∈ posEigenvalueFinset F,
      clusterSubspace W μ = LinearMap.range (spectralProj F μ).toEuclideanLin := fun μ hμ ↦ by
    refine le_antisymm (clusterSubspace_le_range_spectralProj W μ) fun v hv ↦ ?_
    have heig_v := (mem_range_spectralProj_iff (isHermitian_frameMatrix W) μ v).mp hv
    have hv_fix : (spectralProj F μ).toEuclideanLin v = v := by
      rcases hv with ⟨u, rfl⟩; rw [← toEuclideanLin_mul_apply, spectralProj_mul_self]
    obtain ⟨c, hc⟩ : v ∈ LinearMap.range W.toEuclideanLin := by
      rw [← range_frameMatrix_eq_range]; exact ⟨μ⁻¹ • v, by rw [map_smul, heig_v, smul_smul,
        inv_mul_cancel₀ (mem_posEigenvalueFinset_iff.mp hμ).2.ne', one_smul]⟩
    rw [← hv_fix, ← hc, show W.toEuclideanLin c = ∑ i : n, c i • Matrix.frameCol W i by
      ext a; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, mul_comm],
      map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, hproj_col μ i]; by_cases hi : i ∈ featureCluster W μ
    · simp only [hi, ↓reduceIte]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
    · simp [hi]
  refine ⟨hpart, fun μ hμ ↦ ?_, fun μ hμ ↦ ⟨hsub_eq μ hμ, ?_⟩,
    fun _ _ h ↦ orthogonal_clusterSubspace W h,
    eq_sum_posEigenvalueFinset_smul_spectralProj (posSemidef_frameMatrix W), fun μ hμ ↦ ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hbot : LinearMap.range (spectralProj F μ).toEuclideanLin = ⊥ := by
      rw [← hsub_eq μ hμ, clusterSubspace_def, hemp]; simp
    exact (spectralProj_ne_zero_iff (isHermitian_frameMatrix W)).mpr
      (mem_eigenvalueFinset_iff.mpr (mem_posEigenvalueFinset_iff.mp hμ).1)
      (Matrix.toEuclideanLin.injective (by simpa using LinearMap.range_eq_bot.mp hbot))
  · exact (show (spectralProj F μ).toEuclideanLin.IsSymmetricProjection from ⟨LinearMap.ext fun x ↦
      by change (spectralProj F μ).toEuclideanLin ((spectralProj F μ).toEuclideanLin x) = _
         rw [← toEuclideanLin_mul_apply, spectralProj_mul_self],
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_spectralProj F μ)⟩).ext
      (Submodule.isSymmetricProjection_starProjection _) (by simpa using (hsub_eq μ hμ).symm)
  · have hmat : clusterFrameMatrix W μ = μ • spectralProj F μ := by
      apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
      have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_spectralProj F μ)
      have hterm : ∀ i : n, ⟪Matrix.frameCol W i, (spectralProj F μ).toEuclideanLin x⟫_ℝ •
          Matrix.frameCol W i = if i ∈ featureCluster W μ then
            ⟪Matrix.frameCol W i, x⟫_ℝ • Matrix.frameCol W i else 0 := fun i ↦ by
        rw [← hsym, hproj_col μ i]; by_cases hi : i ∈ featureCluster W μ <;> simp [hi]
      calc (clusterFrameMatrix W μ).toEuclideanLin x
          = ∑ i : n, ⟪Matrix.frameCol W i, (spectralProj F μ).toEuclideanLin x⟫_ℝ •
              Matrix.frameCol W i := by rw [toEuclideanLin_clusterFrameMatrix_apply]
                                        simp_rw [hterm, ← Finset.sum_filter,
                                          Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = (μ • spectralProj F μ).toEuclideanLin x := by
            rw [← TauCeti.frameOperator_apply, ← toEuclideanLin_frameMatrix,
              ← toEuclideanLin_mul_apply, mul_spectralProj (isHermitian_frameMatrix W) μ]
    have hact : ∀ v ∈ clusterSubspace W μ, (clusterFrameMatrix W μ).toEuclideanLin v = μ • v := by
      intro v hv; rw [hsub_eq μ hμ] at hv; rcases hv with ⟨u, rfl⟩
      rw [hmat, map_smul, LinearMap.smul_apply, ← toEuclideanLin_mul_apply, spectralProj_mul_self]
    refine ⟨hmat, hact, ?_⟩
    rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
    refine ⟨(mem_posEigenvalueFinset_iff.mp hμ).2, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    have htsum : (∑' i : featureCluster W μ,
        ‖⟪(clusterSubspace W μ).orthogonalProjectionOnto (Matrix.frameCol W i.1), x⟫_ℝ‖ ^ 2) =
        μ * ‖x‖ ^ 2 := by
      have hterm : ∀ i : featureCluster W μ,
          ‖⟪(clusterSubspace W μ).orthogonalProjectionOnto (Matrix.frameCol W i.1), x⟫_ℝ‖ ^ 2 =
            ⟪Matrix.frameCol W i.1, (x : EuclideanSpace ℝ m)⟫_ℝ ^ 2 := fun i ↦ by
        have hcoe : (clusterSubspace W μ).starProjection (Matrix.frameCol W i.1) =
            Matrix.frameCol W i.1 := Submodule.starProjection_eq_self_iff.mpr
          (Submodule.subset_span ⟨i.1, Finset.mem_coe.mpr i.2, rfl⟩)
        rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply, hcoe,
          Real.norm_eq_abs, sq_abs]
      rw [tsum_fintype]; simp_rw [hterm]; rw [Finset.sum_coe_sort (featureCluster W μ)
        (fun j ↦ ⟪Matrix.frameCol W j, (x : EuclideanSpace ℝ m)⟫_ℝ ^ 2)]
      calc ∑ j ∈ featureCluster W μ, ⟪Matrix.frameCol W j, (x : EuclideanSpace ℝ m)⟫_ℝ ^ 2
          = ⟪(clusterFrameMatrix W μ).toEuclideanLin x.1, x.1⟫_ℝ := by
            rw [toEuclideanLin_clusterFrameMatrix_apply, sum_inner]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [inner_smul_left, conj_trivial, sq]
        _ = μ * ‖x‖ ^ 2 := by
            rw [hact x.1 x.2, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]; rfl
    exact ⟨htsum.ge, htsum.le⟩
end TightFrameDecomposition

/-! ### Association-Scheme and Regular-Simplex Spectral Identification -/
section AssociationSchemeIdentification
variable {Ω I J : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J] [DecidableEq J]
/-- Theorem 4: Bose--Mesner span iff stratum-scalar. -/
theorem spectral_identification_of_geometry {i₀ : I} {A : I → Matrix Ω Ω ℝ} {e₀ : J}
    {E : J → Matrix Ω Ω ℂ} (hA : IsRealSymmAssociationScheme i₀ A)
    (hE : hA.toComplex.1.IsPrimitiveIdempotentBasis e₀ E) (M_k : Matrix Ω Ω ℝ) :
    (M_k ∈ Submodule.span ℝ (Set.range A) ↔ ∀ e : J, ∃ θ : ℝ,
      ∀ v ∈ stratumSubspace (realStratumProj E) e, M_k.toEuclideanLin v = θ • v) ∧
    (M_k ∈ Submodule.span ℝ (Set.range A) →
      ∃! θ : J → ℝ, M_k = ∑ e : J, θ e • realStratumProj E e) := by
  let S := realStratumProj E
  have hexp : (∀ e : J, ∃ θ : ℝ, ∀ v ∈ stratumSubspace S e, M_k.toEuclideanLin v = θ • v) →
      ∃ θ : J → ℝ, M_k = ∑ e : J, θ e • S e := fun hscal ↦ by
    refine ⟨fun e ↦ Classical.choose (hscal e), Matrix.toEuclideanLin.injective
      (LinearMap.ext fun x ↦ ?_)⟩
    have hx : x = ∑ e : J, (S e).toEuclideanLin x := by
      simpa [map_sum, S] using
        congrArg (fun N : Matrix Ω Ω ℝ ↦ N.toEuclideanLin x) (sum_realStratumProj hA hE).symm
    conv_lhs => rw [hx, map_sum]
    rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Classical.choose_spec (hscal e) _ ⟨x, rfl⟩, map_smul, LinearMap.smul_apply]
  have hfwd : M_k ∈ Submodule.span ℝ (Set.range A) →
      ∀ e : J, ∃ θ : ℝ, ∀ v ∈ stratumSubspace S e, M_k.toEuclideanLin v = θ • v :=
    fun hM e ↦ let ⟨θ, _, hact⟩ := stratumSubspace_le_eigenspace hA hE hM e; ⟨θ, hact⟩
  refine ⟨⟨hfwd, fun hscal ↦ ?_⟩, fun hM ↦ ?_⟩
  · obtain ⟨θ, rfl⟩ := hexp hscal; refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ ?_
    dsimp only [S]; rw [realStratumProj_eq_sum_schemeDualMatrix hA hE e]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨θ, hθ⟩ := hexp (hfwd hM); refine ⟨θ, hθ, fun η hη ↦ funext fun f ↦ ?_⟩
    have hmul : (∑ e : J, η e • S e) * S f = (∑ e : J, θ e • S e) * S f := by rw [← hη, ← hθ]
    have hsimp : ∀ c : J → ℝ, (∑ e : J, c e • S e) * S f = c f • S f := fun c ↦ by
      rw [Finset.sum_mul, Finset.sum_eq_single f]
      · dsimp only [S]; rw [Matrix.smul_mul, realStratumProj_mul hA hE f f]; simp
      · intro e _ hef; dsimp only [S]; rw [Matrix.smul_mul, realStratumProj_mul hA hE e f]
        simp [hef]
      · exact fun h ↦ (h (Finset.mem_univ f)).elim
    rw [hsimp η, hsimp θ] at hmul; have htr := congrArg Matrix.trace hmul
    rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr
    exact mul_right_cancel₀ (trace_realStratumProj_pos hA hE f).ne' htr
/-- Specialization of `spectral_identification_of_geometry` to $M_k = W_C^\top W_C$. -/
theorem spectral_identification_of_gramMatrix {m : Type*} [Fintype m] {i₀ : I}
    {A : I → Matrix Ω Ω ℝ} {e₀ : J} {E : J → Matrix Ω Ω ℂ} (hA : IsRealSymmAssociationScheme i₀ A)
    (hE : hA.toComplex.1.IsPrimitiveIdempotentBasis e₀ E) (W_C : Matrix m Ω ℝ) :
    (gramMatrix W_C ∈ Submodule.span ℝ (Set.range A) ↔ ∀ e : J, ∃ θ : ℝ,
      ∀ v ∈ stratumSubspace (realStratumProj E) e, (gramMatrix W_C).toEuclideanLin v = θ • v) ∧
    (gramMatrix W_C ∈ Submodule.span ℝ (Set.range A) →
      ∃! θ : J → ℝ, gramMatrix W_C = ∑ e : J, θ e • realStratumProj E e) :=
  spectral_identification_of_geometry hA hE (gramMatrix W_C)
end AssociationSchemeIdentification
/-- All-ones vector $\mathbf{1} \in \mathbb{R}^\Omega$ in `EuclideanSpace ℝ Ω`. -/
def onesVec (Ω : Type*) : EuclideanSpace ℝ Ω := WithLp.toLp 2 (fun _ : Ω ↦ (1 : ℝ))
lemma onesVec_def (Ω : Type*) : onesVec Ω = WithLp.toLp 2 (fun _ : Ω ↦ (1 : ℝ)) := rfl
@[simp, grind =] lemma onesVec_apply (Ω : Type*) (i : Ω) : onesVec Ω i = 1 := rfl
/-- Constant-vector subspace $W_0 = \mathrm{span}(\mathbf{1}) \le \mathbb{R}^\Omega$. -/
def onesSubspace (Ω : Type*) : Submodule ℝ (EuclideanSpace ℝ Ω) := ℝ ∙ onesVec Ω
lemma onesSubspace_def (Ω : Type*) : onesSubspace Ω = ℝ ∙ onesVec Ω := rfl
section SimplexHelpers
variable {Ω : Type*} [Fintype Ω]
private lemma inner_onesVec_self : ⟪onesVec Ω, onesVec Ω⟫_ℝ = (Fintype.card Ω : ℝ) := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]; simp
private lemma mem_orthogonal_onesSubspace_iff (v : EuclideanSpace ℝ Ω) :
    v ∈ (onesSubspace Ω)ᗮ ↔ ⟪onesVec Ω, v⟫_ℝ = 0 := by
  rw [onesSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
end SimplexHelpers
section SimplexIdentification
variable {m Ω : Type*} [Fintype m] [Fintype Ω] [DecidableEq Ω]
private lemma toEuclideanLin_allOnes_apply (v : EuclideanSpace ℝ Ω) :
    (AssociationScheme.allOnes Ω ℝ).toEuclideanLin v = ⟪onesVec Ω, v⟫_ℝ • onesVec Ω := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, AssociationScheme.allOnes_apply,
    PiLp.inner_apply]
private lemma simplexStratumProj_one_apply_eq_zero_iff (hp : 2 ≤ Fintype.card Ω)
    (v : EuclideanSpace ℝ Ω) :
    (simplexStratumProj Ω 1).toEuclideanLin v = 0 ↔ v ∈ onesSubspace Ω := by
  have hp0 : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [simplexStratumProj_one, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_allOnes_apply, show (1 : Matrix Ω Ω ℝ).toEuclideanLin v = v by simp,
    sub_eq_zero, onesSubspace_def, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨(Fintype.card Ω : ℝ)⁻¹ * ⟪onesVec Ω, v⟫_ℝ, by rw [mul_smul]; exact hv.symm⟩,
    fun ⟨c, hc⟩ ↦ ?_⟩; subst hc; rw [inner_smul_right, inner_onesVec_self, smul_smul, mul_comm c,
    ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
private lemma eq_smul_simplexStratumProj_one_of_ker_and_orth (hp : 2 ≤ Fintype.card Ω)
    {M : Matrix Ω Ω ℝ} {lam : ℝ} (hker : LinearMap.ker M.toEuclideanLin = onesSubspace Ω)
    (horth : ∀ v ∈ (onesSubspace Ω)ᗮ, M.toEuclideanLin v = lam • v) :
    M = lam • simplexStratumProj Ω 1 := by
  have hp0 : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  let v₀ := (simplexStratumProj Ω 0).toEuclideanLin x
  let v₁ := (simplexStratumProj Ω 1).toEuclideanLin x
  have hv₀ : M.toEuclideanLin v₀ = 0 := by
    rw [← LinearMap.mem_ker, hker, onesSubspace_def, Submodule.mem_span_singleton]
    exact ⟨(Fintype.card Ω : ℝ)⁻¹ * ⟪onesVec Ω, x⟫_ℝ,
      by simp [v₀, simplexStratumProj_zero, toEuclideanLin_allOnes_apply, smul_smul]⟩
  have hv₁ : v₁ ∈ (onesSubspace Ω)ᗮ := by
    rw [mem_orthogonal_onesSubspace_iff]; simp only [v₁, simplexStratumProj_one, map_sub,
      LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_allOnes_apply,
      inner_sub_right, inner_smul_right, inner_onesVec_self,
      show (1 : Matrix Ω Ω ℝ).toEuclideanLin x = x by simp]; field_simp [hp0]; ring
  have hdec : x = v₀ + v₁ := by simp [v₀, v₁, simplexStratumProj_zero, simplexStratumProj_one]
  conv_lhs => rw [hdec, map_add, hv₀, zero_add, horth v₁ hv₁]
  rw [map_smul, LinearMap.smul_apply]
private lemma finrank_range_of_ker_eq_onesSubspace (hp : 2 ≤ Fintype.card Ω) {W_C : Matrix m Ω ℝ}
    (hker : LinearMap.ker (gramMatrix W_C).toEuclideanLin = onesSubspace Ω) :
    Module.finrank ℝ (LinearMap.range W_C.toEuclideanLin) = Fintype.card Ω - 1 := by
  have ⟨i₀⟩ : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker W_C.toEuclideanLin
  rw [← ker_gramMatrix_eq_ker, hker, onesSubspace_def, finrank_span_singleton
    (fun h0 ↦ by simpa using congrArg (fun v ↦ v i₀) h0), finrank_euclideanSpace] at hrn; omega
/-- Corollary 5: simplex Gram matrix spectral characterization. -/
theorem simplex_identification (hp : 2 ≤ Fintype.card Ω) (W_C : Matrix m Ω ℝ) :
    (gramMatrix W_C = simplexGramMatrix Ω ↔
      LinearMap.ker (gramMatrix W_C).toEuclideanLin = onesSubspace Ω ∧
        ∀ v ∈ (onesSubspace Ω)ᗮ, (gramMatrix W_C).toEuclideanLin v =
          ((Fintype.card Ω : ℝ) / ((Fintype.card Ω : ℝ) - 1)) • v) ∧
    (gramMatrix W_C = simplexGramMatrix Ω ↔
      LinearMap.ker (gramMatrix W_C).toEuclideanLin = onesSubspace Ω ∧
        ∀ v ∈ (onesSubspace Ω)ᗮ, (gramMatrix W_C).toEuclideanLin v = ((Fintype.card Ω : ℝ) /
          (Module.finrank ℝ (LinearMap.range W_C.toEuclideanLin) : ℝ)) • v) ∧
    (gramMatrix W_C = simplexGramMatrix Ω →
      LinearMap.range (gramMatrix W_C).toEuclideanLin = (onesSubspace Ω)ᗮ ∧
        Module.finrank ℝ (LinearMap.range W_C.toEuclideanLin) = Fintype.card Ω - 1) := by
  let p : ℝ := (Fintype.card Ω : ℝ); let G := gramMatrix W_C
  have hp0 : p ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have hS := (simplexGramMatrix_eq_smul_simplexStratumProj (V := Ω) hp).2
  have hiff1 : G = simplexGramMatrix Ω ↔ LinearMap.ker G.toEuclideanLin = onesSubspace Ω ∧
      ∀ v ∈ (onesSubspace Ω)ᗮ, G.toEuclideanLin v = (p / (p - 1)) • v :=
    ⟨fun hM ↦ ⟨by ext v; rw [LinearMap.mem_ker, hM, hS, map_smul, LinearMap.smul_apply,
        smul_eq_zero, or_iff_right (div_ne_zero hp0 hp1)]
                  exact simplexStratumProj_one_apply_eq_zero_iff hp v,
      fun v hv ↦ by rw [hM, hS, map_smul, LinearMap.smul_apply, simplexStratumProj_one, map_sub,
        LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_allOnes_apply,
        (mem_orthogonal_onesSubspace_iff v).mp hv, zero_smul, smul_zero, sub_zero]; simp; rfl⟩,
      fun ⟨hker, horth⟩ ↦ hS ▸ eq_smul_simplexStratumProj_one_of_ker_and_orth hp hker horth⟩
  refine ⟨hiff1, hiff1.trans (and_congr_right fun hker ↦ by
    rw [finrank_range_of_ker_eq_onesSubspace hp hker,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card Ω), Nat.cast_one]), fun hM ↦ ?_⟩
  obtain ⟨hker, horth⟩ := hiff1.mp hM; refine ⟨le_antisymm ?_ fun v hv ↦ ⟨((p - 1) / p) • v, by
    rw [map_smul, horth v hv, smul_smul]; field_simp [hp0, hp1]; exact one_smul ℝ v⟩,
    finrank_range_of_ker_eq_onesSubspace hp hker⟩
  rintro _ ⟨x, rfl⟩; rw [mem_orthogonal_onesSubspace_iff]
  have h1 : G.toEuclideanLin (onesVec Ω) = 0 := by rw [← LinearMap.mem_ker, hker, onesSubspace_def]
                                                   exact Submodule.mem_span_singleton_self _
  rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_gramMatrix W_C), h1, inner_zero_left]
/-- Unit-norm simplex characterization via $\ker = \mathrm{span}(\mathbf{1})$ and $\mathbf{1}^\perp$
eigenspace. -/
theorem simplex_identification_of_unit_norm (hp : 2 ≤ Fintype.card Ω) {W_C : Matrix m Ω ℝ}
    (hunit : ∀ i : Ω, ‖Matrix.frameCol W_C i‖ = 1) : gramMatrix W_C = simplexGramMatrix Ω ↔
      LinearMap.ker (gramMatrix W_C).toEuclideanLin = onesSubspace Ω ∧
        ∃ lam : ℝ, ∀ v ∈ (onesSubspace Ω)ᗮ, (gramMatrix W_C).toEuclideanLin v = lam • v := by
  rw [(simplex_identification hp W_C).1]
  refine ⟨fun ⟨hker, horth⟩ ↦ ⟨hker, _, horth⟩, fun ⟨hker, lam, hlam⟩ ↦ ⟨hker, ?_⟩⟩
  let p : ℝ := (Fintype.card Ω : ℝ); have hp0 : p ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have htr : (gramMatrix W_C).trace = p := by simp [Matrix.trace, hunit, p]
  have htr_proj : (simplexStratumProj Ω 1).trace = p - 1 := by
    simp [simplexStratumProj_one, Matrix.trace, AssociationScheme.allOnes_apply,
      mul_inv_cancel₀ hp0, p]
  rw [eq_smul_simplexStratumProj_one_of_ker_and_orth hp hker hlam, Matrix.trace_smul, htr_proj,
    smul_eq_mul] at htr; rwa [← eq_div_of_mul_eq hp1 htr]
end SimplexIdentification
/-! ### Perturbative Tail-Mass, Residual CV, Kantorovich Band Bounds, and Taxonomy -/
section TailMassBound
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
/-- Theorem B.14: leverage tail-mass bound $\le \varepsilon / \tau$. -/
theorem delocalized_tail_mass_bound {W : Matrix m n ℝ} {ε τ : ℝ} (hr : 0 < W.rank)
    (hsat : (1 - ε) * (W.rank : ℝ) ≤ ∑ i : n, featureDim W i) (hτ : 0 < τ) : (W.rank : ℝ)⁻¹ *
      ∑ i ∈ Finset.univ.filter (fun i ↦ τ ≤ relativeSlack W i), leverageScore W i ≤ ε / τ := by
  have hr_pos : 0 < (W.rank : ℝ) := Nat.cast_pos.mpr hr
  have hnn : ∀ i : n, 0 ≤ leverageScore W i * relativeSlack W i := fun i ↦ by
    rw [leverageScore_mul_relativeSlack, sub_nonneg]; exact featureDim_le_leverageScore W i
  let S := Finset.univ.filter fun i : n ↦ τ ≤ relativeSlack W i
  have hmarkov : τ * ∑ i ∈ S, leverageScore W i ≤ ε * (W.rank : ℝ) :=
    calc τ * ∑ i ∈ S, leverageScore W i = ∑ i ∈ S, τ * leverageScore W i := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ S, leverageScore W i * relativeSlack W i := Finset.sum_le_sum fun i hi ↦ by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (leverageScore_nonneg W i)
      _ ≤ ∑ i : n, leverageScore W i * relativeSlack W i := Finset.sum_le_univ_sum_of_nonneg hnn
      _ = (W.rank : ℝ) - ∑ i : n, featureDim W i := (rank_sub_sum_featureDim_eq W).symm
      _ ≤ ε * (W.rank : ℝ) := by linarith
  rw [inv_mul_eq_div, div_le_div_iff₀ hr_pos hτ]; linarith
end TailMassBound
section ResidualVarianceAndKantorovich
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
/-- Spectral CV formula $\mathrm{CV}_i = \|F W_i - \kappa_i W_i\| / (\kappa_i \|W_i\|)$. -/
theorem spectralCV_eq {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    spectralCV W i = ‖(frameMatrix W).toEuclideanLin (Matrix.frameCol W i) -
      rayleighQuotient W i • Matrix.frameCol W i‖ /
        (rayleighQuotient W i * ‖Matrix.frameCol W i‖) := by
  rw [spectralCV_def, ← eigenvector_residual_eq_spectralVariance hW, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), div_div,
    mul_comm (rayleighQuotient W i)]
/-- Eigenvector characterization of $\mathrm{CV}_i = 0$ for nonzero $W_i$. -/
theorem spectralCV_eq_zero_iff {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    spectralCV W i = 0 ↔ ∃ μ ∈ posEigenvalueFinset (frameMatrix W),
      (frameMatrix W).toEuclideanLin (Matrix.frameCol W i) = μ • Matrix.frameCol W i := by
  have hden : rayleighQuotient W i * ‖Matrix.frameCol W i‖ ≠ 0 :=
    mul_ne_zero (rayleighQuotient_pos hW).ne' (norm_ne_zero_iff.mpr hW)
  rw [spectralCV_eq hW, div_eq_zero_iff, or_iff_left hden, norm_eq_zero, sub_eq_zero]
  refine ⟨fun heig ↦ ⟨rayleighQuotient W i, mem_posEigenvalueFinset_of_eigenvector hW heig, heig⟩,
    fun ⟨μ, _, heig⟩ ↦ ?_⟩; rw [(projective_linearity hW heig).2.1]; exact heig
/-- Positive $\mathrm{CV}_i > 0$ implies positive relative slack $\sigma_i > 0$ for $W_i \neq 0$. -/
theorem relativeSlack_pos_of_spectralCV_pos {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) (hcv : 0 < spectralCV W i) : 0 < relativeSlack W i := by
  refine lt_of_le_of_ne (relativeSlack_nonneg hW) fun h0 ↦ hcv.ne' ?_
  have h0' : relativeSlack W i = 0 := h0.symm
  rwa [relativeSlack_eq_zero_iff hW, featureDim_eq_leverageScore_iff_eigenvector hW,
    ← spectralCV_eq_zero_iff hW] at h0'
/-- Equivalence between $\mu_i([a, b]^c) = 0$ and atom-support inclusion in $[a, b]$. -/
theorem featureSpectralMeasure_compl_Icc_eq_zero_iff (W : Matrix m n ℝ) (i : n) (a b : ℝ) :
    featureSpectralMeasure W i (Set.Icc a b)ᶜ = 0 ↔
      ∀ μ ∈ posEigenvalueFinset (gramMatrix W), spectralWeight W i μ ≠ 0 → μ ∈ Set.Icc a b := by
  rw [featureSpectralMeasure_def, sum_apply, Finset.sum_eq_zero_iff]
  refine forall₂_congr fun μ _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' μ isClosed_Icc.measurableSet.compl, smul_eq_mul, mul_eq_zero]
  refine ⟨fun h hne ↦ ?_, fun h ↦ ?_⟩
  · have hind := h.resolve_left (ENNReal.ofReal_pos.mpr
      (lt_of_le_of_ne (spectralWeight_nonneg W i μ) hne.symm)).ne'
    by_contra hnot; simp [Set.mem_compl_iff, hnot] at hind
  · by_cases h0 : spectralWeight W i μ = 0 <;> [left; right] <;> simp [h0, Set.mem_compl_iff, h]
/-- Theorem B.14: Kantorovich moment-product and slack bounds. -/
theorem kantorovich_band_bound {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hsupp : ∀ μ ∈ posEigenvalueFinset (gramMatrix W),
      spectralWeight W i μ ≠ 0 → μ ∈ Set.Icc a b) : (∫ lam, lam ∂(featureSpectralMeasure W i)) *
      (∫ lam, lam⁻¹ ∂(featureSpectralMeasure W i)) ≤ (b / a + 1) ^ 2 / (4 * (b / a)) ∧
    relativeSlack W i ≤ 1 - 4 * (b / a) / (b / a + 1) ^ 2 ∧
    relativeSlack W i ≤ ((b - a) / (b + a)) ^ 2 := by
  have hb : 0 < b := ha.trans_le hab; let E1 := ∫ lam, lam ∂(featureSpectralMeasure W i)
  let Em1 := ∫ lam, lam⁻¹ ∂(featureSpectralMeasure W i)
  have hE1 : 0 < E1 := by dsimp [E1]; rw [← rayleighQuotient_eq_integral hW]
                          exact rayleighQuotient_pos hW
  have hEm1 : 0 < Em1 := by dsimp [Em1]; rw [integral_inv_featureSpectralMeasure hW,
                              ← leverageScore_def]
                            exact div_pos (leverageScore_pos hW) (pow_pos (norm_pos_iff.mpr hW) 2)
  have hsum_le : E1 + a * b * Em1 ≤ a + b := by
    rw [show E1 = _ from integral_featureSpectralMeasure W i id,
      show Em1 = _ from integral_featureSpectralMeasure W i (·⁻¹), Finset.mul_sum,
      ← Finset.sum_add_distrib, ← show (∑ μ ∈ posEigenvalueFinset (gramMatrix W),
        spectralWeight W i μ) * (a + b) = a + b by rw [sum_spectralWeight_eq_one hW, one_mul],
      Finset.sum_mul]; refine Finset.sum_le_sum fun μ hμ ↦ ?_
    by_cases hw : spectralWeight W i μ = 0; · simp [hw]
    obtain ⟨haμ, hμb⟩ := hsupp μ hμ hw; have hμ0 : 0 < μ := ha.trans_le haμ
    have hpt : μ + a * b * μ⁻¹ ≤ a + b := (mul_le_mul_iff_of_pos_right hμ0).mp (by
      have : (μ + a * b * μ⁻¹) * μ = μ ^ 2 + a * b := by
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hμ0.ne', mul_one, sq]
      nlinarith)
    calc spectralWeight W i μ * id μ + a * b * (spectralWeight W i μ * μ⁻¹)
        = spectralWeight W i μ * (μ + a * b * μ⁻¹) := by dsimp; ring
      _ ≤ spectralWeight W i μ * (a + b) :=
          mul_le_mul_of_nonneg_left hpt (spectralWeight_nonneg W i μ)
  have hamgm : 4 * a * b * (E1 * Em1) ≤ (a + b) ^ 2 :=
    (by nlinarith [sq_nonneg (E1 - a * b * Em1)] :
      4 * a * b * (E1 * Em1) ≤ (E1 + a * b * Em1) ^ 2).trans
      (pow_le_pow_left₀ (by positivity) hsum_le 2)
  have hk1 : E1 * Em1 ≤ (b / a + 1) ^ 2 / (4 * (b / a)) := by
    have hbound : E1 * Em1 ≤ (a + b) ^ 2 / (4 * a * b) :=
      (le_div_iff₀ (by positivity : 0 < 4 * a * b)).mpr (by linarith)
    refine hbound.trans_eq ?_; field_simp [ha.ne', hb.ne']; ring
  have hk2 : relativeSlack W i ≤ 1 - 4 * (b / a) / (b / a + 1) ^ 2 := by
    have hnx : ‖Matrix.frameCol W i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hW)
    have hratio : featureDim W i / leverageScore W i = (E1 * Em1)⁻¹ := by
      rw [featureDim_eq_norm_sq_div_integral hW, leverageScore_eq_norm_sq_mul_integral_inv]
      change (‖Matrix.frameCol W i‖ ^ 2 / E1) / (‖Matrix.frameCol W i‖ ^ 2 * Em1) = (E1 * Em1)⁻¹
      field_simp [hnx, hE1.ne', hEm1.ne']
    have hinv : 4 * (b / a) / (b / a + 1) ^ 2 ≤ (E1 * Em1)⁻¹ := by
      simpa [one_div_div] using one_div_le_one_div_of_le (mul_pos hE1 hEm1) hk1
    rw [relativeSlack_def, hratio]; linarith
  have halg : 1 - 4 * (b / a) / (b / a + 1) ^ 2 = ((b - a) / (b + a)) ^ 2 := by
    field_simp [ha.ne', (add_pos hb ha).ne', (by positivity : b / a + 1 ≠ 0)]; ring
  exact ⟨hk1, hk2, halg ▸ hk2⟩
/-- Theorem B.14: three-class near-saturation taxonomy. -/
theorem near_saturation_taxonomy (W : Matrix m n ℝ) :
    (∀ i : n, Matrix.frameCol W i ≠ 0 → (relativeSlack W i = 0 ↔ spectralCV W i = 0) ∧
      (spectralCV W i = 0 ↔ ∃ μ ∈ posEigenvalueFinset (frameMatrix W),
        featureSpectralMeasure W i = Measure.dirac μ)) ∧
    (∀ (i : n) {a b : ℝ}, Matrix.frameCol W i ≠ 0 → 0 < a → a ≤ b →
      (∀ μ ∈ posEigenvalueFinset (gramMatrix W), spectralWeight W i μ ≠ 0 → μ ∈ Set.Icc a b) →
      relativeSlack W i ≤ ((b - a) / (b + a)) ^ 2) ∧
    ((∀ i : n, Matrix.frameCol W i ≠ 0 → 0 < spectralCV W i → 0 < relativeSlack W i) ∧
      (∀ {ε τ : ℝ}, 0 < W.rank → (1 - ε) * (W.rank : ℝ) ≤ ∑ i : n, featureDim W i → 0 < τ →
        (W.rank : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ τ ≤ relativeSlack W i),
          leverageScore W i ≤ ε / τ)) := by
  refine ⟨fun i hW ↦ ⟨?_, ?_⟩,
    fun i {a b} hW ha hab hsupp ↦ (kantorovich_band_bound hW ha hab hsupp).2.2,
    ⟨fun i hW hcv ↦ relativeSlack_pos_of_spectralCV_pos hW hcv,
      fun hr hsat hτ ↦ delocalized_tail_mass_bound hr hsat hτ⟩⟩
  · rw [relativeSlack_eq_zero_iff hW, featureDim_eq_leverageScore_iff_eigenvector hW,
      spectralCV_eq_zero_iff hW]
  · rw [spectralCV_eq_zero_iff hW, ← featureDim_eq_leverageScore_iff_eigenvector hW,
      featureDim_eq_leverageScore_iff hW]
end ResidualVarianceAndKantorovich
/-! ### Joint Intended-Domain Non-Vacuity on the Triangle--Digon Warm-Up Matrix -/
section WarmupNonVacuity
/-- Joint non-vacuity on `warmupWeightMatrix`: rank $3$, saturation, and cluster partition. -/
theorem warmupWeightMatrix_joint_nonvacuity :
    warmupWeightMatrix.rank = 3 ∧ (∀ i : Fin 5, Matrix.frameCol warmupWeightMatrix i ≠ 0) ∧
    ∑ i : Fin 5, featureDim warmupWeightMatrix i = 3 ∧ IsSpectrallyLocalized warmupWeightMatrix ∧
    featureCluster warmupWeightMatrix (3 / 2) = {0, 1, 2} ∧
    featureCluster warmupWeightMatrix 2 = {3, 4} := by
  let W₀ := warmupWeightMatrix
  have hcol : ∀ i : Fin 5, Matrix.frameCol W₀ i ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by rw [warmup_spectral_recovery.1 i]; exact one_ne_zero)
  obtain ⟨hΔ, hD⟩ := featureDim_warmupWeightMatrix
  have hD_i : ∀ i : Fin 5, featureDim W₀ i = if i.val < 3 then 2 / 3 else 1 / 2 := fun i ↦ by
    fin_cases i <;> [exact hΔ 0 (by simp); exact hΔ 1 (by simp); exact hΔ 2 (by simp);
      exact hD 3 (by simp); exact hD 4 (by simp)]
  have hsum : ∑ i : Fin 5, featureDim W₀ i = 3 := by simp [Fin.sum_univ_five, hD_i]; norm_num
  have hrank : W₀.rank = 3 := le_antisymm
    (by simpa [Matrix.rank] using Submodule.finrank_le (LinearMap.range W₀.mulVecLin))
    (by exact_mod_cast (show (3 : ℝ) ≤ (W₀.rank : ℝ) by
      rw [← hsum, ← sum_leverageScore_eq_rank]
      exact Finset.sum_le_sum fun i _ ↦ featureDim_le_leverageScore _ i))
  have hloc : IsSpectrallyLocalized W₀ := spectral_localization hcol (by rw [hrank, hsum]; norm_num)
  have heig : ∀ i : Fin 5, (frameMatrix W₀).toEuclideanLin (Matrix.frameCol W₀ i) =
      (if i.val < 3 then (3 / 2 : ℝ) else 2) • Matrix.frameCol W₀ i := fun i ↦ by
    obtain ⟨μ, _, heig_i, _, hD_eq⟩ := hloc.projective_linearity hcol i
    rw [hD_i i, warmup_spectral_recovery.1 i, one_pow, mul_one] at hD_eq
    suffices μ = if i.val < 3 then (3 / 2 : ℝ) else 2 by rwa [← this]
    split_ifs at hD_eq ⊢ <;> exact inv_injective (by norm_num [← hD_eq])
  have hcl : ∀ (μ : ℝ) (i : Fin 5), i ∈ featureCluster W₀ μ ↔
      (if i.val < 3 then (3 / 2 : ℝ) else 2) = μ := fun μ i ↦
    ⟨fun h ↦ sub_eq_zero.mp ((smul_eq_zero.mp
      (by rw [sub_smul, ← heig i, mem_featureCluster_iff.mp h, sub_self])).resolve_right (hcol i)),
      fun h ↦ mem_featureCluster_iff.mpr (by rw [heig i, h])⟩
  exact ⟨hrank, hcol, hsum, hloc, by ext i; rw [hcl]; fin_cases i <;> norm_num,
    by ext i; rw [hcl]; fin_cases i <;> norm_num⟩
end WarmupNonVacuity
end Papers.arxiv_2602_02224
