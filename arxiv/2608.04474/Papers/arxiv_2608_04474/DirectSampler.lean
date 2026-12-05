module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ş. İlker Birbil, Wenhao Chi, "Local
   Violation Certification for Linear Predict-Then-Optimize Pipelines", arXiv:2608.04474 (v1),
   https://arxiv.org/abs/2608.04474. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04474.Defs
public import Papers.arxiv_2608_04474.LinearGeometry
public import Papers.arxiv_2608_04474.LocalRate
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Concentration.KmtQuantileCoupling
import PaperLib.Statistics.Asymptotic.WaldWilks.Basic

/-!
# Direct Sampler for the Local Violation Distribution (`arXiv:2608.04474v1`)

This module formalizes Section 5.4 of Ş. İlker Birbil and Wenhao
Chi, *"Local Violation Certification for Linear Predict-Then-Optimize Pipelines"*
(`arXiv:2608.04474v1`):

1. **Gaussian projection and Schur-complement conditional law**: under `X ~ N(x₀, Σ)`, `T = ⟪a, X⟫`
   has marginal `N(⟪a, x₀⟫, aᵀ Σ a)` and conditional law `N(samplerCondMean x₀ Σ a t,
   samplerCondCov Σ a)` given `T = t`, identified directly and via
   `EuclideanSpace.gaussianCondMean`, `Matrix.gaussianCondCov`, and `gaussianCondKernel` on
   `ι ⊕ Unit`.
2. **Exact two-stage direct sampler and certificate routine**: transforming `U ~ U(0, 1)` via
   `truncatedUpperQuantile` to `N(⟪a, x₀⟫, s²)` truncated to `[b₀, ∞)` and adding `L Z`
   (`L Lᵀ = Σ_{X|T}`) yields exact single and `n`-sample i.i.d. draws from
   `(localInputDist x₀ Σ)[| {x | b₀ ≤ ⟪a, x⟫}]`, paired with `localCertificateStage1`.
3. **Total-variation accuracy bound**: conditioning on positive-mass events of symmetric difference
   at most `ε` perturbs event probabilities by at most `ε / μ(E₁)` and `tvDist` (and bounded-by-1
   expectations) by at most `2 ε / μ(E₁)`, bounding `tvDist directSamplerLaw Q_local`.
4. **Mills-ratio squared-distance TV refinement**: `J Φ(-ρ_min) / Φ(-d^*_Σ) ≤
   J exp(-(ρ_min² - d^{*2}_Σ) / 2)`, so `ρ_min² - d^{*2}_Σ ≥ 2 log(J / δ)` guarantees relative error
   at most `δ` and yields a non-asymptotic TV bound against `Q_local`.
5. **Whitening decomposition**: `Y = Σ^{-1/2}(X - x₀) ~ N(0, I)` maps `{b₀ ≤ ⟪a, x⟫}` to
   `{b₀ - ⟪a, x₀⟫ ≤ ⟪Σ^{1/2} a, y⟫}`, and `y ↦ x₀ + Σ^{1/2} y` recovers `directSamplerLaw`.

## Main declarations

- **Gaussian conditional decomposition**: `samplerCondMean`, `samplerCondCov`,
  `posSemidef_samplerCondCov`, `samplerCondCov_mulVec_self`, `inner_samplerCondMean`,
  `mahalanobisSignedDist_le_iff`, `samplerJointMean`, `samplerJointCov`,
  `gaussianCondCov_samplerJointCov`, `gaussianCondMean_samplerJointMean`, `samplerCondKernel`,
  `map_inner_prod_id_localInputDist`, `map_add_samplerCondMean_prod`.
- **Two-stage direct sampler & certificate algorithm**: `truncatedUpperQuantile`,
  `map_truncatedUpperQuantile_uniformMeasure`, `map_truncatedUpperQuantile_mahalanobis`,
  `directSamplerLaw`, `directSamplerLaw_eq_cond_halfspace`, `directSamplerStage2`,
  `map_directSamplerStage2_eq_directSamplerLaw`, `map_directSamplerStage2_eq_cond_halfspace`,
  `map_directSamplerStage2_cfcSqrt_eq_cond_halfspace`,
  `map_pi_directSamplerStage2_eq_pi_cond_halfspace`, `localCertificateStage1`,
  `localCertificateStage1_rate_approx`.
- **Total-variation & Mills-ratio bounds**: `abs_integral_sub_le_tvDist`,
  `abs_cond_real_sub_le_of_symmDiff`, `tvDist_cond_le_of_symmDiff`,
  `directSamplerLaw_event_error_le_of_selector`, `directSamplerLaw_tvDist_le_of_selector`,
  `directSamplerLaw_integral_error_le_of_selector`, `directSamplerLaw_tvDist_le`,
  `exists_measurable_selector_directSamplerLaw_tvDist_le`,
  `localInputDist_compl_basisRegion_le_card_mul_stdNormalCDF`, `exit_div_gaussianQ_le_exp_sq_gap`,
  `exit_div_stdNormalCDF_le_exp_sq_gap`, `exit_div_gaussianQ_le_of_sq_margin_gap`,
  `directSamplerLaw_tvDist_le_of_sq_margin_ratio`, `directSamplerLaw_tvDist_le_of_sq_margin_gap`.
- **Whitening decomposition**: `whitenMap`, `unwhitenMap`, `whitenedNormal`, `whitenedOffset`,
  `map_whitenMap_localInputDist`, `unwhitenMap_halfspace_iff`, `norm_whitenedNormal`,
  `unwhitenMap_samplerCondMean`, `cfcSqrt_mul_samplerCondCov_whitened`,
  `map_unwhitenMap_directSamplerLaw`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.04474v1`), Section 5.4.

## Formalization Notes

See `README.md#formalization-notes` for the sign discrepancy in `main.tex` line 548,
repaired in `mahalanobisSignedDist_le_iff`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2608_04474

/-! ### 1. Gaussian Projection and Schur-Complement Conditional Law -/

/-- Augmented `(ι ⊕ Unit) × ι` projection matrix stacking the identity with row `aᵀ`. -/
def samplerJointMatrix {ι : Type*} [DecidableEq ι] (a : EuclideanSpace ℝ ι) :
    Matrix (ι ⊕ Unit) ι ℝ :=
  Matrix.fromRows 1 (Matrix.of fun (_ : Unit) j ↦ a.ofLp j)

lemma samplerJointMatrix_def {ι : Type*} [DecidableEq ι] (a : EuclideanSpace ℝ ι) :
    samplerJointMatrix a = Matrix.fromRows 1 (Matrix.of fun (_ : Unit) j ↦ a.ofLp j) := by rfl

private lemma samplerJointMatrix_inl {ι : Type*} [DecidableEq ι] (a : EuclideanSpace ℝ ι)
    (i k : ι) : samplerJointMatrix a (Sum.inl i) k = if i = k then 1 else 0 := by
  simp [samplerJointMatrix, Matrix.one_apply]

private lemma samplerJointMatrix_inr {ι : Type*} [DecidableEq ι] (a : EuclideanSpace ℝ ι)
    (u : Unit) (k : ι) : samplerJointMatrix a (Sum.inr u) k = a.ofLp k := rfl

section GaussianConditionalDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ ι) : ⟪x, M.toEuclideanLin y⟫ = ⟪M.toEuclideanLin x, y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  calc
    ∑ i : ι, (∑ j : ι, M i j * y.ofLp j) * x.ofLp i
        = ∑ j : ι, ∑ i : ι, M i j * y.ofLp j * x.ofLp i := by
          rw [← Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ j : ι, y.ofLp j * ∑ i : ι, M j i * x.ofLp i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hM.apply i j]; ring

/-- Conditional mean `μ_{X|T}(t) = x₀ + ((t - ⟪a, x₀⟫) / (aᵀ Σ a)) • Σ a` of `X ~ N(x₀, Σ)` given
the linear projection `T = ⟪a, X⟫ = t`. -/
def samplerCondMean (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι)
    (t : ℝ) : EuclideanSpace ℝ ι :=
  x₀ + ((t - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a ^ 2) • Sigma.toEuclideanLin a

lemma samplerCondMean_def (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (t : ℝ) :
    samplerCondMean x₀ Sigma a t =
      x₀ + ((t - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a ^ 2) • Sigma.toEuclideanLin a := by rfl

@[simp, grind =]
lemma samplerCondMean_apply (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (t : ℝ) (i : ι) :
    samplerCondMean x₀ Sigma a t i =
      x₀ i + ((t - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a ^ 2) * (Sigma *ᵥ a.ofLp) i := by
  simp [samplerCondMean, Matrix.toLpLin_apply]

@[simp]
lemma samplerCondMean_self (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) : samplerCondMean x₀ Sigma a ⟪a, x₀⟫ = x₀ := by simp [samplerCondMean]

@[fun_prop]
lemma measurable_samplerCondMean (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) : Measurable (samplerCondMean x₀ Sigma a) := by
  rw [funext (samplerCondMean_def x₀ Sigma a)]; fun_prop

/-- Representation of `samplerCondMean` along `mostSensitiveDir Sigma a`. -/
lemma samplerCondMean_eq_mostSensitiveDir (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (t : ℝ) :
    samplerCondMean x₀ Sigma a t =
      x₀ + ((t - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a) • mostSensitiveDir Sigma a := by
  rw [samplerCondMean_def, mostSensitiveDir_def, smul_smul]; congr 2; ring

/-- Standardized half-space threshold equivalence: for `Sigma.PosDef` and `a ≠ 0`, `b₀ ≤ t` iff
`mahalanobisSignedDist Sigma x₀ a b₀ ≤ (t - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a`. -/
theorem mahalanobisSignedDist_le_iff (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ t : ℝ) :
    b₀ ≤ t ↔ mahalanobisSignedDist Sigma x₀ a b₀ ≤ (t - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a := by
  rw [mahalanobisSignedDist_def, div_le_div_iff_of_pos_right (mahalanobisStdDev_pos hSigma ha)]
  exact (sub_le_sub_iff_right ⟪a, x₀⟫).symm

/-- Along any `a ≠ 0` with `Sigma.PosDef`, `⟪a, samplerCondMean x₀ Sigma a t⟫ = t`. -/
theorem inner_samplerCondMean (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (t : ℝ) :
    ⟪a, samplerCondMean x₀ Sigma a t⟫ = t := by
  have hs_ne := pow_ne_zero 2 (mahalanobisStdDev_pos hSigma ha).ne'
  rw [samplerCondMean_def, inner_add_right, real_inner_smul_right,
    ← mahalanobisStdDev_sq hSigma.posSemidef a, div_mul_cancel₀ _ hs_ne]; ring

/-- Schur-complement conditional covariance `Σ_{X|T} = Σ - (aᵀ Σ a)⁻¹ Σ a aᵀ Σ` of `X ~ N(x₀, Σ)`
given `T = ⟪a, X⟫`. -/
def samplerCondCov (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Sigma - (mahalanobisStdDev Sigma a ^ 2)⁻¹ • Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp)

lemma samplerCondCov_def (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    samplerCondCov Sigma a =
      Sigma - (mahalanobisStdDev Sigma a ^ 2)⁻¹ •
        Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp) := by rfl

@[simp, grind =]
lemma samplerCondCov_apply (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) (i j : ι) :
    samplerCondCov Sigma a i j =
      Sigma i j - (mahalanobisStdDev Sigma a ^ 2)⁻¹ * ((Sigma *ᵥ a.ofLp) i * (Sigma *ᵥ a.ofLp) j) :=
  by simp [samplerCondCov, Matrix.vecMulVec_apply]

/-- If `Sigma` is symmetric, then `samplerCondCov Sigma a` is symmetric. -/
lemma isSymm_samplerCondCov {Sigma : Matrix ι ι ℝ} (hSymm : Sigma.IsSymm)
    (a : EuclideanSpace ℝ ι) : (samplerCondCov Sigma a).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, samplerCondCov_apply, hSymm.apply j i,
    mul_comm ((Sigma *ᵥ _) j)]

/-- For `Sigma.PosDef` and `a ≠ 0`, `samplerCondCov Sigma a *ᵥ a.ofLp = 0`. -/
theorem samplerCondCov_mulVec_self {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) : samplerCondCov Sigma a *ᵥ a.ofLp = 0 := by
  have hdot : (Sigma *ᵥ a.ofLp) ⬝ᵥ a.ofLp = mahalanobisStdDev Sigma a ^ 2 := by
    rw [mahalanobisStdDev_sq hSigma.posSemidef a, dotProduct_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hs_ne := pow_ne_zero 2 (mahalanobisStdDev_pos hSigma ha).ne'
  ext i; change ∑ j : ι, samplerCondCov Sigma a i j * a.ofLp j = 0
  simp_rw [samplerCondCov_apply, sub_mul]; rw [Finset.sum_sub_distrib]
  have hsum :
      ∑ j : ι, (mahalanobisStdDev Sigma a ^ 2)⁻¹ * ((Sigma *ᵥ a.ofLp) i * (Sigma *ᵥ a.ofLp) j) *
          a.ofLp j =
        (mahalanobisStdDev Sigma a ^ 2)⁻¹ * (Sigma *ᵥ a.ofLp) i * ((Sigma *ᵥ a.ofLp) ⬝ᵥ a.ofLp) :=
    by rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hdot, mul_right_comm, inv_mul_cancel₀ hs_ne, one_mul]
  exact sub_self (∑ j : ι, Sigma i j * a.ofLp j)

/-- Euclidean linear operator form of `samplerCondCov_mulVec_self`. -/
lemma toEuclideanLin_samplerCondCov_self {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) : (samplerCondCov Sigma a).toEuclideanLin a = 0 := by
  ext i; simpa [Matrix.toLpLin_apply] using congrFun (samplerCondCov_mulVec_self hSigma ha) i

/-- Every vector in the image of `samplerCondCov Sigma a` is orthogonal to `a`. -/
lemma inner_toEuclideanLin_samplerCondCov {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (w : EuclideanSpace ℝ ι) :
    ⟪a, (samplerCondCov Sigma a).toEuclideanLin w⟫ = 0 := by
  have hSymm := isSymm_samplerCondCov (by ext i j; simpa using hSigma.isHermitian.apply i j) a
  rw [inner_toEuclideanLin_symm hSymm, toEuclideanLin_samplerCondCov_self hSigma ha,
    inner_zero_left]

/-- Augmented mean `(x₀, ⟪a, x₀⟫)` of `(X, ⟪a, X⟫)` in `EuclideanSpace ℝ (ι ⊕ Unit)`. -/
def samplerJointMean (x₀ a : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ Unit) :=
  (samplerJointMatrix a).toEuclideanLin x₀

lemma samplerJointMean_def (x₀ a : EuclideanSpace ℝ ι) :
    samplerJointMean x₀ a = (samplerJointMatrix a).toEuclideanLin x₀ := by rfl

/-- Augmented covariance matrix of `(X, ⟪a, X⟫)` on `ι ⊕ Unit`. -/
def samplerJointCov (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  samplerJointMatrix a * Sigma * (samplerJointMatrix a)ᵀ

lemma samplerJointCov_def (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    samplerJointCov Sigma a = samplerJointMatrix a * Sigma * (samplerJointMatrix a)ᵀ := by rfl

private lemma sumEquivProd_samplerJointMatrix (a x : EuclideanSpace ℝ ι) :
    EuclideanSpace.sumEquivProd ((samplerJointMatrix a).toEuclideanLin x) =
      (x, WithLp.toLp 2 fun _ : Unit ↦ ⟪a, x⟫) := by
  ext i
  · change ((samplerJointMatrix a).toEuclideanLin x).ofLp (Sum.inl i) = x.ofLp i
    simp [samplerJointMatrix, Matrix.toLpLin_apply, Matrix.fromRows_mulVec]
  · change ((samplerJointMatrix a).toEuclideanLin x).ofLp (Sum.inr i) = ⟪a, x⟫
    simp only [samplerJointMatrix, Matrix.toLpLin_apply, Matrix.fromRows_mulVec, Sum.elim_inr,
      Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma samplerJointCov_inl_inl (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    (samplerJointCov Sigma a).submatrix Sum.inl Sum.inl = Sigma := by
  ext i j; simp [samplerJointCov, Matrix.mul_apply, samplerJointMatrix_inl]

private lemma samplerJointCov_inl_inr (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    (samplerJointCov Sigma a).submatrix Sum.inl Sum.inr =
      Matrix.of fun i (_ : Unit) ↦ (Sigma *ᵥ a.ofLp) i := by
  ext i u
  simp [samplerJointCov, Matrix.mul_apply, samplerJointMatrix_inl, samplerJointMatrix_inr,
    Matrix.mulVec, dotProduct]

private lemma samplerJointCov_inr_inl {Sigma : Matrix ι ι ℝ} (hSymm : Sigma.IsSymm)
    (a : EuclideanSpace ℝ ι) :
    (samplerJointCov Sigma a).submatrix Sum.inr Sum.inl =
      Matrix.of fun (_ : Unit) j ↦ (Sigma *ᵥ a.ofLp) j := by
  ext u j
  simp only [samplerJointCov, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    samplerJointMatrix_inl, samplerJointMatrix_inr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.of_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← hSymm.apply k j, mul_comm]

private lemma samplerJointCov_inr_inr (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    (samplerJointCov Sigma a).submatrix Sum.inr Sum.inr =
      Matrix.of fun (_ _ : Unit) ↦ ⟪a, Sigma.toEuclideanLin a⟫ := by
  ext u v
  simp only [samplerJointCov, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    samplerJointMatrix_inr, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  calc
    ∑ l : ι, (∑ k : ι, a.ofLp k * Sigma k l) * a.ofLp l
        = ∑ k : ι, ∑ l : ι, a.ofLp k * Sigma k l * a.ofLp l := by
          rw [← Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ k : ι, (∑ l : ι, Sigma k l * a.ofLp l) * a.ofLp k := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `samplerJointCov Sigma a` whenever `Sigma.PosSemidef`. -/
theorem posSemidef_samplerJointCov {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (a : EuclideanSpace ℝ ι) : (samplerJointCov Sigma a).PosSemidef := by
  rw [samplerJointCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hSigma.mul_mul_conjTranspose_same (samplerJointMatrix a)

private lemma posDef_samplerJointCov_inr_of_pos {Sigma : Matrix ι ι ℝ} {a : EuclideanSpace ℝ ι}
    (hv : 0 < ⟪a, Sigma.toEuclideanLin a⟫) :
    ((samplerJointCov Sigma a).submatrix Sum.inr Sum.inr).PosDef := by
  rw [samplerJointCov_inr_inr]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext; rfl) fun x hx ↦ ?_
  have hx0 : x () ≠ 0 := fun h0 ↦ hx (funext fun u ↦ by cases u; exact h0)
  simp only [star_trivial, dotProduct, Fintype.univ_punit, Finset.sum_singleton, Matrix.mulVec,
    Matrix.of_apply]
  nlinarith [mul_self_pos.mpr hx0]

/-- Positive definiteness of the `1 × 1` observed covariance block when `Sigma.PosDef` and `a ≠ 0`.
-/
theorem posDef_samplerJointCov_inr {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    ((samplerJointCov Sigma a).submatrix Sum.inr Sum.inr).PosDef :=
  posDef_samplerJointCov_inr_of_pos (inner_toEuclideanLin_pos_of_posDef hSigma ha)

private lemma inv_const_unit_matrix {v : ℝ} (hv : v ≠ 0) :
    (Matrix.of fun (_ _ : Unit) ↦ v)⁻¹ = Matrix.of fun (_ _ : Unit) ↦ v⁻¹ :=
  Matrix.inv_eq_right_inv (by ext u w; cases u; cases w; simp [Matrix.mul_apply, hv])

private lemma gaussianCondCov_samplerJointCov_of_pos {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) {a : EuclideanSpace ℝ ι} (hv : 0 < ⟪a, Sigma.toEuclideanLin a⟫) :
    (samplerJointCov Sigma a).gaussianCondCov = samplerCondCov Sigma a := by
  have hSymm : Sigma.IsSymm := by ext i j; simpa using hSigma.isHermitian.apply i j
  rw [Matrix.gaussianCondCov_of_posDef (posDef_samplerJointCov_inr_of_pos hv),
    samplerJointCov_inl_inl, samplerJointCov_inl_inr, samplerJointCov_inr_inl hSymm,
    samplerJointCov_inr_inr, inv_const_unit_matrix hv.ne', ← mahalanobisStdDev_sq hSigma a]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
    Matrix.of_apply, samplerCondCov_apply]; ring

/-- Agreement of `Matrix.gaussianCondCov` on `samplerJointCov Sigma a` with `samplerCondCov`. -/
theorem gaussianCondCov_samplerJointCov {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    (samplerJointCov Sigma a).gaussianCondCov = samplerCondCov Sigma a :=
  gaussianCondCov_samplerJointCov_of_pos hSigma.posSemidef
    (inner_toEuclideanLin_pos_of_posDef hSigma ha)

/-- `samplerCondCov Sigma a` is positive semidefinite for every positive-semidefinite `Sigma`. -/
theorem posSemidef_samplerCondCov {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (a : EuclideanSpace ℝ ι) : (samplerCondCov Sigma a).PosSemidef := by
  by_cases hv : ⟪a, Sigma.toEuclideanLin a⟫ = 0
  · have hs0 : mahalanobisStdDev Sigma a ^ 2 = 0 := by rw [mahalanobisStdDev_sq hSigma a, hv]
    simpa [samplerCondCov_def, hs0] using hSigma
  · have hv_pos : 0 < ⟪a, Sigma.toEuclideanLin a⟫ :=
      lt_of_le_of_ne (mahalanobisStdDev_sq hSigma a ▸ sq_nonneg _) (Ne.symm hv)
    exact gaussianCondCov_samplerJointCov_of_pos hSigma hv_pos ▸
      (posSemidef_samplerJointCov hSigma a).gaussianCondCov

/-- Agreement of `EuclideanSpace.gaussianCondMean` on `samplerJointMean` and `samplerJointCov`
with `samplerCondMean`. -/
theorem gaussianCondMean_samplerJointMean (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (t : ℝ) :
    (samplerJointMean x₀ a).gaussianCondMean (samplerJointCov Sigma a)
        (WithLp.toLp 2 fun _ : Unit ↦ t) = samplerCondMean x₀ Sigma a t := by
  have hv_pos := inner_toEuclideanLin_pos_of_posDef hSigma ha
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ (posDef_samplerJointCov_inr hSigma ha),
    samplerJointMean_def, sumEquivProd_samplerJointMatrix, samplerJointCov_inl_inr,
    samplerJointCov_inr_inr, inv_const_unit_matrix hv_pos.ne',
    ← mahalanobisStdDev_sq hSigma.posSemidef a]
  ext i
  simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.univ_punit,
    Finset.sum_singleton, Matrix.mul_apply, Matrix.of_apply, PiLp.sub_apply, samplerCondMean_apply]
  ring

/-- Markov kernel `t ↦ N(samplerCondMean x₀ Sigma a t, samplerCondCov Sigma a)` for `X | ⟪a, X⟫`. -/
def samplerCondKernel (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) : Kernel ℝ (EuclideanSpace ℝ ι) where
  toFun t := multivariateGaussian (samplerCondMean x₀ Sigma a t) (samplerCondCov Sigma a)
  measurable' := measurable_multivariateGaussian.comp
    ((measurable_samplerCondMean x₀ Sigma a).prodMk measurable_const)

lemma samplerCondKernel_def (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (t : ℝ) :
    samplerCondKernel x₀ Sigma a t =
      multivariateGaussian (samplerCondMean x₀ Sigma a t) (samplerCondCov Sigma a) := by
  dsimp [samplerCondKernel]; rfl

@[simp, grind =]
lemma samplerCondKernel_apply (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (t : ℝ) :
    samplerCondKernel x₀ Sigma a t =
      multivariateGaussian (samplerCondMean x₀ Sigma a t) (samplerCondCov Sigma a) := by
  dsimp [samplerCondKernel]; rfl

/-- `samplerCondKernel x₀ Sigma a` is a Markov kernel. -/
instance instIsMarkovKernelSamplerCondKernel (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) : IsMarkovKernel (samplerCondKernel x₀ Sigma a) where
  isProbabilityMeasure t := by rw [samplerCondKernel_apply]; infer_instance

/-- Identification of `samplerCondKernel` with `EuclideanSpace.gaussianCondKernel` on `ι ⊕ Unit`. -/
theorem samplerCondKernel_eq_gaussianCondKernel (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (t : ℝ) :
    samplerCondKernel x₀ Sigma a t =
      (samplerJointMean x₀ a).gaussianCondKernel (samplerJointCov Sigma a)
        (WithLp.toLp 2 fun _ : Unit ↦ t) := by
  rw [samplerCondKernel_apply, EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_samplerJointMean x₀ hSigma ha t, gaussianCondCov_samplerJointCov hSigma ha]

/-- Composing any `SFinite` scalar law `ν` with `samplerCondKernel` coincides with pushing
`ν.prod (multivariateGaussian 0 (samplerCondCov …))` forward under `(t, w) ↦ (t, μ_{X|T}(t) + w)`.
-/
theorem compProd_samplerCondKernel_eq_map_prod (ν : Measure ℝ) [SFinite ν]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (a : EuclideanSpace ℝ ι) :
    ν ⊗ₘ samplerCondKernel x₀ Sigma a =
      (ν.prod (multivariateGaussian 0 (samplerCondCov Sigma a))).map
        (fun tw : ℝ × EuclideanSpace ℝ ι ↦ (tw.1, samplerCondMean x₀ Sigma a tw.1 + tw.2)) := by
  have hpsd := posSemidef_samplerCondCov hSigma a
  have hshift (t : ℝ) :
      (multivariateGaussian 0 (samplerCondCov Sigma a)).map
        (fun w ↦ samplerCondMean x₀ Sigma a t + w) = samplerCondKernel x₀ Sigma a t := by
    have hfun : (fun w : EuclideanSpace ℝ ι ↦ samplerCondMean x₀ Sigma a t + w) =
        fun w ↦ (1 : Matrix ι ι ℝ).toEuclideanLin w + samplerCondMean x₀ Sigma a t := by
      ext w i; simp [add_comm]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 hpsd 1
      (samplerCondMean x₀ Sigma a t), samplerCondKernel_apply]; simp
  ext E hE
  rw [Measure.compProd_apply hE, Measure.map_apply (by fun_prop) hE,
    Measure.prod_apply (hE.preimage (by fun_prop))]
  refine lintegral_congr fun t ↦ ?_
  rw [← hshift t, Measure.map_apply (by fun_prop) (measurable_prodMk_left hE)]; rfl

/-- **Gaussian joint projection-conditional factorization**: under `X ~ localInputDist x₀ Sigma`
(`Sigma.PosDef`, `a ≠ 0`), `(⟪a, X⟫, X)` has law
`gaussianReal ⟪a, x₀⟫ (mahalanobisStdDev Sigma a ^ 2).toNNReal ⊗ₘ samplerCondKernel x₀ Sigma a`. -/
theorem map_inner_prod_id_localInputDist (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    (localInputDist x₀ Sigma).map (fun x ↦ (⟪a, x⟫, x)) =
      gaussianReal ⟪a, x₀⟫ (mahalanobisStdDev Sigma a ^ 2).toNNReal ⊗ₘ
        samplerCondKernel x₀ Sigma a := by
  let m := samplerJointMean x₀ a; let S := samplerJointCov Sigma a
  have hS := posSemidef_samplerJointCov hSigma.posSemidef a
  have hjoint : (localInputDist x₀ Sigma).map (samplerJointMatrix a).toEuclideanLin =
      multivariateGaussian m S := by
    have hlin : ((samplerJointMatrix a).toEuclideanLin :
        EuclideanSpace ℝ ι → EuclideanSpace ℝ (ι ⊕ Unit)) =
        fun x ↦ (samplerJointMatrix a).toEuclideanLin x + 0 := by funext x; simp
    rw [localInputDist_def, hlin,
      TauCeti.Probability.map_affine_multivariateGaussian x₀ hSigma.posSemidef
        (samplerJointMatrix a) 0]
    simp [m, S, samplerJointMean_def, samplerJointCov_def]
  let proj : EuclideanSpace ℝ (ι ⊕ Unit) → EuclideanSpace ℝ Unit × EuclideanSpace ℝ ι :=
    fun y ↦ ((EuclideanSpace.sumEquivProd y).2, (EuclideanSpace.sumEquivProd y).1)
  let unUnit : EuclideanSpace ℝ Unit × EuclideanSpace ℝ ι → ℝ × EuclideanSpace ℝ ι :=
    fun p ↦ (p.1.ofLp (), p.2)
  have hcomp : (fun x : EuclideanSpace ℝ ι ↦ (⟪a, x⟫, x)) =
      unUnit ∘ proj ∘ (samplerJointMatrix a).toEuclideanLin := by
    funext x; dsimp only [Function.comp_apply, proj, unUnit]; rw [sumEquivProd_samplerJointMatrix]
  have hmap_lhs : (localInputDist x₀ Sigma).map (fun x ↦ (⟪a, x⟫, x)) =
      ((multivariateGaussian m S).map proj).map unUnit := by
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), hjoint]
  rw [hmap_lhs, EuclideanSpace.map_snd_fst_multivariateGaussian m hS]
  let μU := multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (S.submatrix Sum.inr Sum.inr)
  have heval_T : μU.map (fun u : EuclideanSpace ℝ Unit ↦ u.ofLp ()) =
      gaussianReal ⟪a, x₀⟫ (mahalanobisStdDev Sigma a ^ 2).toNNReal := by
    let e1 : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ : Unit ↦ (1 : ℝ))
    have hfun : (fun u : EuclideanSpace ℝ Unit ↦ u.ofLp ()) = fun u ↦ ⟪e1, u⟫ := by
      funext u; simp [e1, PiLp.inner_apply]
    have hm_snd : (EuclideanSpace.sumEquivProd m).2 = WithLp.toLp 2 (fun _ : Unit ↦ ⟪a, x₀⟫) :=
      congrArg Prod.snd (sumEquivProd_samplerJointMatrix a x₀)
    rw [hfun, TauCeti.Probability.map_inner_multivariateGaussian _ e1
      (posDef_samplerJointCov_inr hSigma ha).posSemidef, hm_snd]
    have hm2 : ⟪e1, WithLp.toLp 2 (fun _ : Unit ↦ ⟪a, x₀⟫)⟫ = ⟪a, x₀⟫ := by
      simp [e1, PiLp.inner_apply]
    have hv2 : ⟪e1, (S.submatrix Sum.inr Sum.inr).toEuclideanLin e1⟫ =
        mahalanobisStdDev Sigma a ^ 2 := by
      rw [mahalanobisStdDev_sq hSigma.posSemidef a]
      simp [S, samplerJointCov_inr_inr, e1, PiLp.inner_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    rw [hm2, hv2]
  ext E hE
  rw [Measure.map_apply (by fun_prop) hE, Measure.compProd_apply (hE.preimage (by fun_prop)),
    Measure.compProd_apply hE, ← heval_T]; symm
  rw [lintegral_map ((samplerCondKernel x₀ Sigma a).measurable_kernel_prodMk_left hE) (by fun_prop)]
  refine lintegral_congr fun u ↦ ?_
  have hu_eq : (WithLp.toLp 2 fun _ : Unit ↦ u.ofLp ()) = u := by ext k; cases k; rfl
  rw [samplerCondKernel_eq_gaussianCondKernel x₀ hSigma ha (u.ofLp ()), hu_eq]; rfl

/-- Product-measure form of `map_inner_prod_id_localInputDist`. -/
theorem map_inner_prod_id_localInputDist_eq_map_prod (x₀ : EuclideanSpace ℝ ι)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    (localInputDist x₀ Sigma).map (fun x ↦ (⟪a, x⟫, x)) =
      ((gaussianReal ⟪a, x₀⟫ (mahalanobisStdDev Sigma a ^ 2).toNNReal).prod
          (multivariateGaussian 0 (samplerCondCov Sigma a))).map
        (fun tw : ℝ × EuclideanSpace ℝ ι ↦ (tw.1, samplerCondMean x₀ Sigma a tw.1 + tw.2)) := by
  rw [map_inner_prod_id_localInputDist x₀ hSigma ha,
    compProd_samplerCondKernel_eq_map_prod _ x₀ hSigma.posSemidef a]

/-- **Gaussian projection-residual reconstruction**: pushing the independent product of
`T ~ N(⟪a, x₀⟫, aᵀ Σ a)` and `W ~ N(0, Σ_{X|T})` forward along `μ_{X|T}(T) + W` recovers
`localInputDist x₀ Sigma`. -/
theorem map_add_samplerCondMean_prod (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    ((gaussianReal ⟪a, x₀⟫ (mahalanobisStdDev Sigma a ^ 2).toNNReal).prod
        (multivariateGaussian 0 (samplerCondCov Sigma a))).map
      (fun tw : ℝ × EuclideanSpace ℝ ι ↦ samplerCondMean x₀ Sigma a tw.1 + tw.2) =
      localInputDist x₀ Sigma := by
  have hcomp : (fun tw : ℝ × EuclideanSpace ℝ ι ↦ samplerCondMean x₀ Sigma a tw.1 + tw.2) =
      Prod.snd ∘ fun tw ↦ (tw.1, samplerCondMean x₀ Sigma a tw.1 + tw.2) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop),
    ← map_inner_prod_id_localInputDist_eq_map_prod x₀ hSigma ha,
    Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id

end GaussianConditionalDecomposition

/-! ### 2. Exact Two-Stage Direct Sampler and Certificate Algorithm -/

/-- Inverse-CDF transform `m₀ + s Φ⁻¹(Φ((b₀ - m₀) / s) + u (1 - Φ((b₀ - m₀) / s)))` mapping
`u ∈ (0, 1)` to `N(m₀, s²)` truncated to `[b₀, ∞)`. -/
def truncatedUpperQuantile (m₀ s b₀ u : ℝ) : ℝ :=
  m₀ + s * (gaussianReal 0 1).quantile
    (stdNormalCDF ((b₀ - m₀) / s) + u * (1 - stdNormalCDF ((b₀ - m₀) / s)))

lemma truncatedUpperQuantile_def (m₀ s b₀ u : ℝ) :
    truncatedUpperQuantile m₀ s b₀ u =
      m₀ + s * (gaussianReal 0 1).quantile
        (stdNormalCDF ((b₀ - m₀) / s) + u * (1 - stdNormalCDF ((b₀ - m₀) / s))) := by rfl

@[fun_prop]
lemma measurable_truncatedUpperQuantile (m₀ s b₀ : ℝ) :
    Measurable (truncatedUpperQuantile m₀ s b₀) := by
  rw [funext (truncatedUpperQuantile_def m₀ s b₀)]
  exact measurable_const.add
    (measurable_const.mul ((gaussianReal 0 1).measurable_quantile.comp (by fun_prop)))

/-- Standard uniform measure `uniformMeasure 0 1` equals `volume.restrict (Set.Ioo 0 1)`. -/
lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  have h1 : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by simp
  rw [h1, one_smul, ← restrict_Ioo_eq_restrict_Ioc]

/-- **Probability integral transform for upper-truncated normal laws**: for `0 < s`, pushing
`uniformMeasure 0 1` forward under `truncatedUpperQuantile m₀ s b₀` yields
`truncatedNormalMeasure m₀ (s ^ 2).toNNReal (Set.Ici b₀)`. -/
theorem map_truncatedUpperQuantile_uniformMeasure (m₀ : ℝ) {s : ℝ} (hs : 0 < s) (b₀ : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).map (truncatedUpperQuantile m₀ s b₀) =
      TauCeti.Probability.truncatedNormalMeasure m₀ (s ^ 2).toNNReal (Set.Ici b₀) := by
  let v : ℝ≥0 := (s ^ 2).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hs)).ne'
  have hsqrt : √(v : ℝ) = s := by rw [Real.coe_toNNReal _ (sq_nonneg s), Real.sqrt_sq hs.le]
  have hs₁ : Real.toEReal ⁻¹' Set.Ioo (b₀ : EReal) ⊤ ⊆ Set.Ici b₀ := fun _ hx ↦
    (EReal.coe_lt_coe_iff.mp hx.1).le
  have hs₂ : Set.Ici b₀ ⊆ Real.toEReal ⁻¹' Set.Icc (b₀ : EReal) ⊤ := fun _ hx ↦
    ⟨EReal.coe_le_coe_iff.mpr hx, le_top⟩
  let ν := TauCeti.Probability.truncatedNormalMeasure m₀ v (Set.Ici b₀)
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt hv
      (EReal.coe_lt_top b₀) hs₁
  have htop : Real.toEReal ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by ext x; simp
  have hq_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, truncatedUpperQuantile m₀ s b₀ u = ν.quantile u :=
    fun u hu ↦ by
      rw [TauCeti.Probability.quantile_truncatedNormalMeasure (m := m₀) hv (EReal.coe_lt_top b₀)
          hs₁ hs₂ hu, EReal.preimage_coe_Iic, htop, probReal_univ, ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m₀ hv, hsqrt, ← stdNormalCDF_def,
        truncatedUpperQuantile_def]
  rw [uniformMeasure_zero_one_eq_restrict_Ioo,
    Measure.map_congr ((ae_restrict_mem measurableSet_Ioo).mono hq_eq)]
  exact Measure.map_quantile_volume_Ioo ν

section TwoStageDirectSampler

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Specialization of `truncatedUpperQuantile` to `m₀ = ⟪a, x₀⟫` and `s = mahalanobisStdDev Σ a`. -/
lemma truncatedUpperQuantile_mahalanobis (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (b₀ u : ℝ) :
    truncatedUpperQuantile ⟪a, x₀⟫ (mahalanobisStdDev Sigma a) b₀ u =
      ⟪a, x₀⟫ + mahalanobisStdDev Sigma a * (gaussianReal 0 1).quantile
        (stdNormalCDF (mahalanobisSignedDist Sigma x₀ a b₀) +
          u * (1 - stdNormalCDF (mahalanobisSignedDist Sigma x₀ a b₀))) := by
  rw [truncatedUpperQuantile_def, mahalanobisSignedDist_def]

/-- Step (i) of the direct sampler: under `Sigma.PosDef` and `a ≠ 0`, pushing `uniformMeasure 0 1`
along `truncatedUpperQuantile ⟪a, x₀⟫ (mahalanobisStdDev Sigma a) b₀` gives the truncated marginal
`truncatedNormalMeasure ⟪a, x₀⟫ (mahalanobisStdDev Sigma a ^ 2).toNNReal (Set.Ici b₀)`. -/
theorem map_truncatedUpperQuantile_mahalanobis (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).map
        (truncatedUpperQuantile ⟪a, x₀⟫ (mahalanobisStdDev Sigma a) b₀) =
      TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
        (mahalanobisStdDev Sigma a ^ 2).toNNReal (Set.Ici b₀) :=
  map_truncatedUpperQuantile_uniformMeasure ⟪a, x₀⟫ (mahalanobisStdDev_pos hSigma ha) b₀

/-- Output distribution of the two-stage direct sampler: pushforward of the independent product of
`T ~ truncatedNormalMeasure ⟪a, x₀⟫ (mahalanobisStdDev Sigma a ^ 2).toNNReal (Set.Ici b₀)` and
`W ~ multivariateGaussian 0 (samplerCondCov Sigma a)` along `(t, w) ↦ samplerCondMean … t + w`. -/
def directSamplerLaw (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι)
    (b₀ : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ((TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
        (mahalanobisStdDev Sigma a ^ 2).toNNReal (Set.Ici b₀)).prod
      (multivariateGaussian 0 (samplerCondCov Sigma a))).map
    (fun tw : ℝ × EuclideanSpace ℝ ι ↦ samplerCondMean x₀ Sigma a tw.1 + tw.2)

lemma directSamplerLaw_def (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    directSamplerLaw x₀ Sigma a b₀ =
      ((TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
            (mahalanobisStdDev Sigma a ^ 2).toNNReal (Set.Ici b₀)).prod
          (multivariateGaussian 0 (samplerCondCov Sigma a))).map
        (fun tw : ℝ × EuclideanSpace ℝ ι ↦ samplerCondMean x₀ Sigma a tw.1 + tw.2) := by rfl

private lemma isProbabilityMeasure_truncatedIci (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    IsProbabilityMeasure (TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
      (mahalanobisStdDev Sigma a ^ 2).toNNReal (Set.Ici b₀)) :=
  TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt
    ((Real.toNNReal_pos.mpr (sq_pos_of_pos (mahalanobisStdDev_pos hSigma ha))).ne')
    (EReal.coe_lt_top b₀) (fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx.1).le)

/-- Under `Sigma.PosDef` and `a ≠ 0`, `directSamplerLaw x₀ Sigma a b₀` is a probability measure. -/
theorem isProbabilityMeasure_directSamplerLaw (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    IsProbabilityMeasure (directSamplerLaw x₀ Sigma a b₀) := by
  let _ := isProbabilityMeasure_truncatedIci x₀ hSigma ha b₀
  rw [directSamplerLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- **Exactness of the two-stage direct sampler on the single-component half-space**: for
`Sigma.PosDef` and `a ≠ 0`, `directSamplerLaw x₀ Sigma a b₀` equals
`(localInputDist x₀ Sigma)[| {x | b₀ ≤ ⟪a, x⟫}]`. -/
theorem directSamplerLaw_eq_cond_halfspace (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    directSamplerLaw x₀ Sigma a b₀ = (localInputDist x₀ Sigma)[| {x | b₀ ≤ ⟪a, x⟫}] := by
  let μT := gaussianReal ⟪a, x₀⟫ (mahalanobisStdDev Sigma a ^ 2).toNNReal
  let νT := TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
    (mahalanobisStdDev Sigma a ^ 2).toNNReal (Set.Ici b₀)
  let _ := isProbabilityMeasure_truncatedIci x₀ hSigma ha b₀
  let κ := samplerCondKernel x₀ Sigma a; let H : Set (EuclideanSpace ℝ ι) := {x | b₀ ≤ ⟪a, x⟫}
  have hH_meas : MeasurableSet H := measurableSet_le measurable_const (by fun_prop)
  have hdirect_compProd : directSamplerLaw x₀ Sigma a b₀ = (νT ⊗ₘ κ).map Prod.snd := by
    have hcomp : (fun tw : ℝ × EuclideanSpace ℝ ι ↦ samplerCondMean x₀ Sigma a tw.1 + tw.2) =
        Prod.snd ∘ fun tw ↦ (tw.1, samplerCondMean x₀ Sigma a tw.1 + tw.2) := rfl
    rw [directSamplerLaw_def, hcomp, ← Measure.map_map measurable_snd (by fun_prop),
      ← compProd_samplerCondKernel_eq_map_prod νT x₀ hSigma.posSemidef a]
  have hPH : localInputDist x₀ Sigma H = μT (Set.Ici b₀) := by
    have hpre : H = (fun x : EuclideanSpace ℝ ι ↦ ⟪a, x⟫) ⁻¹' Set.Ici b₀ := rfl
    rw [hpre, ← Measure.map_apply (by fun_prop) measurableSet_Ici,
      map_inner_localInputDist x₀ a hSigma.posSemidef, ← mahalanobisStdDev_sq hSigma.posSemidef a]
  have hν_smul : νT = (μT (Set.Ici b₀))⁻¹ • μT.restrict (Set.Ici b₀) := by
    rw [show νT = μT[|Set.Ici b₀] from TauCeti.Probability.truncatedNormalMeasure_def _ _ _]
    ext B hB; rw [cond_apply' hB, smul_apply, Measure.restrict_apply hB, inter_comm, smul_eq_mul]
  ext A hA
  have hsnd_pre : (Prod.snd : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) ⁻¹' A =
      Set.univ ×ˢ A := by ext p; simp
  rw [hdirect_compProd, Measure.map_apply measurable_snd hA, hsnd_pre,
    Measure.compProd_apply_prod MeasurableSet.univ hA, Measure.restrict_univ, hν_smul,
    lintegral_smul_measure, smul_eq_mul, cond_apply hH_meas, hPH]
  congr 1
  have hinter : H ∩ A = (fun x : EuclideanSpace ℝ ι ↦ (⟪a, x⟫, x)) ⁻¹' (Set.Ici b₀ ×ˢ A) := by
    ext x; simp [H]
  rw [← Measure.compProd_apply_prod measurableSet_Ici hA,
    ← map_inner_prod_id_localInputDist x₀ hSigma ha,
    Measure.map_apply (by fun_prop) (measurableSet_Ici.prod hA), ← hinter]

/-- Single-draw Stage 2 sample map: given `(u, z) ~ U(0, 1) × N(0, I)` and covariance factor `L`,
outputs `samplerCondMean x₀ Sigma a (truncatedUpperQuantile ⟪a, x₀⟫ s b₀ u) + L z`. -/
def directSamplerStage2 (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι)
    (b₀ : ℝ) (L : Matrix ι ι ℝ) (uz : ℝ × EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  samplerCondMean x₀ Sigma a
    (truncatedUpperQuantile ⟪a, x₀⟫ (mahalanobisStdDev Sigma a) b₀ uz.1) + L.toEuclideanLin uz.2

lemma directSamplerStage2_def (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (b₀ : ℝ) (L : Matrix ι ι ℝ) (uz : ℝ × EuclideanSpace ℝ ι) :
    directSamplerStage2 x₀ Sigma a b₀ L uz =
      samplerCondMean x₀ Sigma a
        (truncatedUpperQuantile ⟪a, x₀⟫ (mahalanobisStdDev Sigma a) b₀ uz.1) +
        L.toEuclideanLin uz.2 := by rfl

@[simp, grind =]
lemma directSamplerStage2_apply (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (b₀ : ℝ) (L : Matrix ι ι ℝ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    directSamplerStage2 x₀ Sigma a b₀ L (u, z) =
      samplerCondMean x₀ Sigma a
        (truncatedUpperQuantile ⟪a, x₀⟫ (mahalanobisStdDev Sigma a) b₀ u) +
        L.toEuclideanLin z := by rfl

@[fun_prop]
lemma measurable_directSamplerStage2 (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (b₀ : ℝ) (L : Matrix ι ι ℝ) :
    Measurable (directSamplerStage2 x₀ Sigma a b₀ L) := by
  rw [funext (directSamplerStage2_def x₀ Sigma a b₀ L)]; fun_prop

/-- For any factor `L * Lᵀ = samplerCondCov Sigma a`, Stage 2 pushes
`(uniformMeasure 0 1).prod (multivariateGaussian 0 1)` to `directSamplerLaw x₀ Sigma a b₀`. -/
theorem map_directSamplerStage2_eq_directSamplerLaw (x₀ : EuclideanSpace ℝ ι)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ)
    {L : Matrix ι ι ℝ} (hL : L * Lᵀ = samplerCondCov Sigma a) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
        (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).map (directSamplerStage2 x₀ Sigma a b₀ L) =
      directSamplerLaw x₀ Sigma a b₀ := by
  have hcomp : directSamplerStage2 x₀ Sigma a b₀ L =
      (fun tw : ℝ × EuclideanSpace ℝ ι ↦ samplerCondMean x₀ Sigma a tw.1 + tw.2) ∘
        Prod.map (truncatedUpperQuantile ⟪a, x₀⟫ (mahalanobisStdDev Sigma a) b₀)
          L.toEuclideanLin := by funext uz; exact directSamplerStage2_def x₀ Sigma a b₀ L uz
  have hL_map : (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map L.toEuclideanLin =
      multivariateGaussian 0 (samplerCondCov Sigma a) := by
    have hlin : (L.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
        fun z ↦ L.toEuclideanLin z + 0 := by funext z; simp
    rw [hlin, TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0]
    simp [hL]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    map_truncatedUpperQuantile_mahalanobis x₀ hSigma ha b₀, hL_map, directSamplerLaw_def]

/-- Stage 2 with any factor `L * Lᵀ = samplerCondCov Sigma a` generates exact samples from
`(localInputDist x₀ Sigma)[| {x | b₀ ≤ ⟪a, x⟫}]`. -/
theorem map_directSamplerStage2_eq_cond_halfspace (x₀ : EuclideanSpace ℝ ι)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ)
    {L : Matrix ι ι ℝ} (hL : L * Lᵀ = samplerCondCov Sigma a) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
        (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).map (directSamplerStage2 x₀ Sigma a b₀ L) =
      (localInputDist x₀ Sigma)[| {x | b₀ ≤ ⟪a, x⟫}] := by
  rw [map_directSamplerStage2_eq_directSamplerLaw x₀ hSigma ha b₀ hL,
    directSamplerLaw_eq_cond_halfspace x₀ hSigma ha b₀]

/-- `L = CFC.sqrt (samplerCondCov Sigma a)` satisfies `L * Lᵀ = samplerCondCov Sigma a`. -/
theorem cfcSqrt_mul_transpose_samplerCondCov {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (a : EuclideanSpace ℝ ι) :
    CFC.sqrt (samplerCondCov Sigma a) * (CFC.sqrt (samplerCondCov Sigma a))ᵀ =
      samplerCondCov Sigma a :=
  (posSemidef_samplerCondCov hSigma a).sqrt_mul_transpose_sqrt

/-- Canonical Stage 2 instantiation with `L = CFC.sqrt (samplerCondCov Sigma a)`. -/
theorem map_directSamplerStage2_cfcSqrt_eq_cond_halfspace (x₀ : EuclideanSpace ℝ ι)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
        (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).map
      (directSamplerStage2 x₀ Sigma a b₀ (CFC.sqrt (samplerCondCov Sigma a))) =
      (localInputDist x₀ Sigma)[| {x | b₀ ≤ ⟪a, x⟫}] :=
  map_directSamplerStage2_eq_cond_halfspace x₀ hSigma ha b₀
    (cfcSqrt_mul_transpose_samplerCondCov hSigma.posSemidef a)

/-- **`n`-sample i.i.d. correctness of Stage 2**: applying `directSamplerStage2` coordinatewise to
`n` i.i.d. draws `(U_i, Z_i) ~ U(0, 1) × N(0, I)` produces `n` i.i.d. draws from
`(localInputDist x₀ Sigma)[| {x | b₀ ≤ ⟪a, x⟫}]`. -/
theorem map_pi_directSamplerStage2_eq_pi_cond_halfspace (n : ℕ) (x₀ : EuclideanSpace ℝ ι)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ)
    {L : Matrix ι ι ℝ} (hL : L * Lᵀ = samplerCondCov Sigma a) :
    (Measure.pi fun _ : Fin n ↦
        (TauCeti.Probability.uniformMeasure 0 1).prod
          (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).map
      (fun uzs i ↦ directSamplerStage2 x₀ Sigma a b₀ L (uzs i)) =
      Measure.pi fun _ : Fin n ↦ (localInputDist x₀ Sigma)[| {x | b₀ ≤ ⟪a, x⟫}] := by
  rw [Measure.pi_map_pi fun _ : Fin n ↦
    (measurable_directSamplerStage2 x₀ Sigma a b₀ L).aemeasurable]
  simp_rw [map_directSamplerStage2_eq_cond_halfspace x₀ hSigma ha b₀ hL]

end TwoStageDirectSampler

section LocalCertificateStage1

variable {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
  (b : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) (w : Fin m → ℝ) (γ : ℝ)
  (x₀ : EuclideanSpace ℝ (Fin p)) (Sigma : Matrix (Fin p) (Fin p) ℝ)

/-- Stage 1 violation certificate `(d^*_Σ(x₀), Φ(-d^*_Σ(x₀)), v^*)` computed from an optimal LP
basis `B₀` at reference input `x₀` and covariance `Sigma`. -/
def localCertificateStage1 : ℝ × ℝ × EuclideanSpace ℝ (Fin p) :=
  let a := violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w
  let b₀ := violationHalfspaceOffset w (affineOffsetVec A b B₀ hcard) γ
  let dstar := mahalanobisSignedDist Sigma x₀ a b₀
  (dstar, stdNormalCDF (-dstar), mostSensitiveDir Sigma a)

lemma localCertificateStage1_def :
    localCertificateStage1 A B b B₀ hcard w γ x₀ Sigma =
      let a := violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w
      let b₀ := violationHalfspaceOffset w (affineOffsetVec A b B₀ hcard) γ
      let dstar := mahalanobisSignedDist Sigma x₀ a b₀
      (dstar, stdNormalCDF (-dstar), mostSensitiveDir Sigma a) := by rfl

@[simp, grind =]
lemma localCertificateStage1_fst :
    (localCertificateStage1 A B b B₀ hcard w γ x₀ Sigma).1 =
      mahalanobisSignedDist Sigma x₀ (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w)
        (violationHalfspaceOffset w (affineOffsetVec A b B₀ hcard) γ) := by rfl

@[simp, grind =]
lemma localCertificateStage1_snd_fst :
    (localCertificateStage1 A B b B₀ hcard w γ x₀ Sigma).2.1 =
      stdNormalCDF (-mahalanobisSignedDist Sigma x₀
        (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w)
        (violationHalfspaceOffset w (affineOffsetVec A b B₀ hcard) γ)) := by rfl

@[simp, grind =]
lemma localCertificateStage1_snd_snd :
    (localCertificateStage1 A B b B₀ hcard w γ x₀ Sigma).2.2 =
      mostSensitiveDir Sigma (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w) := by rfl

end LocalCertificateStage1

/-! ### 3. Total-Variation Error Bound and Mills-Ratio Squared-Distance Refinement -/

/-- For any two finite measures `μ` and `ν` and any measurable `f : α → ℝ` bounded in magnitude by
`1`, `|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ tvDist μ ν`. -/
theorem abs_integral_sub_le_tvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f)
    (hbound : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ tvDist μ ν := by
  let s := μ.toSignedMeasure - ν.toSignedMeasure
  let p := s.toJordanDecomposition.posPart
  let q := s.toJordanDecomposition.negPart
  have hnorm : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by simpa only [Real.norm_eq_abs] using hbound x
  have hadd : μ + q = ν + p := by
    ext A hA
    have hreal : μ.real A + q.real A = ν.real A + p.real A := by
      linarith [s.apply_eq_posPart_real_sub_negPart_real hA,
        Measure.toSignedMeasure_sub_apply (μ := μ) (ν := ν) hA]
    rw [add_apply, ← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := q),
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, hreal,
      ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, add_apply, ofReal_measureReal,
      ofReal_measureReal]
  have hint (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hnorm)
  have h1 : ∫ x, f x ∂μ + ∫ x, f x ∂q = ∫ x, f x ∂ν + ∫ x, f x ∂p := by
    rw [← integral_add_measure (hint μ) (hint q), hadd, integral_add_measure (hint ν) (hint p)]
  have hint_eq : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, f x ∂p - ∫ x, f x ∂q := by linarith
  have hp_le : |∫ x, f x ∂p| ≤ p.real Set.univ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (.of_forall hnorm)
  have hq_le : |∫ x, f x ∂q| ≤ q.real Set.univ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (.of_forall hnorm)
  rw [hint_eq, tvDist, etvDist_eq_posPart_univ_add_negPart_univ,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def]
  exact (abs_sub _ _).trans (add_le_add hp_le hq_le)

/-- **Eventwise conditioning perturbation bound**: conditioning a finite measure `μ` on two
measurable events `E₁, E₂` of positive measure with `μ.real (symmDiff E₁ E₂) ≤ ε` changes the
probability of every measurable event `A` by at most `ε / μ.real E₁`. -/
theorem abs_cond_real_sub_le_of_symmDiff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hp₁ : 0 < μ.real E₁) (hp₂ : 0 < μ.real E₂) {ε : ℝ} (hε : μ.real (symmDiff E₁ E₂) ≤ ε)
    {A : Set Ω} (hA : MeasurableSet A) :
    |(μ[|E₁]).real A - (μ[|E₂]).real A| ≤ ε / μ.real E₁ := by
  let p₁ := μ.real E₁; let p₂ := μ.real E₂
  let q₁ := (μ[|E₁]).real A; let q₂ := (μ[|E₂]).real A
  have hq₁_eq : q₁ = μ.real (E₁ ∩ A) / p₁ := by
    simp [q₁, p₁, measureReal_def, cond_apply hE₁ μ A, div_eq_inv_mul]
  have hq₂_eq : q₂ = μ.real (E₂ ∩ A) / p₂ := by
    simp [q₂, p₂, measureReal_def, cond_apply hE₂ μ A, div_eq_inv_mul]
  have hq₂_nonneg : 0 ≤ q₂ := measureReal_nonneg
  have hq₂_le_one : q₂ ≤ 1 := by
    rw [hq₂_eq, div_le_one hp₂]; exact measureReal_mono inter_subset_left
  have hp₁q₁ : p₁ * q₁ = μ.real (E₁ ∩ A) := by rw [hq₁_eq, mul_div_cancel₀ _ hp₁.ne']
  have hp₂q₂ : p₂ * q₂ = μ.real (E₂ ∩ A) := by rw [hq₂_eq, mul_div_cancel₀ _ hp₂.ne']
  have hsplit (B : Set Ω) (hB : MeasurableSet B) :
      μ.real (E₁ ∩ B) - μ.real (E₂ ∩ B) = μ.real ((E₁ \ E₂) ∩ B) - μ.real ((E₂ \ E₁) ∩ B) := by
    have hu1 : E₁ ∩ B = ((E₁ ∩ E₂) ∩ B) ∪ ((E₁ \ E₂) ∩ B) := by
      ext x; simp only [mem_inter_iff, mem_union, mem_sdiff]; tauto
    have hu2 : E₂ ∩ B = ((E₁ ∩ E₂) ∩ B) ∪ ((E₂ \ E₁) ∩ B) := by
      ext x; simp only [mem_inter_iff, mem_union, mem_sdiff]; tauto
    have hd1 : Disjoint ((E₁ ∩ E₂) ∩ B) ((E₁ \ E₂) ∩ B) :=
      disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1.2 hx1.1.2
    have hd2 : Disjoint ((E₁ ∩ E₂) ∩ B) ((E₂ \ E₁) ∩ B) :=
      disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1.2 hx1.1.1
    rw [hu1, measureReal_union hd1 ((hE₁.diff hE₂).inter hB), hu2,
      measureReal_union hd2 ((hE₂.diff hE₁).inter hB)]; ring
  have hsplitE : p₂ - p₁ = μ.real (E₂ \ E₁) - μ.real (E₁ \ E₂) := by
    have hU := hsplit Set.univ MeasurableSet.univ
    simp only [inter_univ] at hU; dsimp only [p₁, p₂]; linarith
  have hsymm : μ.real (E₁ \ E₂) + μ.real (E₂ \ E₁) = μ.real (symmDiff E₁ E₂) := by
    change μ.real (E₁ \ E₂) + μ.real (E₂ \ E₁) = μ.real ((E₁ \ E₂) ∪ (E₂ \ E₁))
    rw [measureReal_union disjoint_sdiff_sdiff (hE₂.diff hE₁)]
  have hprod : p₁ * (q₁ - q₂) =
      (μ.real ((E₁ \ E₂) ∩ A) - q₂ * μ.real (E₁ \ E₂)) +
        (q₂ * μ.real (E₂ \ E₁) - μ.real ((E₂ \ E₁) ∩ A)) := by
    calc
      p₁ * (q₁ - q₂) = (p₁ * q₁ - p₂ * q₂) + (p₂ - p₁) * q₂ := by ring
      _ = (μ.real (E₁ ∩ A) - μ.real (E₂ ∩ A)) + (p₂ - p₁) * q₂ := by rw [hp₁q₁, hp₂q₂]
      _ = _ := by rw [hsplit A hA, hsplitE]; ring
  have hle1 : μ.real ((E₁ \ E₂) ∩ A) ≤ μ.real (E₁ \ E₂) := measureReal_mono inter_subset_left
  have hle2 : μ.real ((E₂ \ E₁) ∩ A) ≤ μ.real (E₂ \ E₁) := measureReal_mono inter_subset_left
  have hnn1 : 0 ≤ μ.real (E₁ \ E₂) := measureReal_nonneg
  have hnn2 : 0 ≤ μ.real (E₂ \ E₁) := measureReal_nonneg
  have hnnA1 : 0 ≤ μ.real ((E₁ \ E₂) ∩ A) := measureReal_nonneg
  have hnnA2 : 0 ≤ μ.real ((E₂ \ E₁) ∩ A) := measureReal_nonneg
  have habs_mul : |p₁ * (q₁ - q₂)| ≤ ε := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> rw [hprod] <;> nlinarith
  rw [abs_mul, abs_of_pos hp₁] at habs_mul
  exact (le_div_iff₀' hp₁).mpr habs_mul

/-- **Total-variation conditioning perturbation bound**: under the hypotheses of
`abs_cond_real_sub_le_of_symmDiff`, `tvDist (μ[|E₁]) (μ[|E₂]) ≤ 2 * ε / μ.real E₁`. -/
theorem tvDist_cond_le_of_symmDiff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hp₁ : 0 < μ.real E₁) (hp₂ : 0 < μ.real E₂) {ε : ℝ} (hε : μ.real (symmDiff E₁ E₂) ≤ ε) :
    tvDist (μ[|E₁]) (μ[|E₂]) ≤ 2 * ε / μ.real E₁ := by
  let _ : IsProbabilityMeasure (μ[|E₁]) :=
    cond_isProbabilityMeasure (fun h0 ↦ hp₁.ne' (by simp [measureReal_def, h0]))
  let _ : IsProbabilityMeasure (μ[|E₂]) :=
    cond_isProbabilityMeasure (fun h0 ↦ hp₂.ne' (by simp [measureReal_def, h0]))
  have hc_nn : 0 ≤ ε / μ.real E₁ := div_nonneg (measureReal_nonneg.trans hε) hp₁.le
  have hetv : etvDist (μ[|E₁]) (μ[|E₂]) ≤ 2 * ENNReal.ofReal (ε / μ.real E₁) := by
    rw [etvDist_le_two_mul_iff (by simp)]; intro A hA
    have hdiff := (abs_le.mp (abs_cond_real_sub_le_of_symmDiff μ hE₁ hE₂ hp₁ hp₂ hε hA)).2
    rw [← ofReal_measureReal (μ := μ[|E₁]) (s := A), ← ofReal_measureReal (μ := μ[|E₂]) (s := A),
      ← ENNReal.ofReal_add measureReal_nonneg hc_nn]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  simpa [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn, mul_div_assoc] using
    ENNReal.toReal_mono (by finiteness) hetv

/-- **Gaussian tail-ratio squared-distance bound**: for `dstar ≤ ρmin` and `0 ≤ J`,
`J * Φ(-ρmin) / Φ(-dstar) ≤ J * exp(-(ρmin² - dstar²) / 2)`. -/
theorem exit_div_gaussianQ_le_exp_sq_gap {J dstar ρmin : ℝ} (hJ : 0 ≤ J) (hd : dstar ≤ ρmin) :
    J * stdNormalCDF (-ρmin) / stdNormalCDF (-dstar) ≤
      J * Real.exp (-(ρmin ^ 2 - dstar ^ 2) / 2) := by
  rw [stdNormalCDF_neg_eq_gaussianQ, stdNormalCDF_neg_eq_gaussianQ, div_le_iff₀ (gaussianQ_pos _)]
  refine (mul_le_mul_of_nonneg_left (gaussianQ_le_exp_mul_gaussianQ hd) hJ).trans_eq ?_
  rw [show -(ρmin - dstar) * (ρmin + dstar) = -(ρmin ^ 2 - dstar ^ 2) by ring]; ring

/-- **Additive squared-margin condition**: when `0 < J`, `0 < δ`, `dstar ≤ ρmin`, and
`2 * log (J / δ) ≤ ρmin² - dstar²`, we have `J * Φ(-ρmin) / Φ(-dstar) ≤ δ`. -/
theorem exit_div_gaussianQ_le_of_sq_margin_gap {J δ dstar ρmin : ℝ} (hJ : 0 < J) (hδ : 0 < δ)
    (hd : dstar ≤ ρmin) (hgap : 2 * Real.log (J / δ) ≤ ρmin ^ 2 - dstar ^ 2) :
    J * stdNormalCDF (-ρmin) / stdNormalCDF (-dstar) ≤ δ := by
  refine (exit_div_gaussianQ_le_exp_sq_gap hJ.le hd).trans ?_
  have hexp : Real.exp (-(ρmin ^ 2 - dstar ^ 2) / 2) ≤ δ / J :=
    (Real.exp_le_exp.mpr (by linarith : -(ρmin ^ 2 - dstar ^ 2) / 2 ≤ -Real.log (J / δ))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (div_pos hJ hδ), inv_div])
  exact (mul_le_mul_of_nonneg_left hexp hJ.le).trans_eq (mul_div_cancel₀ δ hJ.ne')

section LocalPipelineSampler

variable {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
  {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}

/-- Stage 1 rate certificate guarantee: `(localCertificateStage1 …).2.1` approximates
`violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ …)` within `ε₀`. -/
theorem localCertificateStage1_rate_approx
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1)
    (hsmall : SmallPerturbationCondition Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀)
    (w : Fin m → ℝ) (γ : ℝ) (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0) :
    |(localCertificateStage1 A B b (activeConstraints A (affinePredictor B b x₀) z₀)
          h.activeConstraints_card_eq w γ x₀ Sigma).2.1 -
        violationRate (localInputDist x₀ Sigma)
          (linearViolationSet w γ (lpOptimalSol A c ∘ affinePredictor B b))| ≤ ε₀ := by
  rw [localCertificateStage1_snd_fst, abs_sub_comm]
  exact local_violation_rate_approx h hSigma hε₀ hsmall w γ ha

private lemma local_symmDiff_halfspace_le_compl
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    (w : Fin m → ℝ) (γ : ℝ) (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x)) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀; let hc := h.activeConstraints_card_eq
    let H : Set (EuclideanSpace ℝ (Fin p)) :=
      {x | violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ ≤
        ⟪violationHalfspaceNormal (affineCoeffMatrix A B B₀ hc) w, x⟫}
    MeasurableSet H ∧ 0 < (localInputDist x₀ Sigma).real H ∧
      (localInputDist x₀ Sigma).real (symmDiff (linearViolationSet w γ z) H) ≤
        (localInputDist x₀ Sigma).real (basisRegion A B b B₀ hc)ᶜ := by
  intro B₀ hc H
  refine ⟨measurableSet_le measurable_const (by fun_prop), ?_, measureReal_mono fun x hx ↦ ?_⟩
  · rw [localInputDist_real_halfspace_ge x₀ hSigma ha]; exact stdNormalCDF_pos _
  · by_contra hx0; rw [mem_compl_iff, not_not] at hx0
    have hinter := h.linearViolationSet_inter_eq_singleComponent w γ hz
    rcases hx with ⟨hxS, hxH⟩ | ⟨hxH, hxS⟩
    · exact hxH (mem_singleComponentViolationSet_iff.mp (hinter ▸ ⟨hxS, hx0⟩)).2
    · exact hxS ((hinter.symm ▸ mem_singleComponentViolationSet_iff.mpr ⟨hx0, hxH⟩).1)

/-- **Eventwise accuracy of `directSamplerLaw` against `Q_local` for any optimal LP selector**:
event probabilities differ by at most `ε₀ / ν_local`. -/
theorem directSamplerLaw_event_error_le_of_selector
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1) (hsmall : SmallPerturbationCondition Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀)
    (w : Fin m → ℝ) (γ : ℝ) (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x))
    (hS : MeasurableSet (linearViolationSet w γ z))
    (hν : 0 < violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z))
    {E : Set (EuclideanSpace ℝ (Fin p))} (hE : MeasurableSet E) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀; let hc := h.activeConstraints_card_eq
    |(directSamplerLaw x₀ Sigma (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hc) w)
          (violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ)).real E -
        (violationDistribution (localInputDist x₀ Sigma) (linearViolationSet w γ z)).real E| ≤
      ε₀ / violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) := by
  intro B₀ hc
  have ⟨hH_meas, hH_pos, hsymm⟩ := local_symmDiff_halfspace_le_compl h hSigma w γ ha hz
  rw [directSamplerLaw_eq_cond_halfspace x₀ hSigma ha _, violationDistribution_eq_cond,
    abs_sub_comm]
  exact abs_cond_real_sub_le_of_symmDiff (localInputDist x₀ Sigma) hS hH_meas hν hH_pos
    (hsymm.trans (localInputDist_compl_basisRegion_le_of_smallPerturbation h hSigma hε₀ hsmall)) hE

/-- **Total-variation accuracy of `directSamplerLaw` against `Q_local` for any optimal LP
selector**: `tvDist (directSamplerLaw …) (violationDistribution P_local S) ≤ 2 * ε₀ / ν_local`. -/
theorem directSamplerLaw_tvDist_le_of_selector
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1) (hsmall : SmallPerturbationCondition Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀)
    (w : Fin m → ℝ) (γ : ℝ) (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x))
    (hS : MeasurableSet (linearViolationSet w γ z))
    (hν : 0 < violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z)) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀; let hc := h.activeConstraints_card_eq
    tvDist (directSamplerLaw x₀ Sigma (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hc) w)
          (violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ))
        (violationDistribution (localInputDist x₀ Sigma) (linearViolationSet w γ z)) ≤
      2 * ε₀ / violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) := by
  intro B₀ hc
  have ⟨hH_meas, hH_pos, hsymm⟩ := local_symmDiff_halfspace_le_compl h hSigma w γ ha hz
  rw [directSamplerLaw_eq_cond_halfspace x₀ hSigma ha _, violationDistribution_eq_cond, tvDist_comm]
  exact tvDist_cond_le_of_symmDiff (localInputDist x₀ Sigma) hS hH_meas hν hH_pos
    (hsymm.trans (localInputDist_compl_basisRegion_le_of_smallPerturbation h hSigma hε₀ hsmall))

/-- **Bounded-expectation accuracy of `directSamplerLaw` against `Q_local`**: for measurable `f`
with `∀ x, |f x| ≤ 1`, expectations differ by at most `2 * ε₀ / ν_local`. -/
theorem directSamplerLaw_integral_error_le_of_selector
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1) (hsmall : SmallPerturbationCondition Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀)
    (w : Fin m → ℝ) (γ : ℝ) (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x))
    (hS : MeasurableSet (linearViolationSet w γ z))
    (hν : 0 < violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z))
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : Measurable f) (hbound : ∀ x, |f x| ≤ 1) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀; let hc := h.activeConstraints_card_eq
    |∫ x, f x ∂directSamplerLaw x₀ Sigma
          (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hc) w)
          (violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ) -
        ∫ x, f x ∂violationDistribution (localInputDist x₀ Sigma) (linearViolationSet w γ z)| ≤
      2 * ε₀ / violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) := by
  intro B₀ hc
  let _ := isProbabilityMeasure_directSamplerLaw x₀ hSigma ha
    (violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ)
  let _ : IsFiniteMeasure
      (violationDistribution (localInputDist x₀ Sigma) (linearViolationSet w γ z)) := by
    rw [violationDistribution_eq_cond]; infer_instance
  exact (abs_integral_sub_le_tvDist _ _ hf hbound).trans
    (directSamplerLaw_tvDist_le_of_selector h hSigma hε₀ hsmall w γ ha hz hS hν)

/-- Specialization of `directSamplerLaw_tvDist_le_of_selector` to `lpOptimalSol A c ∘ θ`. -/
theorem directSamplerLaw_tvDist_le
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1) (hsmall : SmallPerturbationCondition Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀)
    (w : Fin m → ℝ) (γ : ℝ) (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0)
    (hS : MeasurableSet (linearViolationSet w γ (lpOptimalSol A c ∘ affinePredictor B b)))
    (hν : 0 < violationRate (localInputDist x₀ Sigma)
      (linearViolationSet w γ (lpOptimalSol A c ∘ affinePredictor B b))) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀; let hc := h.activeConstraints_card_eq
    tvDist (directSamplerLaw x₀ Sigma (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hc) w)
          (violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ))
        (violationDistribution (localInputDist x₀ Sigma)
          (linearViolationSet w γ (lpOptimalSol A c ∘ affinePredictor B b))) ≤
      2 * ε₀ / violationRate (localInputDist x₀ Sigma)
        (linearViolationSet w γ (lpOptimalSol A c ∘ affinePredictor B b)) := by
  intro B₀ hc
  refine directSamplerLaw_tvDist_le_of_selector h hSigma hε₀ hsmall w γ ha (fun x hx ↦ ?_) hS hν
  dsimp only [Function.comp_apply]; rw [h.lpOptimalSol_eq_affine_on_basisRegion hx]
  exact h.lpPrimalOptimal_affine_on_basisRegion hx

/-- Existence of a globally Borel-measurable optimal LP selector whose `linearViolationSet` is
measurable and satisfies the `directSamplerLaw` total-variation bound whenever `0 < ν_local`. -/
theorem exists_measurable_selector_directSamplerLaw_tvDist_le
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1) (hsmall : SmallPerturbationCondition Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀)
    (w : Fin m → ℝ) (γ : ℝ) (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀; let hc := h.activeConstraints_card_eq
    ∃ z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ,
      Measurable z ∧ MeasurableSet (linearViolationSet w γ z) ∧
      (∀ x, (∃ z', lpPrimalFeasible A (affinePredictor B b x) z') →
        lpPrimalOptimal A (affinePredictor B b x) c (z x)) ∧
      (0 < violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) →
        tvDist (directSamplerLaw x₀ Sigma
              (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hc) w)
              (violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ))
            (violationDistribution (localInputDist x₀ Sigma) (linearViolationSet w γ z)) ≤
          2 * ε₀ / violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z)) := by
  intro B₀ hc
  obtain ⟨z, hz_meas, hz_opt, _⟩ := exists_measurable_lpOptimalSol_of_nondegenerate h
  have hS := measurableSet_linearViolationSet_of_measurable w γ hz_meas
  exact ⟨z, hz_meas, hS, hz_opt, fun hν ↦
    directSamplerLaw_tvDist_le_of_selector h hSigma hε₀ hsmall w γ ha
      (fun x hx ↦ hz_opt x ⟨_, (h.lpPrimalOptimal_affine_on_basisRegion hx).1⟩) hS hν⟩

/-- Union-bound exit estimate in terms of `minFacetMargin`:
`P_local(X ∉ X₀) ≤ J * Φ(-ρ_min(x₀))`. -/
theorem localInputDist_compl_basisRegion_le_card_mul_stdNormalCDF
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    (hne : (nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq).Nonempty) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀; let hc := h.activeConstraints_card_eq
    (localInputDist x₀ Sigma).real (basisRegion A B b B₀ hc)ᶜ ≤
      ((nontrivialFacets A B B₀ hc).card : ℝ) *
        stdNormalCDF (-minFacetMargin Sigma x₀ A B b B₀ hc hne) := by
  intro B₀ hc
  refine (localInputDist_compl_basisRegion_le_sum h hSigma).trans ?_
  refine (Finset.sum_le_sum fun j hj ↦
    strictAnti_stdNormalCDF_neg.antitone (minFacetMargin_le _ _ _ _ _ _ _ hne hj)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Combined two-step exit-to-violation tail ratio bound (`P_local(X ∉ X₀) / Φ(-d^*_Σ)`):
`P_local(X ∉ X₀) / Φ(-d^*_Σ) ≤ J * Φ(-ρ_min) / Φ(-d^*_Σ) ≤ J * exp(-(ρ_min² - d^{*2}_Σ) / 2)`. -/
theorem exit_div_stdNormalCDF_le_exp_sq_gap
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    (hne : (nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq).Nonempty) (w : Fin m → ℝ) (γ : ℝ)
    (hd : mahalanobisSignedDist Sigma x₀
        (violationHalfspaceNormal (affineCoeffMatrix A B
          (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w)
        (violationHalfspaceOffset w (affineOffsetVec A b
          (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) γ) ≤
      minFacetMargin Sigma x₀ A B b
        (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq hne) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀; let hc := h.activeConstraints_card_eq
    let J : ℝ := (nontrivialFacets A B B₀ hc).card
    let ρmin := minFacetMargin Sigma x₀ A B b B₀ hc hne
    let dstar := mahalanobisSignedDist Sigma x₀
      (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hc) w)
      (violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ)
    (localInputDist x₀ Sigma).real (basisRegion A B b B₀ hc)ᶜ / stdNormalCDF (-dstar) ≤
        J * stdNormalCDF (-ρmin) / stdNormalCDF (-dstar) ∧
      J * stdNormalCDF (-ρmin) / stdNormalCDF (-dstar) ≤
        J * Real.exp (-(ρmin ^ 2 - dstar ^ 2) / 2) :=
  ⟨div_le_div_of_nonneg_right
      (localInputDist_compl_basisRegion_le_card_mul_stdNormalCDF h hSigma hne)
      (stdNormalCDF_pos _).le, exit_div_gaussianQ_le_exp_sq_gap (Nat.cast_nonneg _) hd⟩

/-- **Non-asymptotic true-`ν_local` total-variation bound**: when `dstar ≤ minFacetMargin` and
`r := J * exp(-(ρ_min² - dstar²) / 2) < 1`, `0 < ν_local` and
`tvDist (directSamplerLaw …) (violationDistribution P_local S) ≤ 2 * r / (1 - r)`. -/
theorem directSamplerLaw_tvDist_le_of_sq_margin_ratio
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    (hne : (nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq).Nonempty) (w : Fin m → ℝ) (γ : ℝ)
    (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0)
    (hd : mahalanobisSignedDist Sigma x₀
        (violationHalfspaceNormal (affineCoeffMatrix A B
          (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w)
        (violationHalfspaceOffset w (affineOffsetVec A b
          (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) γ) ≤
      minFacetMargin Sigma x₀ A B b
        (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq hne)
    (hr : ((nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq).card : ℝ) *
      Real.exp (-(minFacetMargin Sigma x₀ A B b
          (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq hne ^ 2 -
        mahalanobisSignedDist Sigma x₀
          (violationHalfspaceNormal (affineCoeffMatrix A B
            (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w)
          (violationHalfspaceOffset w (affineOffsetVec A b
            (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) γ) ^ 2) /
        2) < 1)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x))
    (hS : MeasurableSet (linearViolationSet w γ z)) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀; let hc := h.activeConstraints_card_eq
    let a := violationHalfspaceNormal (affineCoeffMatrix A B B₀ hc) w
    let b₀ := violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ
    let dstar := mahalanobisSignedDist Sigma x₀ a b₀
    let ρmin := minFacetMargin Sigma x₀ A B b B₀ hc hne
    let r := ((nontrivialFacets A B B₀ hc).card : ℝ) * Real.exp (-(ρmin ^ 2 - dstar ^ 2) / 2)
    0 < violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) ∧
      tvDist (directSamplerLaw x₀ Sigma a b₀)
          (violationDistribution (localInputDist x₀ Sigma) (linearViolationSet w γ z)) ≤
        2 * r / (1 - r) := by
  intro B₀ hc a b₀ dstar ρmin r
  have hPhi_pos : 0 < stdNormalCDF (-dstar) := stdNormalCDF_pos _
  have hexit_le :
      (localInputDist x₀ Sigma).real (basisRegion A B b B₀ hc)ᶜ ≤ r * stdNormalCDF (-dstar) :=
    (div_le_iff₀ hPhi_pos).mp <|
      (exit_div_stdNormalCDF_le_exp_sq_gap h hSigma hne w γ hd).1.trans
        (exit_div_stdNormalCDF_le_exp_sq_gap h hSigma hne w γ hd).2
  have hrate_lb : (1 - r) * stdNormalCDF (-dstar) ≤
      violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) := by
    have habs := abs_violationRate_sub_stdNormalCDF_le_compl h hSigma w γ ha hz
    linarith [(abs_sub_le_iff.mp habs).2]
  have hν_pos : 0 < violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) :=
    (mul_pos (sub_pos.mpr hr) hPhi_pos).trans_le hrate_lb
  refine ⟨hν_pos, ?_⟩
  have ⟨hH_meas, hH_pos, hsymm⟩ := local_symmDiff_halfspace_le_compl h hSigma w γ ha hz
  rw [directSamplerLaw_eq_cond_halfspace x₀ hSigma ha b₀, violationDistribution_eq_cond,
    tvDist_comm]
  refine (tvDist_cond_le_of_symmDiff (localInputDist x₀ Sigma) hS hH_meas hν_pos hH_pos
    (hsymm.trans hexit_le)).trans ?_
  have hr_nn : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.mpr hr) hPhi_pos)
    hrate_lb).trans_eq ?_
  rw [← mul_assoc, mul_div_mul_right (2 * r) (1 - r) hPhi_pos.ne']

/-- Squared-margin-gap corollary for `directSamplerLaw` against `Q_local`: when `δ ∈ (0, 1)` and
`2 * log (J / δ) ≤ ρ_min² - dstar²`, we have `0 < ν_local` and `tvDist ≤ 2 * δ / (1 - δ)`. -/
theorem directSamplerLaw_tvDist_le_of_sq_margin_gap
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) (hSigma : Sigma.PosDef)
    (hne : (nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq).Nonempty) (w : Fin m → ℝ) (γ : ℝ)
    (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hgap : 2 * Real.log (((nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq).card : ℝ) / δ) ≤
      minFacetMargin Sigma x₀ A B b
          (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq hne ^ 2 -
        mahalanobisSignedDist Sigma x₀
          (violationHalfspaceNormal (affineCoeffMatrix A B
            (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w)
          (violationHalfspaceOffset w (affineOffsetVec A b
            (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) γ) ^ 2)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x))
    (hS : MeasurableSet (linearViolationSet w γ z)) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀; let hc := h.activeConstraints_card_eq
    0 < violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) ∧
      tvDist (directSamplerLaw x₀ Sigma (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hc) w)
            (violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ))
          (violationDistribution (localInputDist x₀ Sigma) (linearViolationSet w γ z)) ≤
        2 * δ / (1 - δ) := by
  intro B₀ hc
  let J : ℝ := (nontrivialFacets A B B₀ hc).card
  let dstar := mahalanobisSignedDist Sigma x₀
    (violationHalfspaceNormal (affineCoeffMatrix A B B₀ hc) w)
    (violationHalfspaceOffset w (affineOffsetVec A b B₀ hc) γ)
  let ρmin := minFacetMargin Sigma x₀ A B b B₀ hc hne
  let r := J * Real.exp (-(ρmin ^ 2 - dstar ^ 2) / 2)
  have hJ_one : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr (Finset.one_le_card.mpr hne)
  have hJ_pos : 0 < J := zero_lt_one.trans_le hJ_one
  have hlog_pos := Real.log_pos ((one_lt_div hδ.1).mpr (hδ.2.trans_le hJ_one))
  have hρ_pos : 0 < ρmin := h.minFacetMargin_pos hSigma hne
  have hd : dstar ≤ ρmin := by nlinarith [hρ_pos, hlog_pos, hgap]
  have hexp : Real.exp (-(ρmin ^ 2 - dstar ^ 2) / 2) ≤ δ / J :=
    (Real.exp_le_exp.mpr (by linarith : -(ρmin ^ 2 - dstar ^ 2) / 2 ≤ -Real.log (J / δ))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (div_pos hJ_pos hδ.1), inv_div])
  have hr_le_δ : r ≤ δ :=
    (mul_le_mul_of_nonneg_left hexp hJ_pos.le).trans_eq (mul_div_cancel₀ δ hJ_pos.ne')
  have ⟨hν_pos, htv⟩ := directSamplerLaw_tvDist_le_of_sq_margin_ratio h hSigma hne w γ ha hd
    (hr_le_δ.trans_lt hδ.2) hz hS
  refine ⟨hν_pos, htv.trans ?_⟩
  have hr_nn : 0 ≤ r := mul_nonneg hJ_pos.le (Real.exp_pos _).le
  rw [div_le_div_iff₀ (sub_pos.mpr (hr_le_δ.trans_lt hδ.2)) (sub_pos.mpr hδ.2)]
  nlinarith

end LocalPipelineSampler

/-! ### 4. Whitening Decomposition (`Y = Σ^{-1/2}(X - x₀)`) -/

/-- Whitened half-space offset `\tilde b = b₀ - ⟪a, x₀⟫`. -/
def whitenedOffset {ι : Type*} [Fintype ι] (x₀ a : EuclideanSpace ℝ ι) (b₀ : ℝ) : ℝ :=
  b₀ - ⟪a, x₀⟫

lemma whitenedOffset_def {ι : Type*} [Fintype ι] (x₀ a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    whitenedOffset x₀ a b₀ = b₀ - ⟪a, x₀⟫ := by rfl

section WhiteningDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Whitening map `y = (CFC.sqrt Sigma)⁻¹ (x - x₀)`. -/
def whitenMap (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ((CFC.sqrt Sigma)⁻¹).toEuclideanLin (x - x₀)

lemma whitenMap_def (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    whitenMap x₀ Sigma x = ((CFC.sqrt Sigma)⁻¹).toEuclideanLin (x - x₀) := by rfl

@[simp, grind =]
lemma whitenMap_apply (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    whitenMap x₀ Sigma x = ((CFC.sqrt Sigma)⁻¹).toEuclideanLin (x - x₀) := by rfl

/-- Inverse whitening map `x = x₀ + CFC.sqrt Sigma y`. -/
def unwhitenMap (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  x₀ + (CFC.sqrt Sigma).toEuclideanLin y

lemma unwhitenMap_def (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    unwhitenMap x₀ Sigma y = x₀ + (CFC.sqrt Sigma).toEuclideanLin y := by rfl

@[simp, grind =]
lemma unwhitenMap_apply (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    unwhitenMap x₀ Sigma y = x₀ + (CFC.sqrt Sigma).toEuclideanLin y := by rfl

/-- Whitened half-space normal `\tilde a = (CFC.sqrt Sigma) a`. -/
def whitenedNormal (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (CFC.sqrt Sigma).toEuclideanLin a

lemma whitenedNormal_def (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    whitenedNormal Sigma a = (CFC.sqrt Sigma).toEuclideanLin a := by rfl

private lemma isUnit_det_cfcSqrt {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) :
    IsUnit (CFC.sqrt Sigma).det := by
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  have hsq := CFC.sqrt_mul_sqrt_self Sigma hSigma.posSemidef.nonneg
  have hp := hSigma.det_pos
  rw [← hsq, Matrix.det_mul, hdet, mul_zero] at hp; exact lt_irrefl 0 hp

/-- `unwhitenMap` is a left inverse of `whitenMap` when `Sigma.PosDef`. -/
theorem unwhitenMap_whitenMap (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) (x : EuclideanSpace ℝ ι) :
    unwhitenMap x₀ Sigma (whitenMap x₀ Sigma x) = x := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_cfcSqrt hSigma)]

/-- `whitenMap` is a left inverse of `unwhitenMap` when `Sigma.PosDef`. -/
theorem whitenMap_unwhitenMap (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) (y : EuclideanSpace ℝ ι) :
    whitenMap x₀ Sigma (unwhitenMap x₀ Sigma y) = y := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_cfcSqrt hSigma)]

/-- **Whitening Gaussian pushforward**: under `X ~ localInputDist x₀ Sigma` (`Sigma.PosDef`),
`whitenMap x₀ Sigma X = Σ^{-1/2}(X - x₀)` has standard normal law `multivariateGaussian 0 1`. -/
theorem map_whitenMap_localInputDist (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) :
    (localInputDist x₀ Sigma).map (whitenMap x₀ Sigma) =
      multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
  have hcomp : whitenMap x₀ Sigma =
      (fun z : EuclideanSpace ℝ ι ↦
        (1 : Matrix ι ι ℝ).toEuclideanLin z + (-((CFC.sqrt Sigma)⁻¹).toEuclideanLin x₀)) ∘
        fun x ↦ ((CFC.sqrt Sigma)⁻¹).toEuclideanLin x := by
    funext x; rw [whitenMap_def, map_sub]; simp [sub_eq_add_neg]
  rw [localInputDist_def, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.map_inv_cfcSqrt_multivariateGaussian hSigma x₀,
    TauCeti.Probability.map_affine_multivariateGaussian _ Matrix.PosSemidef.one 1 _]; simp

/-- Pushing `multivariateGaussian 0 1` along `unwhitenMap x₀ Sigma` recovers
`localInputDist x₀ Sigma`. -/
theorem map_unwhitenMap_multivariateGaussian_one (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) :
    (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map (unwhitenMap x₀ Sigma) =
      localInputDist x₀ Sigma := by
  have hfun : unwhitenMap x₀ Sigma = fun y ↦ (CFC.sqrt Sigma).toEuclideanLin y + x₀ := by
    funext y; rw [unwhitenMap_def, add_comm]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one
    (CFC.sqrt Sigma) x₀, localInputDist_def]; simp [hSigma.sqrt_mul_transpose_sqrt]

/-- Symmetry identity `⟪a, Σ^{1/2} y⟫ = ⟪whitenedNormal Sigma a, y⟫`. -/
lemma inner_whitenedNormal_eq (Sigma : Matrix ι ι ℝ) (a y : EuclideanSpace ℝ ι) :
    ⟪a, (CFC.sqrt Sigma).toEuclideanLin y⟫ = ⟪whitenedNormal Sigma a, y⟫ := by
  have hpsd := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Sigma)
  rw [inner_toEuclideanLin_symm (by ext i j; simpa using hpsd.isHermitian.apply i j),
    whitenedNormal_def]

/-- **Whitened half-space equivalence**: `b₀ ≤ ⟪a, x₀ + Σ^{1/2} y⟫` holds iff
`whitenedOffset x₀ a b₀ ≤ ⟪whitenedNormal Sigma a, y⟫`. -/
theorem unwhitenMap_halfspace_iff (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (b₀ : ℝ) (y : EuclideanSpace ℝ ι) :
    b₀ ≤ ⟪a, unwhitenMap x₀ Sigma y⟫ ↔
      whitenedOffset x₀ a b₀ ≤ ⟪whitenedNormal Sigma a, y⟫ := by
  rw [unwhitenMap_def, inner_add_right, inner_whitenedNormal_eq Sigma a y, whitenedOffset_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The Euclidean norm of `whitenedNormal Sigma a` equals `mahalanobisStdDev Sigma a`. -/
theorem norm_whitenedNormal {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (a : EuclideanSpace ℝ ι) : ‖whitenedNormal Sigma a‖ = mahalanobisStdDev Sigma a := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mahalanobisStdDev_nonneg Sigma a)).mp ?_
  rw [← real_inner_self_eq_norm_sq, whitenedNormal_def]
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ)
    (CFC.sqrt Sigma) (1 : Matrix ι ι ℝ) a
  have h1 (z : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin z = z := by simp
  have hmul : (CFC.sqrt Sigma)ᴴ * (1 : Matrix ι ι ℝ) * CFC.sqrt Sigma = Sigma := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Sigma)).isHermitian.eq, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self Sigma hSigma.nonneg]
  rw [h1, hmul] at h; rw [h, mahalanobisStdDev_sq hSigma a]

private lemma mahalanobisStdDev_one_whitenedNormal {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (a : EuclideanSpace ℝ ι) :
    mahalanobisStdDev (1 : Matrix ι ι ℝ) (whitenedNormal Sigma a) = mahalanobisStdDev Sigma a := by
  have h1 : (1 : Matrix ι ι ℝ) = (1 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ) := by simp
  rw [h1, mahalanobisStdDev_smul_one zero_le_one, one_mul, norm_whitenedNormal hSigma a]

/-- For `Sigma.PosDef` and `a ≠ 0`, `whitenedNormal Sigma a ≠ 0`. -/
lemma whitenedNormal_ne_zero {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) : whitenedNormal Sigma a ≠ 0 := by
  rw [← norm_pos_iff, norm_whitenedNormal hSigma.posSemidef a]
  exact mahalanobisStdDev_pos hSigma ha

/-- Agreement of Mahalanobis signed distance in whitened coordinates with `mahalanobisSignedDist`.
-/
theorem mahalanobisSignedDist_whitened (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    mahalanobisSignedDist (1 : Matrix ι ι ℝ) 0 (whitenedNormal Sigma a) (whitenedOffset x₀ a b₀) =
      mahalanobisSignedDist Sigma x₀ a b₀ := by
  have h1 : (1 : Matrix ι ι ℝ) = (1 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ) := by simp
  rw [h1, mahalanobisSignedDist_smul_one zero_lt_one, inner_zero_right, sub_zero, div_one,
    whitenedOffset_def, norm_whitenedNormal hSigma a, mahalanobisSignedDist_def]

/-- Mapping the whitened conditional mean through `unwhitenMap x₀ Sigma` recovers
`samplerCondMean x₀ Sigma a t`. -/
theorem unwhitenMap_samplerCondMean (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (a : EuclideanSpace ℝ ι) (t : ℝ) :
    unwhitenMap x₀ Sigma (samplerCondMean 0 (1 : Matrix ι ι ℝ) (whitenedNormal Sigma a)
        (t - ⟪a, x₀⟫)) = samplerCondMean x₀ Sigma a t := by
  have hmul : (CFC.sqrt Sigma).toEuclideanLin (whitenedNormal Sigma a) =
      Sigma.toEuclideanLin a := by
    ext i
    simp [whitenedNormal_def, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      CFC.sqrt_mul_sqrt_self Sigma hSigma.nonneg]
  rw [samplerCondMean_def, unwhitenMap_def, mahalanobisStdDev_one_whitenedNormal hSigma a]
  simp only [inner_zero_right, sub_zero, zero_add, Matrix.toLpLin_one, LinearMap.id_coe, id_eq,
    map_smul, hmul, samplerCondMean_def]

/-- Conjugating `samplerCondCov 1 (whitenedNormal Σ a)` by `CFC.sqrt Sigma` recovers
`samplerCondCov Sigma a`. -/
theorem cfcSqrt_mul_samplerCondCov_whitened {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (a : EuclideanSpace ℝ ι) :
    CFC.sqrt Sigma * samplerCondCov (1 : Matrix ι ι ℝ) (whitenedNormal Sigma a) *
        (CFC.sqrt Sigma)ᵀ = samplerCondCov Sigma a := by
  let u := (whitenedNormal Sigma a).ofLp
  have hvec : CFC.sqrt Sigma *ᵥ u = Sigma *ᵥ a.ofLp := by
    simp [u, whitenedNormal_def, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      CFC.sqrt_mul_sqrt_self Sigma hSigma.nonneg]
  ext i j
  rw [samplerCondCov_def, mahalanobisStdDev_one_whitenedNormal hSigma a]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    hSigma.sqrt_mul_transpose_sqrt, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    samplerCondCov_apply]
  congr 2
  calc
    (CFC.sqrt Sigma * Matrix.vecMulVec ((1 : Matrix ι ι ℝ) *ᵥ u) ((1 : Matrix ι ι ℝ) *ᵥ u) *
        (CFC.sqrt Sigma)ᵀ) i j
        = ∑ l : ι, (CFC.sqrt Sigma *ᵥ u) i * (CFC.sqrt Sigma j l * u l) := by
          simp only [Matrix.one_mulVec, Matrix.mul_apply, Matrix.vecMulVec_apply,
            Matrix.transpose_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (CFC.sqrt Sigma *ᵥ u) i * (CFC.sqrt Sigma *ᵥ u) j := (Finset.mul_sum _ _ _).symm
    _ = (Sigma *ᵥ a.ofLp) i * (Sigma *ᵥ a.ofLp) j := by rw [hvec]

/-- **Equivalence of whitened and direct samplers**: running `directSamplerLaw` on the whitened
standard-Gaussian half-space `(0, 1, Σ^{1/2} a, b₀ - ⟪a, x₀⟫)` and mapping back via
`unwhitenMap x₀ Sigma` recovers `directSamplerLaw x₀ Sigma a b₀`. -/
theorem map_unwhitenMap_directSamplerLaw (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    (directSamplerLaw 0 (1 : Matrix ι ι ℝ) (whitenedNormal Sigma a)
        (whitenedOffset x₀ a b₀)).map (unwhitenMap x₀ Sigma) =
      directSamplerLaw x₀ Sigma a b₀ := by
  let a_t := whitenedNormal Sigma a; let b_t := whitenedOffset x₀ a b₀
  have ha_t : a_t ≠ 0 := whitenedNormal_ne_zero hSigma ha
  let L_t := CFC.sqrt (samplerCondCov (1 : Matrix ι ι ℝ) a_t)
  have hL_t := cfcSqrt_mul_transpose_samplerCondCov Matrix.PosSemidef.one a_t
  let L := CFC.sqrt Sigma * L_t
  have hL : L * Lᵀ = samplerCondCov Sigma a := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L_t, hL_t, ← Matrix.mul_assoc,
      cfcSqrt_mul_samplerCondCov_whitened hSigma.posSemidef a]
  have hunw_meas : Measurable (unwhitenMap x₀ Sigma) := by
    rw [funext (unwhitenMap_def x₀ Sigma)]; fun_prop
  rw [← map_directSamplerStage2_eq_directSamplerLaw 0 Matrix.PosDef.one ha_t b_t hL_t,
    ← map_directSamplerStage2_eq_directSamplerLaw x₀ hSigma ha b₀ hL,
    Measure.map_map hunw_meas (measurable_directSamplerStage2 0 1 a_t b_t L_t)]
  congr 1; funext uz
  have hquant :
      truncatedUpperQuantile ⟪a_t, 0⟫ (mahalanobisStdDev (1 : Matrix ι ι ℝ) a_t) b_t uz.1 =
        truncatedUpperQuantile ⟪a, x₀⟫ (mahalanobisStdDev Sigma a) b₀ uz.1 - ⟪a, x₀⟫ := by
    rw [inner_zero_right, mahalanobisStdDev_one_whitenedNormal hSigma.posSemidef a,
      truncatedUpperQuantile_def, truncatedUpperQuantile_def]
    simp only [b_t, whitenedOffset_def, sub_zero]; ring
  have hmean := unwhitenMap_samplerCondMean x₀ hSigma.posSemidef a
    (truncatedUpperQuantile ⟪a, x₀⟫ (mahalanobisStdDev Sigma a) b₀ uz.1)
  have hlin : (CFC.sqrt Sigma).toEuclideanLin (L_t.toEuclideanLin uz.2) =
      L.toEuclideanLin uz.2 := by ext i; simp [L, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  calc
    unwhitenMap x₀ Sigma (directSamplerStage2 0 (1 : Matrix ι ι ℝ) a_t b_t L_t uz)
        = unwhitenMap x₀ Sigma (samplerCondMean 0 (1 : Matrix ι ι ℝ) a_t
            (truncatedUpperQuantile ⟪a, x₀⟫ (mahalanobisStdDev Sigma a) b₀ uz.1 - ⟪a, x₀⟫)) +
            (CFC.sqrt Sigma).toEuclideanLin (L_t.toEuclideanLin uz.2) := by
          rw [directSamplerStage2_def, hquant, unwhitenMap_def, unwhitenMap_def, map_add, add_assoc]
    _ = directSamplerStage2 x₀ Sigma a b₀ L uz := by rw [hmean, hlin, directSamplerStage2_def]

end WhiteningDecomposition

end Papers.arxiv_2608_04474
