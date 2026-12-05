module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan D. Bindoff, "A Flat Connection: The
   Pooling Factor and the Geometry of Centring in Hierarchical MCMC", arXiv:2606.19655 (v1),
   https://arxiv.org/abs/2606.19655. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2606_19655.EhresmannFlatness
public import Papers.arxiv_2606_19655.LogisticGlmm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Reparameterisations, Prior-Fraction Comparative Statics, and Working-Metric Curvature

This module formalizes the practitioner reparameterisation guidance, prior-fraction comparative
statics and asymptotic limits, the direct bridge between the general product-bundle Ehresmann
connection framework and the two-level centred logistic GLMM, and the working-metric rotational
curvature analysis from Aidan D. Bindoff, *"A Flat Connection: The Pooling Factor and the Geometry
of Centring in Hierarchical MCMC"* (`arXiv:2606.19655v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_19655.glmmGFFMatrix_det_pos`,
  `Papers.arxiv_2606_19655.glmmGFFMatrix_isUnit_det`,
  `Papers.arxiv_2606_19655.ehresmannConnection_glmm_mu`,
  `Papers.arxiv_2606_19655.ehresmannConnection_glmm_sigma`,
  `Papers.arxiv_2606_19655.glmm_scoreDifferentialLM_horizontalLift_eq_zero`,
  `Papers.arxiv_2606_19655.glmm_finrank_ker_scoreDifferential_eq_two`: Direct bridge showing that
  `ehresmannConnection` evaluated on `glmmGFFMatrix` and `glmmGBFMatrix` has nonsingular fiber block
  for $\sigma \ne 0$, reproduces `glmmGroupConnMu` and `glmmGroupConnSigma`, annihilates the score
  differential along horizontal lifts, and has a two-dimensional horizontal score-kernel subspace.
* `Papers.arxiv_2606_19655.benchmarkGroupCount`, `Papers.arxiv_2606_19655.benchmarkBeta`,
  `Papers.arxiv_2606_19655.benchmarkCovariates`, `Papers.arxiv_2606_19655.benchmarkResponses`,
  `Papers.arxiv_2606_19655.benchmarkAlpha`,
  `Papers.arxiv_2606_19655.benchmark_intended_domain_nonvacuity`: Concrete $J = 8, n_j = 3, P = 2$
  intended-domain logistic GLMM benchmark instantiating all standing hypotheses with
  $\pi_j \in (0, 1)$, $F_j < 0$, and $F_j^{\mathrm{full}} = 0$.
* `Papers.arxiv_2606_19655.partialNonCentering`,
  `Papers.arxiv_2606_19655.partialNonCenteringCoord`,
  `Papers.arxiv_2606_19655.partialNonCenteringEquiv`,
  `Papers.arxiv_2606_19655.groupPartialNonCentering`,
  `Papers.arxiv_2606_19655.priorFraction_mem_Icc`: Per-group partial non-centering
  $\alpha_j = \mu + \sigma^{w_j} \tilde{\alpha}_j^{(w_j)}$ interpolating between centred ($w_j = 0$)
  and non-centred ($w_j = 1$) coordinates, with adaptive weight $w_j = \pi_j \in [0, 1]$.
* `Papers.arxiv_2606_19655.horizCorrectedCoord`, `Papers.arxiv_2606_19655.horizCorrectedParam`,
  `Papers.arxiv_2606_19655.horizCorrectedEquiv`, `Papers.arxiv_2606_19655.horizProposalAlpha`,
  `Papers.arxiv_2606_19655.precisionWeightedResidual`,
  `Papers.arxiv_2606_19655.sdWeightedResidual`,
  `Papers.arxiv_2606_19655.hasDerivAt_precisionWeightedResidual_along_priorHorizontalLift`,
  `Papers.arxiv_2606_19655.hasDerivAt_sdWeightedResidual_along_priorHorizontalLift`:
  Horizontally-corrected linear reparameterisation, connection-corrected proposal pre-displacement,
  and the contrast between the precision-weighted Gaussian score residual
  $(\alpha_j - \mu)/\sigma^2$ (horizontal for $A$) and SD-weighted non-centering
  $(\alpha_j - \mu)/\sigma$ (non-horizontal in the $\sigma$ direction).
* `Papers.arxiv_2606_19655.priorFraction_strictAntiOn_sigma`,
  `Papers.arxiv_2606_19655.priorFraction_strictAntiOn_info`,
  `Papers.arxiv_2606_19655.tendsto_priorFraction_atTop_sigma`,
  `Papers.arxiv_2606_19655.tendsto_priorFraction_zero_sigma`,
  `Papers.arxiv_2606_19655.tendsto_priorFraction_zero_info`,
  `Papers.arxiv_2606_19655.tendsto_priorFraction_atTop_info`: Strict monotonicity of $\pi_j$ in
  $\sigma$ and $S_j$ and the four asymptotic limits ($\sigma \to \infty$, $\sigma \to 0$,
  $S_j \to 0$, and $S_j \to \infty$).
* `Papers.arxiv_2606_19655.workingMetricConnection`,
  `Papers.arxiv_2606_19655.bivariateRotMatrix`,
  `Papers.arxiv_2606_19655.bivariateAnisoDiag`,
  `Papers.arxiv_2606_19655.bivariatePriorPrecision`,
  `Papers.arxiv_2606_19655.bivariatePrecisionDerivTheta1AtZero`,
  `Papers.arxiv_2606_19655.bivariatePrecisionDerivTheta2AtZero`,
  `Papers.arxiv_2606_19655.workingCurvatureOperator`,
  `Papers.arxiv_2606_19655.workingCurvatureOperator_identity_eq`,
  `Papers.arxiv_2606_19655.det_workingCurvatureOperator_identity_pos`,
  `Papers.arxiv_2606_19655.det_workingCurvatureOperator_aniso_pos`: Working-metric Ehresmann
  connections $A_M = -M_{FF}^{-1} G_{BF}$ and the bivariate correlated-prior model demonstrating
  analytically that fixed working metrics ($M_{FF} = I_2$ and $M_{FF} = \mathrm{diag}(1, 3)$)
  generate non-zero trace-free rotational curvature with strictly positive determinant.

## Source correspondence

* Section 3.4 (`\label{sec:which_connection}`, lines 720–724) and Section 3.6
  (`\label{sec:universal_flat}`, lines 807–810): `precisionWeightedResidual`, `sdWeightedResidual`,
  `glmmConnMu_gaussianPrior`, `glmmConnSigma_gaussianPrior`,
  `hasDerivAt_precisionWeightedResidual_along_priorHorizontalLift`,
  `hasDerivAt_sdWeightedResidual_along_priorHorizontalLift`,
  `deriv_sdWeightedResidual_sigma_priorHorizontalLift_ne_zero`.
* Section 5.2–5.4 and Section 6.1–6.2 (`\label{sec:simulation}`,
  lines 1534–1593): `glmmGFFMatrix_isSymm`, `glmmGFFMatrix_det_pos`, `glmmGFFMatrix_isUnit_det`,
  `ehresmannConnection_glmm_mu`, `ehresmannConnection_glmm_sigma`,
  `glmm_scoreDifferentialLM_horizontalLift_eq_zero`,
  `glmm_ker_scoreDifferential_eq_horizontalSubspace`,
  `glmm_finrank_ker_scoreDifferential_eq_two`, `benchmarkGroupCount`, `benchmarkBeta`,
  `benchmarkCovariates`, `benchmarkResponses`, `benchmarkAlpha`,
  `benchmark_intended_domain_nonvacuity`, `priorFraction_strictAntiOn_sigma`,
  `priorFraction_strictAntiOn_info`.
* Section 7.1 (`\label{sec:guidance}`, lines 1708–1775):
  `partialNonCentering`, `partialNonCenteringCoord`, `partialNonCentering_zero_weight`,
  `partialNonCentering_one_weight`, `partialNonCentering_coord`,
  `partialNonCenteringCoord_apply`, `partialNonCenteringEquiv`, `groupPartialNonCentering`,
  `groupPartialNonCenteringCoord`, `groupPartialNonCenteringEquiv`, `priorFraction_mem_Icc`,
  `glmmPriorFraction_mem_Icc`.
* Section 7.4 (`\label{sec:reparam}`, Equation 18,
  lines 1847–1910): `horizCorrectedCoord`, `horizCorrectedParam`, `horizCorrectedEquiv`,
  `horizCorrectedCoord_translate_horizontal`,
  `hasDerivAt_horizCorrectedCoord_along_horizontal`.
* Section 7.5 (`\label{sec:guidance_horizontal}`, lines 1912–1942): `horizProposalAlpha`,
  `horizCorrectedCoord_horizProposalAlpha`.
* Section 7.6 (`\label{sec:guidance_prior}`, Remark 7,
  lines 1944–1975): `tendsto_priorFraction_atTop_sigma`, `tendsto_priorFraction_zero_sigma`,
  `tendsto_priorFraction_zero_info`, `tendsto_priorFraction_atTop_info`.
* Section 9.2 (`\label{sec:discussion}`, Figure 8, lines 2086–2191): `workingMetricConnection`,
  `bivariateRotMatrix`,
  `bivariateAnisoDiag`, `bivariatePriorPrecision`, `bivariatePriorPrecision_isSymm`,
  `bivariatePriorPrecision_det`, `bivariatePrecisionDerivTheta1AtZero`,
  `bivariatePrecisionDerivTheta2AtZero`, `hasDerivAt_bivariatePriorPrecision_theta1_at_zero`,
  `hasDerivAt_bivariatePriorPrecision_theta2_at_zero`, `workingCurvatureOperator`,
  `workingCurvatureOperator_identity_eq`, `trace_workingCurvatureOperator_identity_eq_zero`,
  `det_workingCurvatureOperator_identity_pos`, `workingCurvatureOperator_identity_ne_zero`,
  `anisoWorkingMetricInv`, `trace_workingCurvatureOperator_aniso_eq_zero`,
  `det_workingCurvatureOperator_aniso_pos`, `workingCurvatureOperator_aniso_ne_zero`,
  `det_workingCurvatureOperator_aniso_lt_identity`.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2606_19655

/-! ### Bridge Between `EhresmannFlatness` and `LogisticGlmm` -/

/-- Explicit diagonal representation of `glmmGFFMatrix` derived from its entry lemmas. -/
theorem glmmGFFMatrix_eq_diagonal {J P : ℕ} (n : Fin J → ℕ) (σ : ℝ) (α : Fin J → ℝ)
    (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ) :
    glmmGFFMatrix n σ α x β = Matrix.diagonal fun j ↦ glmmGFFEntry (n j) σ (α j) (x j) β := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]
/-- The logistic GLMM fiber Fisher information block $G_{FF}$ is symmetric. -/
theorem glmmGFFMatrix_isSymm {J P : ℕ} (n : Fin J → ℕ) (σ : ℝ) (α : Fin J → ℝ)
    (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ) :
    (glmmGFFMatrix n σ α x β).IsSymm := by
  rw [glmmGFFMatrix_eq_diagonal]; exact Matrix.isSymm_diagonal _
/-- Determinant formula $\det G_{FF} = \prod_{j=1}^J G_{FF,jj}$ for the diagonal fiber block. -/
theorem glmmGFFMatrix_det {J P : ℕ} (n : Fin J → ℕ) (σ : ℝ) (α : Fin J → ℝ)
    (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ) :
    (glmmGFFMatrix n σ α x β).det = ∏ j : Fin J, glmmGFFEntry (n j) σ (α j) (x j) β := by
  rw [glmmGFFMatrix_eq_diagonal, Matrix.det_diagonal]
/-- Global positivity of the GLMM fiber block determinant $\det G_{FF} > 0$ for $\sigma \ne 0$. -/
theorem glmmGFFMatrix_det_pos {J P : ℕ} (n : Fin J → ℕ) {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ)
    (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ) :
    0 < (glmmGFFMatrix n σ α x β).det := by
  rw [glmmGFFMatrix_det]; exact Finset.prod_pos fun j _ ↦ glmmGFFEntry_pos (n j) hσ (α j) (x j) β
/-- The GLMM fiber Fisher information block $G_{FF}$ has unit determinant whenever $\sigma \ne 0$.
-/
theorem glmmGFFMatrix_isUnit_det {J P : ℕ} (n : Fin J → ℕ) {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ)
    (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ) :
    IsUnit (glmmGFFMatrix n σ α x β).det :=
  isUnit_iff_ne_zero.mpr (ne_of_gt (glmmGFFMatrix_det_pos n hσ α x β))
/-- Every entry $(j, k)$ of the GLMM Ehresmann connection matrix satisfies
$A_{j,k} = -G_{FF,jj}^{-1} G_{BF,jk}$ whenever $\sigma \ne 0$. -/
theorem ehresmannConnection_glmm_apply {J P : ℕ} (n : Fin J → ℕ) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (α : Fin J → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ)
    (j : Fin J) (k : Fin 2) :
    ehresmannConnection (glmmGFFMatrix n σ α x β) (glmmGBFMatrix μ σ α) j k =
      -(glmmGFFEntry (n j) σ (α j) (x j) β)⁻¹ * glmmGBFMatrix μ σ α j k := by
  let A := ehresmannConnection (glmmGFFMatrix n σ α x β) (glmmGBFMatrix μ σ α)
  have hmul : (Matrix.diagonal fun l ↦ glmmGFFEntry (n l) σ (α l) (x l) β) * A =
      -glmmGBFMatrix μ σ α := by
    rw [← glmmGFFMatrix_eq_diagonal]
    exact mul_ehresmannConnection (glmmGFFMatrix_isUnit_det n hσ α x β) (glmmGBFMatrix μ σ α)
  have hentry := congr_fun (congr_fun hmul j) k
  rw [Matrix.diagonal_mul, Matrix.neg_apply] at hentry
  have hne := glmmGFFEntry_ne_zero (n j) hσ (α j) (x j) β
  calc A j k = (glmmGFFEntry (n j) σ (α j) (x j) β)⁻¹ *
          (glmmGFFEntry (n j) σ (α j) (x j) β * A j k) := by rw [inv_mul_cancel_left₀ hne]
    _ = -(glmmGFFEntry (n j) σ (α j) (x j) β)⁻¹ * glmmGBFMatrix μ σ α j k := by rw [hentry]; ring
/-- The $(j, 0)$-entry ($\mu$-column) of the general matrix Ehresmann connection evaluated on the
GLMM blocks coincides with `glmmGroupConnMu` whenever $\sigma \ne 0$. -/
theorem ehresmannConnection_glmm_mu {J P : ℕ} (n : Fin J → ℕ) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (α : Fin J → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ) (j : Fin J) :
    ehresmannConnection (glmmGFFMatrix n σ α x β) (glmmGBFMatrix μ σ α) j 0 =
      glmmGroupConnMu (n j) σ (α j) (x j) β := by
  rw [ehresmannConnection_glmm_apply n μ hσ α x β j 0, glmmGBFMatrix_apply_zero,
    glmmGroupConnMu_eq_neg_inv_mul_gbfMu]
/-- The $(j, 1)$-entry ($\sigma$-column) of the general matrix Ehresmann connection evaluated on
the GLMM blocks coincides with `glmmGroupConnSigma` whenever $\sigma \ne 0$. -/
theorem ehresmannConnection_glmm_sigma {J P : ℕ} (n : Fin J → ℕ) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (α : Fin J → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ) (j : Fin J) :
    ehresmannConnection (glmmGFFMatrix n σ α x β) (glmmGBFMatrix μ σ α) j 1 =
      glmmGroupConnSigma (n j) μ σ (α j) (x j) β := by
  rw [ehresmannConnection_glmm_apply n μ hσ α x β j 1, glmmGBFMatrix_apply_one,
    glmmGroupConnSigma_eq_neg_inv_mul_gbfSigma]
/-- The $j$-th fiber component of the horizontal lift of $v_B = (v_\mu, v_\sigma) \in \mathbb{R}^2$
under the GLMM Ehresmann connection equals $A_{j,\mu} v_\mu + A_{j,\sigma} v_\sigma$. -/
theorem horizontalLift_glmm_snd_apply {J P : ℕ} (n : Fin J → ℕ) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (α : Fin J → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ) (β : Fin P → ℝ)
    (v_B : BaseVec 2) (j : Fin J) :
    (horizontalLift (ehresmannConnection (glmmGFFMatrix n σ α x β) (glmmGBFMatrix μ σ α))
      v_B).2 j =
      glmmGroupConnMu (n j) σ (α j) (x j) β * v_B 0 +
        glmmGroupConnSigma (n j) μ σ (α j) (x j) β * v_B 1 := by
  rw [horizontalLift_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    ehresmannConnection_glmm_mu n μ hσ, ehresmannConnection_glmm_sigma n μ hσ]
/-- The GLMM fiber score differential `scoreDifferentialLM` vanishes identically on every
horizontal lift whenever $\sigma \ne 0$. -/
theorem glmm_scoreDifferentialLM_horizontalLift_eq_zero {J P : ℕ} (n : Fin J → ℕ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (β : Fin P → ℝ) (v_B : BaseVec 2) :
    scoreDifferentialLM (glmmGBFMatrix μ σ α) (glmmGFFMatrix n σ α x β)
      (horizontalLift (ehresmannConnection (glmmGFFMatrix n σ α x β) (glmmGBFMatrix μ σ α))
        v_B) = 0 :=
  scoreDifferentialLM_horizontalLift_eq_zero (glmmGFFMatrix_isUnit_det n hσ α x β)
    (glmmGBFMatrix μ σ α) v_B
/-- For the centred two-level logistic GLMM with $\sigma \ne 0$, the kernel of the score
differential coincides with the horizontal subspace of the Ehresmann connection. -/
theorem glmm_ker_scoreDifferential_eq_horizontalSubspace {J P : ℕ} (n : Fin J → ℕ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (β : Fin P → ℝ) :
    LinearMap.ker (scoreDifferentialLM (glmmGBFMatrix μ σ α) (glmmGFFMatrix n σ α x β)) =
      LinearMap.range
        (horizontalLiftLM (ehresmannConnection (glmmGFFMatrix n σ α x β) (glmmGBFMatrix μ σ α))) :=
  ker_scoreDifferential_eq_horizontalSubspace (glmmGFFMatrix_isUnit_det n hσ α x β)
    (glmmGBFMatrix μ σ α)
/-- For the centred two-level logistic GLMM with $\sigma \ne 0$, the kernel of the fiber score
differential has dimension $K = 2$, matching the two-dimensional $(\mu, \sigma)$ base space. -/
theorem glmm_finrank_ker_scoreDifferential_eq_two {J P : ℕ} (n : Fin J → ℕ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (α : Fin J → ℝ) (x : (j : Fin J) → Fin (n j) → Fin P → ℝ)
    (β : Fin P → ℝ) :
    Module.finrank ℝ
      (LinearMap.ker (scoreDifferentialLM (glmmGBFMatrix μ σ α) (glmmGFFMatrix n σ α x β))) = 2 :=
  finrank_ker_scoreDifferentialLM_eq (glmmGFFMatrix_isUnit_det n hσ α x β) (glmmGBFMatrix μ σ α)

/-! ### Concrete $J = 8, n_j = 3, P = 2$ Intended-Domain GLMM Benchmark -/

/-- Group observation counts $n_j = 3$ for each of the $J = 8$ groups in the sparse GLMM benchmark.
-/
def benchmarkGroupCount : Fin 8 → ℕ := fun _ ↦ 3
theorem benchmarkGroupCount_def (j : Fin 8) : benchmarkGroupCount j = 3 := by rfl
@[simp] theorem benchmarkGroupCount_pos (j : Fin 8) : 0 < benchmarkGroupCount j := by
  change 0 < 3; decide
/-- True fixed-effect parameter vector $\beta = (0.8, -0.5) \in \mathbb{R}^2$. -/
noncomputable def benchmarkBeta : Fin 2 → ℝ
  | 0 => 4 / 5
  | 1 => -1 / 2
@[simp, grind =] theorem benchmarkBeta_zero : benchmarkBeta 0 = 4 / 5 := by rfl
@[simp, grind =] theorem benchmarkBeta_one : benchmarkBeta 1 = -1 / 2 := by rfl
/-- Concrete covariate array $x_{ji} \in \mathbb{R}^2$ for the $J = 8, n_j = 3, P = 2$ benchmark. -/
noncomputable def benchmarkCovariates (j : Fin 8) (i : Fin (benchmarkGroupCount j))
    (p : Fin 2) : ℝ :=
  ((j : ℕ) : ℝ) / 8 + ((i : ℕ) : ℝ) / 3 - ((p : ℕ) : ℝ) / 2
/-- Concrete binary response array $y_{ji} \in \{0, 1\}$ for the $J = 8, n_j = 3$ benchmark. -/
def benchmarkResponses (j : Fin 8) (i : Fin (benchmarkGroupCount j)) : ℝ :=
  if (j.val + i.val) % 2 = 0 then 1 else 0
/-- Concrete group random-effect vector $\alpha \in \mathbb{R}^8$ for the $J = 8, n_j = 3$
benchmark. -/
noncomputable def benchmarkAlpha (j : Fin 8) : ℝ := (((j : ℕ) : ℝ) - 7 / 2) / 4
/-- The benchmark base point $(\mu, \sigma) = (0, 1)$ lies in `glmmBaseSpace`. -/
theorem benchmark_base_mem_glmmBaseSpace : ((0 : ℝ), (1 : ℝ)) ∈ glmmBaseSpace := by
  simp [mem_glmmBaseSpace_iff]
/-- Joint non-vacuity verification on the concrete $J = 8, n_j = 3, P = 2$ logistic GLMM benchmark
at $(\mu, \sigma) = (0, 1)$: $(0, 1) \in \mathrm{glmmBaseSpace}$, $\det G_{FF}$ is a unit, every
group prior fraction $\pi_j \in (0, 1)$, every group linearised curvature $F_j < 0$, every group
full curvature $F_j^{\mathrm{full}} = 0$, and $\dim \ker ds = 2$. -/
theorem benchmark_intended_domain_nonvacuity :
    ((0 : ℝ), (1 : ℝ)) ∈ glmmBaseSpace ∧
    IsUnit
      (glmmGFFMatrix benchmarkGroupCount 1 benchmarkAlpha benchmarkCovariates benchmarkBeta).det ∧
    (∀ j : Fin 8,
      0 < glmmPriorFraction (benchmarkGroupCount j) 1 (benchmarkAlpha j)
            (benchmarkCovariates j) benchmarkBeta ∧
        glmmPriorFraction (benchmarkGroupCount j) 1 (benchmarkAlpha j)
            (benchmarkCovariates j) benchmarkBeta < 1) ∧
    (∀ j : Fin 8,
      glmmLinearisedCurvature 1
        (glmmGFFEntry (benchmarkGroupCount j) 1 (benchmarkAlpha j)
          (benchmarkCovariates j) benchmarkBeta) < 0) ∧
    (∀ j : Fin 8,
      glmmFullCurvature
        (fun a ↦ glmmGroupLikInfo (benchmarkGroupCount j) a
          (benchmarkCovariates j) benchmarkBeta) 0 1 (benchmarkAlpha j) = 0) ∧
    Module.finrank ℝ
      (LinearMap.ker (scoreDifferentialLM (glmmGBFMatrix 0 1 benchmarkAlpha)
        (glmmGFFMatrix benchmarkGroupCount 1 benchmarkAlpha
          benchmarkCovariates benchmarkBeta))) = 2 := by
  refine ⟨benchmark_base_mem_glmmBaseSpace,
    glmmGFFMatrix_isUnit_det benchmarkGroupCount one_ne_zero benchmarkAlpha
      benchmarkCovariates benchmarkBeta,
    fun j ↦ glmmPriorFraction_mem_Ioo (benchmarkGroupCount_pos j) one_ne_zero
      (benchmarkAlpha j) (benchmarkCovariates j) benchmarkBeta,
    fun j ↦ glmmLinearisedCurvature_neg zero_lt_one
      (glmmGFFEntry_ne_zero (benchmarkGroupCount j) one_ne_zero (benchmarkAlpha j)
        (benchmarkCovariates j) benchmarkBeta),
    fun j ↦ glmmFullCurvature_group_eq_zero (benchmarkGroupCount j) 0 one_ne_zero
      (benchmarkAlpha j) (benchmarkCovariates j) benchmarkBeta,
    glmm_finrank_ker_scoreDifferential_eq_two benchmarkGroupCount 0 one_ne_zero
      benchmarkAlpha benchmarkCovariates benchmarkBeta⟩

/-! ### Section 7.1: Per-Group Partial Non-Centering Guided by the Prior Fraction -/

/-- Partial non-centering map $\alpha_j = \mu + \sigma^w \tilde{\alpha}_j^{(w)}$ with weight
$w \in [0, 1]$, interpolating between centred ($w = 0$) and non-centred ($w = 1$) coordinates. -/
noncomputable def partialNonCentering (μ σ w α_tilde : ℝ) : ℝ := μ + σ ^ w * α_tilde
theorem partialNonCentering_def (μ σ w α_tilde : ℝ) :
    partialNonCentering μ σ w α_tilde = μ + σ ^ w * α_tilde := by rfl
/-- Inverse partial non-centering coordinate $\tilde{\alpha}_j^{(w)} = (\alpha_j - \mu) / \sigma^w$.
-/
noncomputable def partialNonCenteringCoord (μ σ w α : ℝ) : ℝ := (α - μ) / σ ^ w
theorem partialNonCenteringCoord_def (μ σ w α : ℝ) :
    partialNonCenteringCoord μ σ w α = (α - μ) / σ ^ w := by rfl
/-- At weight $w = 0$, partial non-centering reduces to the centred shift $\mu + \tilde{\alpha}_j$.
-/
@[simp, grind =] theorem partialNonCentering_zero_weight (μ σ α_tilde : ℝ) :
    partialNonCentering μ σ 0 α_tilde = μ + α_tilde := by simp [partialNonCentering]
/-- At weight $w = 0$, the partial non-centering coordinate is the centred residual
$\alpha_j - \mu$. -/
@[simp, grind =] theorem partialNonCenteringCoord_zero_weight (μ σ α : ℝ) :
    partialNonCenteringCoord μ σ 0 α = α - μ := by simp [partialNonCenteringCoord]
/-- At weight $w = 1$, partial non-centering reduces to full non-centering
$\mu + \sigma \tilde{\alpha}_j$. -/
@[simp, grind =] theorem partialNonCentering_one_weight (μ σ α_tilde : ℝ) :
    partialNonCentering μ σ 1 α_tilde = μ + σ * α_tilde := by simp [partialNonCentering]
/-- At weight $w = 1$, the partial non-centering coordinate is $(\alpha_j - \mu) / \sigma$. -/
@[simp, grind =] theorem partialNonCenteringCoord_one_weight (μ σ α : ℝ) :
    partialNonCenteringCoord μ σ 1 α = (α - μ) / σ := by simp [partialNonCenteringCoord]
/-- Reconstructing $\alpha_j$ from its partial non-centering coordinate is the identity for
$\sigma > 0$. -/
theorem partialNonCentering_coord (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (w α : ℝ) :
    partialNonCentering μ σ w (partialNonCenteringCoord μ σ w α) = α := by
  unfold partialNonCentering partialNonCenteringCoord
  have hpow : σ ^ w ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hσ w)
  rw [mul_div_cancel₀ _ hpow, add_sub_cancel]
/-- Extracting the partial non-centering coordinate of $\mu + \sigma^w \tilde{\alpha}_j^{(w)}$
recovers $\tilde{\alpha}_j^{(w)}$ for $\sigma > 0$. -/
theorem partialNonCenteringCoord_apply (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (w α_tilde : ℝ) :
    partialNonCenteringCoord μ σ w (partialNonCentering μ σ w α_tilde) = α_tilde := by
  unfold partialNonCentering partialNonCenteringCoord
  have hpow : σ ^ w ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hσ w)
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hpow]
/-- Equivalence $\mathbb{R} \simeq \mathbb{R}$ between $\tilde{\alpha}_j^{(w)}$ and $\alpha_j$ for
$\sigma > 0$. -/
noncomputable def partialNonCenteringEquiv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (w : ℝ) : ℝ ≃ ℝ where
  toFun := partialNonCentering μ σ w
  invFun := partialNonCenteringCoord μ σ w
  left_inv := partialNonCenteringCoord_apply μ hσ w
  right_inv := partialNonCentering_coord μ hσ w
@[simp, grind =] theorem partialNonCenteringEquiv_apply (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (w α_tilde : ℝ) :
    partialNonCenteringEquiv μ hσ w α_tilde = partialNonCentering μ σ w α_tilde := by rfl
@[simp, grind =] theorem partialNonCenteringEquiv_symm_apply (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (w α : ℝ) :
    (partialNonCenteringEquiv μ hσ w).symm α = partialNonCenteringCoord μ σ w α := by rfl
/-- Vectorized per-group partial non-centering $\alpha_j = \mu + \sigma^{w_j} \tilde{\alpha}_j$
across $J$ groups with group-specific weights $w : \mathrm{Fin}\,J \to \mathbb{R}$. -/
noncomputable def groupPartialNonCentering {J : ℕ} (μ σ : ℝ)
    (w α_tilde : Fin J → ℝ) : Fin J → ℝ := fun j ↦ partialNonCentering μ σ (w j) (α_tilde j)
theorem groupPartialNonCentering_def {J : ℕ} (μ σ : ℝ) (w α_tilde : Fin J → ℝ) :
    groupPartialNonCentering μ σ w α_tilde =
      fun j ↦ partialNonCentering μ σ (w j) (α_tilde j) := by rfl
@[simp, grind =] theorem groupPartialNonCentering_apply {J : ℕ} (μ σ : ℝ) (w α_tilde : Fin J → ℝ)
    (j : Fin J) :
    groupPartialNonCentering μ σ w α_tilde j = partialNonCentering μ σ (w j) (α_tilde j) := by rfl
/-- Vectorized inverse per-group partial non-centering coordinate
$\tilde{\alpha}_j = (\alpha_j - \mu) / \sigma^{w_j}$. -/
noncomputable def groupPartialNonCenteringCoord {J : ℕ} (μ σ : ℝ)
    (w α : Fin J → ℝ) : Fin J → ℝ := fun j ↦ partialNonCenteringCoord μ σ (w j) (α j)
theorem groupPartialNonCenteringCoord_def {J : ℕ} (μ σ : ℝ) (w α : Fin J → ℝ) :
    groupPartialNonCenteringCoord μ σ w α =
      fun j ↦ partialNonCenteringCoord μ σ (w j) (α j) := by rfl
@[simp, grind =] theorem groupPartialNonCenteringCoord_apply {J : ℕ} (μ σ : ℝ) (w α : Fin J → ℝ)
    (j : Fin J) :
    groupPartialNonCenteringCoord μ σ w α j = partialNonCenteringCoord μ σ (w j) (α j) := by rfl
/-- Fiber-space bijection $(\mathrm{Fin}\,J \to \mathbb{R}) \simeq (\mathrm{Fin}\,J \to \mathbb{R})$
induced by per-group partial non-centering for $\sigma > 0$. -/
noncomputable def groupPartialNonCenteringEquiv {J : ℕ} (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (w : Fin J → ℝ) : (Fin J → ℝ) ≃ (Fin J → ℝ) where
  toFun := groupPartialNonCentering μ σ w
  invFun := groupPartialNonCenteringCoord μ σ w
  left_inv α_tilde := by ext j; exact partialNonCenteringCoord_apply μ hσ (w j) (α_tilde j)
  right_inv α := by ext j; exact partialNonCentering_coord μ hσ (w j) (α j)
/-- The prior fraction $\pi_j$ belongs to the partial non-centering weight interval $[0, 1]$
whenever $\sigma \ne 0$ and $S_j \ge 0$. -/
theorem priorFraction_mem_Icc {σ : ℝ} (hσ : σ ≠ 0) {S_j : ℝ} (hS : 0 ≤ S_j) :
    priorFraction σ S_j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_of_lt (priorFraction_pos hσ hS), priorFraction_le_one hσ hS⟩
/-- For every group $j$ of the centred logistic GLMM with $\sigma \ne 0$, the adaptive
prior-fraction weight $w_j = \pi_j$ lies in $[0, 1]$. -/
theorem glmmPriorFraction_mem_Icc {P : ℕ} (n_j : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (α_j : ℝ) (x_j : Fin n_j → Fin P → ℝ) (β : Fin P → ℝ) :
    glmmPriorFraction n_j σ α_j x_j β ∈ Set.Icc (0 : ℝ) 1 := by
  rw [glmmPriorFraction_def]; exact priorFraction_mem_Icc hσ (glmmGroupLikInfo_nonneg n_j α_j x_j β)

/-! ### Section 7.4, Section 7.5 & Section 3.4: Horizontally-Corrected Reparameterisation vs. Score
-/

/-- Horizontally-corrected fiber coordinate
$\tilde{\alpha}_j = \alpha_j - A_{j,\mu}(\mu - \mu_0) - A_{j,\sigma}(\sigma - \sigma_0)$
with connection coefficients frozen at $(\mu_0, \sigma_0)$. -/
def horizCorrectedCoord (A_mu A_sigma μ₀ σ₀ μ σ α_j : ℝ) : ℝ :=
  α_j - A_mu * (μ - μ₀) - A_sigma * (σ - σ₀)
theorem horizCorrectedCoord_def (A_mu A_sigma μ₀ σ₀ μ σ α_j : ℝ) :
    horizCorrectedCoord A_mu A_sigma μ₀ σ₀ μ σ α_j =
      α_j - A_mu * (μ - μ₀) - A_sigma * (σ - σ₀) := by rfl
/-- Inverse horizontally-corrected parameterisation
$\alpha_j = \tilde{\alpha}_j + A_{j,\mu}(\mu - \mu_0) + A_{j,\sigma}(\sigma - \sigma_0)$. -/
def horizCorrectedParam (A_mu A_sigma μ₀ σ₀ μ σ α_tilde_j : ℝ) : ℝ :=
  α_tilde_j + A_mu * (μ - μ₀) + A_sigma * (σ - σ₀)
theorem horizCorrectedParam_def (A_mu A_sigma μ₀ σ₀ μ σ α_tilde_j : ℝ) :
    horizCorrectedParam A_mu A_sigma μ₀ σ₀ μ σ α_tilde_j =
      α_tilde_j + A_mu * (μ - μ₀) + A_sigma * (σ - σ₀) := by rfl
/-- At $(\mu, \sigma) = (\mu_0, \sigma_0)$, `horizCorrectedCoord` equals $\alpha_j$. -/
@[simp, grind =] theorem horizCorrectedCoord_at_ref (A_mu A_sigma μ₀ σ₀ α_j : ℝ) :
    horizCorrectedCoord A_mu A_sigma μ₀ σ₀ μ₀ σ₀ α_j = α_j := by unfold horizCorrectedCoord; ring
/-- At $(\mu, \sigma) = (\mu_0, \sigma_0)$, `horizCorrectedParam` equals $\tilde{\alpha}_j$. -/
@[simp, grind =] theorem horizCorrectedParam_at_ref (A_mu A_sigma μ₀ σ₀ α_tilde_j : ℝ) :
    horizCorrectedParam A_mu A_sigma μ₀ σ₀ μ₀ σ₀ α_tilde_j = α_tilde_j := by
  unfold horizCorrectedParam; ring
/-- Round-trip identity: reconstructing $\alpha_j$ from `horizCorrectedCoord` is the identity. -/
@[simp, grind =] theorem horizCorrectedParam_coord (A_mu A_sigma μ₀ σ₀ μ σ α_j : ℝ) :
    horizCorrectedParam A_mu A_sigma μ₀ σ₀ μ σ
      (horizCorrectedCoord A_mu A_sigma μ₀ σ₀ μ σ α_j) = α_j := by
  unfold horizCorrectedParam horizCorrectedCoord; ring
/-- Round-trip identity: extracting `horizCorrectedCoord` from `horizCorrectedParam` is the
identity. -/
@[simp, grind =] theorem horizCorrectedCoord_param (A_mu A_sigma μ₀ σ₀ μ σ α_tilde_j : ℝ) :
    horizCorrectedCoord A_mu A_sigma μ₀ σ₀ μ σ
      (horizCorrectedParam A_mu A_sigma μ₀ σ₀ μ σ α_tilde_j) = α_tilde_j := by
  unfold horizCorrectedParam horizCorrectedCoord; ring
/-- Equivalence $\mathbb{R} \simeq \mathbb{R}$ between $\alpha_j$ and $\tilde{\alpha}_j$ at
$(\mu, \sigma)$. -/
def horizCorrectedEquiv (A_mu A_sigma μ₀ σ₀ μ σ : ℝ) : ℝ ≃ ℝ where
  toFun := horizCorrectedCoord A_mu A_sigma μ₀ σ₀ μ σ
  invFun := horizCorrectedParam A_mu A_sigma μ₀ σ₀ μ σ
  left_inv := horizCorrectedParam_coord A_mu A_sigma μ₀ σ₀ μ σ
  right_inv := horizCorrectedCoord_param A_mu A_sigma μ₀ σ₀ μ σ
/-- Invariance of `horizCorrectedCoord` under linearised horizontal displacements
$(\mu + \delta\mu, \sigma + \delta\sigma,
\alpha_j + A_{j,\mu}\delta\mu + A_{j,\sigma}\delta\sigma)$. -/
theorem horizCorrectedCoord_translate_horizontal (A_mu A_sigma μ₀ σ₀ μ σ α_j δμ δσ : ℝ) :
    horizCorrectedCoord A_mu A_sigma μ₀ σ₀ (μ + δμ) (σ + δσ)
      (α_j + A_mu * δμ + A_sigma * δσ) =
      horizCorrectedCoord A_mu A_sigma μ₀ σ₀ μ σ α_j := by
  unfold horizCorrectedCoord; ring
/-- The directional derivative of `horizCorrectedCoord` along any linearised horizontal lift
$(v_\mu, v_\sigma, A_{j,\mu} v_\mu + A_{j,\sigma} v_\sigma)$ vanishes identically. -/
theorem hasDerivAt_horizCorrectedCoord_along_horizontal
    (A_mu A_sigma μ₀ σ₀ μ σ α_j v_mu v_sigma t : ℝ) :
    HasDerivAt
      (fun τ ↦ horizCorrectedCoord A_mu A_sigma μ₀ σ₀ (μ + τ * v_mu) (σ + τ * v_sigma)
        (α_j + τ * (A_mu * v_mu + A_sigma * v_sigma))) 0 t := by
  have hconst : (fun τ ↦ horizCorrectedCoord A_mu A_sigma μ₀ σ₀ (μ + τ * v_mu) (σ + τ * v_sigma)
        (α_j + τ * (A_mu * v_mu + A_sigma * v_sigma))) =
      fun _ ↦ horizCorrectedCoord A_mu A_sigma μ₀ σ₀ μ σ α_j := by
    ext τ; unfold horizCorrectedCoord; ring
  rw [hconst]; exact hasDerivAt_const t _
/-- Connection-corrected fiber pre-displacement
$\alpha'_j = \alpha_j + A_{j,\mu} \Delta\mu + A_{j,\sigma} \Delta\sigma$ for a base proposal
$(\Delta\mu, \Delta\sigma)$. -/
def horizProposalAlpha {J : ℕ} (A_mu A_sigma : Fin J → ℝ) (Δμ Δσ : ℝ)
    (α : Fin J → ℝ) : Fin J → ℝ := fun j ↦ α j + A_mu j * Δμ + A_sigma j * Δσ
theorem horizProposalAlpha_def {J : ℕ} (A_mu A_sigma : Fin J → ℝ) (Δμ Δσ : ℝ) (α : Fin J → ℝ) :
    horizProposalAlpha A_mu A_sigma Δμ Δσ α =
      fun j ↦ α j + A_mu j * Δμ + A_sigma j * Δσ := by rfl
@[simp, grind =] theorem horizProposalAlpha_apply {J : ℕ} (A_mu A_sigma : Fin J → ℝ) (Δμ Δσ : ℝ)
    (α : Fin J → ℝ) (j : Fin J) :
    horizProposalAlpha A_mu A_sigma Δμ Δσ α j = α j + A_mu j * Δμ + A_sigma j * Δσ := by rfl
/-- With zero base displacement ($\Delta\mu = 0, \Delta\sigma = 0$), the connection-corrected
proposal leaves the fiber unchanged. -/
@[simp, grind =] theorem horizProposalAlpha_zero_delta {J : ℕ} (A_mu A_sigma : Fin J → ℝ)
    (α : Fin J → ℝ) : horizProposalAlpha A_mu A_sigma 0 0 α = α := by
  ext j; simp [horizProposalAlpha]
/-- The connection-corrected proposal pre-displacement preserves `horizCorrectedCoord`. -/
theorem horizCorrectedCoord_horizProposalAlpha {J : ℕ} (A_mu A_sigma : Fin J → ℝ)
    (μ₀ σ₀ μ σ Δμ Δσ : ℝ) (α : Fin J → ℝ) (j : Fin J) :
    horizCorrectedCoord (A_mu j) (A_sigma j) μ₀ σ₀ (μ + Δμ) (σ + Δσ)
      (horizProposalAlpha A_mu A_sigma Δμ Δσ α j) =
      horizCorrectedCoord (A_mu j) (A_sigma j) μ₀ σ₀ μ σ (α j) :=
  horizCorrectedCoord_translate_horizontal (A_mu j) (A_sigma j) μ₀ σ₀ μ σ (α j) Δμ Δσ
/-- For the Gaussian prior $\alpha_j \mid \mu, \sigma \sim \mathcal{N}(\mu, \sigma^2)$ ($S_j = 0$,
$G_{FF,j} = 1/\sigma^2$), the $\mu$-connection coefficient is $A_{j,\mu}^{\mathrm{prior}} = 1$. -/
theorem glmmConnMu_gaussianPrior {σ : ℝ} (hσ : σ ≠ 0) :
    glmmConnMu σ (1 / σ ^ 2) = 1 := by
  rw [glmmConnMu_def]; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; field_simp
/-- For the Gaussian prior ($G_{FF,j} = 1/\sigma^2$), the $\sigma$-connection coefficient is
$A_{j,\sigma}^{\mathrm{prior}} = 2(\alpha_j - \mu)/\sigma$. -/
theorem glmmConnSigma_gaussianPrior (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α_j : ℝ) :
    glmmConnSigma μ σ α_j (1 / σ ^ 2) = 2 * (α_j - μ) / σ := by
  rw [glmmConnSigma_def]; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; field_simp
/-- The precision-weighted Gaussian score residual $(\alpha_j - \mu) / \sigma^2$. -/
noncomputable def precisionWeightedResidual (μ σ α_j : ℝ) : ℝ := (α_j - μ) / σ ^ 2
theorem precisionWeightedResidual_def (μ σ α_j : ℝ) :
    precisionWeightedResidual μ σ α_j = (α_j - μ) / σ ^ 2 := by rfl
/-- The standard-deviation-weighted non-centred coordinate $(\alpha_j - \mu) / \sigma$. -/
noncomputable def sdWeightedResidual (μ σ α_j : ℝ) : ℝ := (α_j - μ) / σ
theorem sdWeightedResidual_def (μ σ α_j : ℝ) :
    sdWeightedResidual μ σ α_j = (α_j - μ) / σ := by rfl
/-- Identity $(\alpha_j - \mu)/\sigma^2 = ((\alpha_j - \mu)/\sigma) / \sigma$. -/
theorem precisionWeightedResidual_eq_sdWeightedResidual_div (μ σ α_j : ℝ) :
    precisionWeightedResidual μ σ α_j = sdWeightedResidual μ σ α_j / σ := by
  unfold precisionWeightedResidual sdWeightedResidual; rw [div_div, sq]
/-- The directional derivative of `precisionWeightedResidual` along the prior-horizontal lift
$(\delta\mu, \delta\sigma, \delta\mu + \frac{2(\alpha_j - \mu)}{\sigma} \delta\sigma)$ vanishes
identically for all $\delta\mu, \delta\sigma \in \mathbb{R}$, confirming that the precision-weighted
score residual is horizontal for the prior connection. -/
theorem hasDerivAt_precisionWeightedResidual_along_priorHorizontalLift
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α_j δμ δσ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ precisionWeightedResidual (μ + t * δμ) (σ + t * δσ)
        (α_j + t * (δμ + 2 * (α_j - μ) / σ * δσ))) 0 0 := by
  unfold precisionWeightedResidual
  have hnum : HasDerivAt
      (fun t : ℝ ↦ α_j + t * (δμ + 2 * (α_j - μ) / σ * δσ) - (μ + t * δμ))
      (2 * (α_j - μ) / σ * δσ) 0 := by
    have hfun : (fun t : ℝ ↦ α_j + t * (δμ + 2 * (α_j - μ) / σ * δσ) - (μ + t * δμ)) =
        fun t : ℝ ↦ (α_j - μ) + t * (2 * (α_j - μ) / σ * δσ) := by ext t; ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * (α_j - μ) / σ * δσ)).const_add (α_j - μ)
  have hbase : HasDerivAt (fun t : ℝ ↦ σ + t * δσ) δσ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δσ).const_add σ
  have hdenom : HasDerivAt (fun t : ℝ ↦ (σ + t * δσ) ^ 2) (2 * σ * δσ) 0 := by
    convert hbase.pow 2 using 1; ring
  have hdenom0 : (σ + (0 : ℝ) * δσ) ^ 2 ≠ 0 := by simp [pow_ne_zero 2 hσ]
  convert hnum.div hdenom hdenom0 using 1
  simp only [zero_mul, add_zero]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; field_simp; ring
/-- In contrast, the directional derivative of `sdWeightedResidual` along the prior-horizontal lift
$(\delta\mu, \delta\sigma, \delta\mu + \frac{2(\alpha_j - \mu)}{\sigma} \delta\sigma)$ equals
$\frac{\alpha_j - \mu}{\sigma^2} \delta\sigma$, which is non-zero whenever $\delta\sigma \ne 0$ and
$\alpha_j \ne \mu$. -/
theorem hasDerivAt_sdWeightedResidual_along_priorHorizontalLift
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α_j δμ δσ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ sdWeightedResidual (μ + t * δμ) (σ + t * δσ)
        (α_j + t * (δμ + 2 * (α_j - μ) / σ * δσ))) ((α_j - μ) * δσ / σ ^ 2) 0 := by
  unfold sdWeightedResidual
  have hnum : HasDerivAt
      (fun t : ℝ ↦ α_j + t * (δμ + 2 * (α_j - μ) / σ * δσ) - (μ + t * δμ))
      (2 * (α_j - μ) / σ * δσ) 0 := by
    have hfun : (fun t : ℝ ↦ α_j + t * (δμ + 2 * (α_j - μ) / σ * δσ) - (μ + t * δμ)) =
        fun t : ℝ ↦ (α_j - μ) + t * (2 * (α_j - μ) / σ * δσ) := by ext t; ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * (α_j - μ) / σ * δσ)).const_add (α_j - μ)
  have hdenom : HasDerivAt (fun t : ℝ ↦ σ + t * δσ) δσ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δσ).const_add σ
  have hdenom0 : σ + (0 : ℝ) * δσ ≠ 0 := by simpa using hσ
  convert hnum.div hdenom hdenom0 using 1
  simp only [zero_mul, add_zero]; field_simp; ring
/-- Along the $\sigma$-direction prior-horizontal lift $(0, 1, 2(\alpha_j - \mu)/\sigma)$, the
directional derivative of `sdWeightedResidual` is $(\alpha_j - \mu)/\sigma^2 \ne 0$ whenever
$\alpha_j \ne \mu$ and $\sigma \ne 0$, proving that SD-weighted non-centering is not horizontal. -/
theorem deriv_sdWeightedResidual_sigma_priorHorizontalLift_ne_zero
    {μ σ α_j : ℝ} (hσ : σ ≠ 0) (hα : α_j ≠ μ) :
    deriv (fun t : ℝ ↦ sdWeightedResidual μ (σ + t) (α_j + t * (2 * (α_j - μ) / σ))) 0 ≠ 0 := by
  have hd := hasDerivAt_sdWeightedResidual_along_priorHorizontalLift μ hσ α_j 0 1
  simp only [mul_zero, add_zero, zero_add, mul_one] at hd
  rw [hd.deriv]; exact div_ne_zero (sub_ne_zero.mpr hα) (pow_ne_zero 2 hσ)

/-! ### Section 7.6, Section 6.2 & Remark 7: Prior-Fraction Comparative Statics and Limits -/

/-- When $S_j > 0$, the prior fraction $\pi_j(\sigma, S_j)$ is strictly decreasing in $\sigma$ on
$(0, \infty)$: increasing $\sigma$ reduces prior precision $1/\sigma^2$ and hence $\pi_j$, even as
it widens the base-space funnel. -/
theorem priorFraction_lt_of_sigma_lt {σ₁ σ₂ S_j : ℝ} (hσ₁ : 0 < σ₁) (h12 : σ₁ < σ₂)
    (hS : 0 < S_j) : priorFraction σ₂ S_j < priorFraction σ₁ S_j := by
  have hσ₂ : 0 < σ₂ := lt_trans hσ₁ h12
  rw [priorFraction_eq_inv_one_add (ne_of_gt hσ₁), priorFraction_eq_inv_one_add (ne_of_gt hσ₂)]
  have hsq : σ₁ ^ 2 < σ₂ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hσ₁, abs_of_pos hσ₂]; exact h12)
  have hpos1 : 0 < 1 + S_j * σ₁ ^ 2 := by positivity
  exact one_div_lt_one_div_of_lt hpos1 (by nlinarith)
/-- `StrictAntiOn` formulation of the decrease of `priorFraction` in $\sigma$ on $(0, \infty)$. -/
theorem priorFraction_strictAntiOn_sigma {S_j : ℝ} (hS : 0 < S_j) :
    StrictAntiOn (fun σ : ℝ ↦ priorFraction σ S_j) (Set.Ioi 0) :=
  fun _ hσ₁ _ _ h12 ↦ priorFraction_lt_of_sigma_lt hσ₁ h12 hS
/-- When $\sigma \ne 0$, the prior fraction $\pi_j(\sigma, S_j)$ is strictly decreasing in the
group likelihood information $S_j$ on $[0, \infty)$. -/
theorem priorFraction_lt_of_info_lt {σ S₁ S₂ : ℝ} (hσ : σ ≠ 0) (hS₁ : 0 ≤ S₁) (h12 : S₁ < S₂) :
    priorFraction σ S₂ < priorFraction σ S₁ := by
  rw [priorFraction_eq_inv_one_add hσ, priorFraction_eq_inv_one_add hσ]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpos1 : 0 < 1 + S₁ * σ ^ 2 := by positivity
  exact one_div_lt_one_div_of_lt hpos1 (by nlinarith)
/-- `StrictAntiOn` formulation of the decrease of `priorFraction` in $S_j$ on $[0, \infty)$. -/
theorem priorFraction_strictAntiOn_info {σ : ℝ} (hσ : σ ≠ 0) :
    StrictAntiOn (fun S_j : ℝ ↦ priorFraction σ S_j) (Set.Ici 0) :=
  fun _ hS₁ _ _ h12 ↦ priorFraction_lt_of_info_lt hσ hS₁ h12
/-- Frequentist flat-prior (no-pooling) limit: for $S_j > 0$, $\pi_j(\sigma, S_j) \to 0$ as
$\sigma \to \infty$. -/
theorem tendsto_priorFraction_atTop_sigma {S_j : ℝ} (hS : 0 < S_j) :
    Filter.Tendsto (fun σ : ℝ ↦ priorFraction σ S_j) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun σ : ℝ ↦ σ ^ 2) Filter.atTop Filter.atTop := by
    simpa only [sq, id_eq] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
  have hdenom : Filter.Tendsto (fun σ : ℝ ↦ 1 + S_j * σ ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop 1 (Filter.Tendsto.const_mul_atTop hS hsq)
  have hinv : Filter.Tendsto (fun σ : ℝ ↦ (1 + S_j * σ ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hdenom
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with σ hσ
  rw [priorFraction_eq_inv_one_add (ne_of_gt hσ), one_div]
/-- Tight-prior (complete-pooling) limit in odds form: $1 / (1 + S_j \sigma^2) \to 1$ as
$\sigma \to 0$. -/
theorem tendsto_priorFraction_zero_sigma (S_j : ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ 1 / (1 + S_j * σ ^ 2)) (nhds 0) (nhds 1) := by
  have hcont : ContinuousAt (fun σ : ℝ ↦ 1 / (1 + S_j * σ ^ 2)) 0 := by
    refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
    exact continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))
  simpa using hcont.tendsto
/-- Tight-prior limit along punctured neighborhoods of $0$: $\lim_{\sigma \to 0, \sigma \ne 0}
\pi_j(\sigma, S_j) = 1$. -/
theorem tendsto_priorFraction_nhdsWithin_zero_sigma (S_j : ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ priorFraction σ S_j) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  refine ((tendsto_priorFraction_zero_sigma S_j).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (priorFraction_eq_inv_one_add hσ S_j).symm
/-- Zero-information limit: for $\sigma \ne 0$, $\pi_j(\sigma, S_j) \to 1$ as $S_j \to 0$. -/
theorem tendsto_priorFraction_zero_info {σ : ℝ} (hσ : σ ≠ 0) :
    Filter.Tendsto (fun S_j : ℝ ↦ priorFraction σ S_j) (nhds 0) (nhds 1) := by
  have hσ2 : 1 / σ ^ 2 ≠ 0 := one_div_ne_zero (pow_ne_zero 2 hσ)
  have hcont : ContinuousAt (fun S_j : ℝ ↦ priorFraction σ S_j) 0 := by
    rw [funext (priorFraction_def σ)]
    exact ContinuousAt.div continuousAt_const
      (continuousAt_const.add continuousAt_id) (by simpa using hσ2)
  simpa [priorFraction_zero_right hσ] using hcont.tendsto
/-- Infinite-information (dense-data) limit: for $\sigma \ne 0$, $\pi_j(\sigma, S_j) \to 0$ as
$S_j \to \infty$. -/
theorem tendsto_priorFraction_atTop_info {σ : ℝ} (hσ : σ ≠ 0) :
    Filter.Tendsto (fun S_j : ℝ ↦ priorFraction σ S_j) Filter.atTop (nhds 0) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hdenom : Filter.Tendsto (fun S_j : ℝ ↦ 1 + S_j * σ ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop 1
      (Filter.Tendsto.atTop_mul_const hσ2 Filter.tendsto_id)
  have hinv : Filter.Tendsto (fun S_j : ℝ ↦ (1 + S_j * σ ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hdenom
  refine hinv.congr fun S_j ↦ ?_
  rw [priorFraction_eq_inv_one_add hσ S_j, one_div]

/-! ### Section 9.2: Working-Metric Connections and Rotational Curvature -/

/-- The working-metric Ehresmann connection $A_M = -M_{FF}^{-1} G_{BF} \in \mathbb{R}^{J \times K}$
with respect to a working fiber metric $M_{FF}$. -/
noncomputable def workingMetricConnection {K J : ℕ} (M_FF : Matrix (Fin J) (Fin J) ℝ)
    (G_BF : Matrix (Fin J) (Fin K) ℝ) : Matrix (Fin J) (Fin K) ℝ := ehresmannConnection M_FF G_BF
theorem workingMetricConnection_def {K J : ℕ} (M_FF : Matrix (Fin J) (Fin J) ℝ)
    (G_BF : Matrix (Fin J) (Fin K) ℝ) :
    workingMetricConnection M_FF G_BF = ehresmannConnection M_FF G_BF := by rfl
theorem workingMetricConnection_eq_neg_inv_mul {K J : ℕ} (M_FF : Matrix (Fin J) (Fin J) ℝ)
    (G_BF : Matrix (Fin J) (Fin K) ℝ) : workingMetricConnection M_FF G_BF = -M_FF⁻¹ * G_BF := by
  rw [workingMetricConnection_def, ehresmannConnection_def]
/-- For the identity working metric $M_{FF} = I_J$, $A_I = -G_{BF}$. -/
@[simp, grind =] theorem workingMetricConnection_one {K J : ℕ} (G_BF : Matrix (Fin J) (Fin K) ℝ) :
    workingMetricConnection (1 : Matrix (Fin J) (Fin J) ℝ) G_BF = -G_BF := by
  rw [workingMetricConnection_eq_neg_inv_mul]; simp
/-- Planar rotation matrix $R(\theta_2) \in \mathbb{R}^{2 \times 2}$ parameterising the prior
correlation angle in the bivariate working-metric model. -/
noncomputable def bivariateRotMatrix (θ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ₂
    | 0, 1 => -Real.sin θ₂
    | 1, 0 => Real.sin θ₂
    | 1, 1 => Real.cos θ₂
@[simp, grind =] theorem bivariateRotMatrix_apply_zero_zero (θ₂ : ℝ) :
    bivariateRotMatrix θ₂ 0 0 = Real.cos θ₂ := by rfl
@[simp, grind =] theorem bivariateRotMatrix_apply_zero_one (θ₂ : ℝ) :
    bivariateRotMatrix θ₂ 0 1 = -Real.sin θ₂ := by rfl
@[simp, grind =] theorem bivariateRotMatrix_apply_one_zero (θ₂ : ℝ) :
    bivariateRotMatrix θ₂ 1 0 = Real.sin θ₂ := by rfl
@[simp, grind =] theorem bivariateRotMatrix_apply_one_one (θ₂ : ℝ) :
    bivariateRotMatrix θ₂ 1 1 = Real.cos θ₂ := by rfl
/-- At $\theta_2 = 0$, the rotation matrix is $I_2$. -/
@[simp, grind =] theorem bivariateRotMatrix_zero : bivariateRotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bivariateRotMatrix]
/-- The planar rotation matrix $R(\theta_2)$ has unit determinant. -/
@[simp, grind =] theorem bivariateRotMatrix_det (θ₂ : ℝ) : (bivariateRotMatrix θ₂).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [bivariateRotMatrix_apply_zero_zero, bivariateRotMatrix_apply_one_one,
    bivariateRotMatrix_apply_zero_one, bivariateRotMatrix_apply_one_zero]
  linarith [Real.cos_sq_add_sin_sq θ₂]
/-- Orthogonality relation $R(\theta_2) R(\theta_2)^\top = I_2$. -/
theorem bivariateRotMatrix_mul_transpose (θ₂ : ℝ) :
    bivariateRotMatrix θ₂ * (bivariateRotMatrix θ₂).transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, bivariateRotMatrix] <;>
    linarith [Real.cos_sq_add_sin_sq θ₂]
/-- Anisotropic diagonal eigenvalue matrix $\mathrm{diag}(e^{\theta_1}, e^{-\theta_1})$. -/
noncomputable def bivariateAnisoDiag (θ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦
    match i with
    | 0 => Real.exp θ₁
    | 1 => Real.exp (-θ₁)
@[simp, grind =] theorem bivariateAnisoDiag_apply_zero_zero (θ₁ : ℝ) :
    bivariateAnisoDiag θ₁ 0 0 = Real.exp θ₁ := by rfl
@[simp, grind =] theorem bivariateAnisoDiag_apply_zero_one (θ₁ : ℝ) :
    bivariateAnisoDiag θ₁ 0 1 = 0 := by rfl
@[simp, grind =] theorem bivariateAnisoDiag_apply_one_zero (θ₁ : ℝ) :
    bivariateAnisoDiag θ₁ 1 0 = 0 := by rfl
@[simp, grind =] theorem bivariateAnisoDiag_apply_one_one (θ₁ : ℝ) :
    bivariateAnisoDiag θ₁ 1 1 = Real.exp (-θ₁) := by rfl
/-- The anisotropic diagonal matrix $\mathrm{diag}(e^{\theta_1}, e^{-\theta_1})$ is symmetric. -/
theorem bivariateAnisoDiag_isSymm (θ₁ : ℝ) : (bivariateAnisoDiag θ₁).IsSymm :=
  Matrix.isSymm_diagonal _
/-- The anisotropic diagonal matrix $\mathrm{diag}(e^{\theta_1}, e^{-\theta_1})$ has determinant
$1$. -/
@[simp, grind =] theorem bivariateAnisoDiag_det (θ₁ : ℝ) : (bivariateAnisoDiag θ₁).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [bivariateAnisoDiag_apply_zero_zero, bivariateAnisoDiag_apply_one_one,
    bivariateAnisoDiag_apply_zero_one, bivariateAnisoDiag_apply_one_zero, mul_zero, sub_zero,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero]
/-- Base-dependent prior precision matrix
$\Lambda(\theta_1, \theta_2) = R(\theta_2) \mathrm{diag}(e^{\theta_1}, e^{-\theta_1})
R(\theta_2)^\top \in \mathbb{R}^{2 \times 2}$. -/
noncomputable def bivariatePriorPrecision (θ₁ θ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  bivariateRotMatrix θ₂ * bivariateAnisoDiag θ₁ * (bivariateRotMatrix θ₂).transpose
theorem bivariatePriorPrecision_def (θ₁ θ₂ : ℝ) :
    bivariatePriorPrecision θ₁ θ₂ =
      bivariateRotMatrix θ₂ * bivariateAnisoDiag θ₁ * (bivariateRotMatrix θ₂).transpose := by rfl
/-- At $\theta_2 = 0$, $\Lambda(\theta_1, 0) = \mathrm{diag}(e^{\theta_1}, e^{-\theta_1})$. -/
@[simp, grind =] theorem bivariatePriorPrecision_at_zero_angle (θ₁ : ℝ) :
    bivariatePriorPrecision θ₁ 0 = bivariateAnisoDiag θ₁ := by simp [bivariatePriorPrecision]
/-- The bivariate prior precision matrix $\Lambda(\theta_1, \theta_2)$ is symmetric. -/
theorem bivariatePriorPrecision_isSymm (θ₁ θ₂ : ℝ) :
    (bivariatePriorPrecision θ₁ θ₂).IsSymm := by
  rw [Matrix.IsSymm, bivariatePriorPrecision, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (bivariateAnisoDiag_isSymm θ₁).eq, Matrix.mul_assoc]
/-- The bivariate prior precision matrix $\Lambda(\theta_1, \theta_2)$ has unit determinant. -/
@[simp, grind =] theorem bivariatePriorPrecision_det (θ₁ θ₂ : ℝ) :
    (bivariatePriorPrecision θ₁ θ₂).det = 1 := by
  rw [bivariatePriorPrecision, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    bivariateRotMatrix_det, bivariateAnisoDiag_det, mul_one, mul_one]
/-- The bivariate prior precision matrix $\Lambda(\theta_1, \theta_2)$ is nonsingular everywhere. -/
theorem bivariatePriorPrecision_isUnit_det (θ₁ θ₂ : ℝ) :
    IsUnit (bivariatePriorPrecision θ₁ θ₂).det := by
  rw [bivariatePriorPrecision_det]; exact isUnit_one
/-- Partial derivative matrix
$\Lambda_1(\theta_1) = \left.\partial_{\theta_1} \Lambda(\theta_1, \theta_2)\right|_{\theta_2 = 0}
= \mathrm{diag}(e^{\theta_1}, -e^{-\theta_1})$. -/
noncomputable def bivariatePrecisionDerivTheta1AtZero (θ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.exp θ₁
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -Real.exp (-θ₁)
@[simp, grind =] theorem bivariatePrecisionDerivTheta1AtZero_zero_zero (θ₁ : ℝ) :
    bivariatePrecisionDerivTheta1AtZero θ₁ 0 0 = Real.exp θ₁ := by rfl
@[simp, grind =] theorem bivariatePrecisionDerivTheta1AtZero_zero_one (θ₁ : ℝ) :
    bivariatePrecisionDerivTheta1AtZero θ₁ 0 1 = 0 := by rfl
@[simp, grind =] theorem bivariatePrecisionDerivTheta1AtZero_one_zero (θ₁ : ℝ) :
    bivariatePrecisionDerivTheta1AtZero θ₁ 1 0 = 0 := by rfl
@[simp, grind =] theorem bivariatePrecisionDerivTheta1AtZero_one_one (θ₁ : ℝ) :
    bivariatePrecisionDerivTheta1AtZero θ₁ 1 1 = -Real.exp (-θ₁) := by rfl
/-- Partial derivative matrix
$\Lambda_2(\theta_1) = \left.\partial_{\theta_2} \Lambda(\theta_1, \theta_2)\right|_{\theta_2 = 0}
= (e^{\theta_1} - e^{-\theta_1}) \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
noncomputable def bivariatePrecisionDerivTheta2AtZero (θ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => Real.exp θ₁ - Real.exp (-θ₁)
    | 1, 0 => Real.exp θ₁ - Real.exp (-θ₁)
    | 1, 1 => 0
@[simp, grind =] theorem bivariatePrecisionDerivTheta2AtZero_zero_zero (θ₁ : ℝ) :
    bivariatePrecisionDerivTheta2AtZero θ₁ 0 0 = 0 := by rfl
@[simp, grind =] theorem bivariatePrecisionDerivTheta2AtZero_zero_one (θ₁ : ℝ) :
    bivariatePrecisionDerivTheta2AtZero θ₁ 0 1 = Real.exp θ₁ - Real.exp (-θ₁) := by rfl
@[simp, grind =] theorem bivariatePrecisionDerivTheta2AtZero_one_zero (θ₁ : ℝ) :
    bivariatePrecisionDerivTheta2AtZero θ₁ 1 0 = Real.exp θ₁ - Real.exp (-θ₁) := by rfl
@[simp, grind =] theorem bivariatePrecisionDerivTheta2AtZero_one_one (θ₁ : ℝ) :
    bivariatePrecisionDerivTheta2AtZero θ₁ 1 1 = 0 := by rfl
/-- Entrywise derivative of $\Lambda(\theta_1, 0)$ with respect to $\theta_1$ equals
`bivariatePrecisionDerivTheta1AtZero θ₁`. -/
theorem hasDerivAt_bivariatePriorPrecision_theta1_at_zero (θ₁ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t ↦ bivariatePriorPrecision t 0 i j)
      (bivariatePrecisionDerivTheta1AtZero θ₁ i j) θ₁ := by
  simp only [bivariatePriorPrecision_at_zero_angle]
  fin_cases i <;> fin_cases j
  · simpa using Real.hasDerivAt_exp θ₁
  · simpa using hasDerivAt_const θ₁ (0 : ℝ)
  · simpa using hasDerivAt_const θ₁ (0 : ℝ)
  · change HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-θ₁)) θ₁
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-θ₁) * (-1)) θ₁ :=
      (Real.hasDerivAt_exp (-θ₁)).comp θ₁ (hasDerivAt_id θ₁).neg
    simpa using hcomp
/-- `deriv` form of the $\theta_1$-partial derivative of `bivariatePriorPrecision` at
$\theta_2 = 0$. -/
theorem deriv_bivariatePriorPrecision_theta1_at_zero (θ₁ : ℝ) (i j : Fin 2) :
    deriv (fun t ↦ bivariatePriorPrecision t 0 i j) θ₁ =
      bivariatePrecisionDerivTheta1AtZero θ₁ i j :=
  (hasDerivAt_bivariatePriorPrecision_theta1_at_zero θ₁ i j).deriv
/-- Entrywise derivative of $\Lambda(\theta_1, \theta_2)$ with respect to $\theta_2$ at
$\theta_2 = 0$ equals `bivariatePrecisionDerivTheta2AtZero θ₁`. -/
theorem hasDerivAt_bivariatePriorPrecision_theta2_at_zero (θ₁ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t ↦ bivariatePriorPrecision θ₁ t i j)
      (bivariatePrecisionDerivTheta2AtZero θ₁ i j) 0 := by
  have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hcs : HasDerivAt (fun t ↦ Real.sin t * Real.cos t) 1 0 := by
    convert hsin.mul hcos using 1; simp
  have hcc : HasDerivAt (fun t ↦ Real.cos t * Real.cos t) 0 0 := by
    convert hcos.mul hcos using 1; simp
  have hss : HasDerivAt (fun t ↦ Real.sin t * Real.sin t) 0 0 := by
    convert hsin.mul hsin using 1; simp
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun t ↦ bivariatePriorPrecision θ₁ t 0 0)
      (bivariatePrecisionDerivTheta2AtZero θ₁ 0 0) 0
    have hfun : (fun t ↦ bivariatePriorPrecision θ₁ t 0 0) =
        fun t ↦ Real.exp θ₁ * (Real.cos t * Real.cos t) +
          Real.exp (-θ₁) * (Real.sin t * Real.sin t) := by
      ext t; simp [bivariatePriorPrecision, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hfun]; convert (hcc.const_mul (Real.exp θ₁)).add (hss.const_mul (Real.exp (-θ₁))) using 1
    simp
  · change HasDerivAt (fun t ↦ bivariatePriorPrecision θ₁ t 0 1)
      (bivariatePrecisionDerivTheta2AtZero θ₁ 0 1) 0
    have hfun : (fun t ↦ bivariatePriorPrecision θ₁ t 0 1) =
        fun t ↦ (Real.exp θ₁ - Real.exp (-θ₁)) * (Real.sin t * Real.cos t) := by
      ext t; simp [bivariatePriorPrecision, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hfun]; convert hcs.const_mul (Real.exp θ₁ - Real.exp (-θ₁)) using 1; simp
  · change HasDerivAt (fun t ↦ bivariatePriorPrecision θ₁ t 1 0)
      (bivariatePrecisionDerivTheta2AtZero θ₁ 1 0) 0
    have hfun : (fun t ↦ bivariatePriorPrecision θ₁ t 1 0) =
        fun t ↦ (Real.exp θ₁ - Real.exp (-θ₁)) * (Real.sin t * Real.cos t) := by
      ext t; simp [bivariatePriorPrecision, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hfun]; convert hcs.const_mul (Real.exp θ₁ - Real.exp (-θ₁)) using 1; simp
  · change HasDerivAt (fun t ↦ bivariatePriorPrecision θ₁ t 1 1)
      (bivariatePrecisionDerivTheta2AtZero θ₁ 1 1) 0
    have hfun : (fun t ↦ bivariatePriorPrecision θ₁ t 1 1) =
        fun t ↦ Real.exp θ₁ * (Real.sin t * Real.sin t) +
          Real.exp (-θ₁) * (Real.cos t * Real.cos t) := by
      ext t; simp [bivariatePriorPrecision, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hfun]; convert (hss.const_mul (Real.exp θ₁)).add (hcc.const_mul (Real.exp (-θ₁))) using 1
    simp
/-- `deriv` form of the $\theta_2$-partial derivative of `bivariatePriorPrecision` at
$\theta_2 = 0$. -/
theorem deriv_bivariatePriorPrecision_theta2_at_zero (θ₁ : ℝ) (i j : Fin 2) :
    deriv (fun t ↦ bivariatePriorPrecision θ₁ t i j) 0 =
      bivariatePrecisionDerivTheta2AtZero θ₁ i j :=
  (hasDerivAt_bivariatePriorPrecision_theta2_at_zero θ₁ i j).deriv
/-- The vertical commutator curvature operator
$[M_{FF}^{-1} \Lambda_1, M_{FF}^{-1} \Lambda_2] =
(M_{FF}^{-1} \Lambda_1)(M_{FF}^{-1} \Lambda_2) - (M_{FF}^{-1} \Lambda_2)(M_{FF}^{-1} \Lambda_1)$
governing the rotational holonomy of a working-metric connection. -/
def workingCurvatureOperator (M_FF_inv Λ₁ Λ₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (M_FF_inv * Λ₁) * (M_FF_inv * Λ₂) - (M_FF_inv * Λ₂) * (M_FF_inv * Λ₁)
theorem workingCurvatureOperator_def (M_FF_inv Λ₁ Λ₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    workingCurvatureOperator M_FF_inv Λ₁ Λ₂ =
      (M_FF_inv * Λ₁) * (M_FF_inv * Λ₂) - (M_FF_inv * Λ₂) * (M_FF_inv * Λ₁) := by rfl
/-- Standard skew-symmetric planar rotation generator
$J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in \mathbb{R}^{2 \times 2}$. -/
def planarSkewGenerator : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 0
@[simp, grind =] theorem planarSkewGenerator_zero_zero : planarSkewGenerator 0 0 = 0 := by rfl
@[simp, grind =] theorem planarSkewGenerator_zero_one : planarSkewGenerator 0 1 = 1 := by rfl
@[simp, grind =] theorem planarSkewGenerator_one_zero : planarSkewGenerator 1 0 = -1 := by rfl
@[simp, grind =] theorem planarSkewGenerator_one_one : planarSkewGenerator 1 1 = 0 := by rfl
/-- The planar rotation generator $J_2$ is skew-symmetric ($J_2^\top = -J_2$). -/
theorem planarSkewGenerator_transpose : planarSkewGenerator.transpose = -planarSkewGenerator := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarSkewGenerator]
/-- Helper identity $(e^{\theta_1} - e^{-\theta_1})(e^{\theta_1} + e^{-\theta_1}) =
e^{2\theta_1} - e^{-2\theta_1}$. -/
private theorem exp_sub_mul_exp_add (θ₁ : ℝ) :
    (Real.exp θ₁ - Real.exp (-θ₁)) * (Real.exp θ₁ + Real.exp (-θ₁)) =
      Real.exp (2 * θ₁) - Real.exp (-(2 * θ₁)) := by
  have h1 : Real.exp θ₁ * Real.exp θ₁ = Real.exp (2 * θ₁) := by rw [← Real.exp_add, two_mul]
  have h2 : Real.exp (-θ₁) * Real.exp (-θ₁) = Real.exp (-(2 * θ₁)) := by
    rw [← Real.exp_add]; ring_nf
  calc (Real.exp θ₁ - Real.exp (-θ₁)) * (Real.exp θ₁ + Real.exp (-θ₁))
      = Real.exp θ₁ * Real.exp θ₁ - Real.exp (-θ₁) * Real.exp (-θ₁) := by ring
    _ = Real.exp (2 * θ₁) - Real.exp (-(2 * θ₁)) := by rw [h1, h2]
/-- Helper lemma: $e^x - e^{-x} \ne 0$ whenever $x \ne 0$. -/
private theorem exp_sub_exp_neg_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Real.exp x - Real.exp (-x) ≠ 0 := by
  intro h; have heq : x = -x := Real.exp_injective (sub_eq_zero.mp h); exact hx (by linarith)
/-- For the identity working metric $M_{FF} = I_2$ ($M_{FF}^{-1} = 1$), the working-metric
curvature operator at $(\theta_1, 0)$ equals
$(e^{2\theta_1} - e^{-2\theta_1}) \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
theorem workingCurvatureOperator_identity_eq (θ₁ : ℝ) :
    workingCurvatureOperator 1
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁) =
      (Real.exp (2 * θ₁) - Real.exp (-(2 * θ₁))) • planarSkewGenerator := by
  have hexp := exp_sub_mul_exp_add θ₁
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [workingCurvatureOperator, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
/-- The identity-working-metric curvature operator is skew-symmetric. -/
theorem workingCurvatureOperator_identity_transpose (θ₁ : ℝ) :
    (workingCurvatureOperator 1
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁)).transpose =
      -workingCurvatureOperator 1
        (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁) := by
  rw [workingCurvatureOperator_identity_eq, Matrix.transpose_smul, planarSkewGenerator_transpose,
    smul_neg]
/-- The identity-working-metric curvature operator has trace $0$. -/
@[simp, grind =] theorem trace_workingCurvatureOperator_identity_eq_zero (θ₁ : ℝ) :
    (workingCurvatureOperator 1
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁)).trace =
      0 := by
  rw [workingCurvatureOperator_identity_eq, Matrix.trace_fin_two]; simp
/-- The determinant of the identity-working-metric curvature operator at $(\theta_1, 0)$ equals
$(e^{2\theta_1} - e^{-2\theta_1})^2$. -/
theorem det_workingCurvatureOperator_identity_eq (θ₁ : ℝ) :
    (workingCurvatureOperator 1
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁)).det =
      (Real.exp (2 * θ₁) - Real.exp (-(2 * θ₁))) ^ 2 := by
  rw [workingCurvatureOperator_identity_eq, Matrix.det_fin_two]; simp; ring
/-- Whenever $\theta_1 \ne 0$, the identity-working-metric curvature operator has strictly
positive determinant $\det = (e^{2\theta_1} - e^{-2\theta_1})^2 > 0$ (and trace $0$), generating
genuine rotational holonomy with purely imaginary spectrum. -/
theorem det_workingCurvatureOperator_identity_pos {θ₁ : ℝ} (hθ₁ : θ₁ ≠ 0) :
    0 < (workingCurvatureOperator 1
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁)).det := by
  rw [det_workingCurvatureOperator_identity_eq]
  exact sq_pos_of_ne_zero (exp_sub_exp_neg_ne_zero (mul_ne_zero two_ne_zero hθ₁))
/-- Whenever $\theta_1 \ne 0$, the identity-working-metric curvature operator is non-zero. -/
theorem workingCurvatureOperator_identity_ne_zero {θ₁ : ℝ} (hθ₁ : θ₁ ≠ 0) :
    workingCurvatureOperator 1
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁) ≠ 0 := by
  intro h; have hdet := det_workingCurvatureOperator_identity_pos hθ₁
  rw [h, Matrix.det_zero] at hdet; exact lt_irrefl 0 hdet
/-- Inverse $M_{FF}^{-1} = \mathrm{diag}(1, 1/3)$ of the anisotropic working metric
$M_{FF} = \mathrm{diag}(1, 3)$. -/
noncomputable def anisoWorkingMetricInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦
    match i with
    | 0 => 1
    | 1 => 1 / 3
@[simp, grind =] theorem anisoWorkingMetricInv_zero_zero : anisoWorkingMetricInv 0 0 = 1 := by rfl
@[simp, grind =] theorem anisoWorkingMetricInv_zero_one : anisoWorkingMetricInv 0 1 = 0 := by rfl
@[simp, grind =] theorem anisoWorkingMetricInv_one_zero : anisoWorkingMetricInv 1 0 = 0 := by rfl
@[simp, grind =] theorem anisoWorkingMetricInv_one_one :
    anisoWorkingMetricInv 1 1 = 1 / 3 := by rfl
/-- The anisotropic working-metric curvature operator for $M_{FF} = \mathrm{diag}(1, 3)$ has
trace $0$. -/
@[simp, grind =] theorem trace_workingCurvatureOperator_aniso_eq_zero (θ₁ : ℝ) :
    (workingCurvatureOperator anisoWorkingMetricInv
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁)).trace =
      0 := by
  rw [Matrix.trace_fin_two]
  simp [workingCurvatureOperator, Matrix.mul_apply, Fin.sum_univ_two]
/-- Closed-form determinant of the anisotropic working-metric curvature operator for
$M_{FF} = \mathrm{diag}(1, 3)$ at $(\theta_1, 0)$:
$\det = \frac{1}{3} (e^{\theta_1} - e^{-\theta_1})^2 (e^{\theta_1} + \frac{1}{3} e^{-\theta_1})^2$.
-/
theorem det_workingCurvatureOperator_aniso_eq (θ₁ : ℝ) :
    (workingCurvatureOperator anisoWorkingMetricInv
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁)).det =
      (1 / 3) * (Real.exp θ₁ - Real.exp (-θ₁)) ^ 2 *
        (Real.exp θ₁ + (1 / 3) * Real.exp (-θ₁)) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [workingCurvatureOperator, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue, anisoWorkingMetricInv_zero_zero, anisoWorkingMetricInv_zero_one,
    anisoWorkingMetricInv_one_zero, anisoWorkingMetricInv_one_one,
    bivariatePrecisionDerivTheta1AtZero_zero_zero, bivariatePrecisionDerivTheta1AtZero_zero_one,
    bivariatePrecisionDerivTheta1AtZero_one_zero, bivariatePrecisionDerivTheta1AtZero_one_one,
    bivariatePrecisionDerivTheta2AtZero_zero_zero, bivariatePrecisionDerivTheta2AtZero_zero_one,
    bivariatePrecisionDerivTheta2AtZero_one_zero, bivariatePrecisionDerivTheta2AtZero_one_one]
  ring
/-- Whenever $\theta_1 \ne 0$, the anisotropic working-metric curvature operator for
$M_{FF} = \mathrm{diag}(1, 3)$ has strictly positive determinant (and trace $0$), generating
non-zero rotational holonomy with purely imaginary curvature eigenvalues. -/
theorem det_workingCurvatureOperator_aniso_pos {θ₁ : ℝ} (hθ₁ : θ₁ ≠ 0) :
    0 < (workingCurvatureOperator anisoWorkingMetricInv
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁)).det := by
  rw [det_workingCurvatureOperator_aniso_eq]
  have h1 : 0 < (Real.exp θ₁ - Real.exp (-θ₁)) ^ 2 :=
    sq_pos_of_ne_zero (exp_sub_exp_neg_ne_zero hθ₁)
  have h2 : 0 < Real.exp θ₁ + (1 / 3) * Real.exp (-θ₁) := by
    positivity [Real.exp_pos θ₁, Real.exp_pos (-θ₁)]
  positivity
/-- Whenever $\theta_1 \ne 0$, the anisotropic working-metric curvature operator for
$M_{FF} = \mathrm{diag}(1, 3)$ is non-zero. -/
theorem workingCurvatureOperator_aniso_ne_zero {θ₁ : ℝ} (hθ₁ : θ₁ ≠ 0) :
    workingCurvatureOperator anisoWorkingMetricInv
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁) ≠ 0 := by
  intro h; have hdet := det_workingCurvatureOperator_aniso_pos hθ₁
  rw [h, Matrix.det_zero] at hdet; exact lt_irrefl 0 hdet
/-- For $\theta_1 \ne 0$, the rotational curvature determinant of the anisotropic working metric
$M_{FF} = \mathrm{diag}(1, 3)$ is strictly smaller than that of the identity working metric
$M_{FF} = I_2$, matching the empirical finding that $\mathrm{diag}(1, 3)$ exhibits a smaller
rotational holonomy angle than the identity working metric. -/
theorem det_workingCurvatureOperator_aniso_lt_identity {θ₁ : ℝ} (hθ₁ : θ₁ ≠ 0) :
    (workingCurvatureOperator anisoWorkingMetricInv
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁)).det <
    (workingCurvatureOperator 1
      (bivariatePrecisionDerivTheta1AtZero θ₁) (bivariatePrecisionDerivTheta2AtZero θ₁)).det := by
  rw [det_workingCurvatureOperator_aniso_eq, det_workingCurvatureOperator_identity_eq,
    ← exp_sub_mul_exp_add, mul_pow]
  have h1 : 0 < (Real.exp θ₁ - Real.exp (-θ₁)) ^ 2 :=
    sq_pos_of_ne_zero (exp_sub_exp_neg_ne_zero hθ₁)
  have hexp1 : 0 < Real.exp θ₁ := Real.exp_pos θ₁
  have hexp2 : 0 < Real.exp (-θ₁) := Real.exp_pos (-θ₁)
  have h2 : (1 / 3) * (Real.exp θ₁ + (1 / 3) * Real.exp (-θ₁)) ^ 2 <
      (Real.exp θ₁ + Real.exp (-θ₁)) ^ 2 := by
    nlinarith [sq_nonneg (Real.exp θ₁), sq_nonneg (Real.exp (-θ₁)), mul_pos hexp1 hexp2]
  nlinarith

end Papers.arxiv_2606_19655
