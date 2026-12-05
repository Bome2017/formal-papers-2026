module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Hay, Nir Sharon, "Anchor-Based Function
   Extrapolation with Proven Bounds and Projection Guarantees", arXiv:2603.09937 (v1),
   https://arxiv.org/abs/2603.09937v1. Original paper copyright (c) 2026 Guy Hay, Nir Sharon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.UniformSphere
public import Papers.arxiv_2603_09937.ExtrapolationBounds
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Probabilistic Spectral Extrapolation Condition Numbers, Beta Laws, and High-Confidence Bounds

Formalizes Section 3.4, Section 3.5, and Appendix B of Guy Hay and Nir Sharon, *Anchor-Based
Function Extrapolation with Proven Bounds and Projection Guarantees* (`arXiv:2603.09937v1`):

1. **Rank-one and dominant-eigenvalue quadratic forms on the sphere**: for $d \ge 2$, $\|u\|_2 =
1$, and
   $G = \lambda_{\max} u u^\top$ ($\lambda_{\max} > 0$), proves that $(s^\top G s) / \lambda_{\max}
   = (u^\top s)^2$ has the $\mathrm{Beta}(1/2, (d - 1)/2)$ law (and agrees in distribution with
   $s_1^2$), proves the spectral sandwich
   $m^2 \lambda_1 Y_1^2 \le c^\top G c \le m^2 (\lambda_1 Y_1^2 + \lambda_2 (1 - Y_1^2))$ for
   general positive-semidefinite $G$, and proves the isotropy covariance identity
   $\mathrm{Cov}(s) = \frac{1}{d} I_d$, trace expectation $\mathbb{E}[c^\top G c] = m^2
   \mathrm{tr}(G) / d = \frac{m^2}{d} \sum_i \lambda_i$, and Beta mean $\mathbb{E}[Z] = 1 / d$.
2. **Probabilistic spectral condition number $\kappa_{\mathrm{spec}}^{\mathrm{prob}}$,
   $\rho$-quantile $\kappa_{\mathrm{spec}}^\rho$, high-confidence extrapolation bounds, and
   comparison with generic sphere concentration**: defines
   $\kappa_{\mathrm{spec}}^{\mathrm{prob}}(s) = s^\top G s$ and its quantile
   $\kappa_{\mathrm{spec}}^\rho$, proves both repaired high-confidence bounds
   $\mathbb{P}(E_\Xi(f, g(s)) \le \kappa_{\mathrm{spec}}^\rho E_\Omega(f, g(s))) \ge \rho$ and
   $\mathbb{P}(\mathcal{E}_\Xi(f, g(s)) \le \sqrt{\kappa_{\mathrm{spec}}^\rho}\,
   \mathcal{E}_\Omega(f, g(s))) \ge \rho$, computes the exact rank-one quantile via
   `inverseRegularizedIncompleteBeta`, and derives the generic sphere-concentration upper quantile
   bound $Q_{1-\delta}(s^\top G s) \le \mathrm{tr}(G)/d + \sqrt{512}\,\|G\|_{\mathrm{op}}
   \sqrt{\log(2/\delta)/d}$.
3. **Low-rank probabilistic amplification model**: for $1 \le r < d$ and
   leading $r$-dimensional eigenspace $U_r$, proves $\|P_{U_r} s\|_2^2 = \sum_{i < r} Y_i^2 \sim
   \mathrm{Beta}(r/2, (d - r)/2)$ together with the remainder sandwich
   $0 \le \kappa_{\mathrm{spec}}^{\mathrm{prob}}(s) - \sum_{i < r} \lambda_i Y_i^2 \le
   \lambda_{r+1} (1 - \|P_{U_r} s\|_2^2)$.

## Main declarations

* `Papers.arxiv_2603_09937.rankOneMatrix`,
  `Papers.arxiv_2603_09937.trace_rankOneMatrix`,
  `Papers.arxiv_2603_09937.map_rankOneMatrix_div_eq_betaMeasure`,
  `Papers.arxiv_2603_09937.map_rankOneMatrix_scaled_eq_map_betaMeasure`,
  `Papers.arxiv_2603_09937.eigenCoord`,
  `Papers.arxiv_2603_09937.map_eigenCoord_uniformSphereMeasure`,
  `Papers.arxiv_2603_09937.dominant_eigenvalue_quadratic_sandwich`,
  `Papers.arxiv_2603_09937.integral_rayleigh_eq_trace_div`,
  `Papers.arxiv_2603_09937.integral_scaled_rayleigh_eq_mul_trace_div`,
  `Papers.arxiv_2603_09937.integral_betaMeasure_half_dim`: Section 3.4.
* `Papers.arxiv_2603_09937.probSpectralKappa`,
  `Papers.arxiv_2603_09937.map_probSpectralKappa_rankOneMatrix`,
  `Papers.arxiv_2603_09937.probSpectralKappaQuantile`,
  `Papers.arxiv_2603_09937.probSpectralKappaQuantile_eq_sInf`,
  `Papers.arxiv_2603_09937.probSpectralKappaQuantile_rankOneMatrix`,
  `Papers.arxiv_2603_09937.probSpectralKappaQuantile_rankOneMatrix_le_div_dim`,
  `Papers.arxiv_2603_09937.domainSqError_eq_probSpectralKappa_mul`,
  `Papers.arxiv_2603_09937.prob_domainSqError_le_probSpectralKappaQuantile_mul`,
  `Papers.arxiv_2603_09937.prob_domainRootError_le_sqrt_probSpectralKappaQuantile_mul`,
  `Papers.arxiv_2603_09937.probSpectralKappaQuantile_le_trace_add_concentration`,
  `Papers.arxiv_2603_09937.measureReal_scaled_rayleigh_le_concentration`: Section 3.5 (through
  Remark 3.20) and Appendix B.
* `Papers.arxiv_2603_09937.leadingEigenspace`,
  `Papers.arxiv_2603_09937.norm_starProjection_leadingEigenspace_sq`,
  `Papers.arxiv_2603_09937.map_norm_starProjection_leadingEigenspace_sq`,
  `Papers.arxiv_2603_09937.probSpectralKappa_low_rank_sandwich`: Proposition 3.21.

## Source correspondence

* `arXiv_main.tex`:
  - `\label{lem:rank_one_beta_sphere}`: `Papers.arxiv_2603_09937.rankOneMatrix`,
    `Papers.arxiv_2603_09937.map_rankOneMatrix_div_eq_betaMeasure`,
    `Papers.arxiv_2603_09937.map_rankOneMatrix_eq_map_sq_eval`,
    `Papers.arxiv_2603_09937.map_rankOneMatrix_scaled_eq_map_betaMeasure`.
  - `\label{cor:almost_rank_one_beta_sphere}`: `Papers.arxiv_2603_09937.eigenCoord`,
    `Papers.arxiv_2603_09937.map_eigenCoord_uniformSphereMeasure`,
    `Papers.arxiv_2603_09937.map_sq_eigenCoord_zero_eq_betaMeasure`,
    `Papers.arxiv_2603_09937.dominant_eigenvalue_quadratic_sandwich`.
  - `\label{rem:mean_eigenvalue_consistency}`, `\label{eq:quadratic_form_mean_trace_scaled}`:
    `Papers.arxiv_2603_09937.covMatrix_uniformSphere`,
    `Papers.arxiv_2603_09937.integral_rayleigh_eq_trace_div`,
    `Papers.arxiv_2603_09937.integral_rayleigh_eq_sum_eigenvalues₀_div`,
    `Papers.arxiv_2603_09937.integral_scaled_rayleigh_eq_mul_trace_div`,
    `Papers.arxiv_2603_09937.integral_scaled_rayleigh_eq_mul_sum_eigenvalues₀_div`,
    `Papers.arxiv_2603_09937.integral_betaMeasure_half_dim`,
    `Papers.arxiv_2603_09937.integral_scaled_betaMeasure_half_dim`,
    `Papers.arxiv_2603_09937.integral_rankOneMatrix_scaled_eq_beta_mean`.
  - `\label{def:prob_spectral_kappa_sphere}`, `\label{def:prob_anchor_function_sphere}`:
    `Papers.arxiv_2603_09937.probSpectralKappa`,
    `Papers.arxiv_2603_09937.probSpectralKappa_eq_div_norm_sq`,
    `Papers.arxiv_2603_09937.map_probSpectralKappa_rankOneMatrix`,
    `Papers.arxiv_2603_09937.probSpectralKappaQuantile`,
    `Papers.arxiv_2603_09937.probSpectralKappaQuantile_eq_sInf`,
    `Papers.arxiv_2603_09937.probSpectralKappaQuantile_rankOneMatrix`.
  - `\label{prop:prob_spec_bound}`, `\label{eq:prob_bound_root_sphere}`:
    `Papers.arxiv_2603_09937.domainSqError_eq_probSpectralKappa_mul`,
    `Papers.arxiv_2603_09937.prob_domainSqError_le_probSpectralKappaQuantile_mul`,
    `Papers.arxiv_2603_09937.prob_domainRootError_le_sqrt_probSpectralKappaQuantile_mul`.
  - `\label{rem:concentration_vs_beta}`,
    `\label{eq:generic_concentration_quantile_trace_app}`:
    `Papers.arxiv_2603_09937.probSpectralKappaQuantile_rankOneMatrix_le_div_dim`,
    `Papers.arxiv_2603_09937.probSpectralKappaQuantile_le_trace_add_concentration`,
    `Papers.arxiv_2603_09937.measureReal_scaled_rayleigh_le_concentration`.
  - `\label{prop:low_rank}`:
    `Papers.arxiv_2603_09937.leadingEigenspace`,
    `Papers.arxiv_2603_09937.norm_starProjection_leadingEigenspace_sq`,
    `Papers.arxiv_2603_09937.map_norm_starProjection_leadingEigenspace_sq`,
    `Papers.arxiv_2603_09937.probSpectralKappa_low_rank_sandwich`.

## Formalization Notes

* In `\label{prop:prob_spec_bound}` (`arXiv:2603.09937v1`, lines 900--925), display
  `\eqref{eq:prob_bound_root_sphere}` writes $\mathbb{P}(E_\Xi(f, g) \le
  \sqrt{\kappa_{\mathrm{spec}}^\rho}\,E_\Omega(f, g)) \ge \rho$, combining squared domain errors
  $E_\Xi, E_\Omega$ with the square-rooted quantile factor $\sqrt{\kappa_{\mathrm{spec}}^\rho}$. As
  shown by the proof identity $E_\Xi(f, g) = \kappa_{\mathrm{spec}}^{\mathrm{prob}} E_\Omega(f, g)$
  at lines 922--924, the true $\ge \rho$ inequalities are
  $E_\Xi(f, g) \le \kappa_{\mathrm{spec}}^\rho E_\Omega(f, g)$ for squared errors and
  $\mathcal{E}_\Xi(f, g) \le \sqrt{\kappa_{\mathrm{spec}}^\rho}\,\mathcal{E}_\Omega(f, g)$ for root
  errors; both are proved below, and a Legendre polynomial counterexample to the hybrid display at
  $\kappa_{\mathrm{spec}}^\rho > 1$ is formalized in `Papers/arxiv_2603_09937/Errata.lean` and
  recorded in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09937

open MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped InnerProductSpace RealInnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Rank-One and Dominant-Eigenvalue Quadratic Forms on the Sphere (Section 3.4) -/

section RankOneAndDominantEigenvalue

/-- Pure rank-one symmetric matrix $G = \lambda_{\max} u u^\top$ associated with scalar `lamMax`
and vector `u : EuclideanSpace ℝ (Fin d)`. -/
def rankOneMatrix {d : ℕ} (lamMax : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ lamMax * u i * u j

/-- Definitional expansion of `Papers.arxiv_2603_09937.rankOneMatrix`. -/
theorem rankOneMatrix_def {d : ℕ} (lamMax : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    rankOneMatrix lamMax u = Matrix.of fun i j ↦ lamMax * u i * u j := by rfl

@[simp, grind =]
theorem rankOneMatrix_apply {d : ℕ} (lamMax : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rankOneMatrix lamMax u i j = lamMax * u i * u j := by rfl

/-- `rankOneMatrix lamMax u` is real symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_rankOneMatrix {d : ℕ} (lamMax : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (rankOneMatrix lamMax u).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, rankOneMatrix_apply]
  ring

/-- Quadratic-form identity `⟪x, (rankOneMatrix lamMax u) x⟫ = lamMax * ⟪u, x⟫ ^ 2`. -/
theorem inner_rankOneMatrix_apply {d : ℕ} (lamMax : ℝ) (u x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (rankOneMatrix lamMax u).toEuclideanLin x⟫_ℝ = lamMax * ⟪u, x⟫_ℝ ^ 2 := by
  have hux : ⟪u, x⟫_ℝ = ∑ i : Fin d, u i * x i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hux, sq, Finset.sum_mul_sum, Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin : ((rankOneMatrix lamMax u).toEuclideanLin x).ofLp i =
      ∑ j : Fin d, lamMax * u i * u j * x j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hlin, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For `0 ≤ lamMax`, `rankOneMatrix lamMax u` is positive semidefinite. -/
theorem posSemidef_rankOneMatrix {d : ℕ} {lamMax : ℝ} (hlam : 0 ≤ lamMax)
    (u : EuclideanSpace ℝ (Fin d)) :
    (rankOneMatrix lamMax u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_rankOneMatrix lamMax u, fun x ↦ ?_⟩
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hquad : star x ⬝ᵥ rankOneMatrix lamMax u *ᵥ x =
      ⟪c, (rankOneMatrix lamMax u).toEuclideanLin c⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  rw [hquad, inner_rankOneMatrix_apply]
  exact mul_nonneg hlam (sq_nonneg _)

/-- Trace of a rank-one matrix $\lambda_{\max} u u^\top$:
$\mathrm{tr}(\lambda_{\max} u u^\top) = \lambda_{\max} \|u\|_2^2$. -/
theorem trace_rankOneMatrix {d : ℕ} (lamMax : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (rankOneMatrix lamMax u).trace = lamMax * ‖u‖ ^ 2 := by
  have hsq := EuclideanSpace.norm_sq_eq u
  have hsum : ∑ i : Fin d, (u i) ^ 2 = ‖u‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  calc (rankOneMatrix lamMax u).trace
      = ∑ i : Fin d, lamMax * u i * u i := by simp [Matrix.trace]
    _ = lamMax * ∑ i : Fin d, (u i) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = lamMax * ‖u‖ ^ 2 := by rw [hsum]

/-- Normalized rank-one sphere quadratic form law: for $d \ge 2$, unit vector $\|u\|_2 = 1$, and
$\lambda_{\max} > 0$, $(s^\top G s) / \lambda_{\max} = (u^\top s)^2$ has the exact distribution
`betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)` under `uniformSphereMeasure`. -/
theorem map_rankOneMatrix_div_eq_betaMeasure {d : ℕ} (hd : 2 ≤ d) {lamMax : ℝ} (hlam : 0 < lamMax)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪(s : EuclideanSpace ℝ (Fin d)),
            (rankOneMatrix lamMax u).toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ / lamMax) =
      betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
  have hfun : (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(s : EuclideanSpace ℝ (Fin d)),
        (rankOneMatrix lamMax u).toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ / lamMax) =
      fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪u, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 := by
    ext s
    rw [inner_rankOneMatrix_apply, mul_div_cancel_left₀ _ hlam.ne']
  have hd_finrank : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace] using hd
  rw [hfun, map_sq_inner_uniformSphereMeasure hd_finrank u, hu, one_pow]
  simp [finrank_euclideanSpace]

/-- Distributional equality $(s^\top G s) / \lambda_{\max} \overset{d}{=} s_1^2$ on the unit sphere
for $d \ge 2$, $\|u\|_2 = 1$, and $G = \lambda_{\max} u u^\top$ ($\lambda_{\max} > 0$). -/
theorem map_rankOneMatrix_eq_map_sq_eval {d : ℕ} (hd : 2 ≤ d) {lamMax : ℝ} (hlam : 0 < lamMax)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪(s : EuclideanSpace ℝ (Fin d)),
            (rankOneMatrix lamMax u).toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ / lamMax) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ((s : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩) ^ 2) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  rw [map_rankOneMatrix_div_eq_betaMeasure hd hlam hu]
  symm
  simp [Fintype.card_fin]

/-- Scaled rank-one sphere quadratic form law: for $d \ge 2$, $\|u\|_2 = 1$, $\lambda_{\max} > 0$,
and $c = m s$, $c^\top G c$ has the law of $\lambda_{\max} m^2 Z$ with
$Z \sim \mathrm{Beta}(1/2, (d - 1)/2)$. -/
theorem map_rankOneMatrix_scaled_eq_map_betaMeasure {d : ℕ} (hd : 2 ≤ d) {lamMax : ℝ}
    (hlam : 0 < lamMax) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (m : ℝ) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪m • (s : EuclideanSpace ℝ (Fin d)),
            (rankOneMatrix lamMax u).toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ) =
      (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)).map (fun z ↦ lamMax * m ^ 2 * z) := by
  have hcomp : (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪m • (s : EuclideanSpace ℝ (Fin d)),
        (rankOneMatrix lamMax u).toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ) =
      (fun z ↦ lamMax * m ^ 2 * z) ∘
        (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪(s : EuclideanSpace ℝ (Fin d)),
            (rankOneMatrix lamMax u).toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ /
            lamMax) := by
    ext s
    simp only [Function.comp_apply, map_smul, real_inner_smul_left, real_inner_smul_right,
      inner_rankOneMatrix_apply]
    field_simp [hlam.ne']
  have hmeas1 : Measurable (fun z : ℝ ↦ lamMax * m ^ 2 * z) := by fun_prop
  have hmeas2 : Measurable (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(s : EuclideanSpace ℝ (Fin d)),
        (rankOneMatrix lamMax u).toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ / lamMax) := by
    have hcont : Continuous (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪(s : EuclideanSpace ℝ (Fin d)),
          (rankOneMatrix lamMax u).toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ) :=
      continuous_subtype_val.inner
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (rankOneMatrix lamMax u)).continuous.comp
          continuous_subtype_val)
    exact (hcont.div_const lamMax).measurable
  rw [hcomp, ← Measure.map_map hmeas1 hmeas2, map_rankOneMatrix_div_eq_betaMeasure hd hlam hu]

/-- Orthogonal spectral coordinate map $Y = U^\top x$ induced by Mathlib's orthonormal eigenbasis
of a real symmetric matrix `G`. -/
def eigenCoord {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card (Fin d))) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvectorBasis finrank_euclideanSpace).repr

/-- Definitional expansion of `Papers.arxiv_2603_09937.eigenCoord`. -/
theorem eigenCoord_def {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) :
    eigenCoord hG =
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvectorBasis
        finrank_euclideanSpace).repr := by rfl

/-- Forward evaluation of `Papers.arxiv_2603_09937.eigenCoord`. -/
@[simp]
theorem eigenCoord_apply {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian)
    (x : EuclideanSpace ℝ (Fin d)) :
    eigenCoord hG x =
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvectorBasis
        finrank_euclideanSpace).repr x := by rfl

/-- Inverse evaluation of `Papers.arxiv_2603_09937.eigenCoord`. -/
@[simp]
theorem eigenCoord_symm_apply {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian)
    (y : EuclideanSpace ℝ (Fin (Fintype.card (Fin d)))) :
    (eigenCoord hG).symm y =
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvectorBasis
        finrank_euclideanSpace).repr.symm y := by rfl

/-- Rotational invariance of the uniform sphere law under $Y = U^\top s$: pushing
`uniformSphereMeasure` forward along `eigenCoord hG` preserves the uniform sphere distribution. -/
theorem map_eigenCoord_uniformSphereMeasure {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsHermitian) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (Subtype.map (eigenCoord hG) fun x hx ↦ by simpa using hx) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (Fintype.card (Fin d)))) :=
  (eigenCoord hG).map_uniformSphereMeasure

/-- Diagonal spectral expansion $c^\top G c = m^2 \sum_{i=1}^d \lambda_i Y_i^2$ for $c = m x$ in
the eigenbasis coordinates `Y = eigenCoord hG x`. -/
theorem inner_scaled_eq_sum_eigenvalues₀_mul_sq {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsHermitian) (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪m • x, G.toEuclideanLin (m • x)⟫_ℝ =
      m ^ 2 * ∑ i : Fin (Fintype.card (Fin d)), hG.eigenvalues₀ i * (eigenCoord hG x i) ^ 2 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  have hdiag : ⟪x, G.toEuclideanLin x⟫_ℝ =
      ∑ i : Fin (Fintype.card (Fin d)), hG.eigenvalues₀ i * (eigenCoord hG x i) ^ 2 := by
    rw [real_inner_comm]
    simpa only [RCLike.re_to_real, Matrix.IsHermitian.eigenvalues₀, eigenCoord_def,
      OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, hdiag]
  ring

/-- For $d \ge 2$, the squared leading eigen-coordinate $Y_1^2$ of a uniform sphere vector has the
exact $\mathrm{Beta}(1/2, (d - 1)/2)$ distribution. -/
theorem map_sq_eigenCoord_zero_eq_betaMeasure {d : ℕ} (hd : 2 ≤ d)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          (eigenCoord hG (s : EuclideanSpace ℝ (Fin d)) ⟨0, by simp; omega⟩) ^ 2) =
      betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
  let idx : Fin (Fintype.card (Fin d)) := ⟨0, by simp; omega⟩
  have : Nontrivial (Fin (Fintype.card (Fin d))) :=
    Fin.nontrivial_iff_two_le.mpr (by simpa using hd)
  let fs : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (Fin d)))) 1 :=
    Subtype.map (eigenCoord hG) fun x hx ↦ by simpa using hx
  have hfs : Measurable fs := (eigenCoord hG).continuous.measurable.subtype_map _
  have hcomp : (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (eigenCoord hG (s : EuclideanSpace ℝ (Fin d)) idx) ^ 2) =
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (Fin d)))) 1 ↦
        ((y : EuclideanSpace ℝ (Fin (Fintype.card (Fin d)))) idx) ^ 2) ∘ fs := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) hfs, map_eigenCoord_uniformSphereMeasure hG,
    map_sq_eval_uniformSphereMeasure idx]
  simp

/-- Dominant-eigenvalue two-sided sandwich on the unit sphere: for positive-semidefinite `G` in
dimension $d \ge 2$ and $c = m s$,
$m^2 \lambda_1 Y_1^2 \le c^\top G c \le m^2 (\lambda_1 Y_1^2 + \lambda_2 (1 - Y_1^2))$. -/
theorem dominant_eigenvalue_quadratic_sandwich {d : ℕ} (hd : 2 ≤ d)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosSemidef) (m : ℝ)
    (s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let i₀ : Fin (Fintype.card (Fin d)) := ⟨0, by simp; omega⟩
    let i₁ : Fin (Fintype.card (Fin d)) := ⟨1, by simp; omega⟩
    let Y₀ : ℝ := eigenCoord hG.isHermitian (s : EuclideanSpace ℝ (Fin d)) i₀
    m ^ 2 * hG.isHermitian.eigenvalues₀ i₀ * Y₀ ^ 2 ≤
        ⟪m • (s : EuclideanSpace ℝ (Fin d)),
          G.toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ ∧
      ⟪m • (s : EuclideanSpace ℝ (Fin d)),
          G.toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ ≤
        m ^ 2 * (hG.isHermitian.eigenvalues₀ i₀ * Y₀ ^ 2 +
          hG.isHermitian.eigenvalues₀ i₁ * (1 - Y₀ ^ 2)) := by
  dsimp only
  set i₀ : Fin (Fintype.card (Fin d)) := ⟨0, by simp; omega⟩
  set i₁ : Fin (Fintype.card (Fin d)) := ⟨1, by simp; omega⟩
  set Y : EuclideanSpace ℝ (Fin (Fintype.card (Fin d))) :=
    eigenCoord hG.isHermitian (s : EuclideanSpace ℝ (Fin d))
  have hY_norm : ∑ i : Fin (Fintype.card (Fin d)), (Y i) ^ 2 = 1 := by
    have hn : ‖Y‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact norm_eq_of_mem_sphere s
    have hsq := EuclideanSpace.norm_sq_eq Y
    rw [hn, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  rw [inner_scaled_eq_sum_eigenvalues₀_mul_sq hG.isHermitian m (s : EuclideanSpace ℝ (Fin d))]
  have hsplit : ∑ i : Fin (Fintype.card (Fin d)), hG.isHermitian.eigenvalues₀ i * (Y i) ^ 2 =
      hG.isHermitian.eigenvalues₀ i₀ * (Y i₀) ^ 2 +
        ∑ i ∈ Finset.univ.erase i₀, hG.isHermitian.eigenvalues₀ i * (Y i) ^ 2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
  have hY_erase : ∑ i ∈ Finset.univ.erase i₀, (Y i) ^ 2 = 1 - (Y i₀) ^ 2 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (Y i) ^ 2) (Finset.mem_univ i₀)
    linarith
  constructor
  · rw [mul_assoc, hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg m)
    have htail_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, hG.isHermitian.eigenvalues₀ i * (Y i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hG.eigenvalues₀_nonneg i) (sq_nonneg _)
    linarith
  · rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg m)
    have htail_le : ∑ i ∈ Finset.univ.erase i₀, hG.isHermitian.eigenvalues₀ i * (Y i) ^ 2 ≤
        hG.isHermitian.eigenvalues₀ i₁ * (1 - (Y i₀) ^ 2) := by
      rw [← hY_erase, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hi_ge : i₁ ≤ i := by
        rw [Fin.le_def]
        have hi1_val : i₁.1 = 1 := rfl
        have hval_ne : i.1 ≠ 0 := fun h0 ↦ hi_ne (Fin.ext h0)
        omega
      exact mul_le_mul_of_nonneg_right (hG.isHermitian.eigenvalues₀_antitone hi_ge) (sq_nonneg _)
    linarith

/-- Spherical isotropy identity: for $d \ge 1$ and $s \sim \mathrm{Unif}(S^{d-1})$, both the
covariance matrix $\mathrm{Cov}(s)$ and the entrywise second-moment matrix
$\mathbb{E}[(s s^\top)_{ij}]$ equal $\frac{1}{d} I_d$. -/
theorem covMatrix_uniformSphere (d : ℕ) [NeZero d] :
    covMatrix ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))) =
      (1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    ∀ i j : Fin d,
      ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          rankOneMatrix 1 (s : EuclideanSpace ℝ (Fin d)) i j
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
        ((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [one_div, eq_inv_smul_iff₀ hd_ne]
    simp [smul_inv_smul₀ hd_ne]
  · let E : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun a b ↦ if a = i then (if b = j then 1 else 0) else 0
    have hquad : (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        rankOneMatrix 1 (s : EuclideanSpace ℝ (Fin d)) i j) =
        fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪(s : EuclideanSpace ℝ (Fin d)),
            E.toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      ext s
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [E, rankOneMatrix_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, mul_comm]
    have htr : E.trace = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
      simp [E, Matrix.trace, Matrix.one_apply]
    rw [hquad, ProbabilityTheory.integral_rayleighQuad_uniformSphereMeasure E, Fintype.card_fin,
      htr, Matrix.smul_apply, smul_eq_mul, one_div_mul_eq_div]

/-- Expectation of the scaled quadratic form $\mathbb{E}[c^\top G c] = m^2 \mathrm{tr}(G) / d$ for
$d \ge 1$ and $c = m s$ with $s \sim \mathrm{Unif}(S^{d-1})$. -/
theorem integral_scaled_rayleigh_eq_mul_trace_div {d : ℕ} [NeZero d]
    (G : Matrix (Fin d) (Fin d) ℝ) (m : ℝ) :
    ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪m • (s : EuclideanSpace ℝ (Fin d)),
          G.toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      m ^ 2 * (G.trace / (d : ℝ)) := by
  have hfun : (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪m • (s : EuclideanSpace ℝ (Fin d)),
        G.toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ) =
      fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        m ^ 2 * ⟪(s : EuclideanSpace ℝ (Fin d)),
          G.toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    ext s
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hfun, integral_const_mul,
    ProbabilityTheory.integral_rayleighQuad_uniformSphereMeasure G, Fintype.card_fin]

/-- Unscaled quadratic-form expectation identity $\mathbb{E}[s^\top G s] = \mathrm{tr}(G) / d$ for
$d \ge 1$ and $s \sim \mathrm{Unif}(S^{d-1})$. -/
theorem integral_rayleigh_eq_trace_div {d : ℕ} [NeZero d] (G : Matrix (Fin d) (Fin d) ℝ) :
    ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪(s : EuclideanSpace ℝ (Fin d)),
          G.toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      G.trace / (d : ℝ) := by
  simpa only [one_smul, one_pow, one_mul] using integral_scaled_rayleigh_eq_mul_trace_div G 1

/-- Mean-eigenvalue expectation identity $\mathbb{E}[c^\top G c] = \frac{m^2}{d} \sum_{i=1}^d
\lambda_i$ for a real symmetric matrix `G` in dimension $d \ge 1$ and $c = m s$ with
$s \sim \mathrm{Unif}(S^{d-1})$. -/
theorem integral_scaled_rayleigh_eq_mul_sum_eigenvalues₀_div {d : ℕ} [NeZero d]
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) (m : ℝ) :
    ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪m • (s : EuclideanSpace ℝ (Fin d)),
          G.toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      m ^ 2 * ((∑ i : Fin (Fintype.card (Fin d)), hG.eigenvalues₀ i) / (d : ℝ)) := by
  rw [integral_scaled_rayleigh_eq_mul_trace_div G m]
  congr 2
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  have htr : G.trace = ∑ i : Fin d, hG.eigenvalues i := by
    simpa using hG.trace_eq_sum_eigenvalues
  rw [htr, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact hG.eigenvalues_apply_equivOfCardEq k

/-- Unscaled mean-eigenvalue expectation identity
$\mathbb{E}[s^\top G s] = \frac{1}{d} \sum_{i=1}^d \lambda_i$ for a real symmetric matrix `G` in
dimension $d \ge 1$ and $s \sim \mathrm{Unif}(S^{d-1})$. -/
theorem integral_rayleigh_eq_sum_eigenvalues₀_div {d : ℕ} [NeZero d]
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) :
    ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪(s : EuclideanSpace ℝ (Fin d)),
          G.toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      (∑ i : Fin (Fintype.card (Fin d)), hG.eigenvalues₀ i) / (d : ℝ) := by
  simpa only [one_smul, one_pow, one_mul] using
    integral_scaled_rayleigh_eq_mul_sum_eigenvalues₀_div hG 1

/-- Mean $\mathbb{E}[Z] = 1 / d$ of $Z \sim \mathrm{Beta}(1/2, (d - 1)/2)$ for $d \ge 2$, confirming
consistency of the rank-one Beta law with the trace expectation identity. -/
theorem integral_betaMeasure_half_dim {d : ℕ} (hd : 2 ≤ d) :
    ∫ z, z ∂betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) = 1 / (d : ℝ) := by
  have hb : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le one_lt_two hd)
    linarith
  rw [integral_id_betaMeasure (by norm_num) hb]
  have hd_ne : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by positivity
    exact this.ne'
  field_simp [hd_ne]
  ring

/-- Scaled Beta expectation identity
$\mathbb{E}[\lambda_{\max} m^2 Z] = \lambda_{\max} m^2 \mathbb{E}[Z] = \lambda_{\max} m^2 / d$
for $Z \sim \mathrm{Beta}(1/2, (d - 1)/2)$ and $d \ge 2$. -/
theorem integral_scaled_betaMeasure_half_dim {d : ℕ} (hd : 2 ≤ d) (lamMax m : ℝ) :
    ∫ z, lamMax * m ^ 2 * z ∂betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) =
      lamMax * m ^ 2 / (d : ℝ) := by
  rw [integral_const_mul, integral_betaMeasure_half_dim hd, mul_one_div]

/-- Rank-one expectation consistency in Remark 3.16: for $d \ge 2$, $\|u\|_2 = 1$, and
$G = \lambda_{\max} u u^\top$, $\mathbb{E}[c^\top G c] = \lambda_{\max} m^2 \mathbb{E}[Z] =
\lambda_{\max} m^2 / d$ for $c = m s$ and $Z \sim \mathrm{Beta}(1/2, (d - 1)/2)$. -/
theorem integral_rankOneMatrix_scaled_eq_beta_mean {d : ℕ} (hd : 2 ≤ d) (lamMax : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (m : ℝ) :
    ∫ s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪m • (s : EuclideanSpace ℝ (Fin d)),
          (rankOneMatrix lamMax u).toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      lamMax * m ^ 2 * (∫ z, z ∂betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) := by
  have : NeZero d := ⟨by omega⟩
  rw [integral_scaled_rayleigh_eq_mul_trace_div, trace_rankOneMatrix, hu, one_pow, mul_one,
    integral_betaMeasure_half_dim hd]
  ring

end RankOneAndDominantEigenvalue

/-! ### 2. Probabilistic Spectral Condition Number, Quantiles, and High-Confidence Bounds -/

section HighConfidenceBounds

/-- Probabilistic spectral extrapolation condition number
$\kappa_{\mathrm{spec}}^{\mathrm{prob}}(s) = s^\top G s$ evaluated at direction $s \in S^{d-1}$. -/
def probSpectralKappa {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  ⟪(s : EuclideanSpace ℝ (Fin d)), G.toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ

/-- Definitional expansion of `Papers.arxiv_2603_09937.probSpectralKappa`. -/
theorem probSpectralKappa_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    probSpectralKappa G =
      fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪(s : EuclideanSpace ℝ (Fin d)),
          G.toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2603_09937.probSpectralKappa`. -/
@[simp, grind =]
theorem probSpectralKappa_apply {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    probSpectralKappa G s =
      ⟪(s : EuclideanSpace ℝ (Fin d)), G.toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ := by rfl

/-- Continuity of `probSpectralKappa G` on the unit sphere. -/
theorem continuous_probSpectralKappa {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (probSpectralKappa G) :=
  continuous_subtype_val.inner
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) G).continuous.comp continuous_subtype_val)

/-- Measurability of `probSpectralKappa G`. -/
@[fun_prop]
theorem measurable_probSpectralKappa {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (probSpectralKappa G) :=
  (continuous_probSpectralKappa G).measurable

/-- Scale-invariant Rayleigh-quotient representation
$(c^\top G c) / \|c\|_2^2 = \kappa_{\mathrm{spec}}^{\mathrm{prob}}(s)$ for $c = m s$ ($m \ne 0$). -/
theorem probSpectralKappa_eq_div_norm_sq {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {m : ℝ} (hm : m ≠ 0) (s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪m • (s : EuclideanSpace ℝ (Fin d)),
        G.toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ /
      ‖m • (s : EuclideanSpace ℝ (Fin d))‖ ^ 2 = probSpectralKappa G s := by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    norm_eq_of_mem_sphere s, mul_one, sq_abs, probSpectralKappa_apply]
  field_simp [hm]

/-- In the pure dominant-eigenvalue case $G = \lambda_{\max} u u^\top$ with $d \ge 2$,
$\lambda_{\max} > 0$, and $\|u\|_2 = 1$, $\kappa_{\mathrm{spec}}^{\mathrm{prob}}$ has the exact
law of $\lambda_{\max} Z$ with $Z \sim \mathrm{Beta}(1/2, (d - 1)/2)$. -/
theorem map_probSpectralKappa_rankOneMatrix {d : ℕ} (hd : 2 ≤ d) {lamMax : ℝ}
    (hlam : 0 < lamMax) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (probSpectralKappa (rankOneMatrix lamMax u)) =
      (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)).map (fun z ↦ lamMax * z) := by
  have hcomp : probSpectralKappa (rankOneMatrix lamMax u) =
      (fun z ↦ lamMax * z) ∘
        (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪(s : EuclideanSpace ℝ (Fin d)),
            (rankOneMatrix lamMax u).toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ /
            lamMax) := by
    ext s
    simp only [Function.comp_apply, probSpectralKappa_apply]
    field_simp [hlam.ne']
  have hmeas2 : Measurable (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(s : EuclideanSpace ℝ (Fin d)),
        (rankOneMatrix lamMax u).toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ /
        lamMax) := ((continuous_probSpectralKappa _).div_const lamMax).measurable
  rw [hcomp, ← Measure.map_map (by fun_prop) hmeas2,
    map_rankOneMatrix_div_eq_betaMeasure hd hlam hu]

/-- The $\rho$-quantile $\kappa_{\mathrm{spec}}^\rho$ of $\kappa_{\mathrm{spec}}^{\mathrm{prob}}$
under the uniform distribution on $S^{d-1}$. -/
def probSpectralKappaQuantile {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) : ℝ :=
  ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map (probSpectralKappa G)).quantile ρ

/-- Definitional expansion of `Papers.arxiv_2603_09937.probSpectralKappaQuantile`. -/
theorem probSpectralKappaQuantile_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    probSpectralKappaQuantile G ρ =
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map (probSpectralKappa G)).quantile ρ := by
  rfl

/-- Explicit infimum characterization
$\kappa_{\mathrm{spec}}^\rho = \inf\{t \in \mathbb{R} : \mathbb{P}(s^\top G s \le t) \ge \rho\}$
for $d \ge 1$. -/
theorem probSpectralKappaQuantile_eq_sInf {d : ℕ} [NeZero d] (G : Matrix (Fin d) (Fin d) ℝ)
    (ρ : ℝ) :
    probSpectralKappaQuantile G ρ =
      sInf {t : ℝ | ρ ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {s | probSpectralKappa G s ≤ t}} := by
  have hprob : IsProbabilityMeasure
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map (probSpectralKappa G)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_probSpectralKappa G).aemeasurable).mpr
      inferInstance
  rw [probSpectralKappaQuantile_def, Measure.quantile_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, cdf_eq_real,
    map_measureReal_apply (measurable_probSpectralKappa G) measurableSet_Iic]
  rfl

/-- For positive-semidefinite `G` and $\rho \in (0, 1)$, `0 ≤ probSpectralKappaQuantile G ρ` and
`probSpectralKappaQuantile G ρ ≤ ‖G‖`. -/
theorem probSpectralKappaQuantile_mem_Icc {d : ℕ} [NeZero d] {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    probSpectralKappaQuantile G ρ ∈ Icc 0 ‖G‖ := by
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  set μq := σ.map (probSpectralKappa G)
  have hprob : IsProbabilityMeasure μq :=
    (Measure.isProbabilityMeasure_map_iff (measurable_probSpectralKappa G).aemeasurable).mpr
      inferInstance
  have hae : ∀ᵐ x ∂μq, x ∈ Icc 0 ‖G‖ := by
    refine (ae_map_iff (p := fun x ↦ x ∈ Icc 0 ‖G‖)
      (measurable_probSpectralKappa G).aemeasurable measurableSet_Icc).mpr ?_
    refine .of_forall fun s ↦ ⟨?_, ?_⟩
    · have h0 := hG.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
        (s : EuclideanSpace ℝ (Fin d))
      have hnn := hG.eigenvalues₀_nonneg
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      rw [norm_eq_of_mem_sphere s, one_pow, mul_one] at h0
      exact hnn.trans h0
    · have h1 := hG.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
        (s : EuclideanSpace ℝ (Fin d))
      rw [norm_eq_of_mem_sphere s, one_pow, mul_one, ← hG.l2_opNorm_eq_eigenvalues₀_zero] at h1
      exact h1
  exact ordConnected_Icc.quantile_mem hae hρ.1 hρ.2

/-- Exact rank-one formula for the probabilistic spectral condition number quantile: for $d \ge 2$,
$\|u\|_2 = 1$, $\lambda_{\max} > 0$, and $\rho \in (0, 1)$,
$\kappa_{\mathrm{spec}}^\rho(\lambda_{\max} u u^\top) = \lambda_{\max}\,I_\rho^{-1}(1/2, (d-1)/2)$.
-/
theorem probSpectralKappaQuantile_rankOneMatrix {d : ℕ} (hd : 2 ≤ d) {lamMax : ℝ}
    (hlam : 0 < lamMax) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 1) :
    probSpectralKappaQuantile (rankOneMatrix lamMax u) ρ =
      lamMax * inverseRegularizedIncompleteBeta (1 / 2) (((d : ℝ) - 1) / 2) ρ := by
  have hb : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le one_lt_two hd)
    linarith
  have hprobBeta : IsProbabilityMeasure (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) :=
    isProbabilityMeasureBeta (by norm_num) hb
  have hmap : (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
      (probSpectralKappa (rankOneMatrix lamMax u)) =
      (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)).map (fun z ↦ 0 + lamMax * z) := by
    simpa only [zero_add] using map_probSpectralKappa_rankOneMatrix hd hlam hu
  rw [probSpectralKappaQuantile_def, hmap, quantile_map_affine_pos hlam hρ.1 hρ.2, zero_add,
    quantile_betaMeasure (by norm_num) hb hρ]

/-- Explicit $O(\lambda_{\max} / d)$ upper bound on the $(1 - \delta)$-quantile of the rank-one
probabilistic spectral condition number: for $d \ge 1$, $\lambda_{\max} \ge 0$, $\|u\|_2 = 1$, and
$\delta \in (0, 1)$,
$Q_{1-\delta}(s^\top (\lambda_{\max} u u^\top) s) \le \lambda_{\max} / (\delta d)$. -/
theorem probSpectralKappaQuantile_rankOneMatrix_le_div_dim {d : ℕ} [NeZero d] {lamMax : ℝ}
    (hlam : 0 ≤ lamMax) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    probSpectralKappaQuantile (rankOneMatrix lamMax u) (1 - δ) ≤
      lamMax / (δ * (d : ℝ)) := by
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  set G := rankOneMatrix lamMax u
  set q := probSpectralKappa G
  set t := lamMax / (δ * (d : ℝ))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hprob : IsProbabilityMeasure (σ.map q) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_probSpectralKappa G).aemeasurable).mpr
      inferInstance
  suffices hcdf : 1 - δ ≤ σ.real {s | q s ≤ t} by
    refine (Measure.quantile_le_iff (σ.map q) (by linarith) (by linarith)).mpr ?_
    rwa [cdf_eq_real, map_measureReal_apply (measurable_probSpectralKappa G) measurableSet_Iic]
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have huniv : {s | q s ≤ t} = univ := eq_univ_of_forall fun s ↦ by
      simp [q, t, G, probSpectralKappa_apply, inner_rankOneMatrix_apply]
    rw [huniv, probReal_univ]
    linarith
  · have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    let E : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := {s | t < q s}
    have hE_meas : MeasurableSet E :=
      isOpen_lt continuous_const (continuous_probSpectralKappa G) |>.measurableSet
    have hq_int : Integrable q σ := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
        (continuous_probSpectralKappa G).continuousOn
      exact Integrable.of_bound (measurable_probSpectralKappa G).aestronglyMeasurable M
        (.of_forall fun s ↦ hM s (mem_univ s))
    have hq_nn : ∀ s, 0 ≤ q s := fun s ↦ by
      simp only [q, G, probSpectralKappa_apply, inner_rankOneMatrix_apply]
      exact mul_nonneg hlam_pos.le (sq_nonneg _)
    have htr : G.trace = lamMax := by
      rw [trace_rankOneMatrix, hu, one_pow, mul_one]
    have hmean : ∫ s, q s ∂σ = lamMax / (d : ℝ) := by
      have := integral_scaled_rayleigh_eq_mul_trace_div G 1
      simpa [q, probSpectralKappa_apply, htr] using this
    have hmarkov : t * σ.real E ≤ lamMax / (d : ℝ) := by
      calc t * σ.real E
          = ∫ _ in E, t ∂σ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ s in E, q s ∂σ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top σ E)) hq_int.integrableOn
              hE_meas fun _ hs ↦ le_of_lt hs
        _ ≤ ∫ s, q s ∂σ := setIntegral_le_integral hq_int (.of_forall hq_nn)
        _ = lamMax / (d : ℝ) := hmean
    have ht_pos : 0 < t := div_pos hlam_pos (mul_pos hδ0 hd_pos)
    have hE_le : σ.real E ≤ δ := by
      have htδ : t * δ = lamMax / (d : ℝ) := by
        dsimp [t]
        field_simp [hδ0.ne', hd_pos.ne']
      nlinarith
    have hcompl : {s | q s ≤ t} = Eᶜ := by
      ext s
      simp [E, not_lt]
    rw [hcompl, measureReal_compl hE_meas, probReal_univ]
    linarith

/-- Multiplicative variance-ratio identity
$E_\Xi(f, g(s)) = \kappa_{\mathrm{spec}}^{\mathrm{prob}}(s)\,E_\Omega(f, g(s))$ under the
isotropic coefficient error model $f - g(s) = \sum_{k=1}^d (m s_k) \phi_k$ in an
$\Omega$-orthonormal basis `φ`. -/
theorem domainSqError_eq_probSpectralKappa_mul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Ω Ξ : Set X) {d : ℕ} {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthonormal μ Ω φ)
    {f : X → ℝ} {g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → X → ℝ} {m : ℝ}
    (hiso : ∀ s, f - g s = ∑ k, (m * (s : EuclideanSpace ℝ (Fin d)) k) • φ k)
    (s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    domainSqError μ Ξ f (g s) =
      probSpectralKappa (gramMatrix μ Ξ φ) s * domainSqError μ Ω f (g s) := by
  have hΩ : domainSqError μ Ω f (g s) = m ^ 2 := by
    rw [domainSqError_eq_domainSqNorm_sub, hiso s,
      domainSqNorm_sum_smul_of_isDomainOrthonormal μ Ω hφΩ horth]
    have hnorm : ∑ k : Fin d, ((s : EuclideanSpace ℝ (Fin d)) k) ^ 2 = 1 := by
      have hn := norm_eq_of_mem_sphere s
      have hsq := EuclideanSpace.norm_sq_eq (s : EuclideanSpace ℝ (Fin d))
      rw [hn, one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
    calc ∑ k : Fin d, (m * (s : EuclideanSpace ℝ (Fin d)) k) ^ 2
        = m ^ 2 * ∑ k : Fin d, ((s : EuclideanSpace ℝ (Fin d)) k) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ mul_pow m _ 2
      _ = m ^ 2 := by rw [hnorm, mul_one]
  rw [hΩ, domainSqError_eq_domainSqNorm_sub, hiso s]
  have hvec : (∑ k : Fin d, (m * (s : EuclideanSpace ℝ (Fin d)) k) • φ k) =
      ∑ k : Fin d, ((m • (s : EuclideanSpace ℝ (Fin d))) k) • φ k := rfl
  rw [hvec, domainSqNorm_sum_smul_eq_inner_gramMatrix μ Ξ hφΞ
    (m • (s : EuclideanSpace ℝ (Fin d))), map_smul, real_inner_smul_left, real_inner_smul_right,
    probSpectralKappa_apply]
  ring

/-- Squared-error high-confidence probabilistic spectral extrapolation bound: under the isotropic
coefficient error model $f - g(s) = \sum_{k=1}^d (m s_k) \phi_k$ in an $\Omega$-orthonormal basis
`φ`, for every $\rho \in (0, 1)$,
$\mathbb{P}(E_\Xi(f, g(s)) \le \kappa_{\mathrm{spec}}^\rho E_\Omega(f, g(s))) \ge \rho$. -/
theorem prob_domainSqError_le_probSpectralKappaQuantile_mul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Ω Ξ : Set X) {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthonormal μ Ω φ)
    {f : X → ℝ} {g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → X → ℝ} {m : ℝ}
    (hiso : ∀ s, f - g s = ∑ k, (m * (s : EuclideanSpace ℝ (Fin d)) k) • φ k)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    ρ ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
      {s | domainSqError μ Ξ f (g s) ≤
        probSpectralKappaQuantile (gramMatrix μ Ξ φ) ρ * domainSqError μ Ω f (g s)} := by
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  set G := gramMatrix μ Ξ φ
  set q := probSpectralKappa G
  set Q := probSpectralKappaQuantile G ρ
  have hprob : IsProbabilityMeasure (σ.map q) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_probSpectralKappa G).aemeasurable).mpr
      inferInstance
  have hcdf : ρ ≤ σ.real {s | q s ≤ Q} := by
    have hle := Measure.le_cdf_quantile (σ.map q) hρ.2
    rwa [cdf_eq_real,
      map_measureReal_apply (measurable_probSpectralKappa G) measurableSet_Iic] at hle
  have hsub : {s | q s ≤ Q} ⊆
      {s | domainSqError μ Ξ f (g s) ≤ Q * domainSqError μ Ω f (g s)} := fun s hs ↦ by
    simp only [Set.mem_ofPred_eq] at hs ⊢
    rw [domainSqError_eq_probSpectralKappa_mul μ Ω Ξ hφΩ hφΞ horth hiso s]
    exact mul_le_mul_of_nonneg_right hs (domainSqError_nonneg μ Ω f (g s))
  exact hcdf.trans (measureReal_mono hsub)

/-- Root-error high-confidence probabilistic spectral extrapolation bound: under the isotropic
coefficient error model $f - g(s) = \sum_{k=1}^d (m s_k) \phi_k$ in an $\Omega$-orthonormal basis
`φ`, for every $\rho \in (0, 1)$,
$\mathbb{P}(\mathcal{E}_\Xi(f, g(s)) \le \sqrt{\kappa_{\mathrm{spec}}^\rho}\,
\mathcal{E}_\Omega(f, g(s))) \ge \rho$. -/
theorem prob_domainRootError_le_sqrt_probSpectralKappaQuantile_mul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Ω Ξ : Set X) {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthonormal μ Ω φ)
    {f : X → ℝ} {g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → X → ℝ} {m : ℝ}
    (hiso : ∀ s, f - g s = ∑ k, (m * (s : EuclideanSpace ℝ (Fin d)) k) • φ k)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    ρ ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
      {s | domainRootError μ Ξ f (g s) ≤
        Real.sqrt (probSpectralKappaQuantile (gramMatrix μ Ξ φ) ρ) *
          domainRootError μ Ω f (g s)} := by
  have hQ_nn : 0 ≤ probSpectralKappaQuantile (gramMatrix μ Ξ φ) ρ :=
    (probSpectralKappaQuantile_mem_Icc (posSemidef_gramMatrix μ Ξ hφΞ) hρ).1
  refine (prob_domainSqError_le_probSpectralKappaQuantile_mul μ Ω Ξ hφΩ hφΞ horth hiso hρ).trans
    (measureReal_mono fun s hs ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hs ⊢
  rw [← sqrt_domainSqError, ← sqrt_domainSqError, ← Real.sqrt_mul hQ_nn]
  exact Real.sqrt_le_sqrt hs

/-- Generic sphere-concentration upper bound on the $(1 - \delta)$-quantile of $s^\top G s$: for
$d \ge 1$ and $\delta \in (0, 1)$,
$Q_{1-\delta}(s^\top G s) \le \mathrm{tr}(G)/d + \sqrt{512}\,\|G\|_{\mathrm{op}}
\sqrt{\log(2/\delta)/d}$. -/
theorem probSpectralKappaQuantile_le_trace_add_concentration {d : ℕ} [NeZero d]
    (G : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    probSpectralKappaQuantile G (1 - δ) ≤
      G.trace / (d : ℝ) +
        Real.sqrt 512 * ‖G‖ * Real.sqrt (Real.log (2 / δ) / (d : ℝ)) := by
  have hfun : probSpectralKappa G =
      fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪(s : EuclideanSpace ℝ (Fin d)), G.toEuclideanLin (s : EuclideanSpace ℝ (Fin d))⟫_ℝ := rfl
  simpa only [probSpectralKappaQuantile_def, hfun, Fintype.card_fin] using
    ProbabilityTheory.quantile_rayleighQuad_uniformSphereMeasure_le G hδ0 hδ1

/-- High-probability scaled quadratic-form concentration bound: for $d \ge 1$, $c = m s$, and
$\delta \in (0, 1)$, with probability at least $1 - \delta$ on $S^{d-1}$,
$c^\top G c \le m^2 \left(\mathrm{tr}(G)/d + \sqrt{512}\,\|G\|_{\mathrm{op}}
\sqrt{\log(2/\delta)/d}\right)$. -/
theorem measureReal_scaled_rayleigh_le_concentration {d : ℕ} [NeZero d]
    (G : Matrix (Fin d) (Fin d) ℝ) (m : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
      {s | ⟪m • (s : EuclideanSpace ℝ (Fin d)),
          G.toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ ≤
        m ^ 2 * (G.trace / (d : ℝ) +
          Real.sqrt 512 * ‖G‖ * Real.sqrt (Real.log (2 / δ) / (d : ℝ)))} := by
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  set q := probSpectralKappa G
  set B := G.trace / (d : ℝ) + Real.sqrt 512 * ‖G‖ * Real.sqrt (Real.log (2 / δ) / (d : ℝ))
  have hprob : IsProbabilityMeasure (σ.map q) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_probSpectralKappa G).aemeasurable).mpr
      inferInstance
  have hq_le := probSpectralKappaQuantile_le_trace_add_concentration G hδ0 hδ1
  have hcdf : 1 - δ ≤ σ.real {s | q s ≤ B} := by
    have h1 := (Measure.quantile_le_iff (σ.map q) (by linarith) (by linarith)).mp hq_le
    rwa [cdf_eq_real,
      map_measureReal_apply (measurable_probSpectralKappa G) measurableSet_Iic] at h1
  refine hcdf.trans (measureReal_mono fun s hs ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hs ⊢
  have hscale : ⟪m • (s : EuclideanSpace ℝ (Fin d)),
      G.toEuclideanLin (m • (s : EuclideanSpace ℝ (Fin d)))⟫_ℝ = m ^ 2 * q s := by
    dsimp [q, probSpectralKappa]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg m)

end HighConfidenceBounds

/-! ### 3. Low-Rank Probabilistic Amplification Model (Proposition 3.21) -/

section LowRankModel

/-- Leading $r$-dimensional eigenspace $U_r = \mathrm{span}\{u_1, \dots, u_r\}$ of a real symmetric
matrix `G`, spanned by the first `r` eigenvectors in decreasing eigenvalue order. -/
def leadingEigenspace {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) (r : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ
    (((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvectorBasis finrank_euclideanSpace) ''
      {i : Fin (Fintype.card (Fin d)) | i.1 < r})

/-- Definitional expansion of `Papers.arxiv_2603_09937.leadingEigenspace`. -/
theorem leadingEigenspace_def {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian)
    (r : ℕ) :
    leadingEigenspace hG r =
      Submodule.span ℝ
        (((Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvectorBasis finrank_euclideanSpace) ''
          {i : Fin (Fintype.card (Fin d)) | i.1 < r}) := by rfl

/-- Orthogonal projection identity onto `leadingEigenspace hG r`:
$\|P_{U_r} x\|_2^2 = \sum_{i < r} Y_i^2$ where $Y = U^\top x$ (`eigenCoord hG x`). -/
theorem norm_starProjection_leadingEigenspace_sq {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsHermitian) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(leadingEigenspace hG r).starProjection x‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin d)) ↦ i.1 < r),
        (eigenCoord hG x i) ^ 2 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set S : Finset (Fin (Fintype.card (Fin d))) := Finset.univ.filter fun i ↦ i.1 < r
  set U := leadingEigenspace hG r
  let p : EuclideanSpace ℝ (Fin d) := ∑ i ∈ S, (b.repr x i) • b i
  let q : EuclideanSpace ℝ (Fin d) := ∑ i ∈ Sᶜ, (b.repr x i) • b i
  have hpq : p + q = x := by
    dsimp [p, q]
    rw [Finset.sum_add_sum_compl, b.sum_repr]
  have hpU : p ∈ U := by
    refine Submodule.sum_mem U fun i hi ↦ Submodule.smul_mem U _ (Submodule.subset_span ?_)
    exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  have hq_orth : q ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, q⟫_ℝ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, hj, rfl⟩
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      dsimp [q]
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hji : j ≠ i := fun h_eq ↦ (Finset.mem_compl.mp hi) (h_eq ▸ hjS)
      rw [real_inner_smul_right, b.orthonormal.2 hji, mul_zero]
    · simp
    · intro v w _ _ hv hw
      rw [inner_add_left, hv, hw, add_zero]
    · intro a v _ hv
      rw [real_inner_smul_left, hv, mul_zero]
  have hproj_p : U.starProjection p = p := Submodule.starProjection_eq_self_iff.mpr hpU
  have hproj_q : U.starProjection q = 0 := by
    have hker : q ∈ U.starProjection.ker := by
      rwa [Submodule.ker_starProjection]
    exact hker
  have hproj_x : U.starProjection x = p := by
    rw [← hpq, map_add, hproj_p, hproj_q, add_zero]
  rw [hproj_x, ← real_inner_self_eq_norm_sq]
  dsimp [p]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one, eigenCoord_apply, sq]
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 (Ne.symm hji),
      mul_zero, mul_zero]
  · intro hi'
    exact absurd hi hi'

/-- Beta distribution of projected energy in the leading $r$-dimensional eigenspace: for
$1 \le r < d$ and $s \sim \mathrm{Unif}(S^{d-1})$,
$\|P_{U_r} s\|_2^2 \sim \mathrm{Beta}(r / 2, (d - r) / 2)$. -/
theorem map_norm_starProjection_leadingEigenspace_sq {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsHermitian) {r : ℕ} (hr1 : 1 ≤ r) (hrd : r < d) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ‖(leadingEigenspace hG r).starProjection (s : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      betaMeasure ((r : ℝ) / 2) (((d - r : ℕ) : ℝ) / 2) := by
  set S : Finset (Fin (Fintype.card (Fin d))) := Finset.univ.filter fun i ↦ i.1 < r
  have hS_card : S.card = r := by
    have hbij : S.card = (Finset.filter (fun i : Fin d ↦ i.1 < r) Finset.univ).card := by
      refine Finset.card_bij (fun i _ ↦ Fin.cast (Fintype.card_fin d) i) ?_ ?_ ?_
      · intro i hi
        simpa [S] using (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        refine ⟨Fin.cast (Fintype.card_fin d).symm j, ?_, by simp⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]
        exact (Finset.mem_filter.mp hj).2
    rw [hbij]
    have hcard_lt : (Finset.filter (fun i : Fin d ↦ i.1 < r) Finset.univ).card =
        (Finset.range r).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        have hkr : k < r := Finset.mem_range.mp hk
        exact ⟨⟨k, hkr.trans hrd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
    rw [hcard_lt, Finset.card_range]
  have hSc_card : Sᶜ.card = d - r := by
    rw [Finset.card_compl, hS_card]
    simp
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  let fs : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (Fin d)))) 1 :=
    Subtype.map (eigenCoord hG) fun x hx ↦ by simpa using hx
  have hfs : Measurable fs := (eigenCoord hG).continuous.measurable.subtype_map _
  have hfun : (fun s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ‖(leadingEigenspace hG r).starProjection (s : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (Fin d)))) 1 ↦
        ∑ i ∈ S, ((y : EuclideanSpace ℝ (Fin (Fintype.card (Fin d)))) i) ^ 2) ∘ fs := by
    ext s
    simp only [Function.comp_apply, fs, Subtype.map_coe]
    exact norm_starProjection_leadingEigenspace_sq hG r (s : EuclideanSpace ℝ (Fin d))
  rw [hfun, ← Measure.map_map (by fun_prop) hfs, map_eigenCoord_uniformSphereMeasure hG,
    map_sum_sq_uniformSphereMeasure hS_ne hSc_ne, hS_card, hSc_card]

/-- Low-rank truncation remainder sandwich for $\kappa_{\mathrm{spec}}^{\mathrm{prob}}(s)$: for
positive-semidefinite `G` and $r < d$,
$\sum_{i < r} \lambda_i Y_i^2 \le s^\top G s \le \sum_{i < r} \lambda_i Y_i^2 +
\lambda_{r+1} (1 - \|P_{U_r} s\|_2^2)$. -/
theorem probSpectralKappa_low_rank_sandwich {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) {r : ℕ} (hrd : r < d)
    (s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let S : Finset (Fin (Fintype.card (Fin d))) := Finset.univ.filter fun i ↦ i.1 < r
    let ir : Fin (Fintype.card (Fin d)) := ⟨r, by simp [hrd]⟩
    (∑ i ∈ S, hG.isHermitian.eigenvalues₀ i *
        (eigenCoord hG.isHermitian (s : EuclideanSpace ℝ (Fin d)) i) ^ 2) ≤
      probSpectralKappa G s ∧
    probSpectralKappa G s ≤
      (∑ i ∈ S, hG.isHermitian.eigenvalues₀ i *
          (eigenCoord hG.isHermitian (s : EuclideanSpace ℝ (Fin d)) i) ^ 2) +
        hG.isHermitian.eigenvalues₀ ir *
          (1 - ‖(leadingEigenspace hG.isHermitian r).starProjection
            (s : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
  dsimp only
  set S : Finset (Fin (Fintype.card (Fin d))) := Finset.univ.filter fun i ↦ i.1 < r
  set ir : Fin (Fintype.card (Fin d)) := ⟨r, by simp [hrd]⟩
  set Y : EuclideanSpace ℝ (Fin (Fintype.card (Fin d))) :=
    eigenCoord hG.isHermitian (s : EuclideanSpace ℝ (Fin d))
  have hrayleigh : probSpectralKappa G s =
      ∑ i : Fin (Fintype.card (Fin d)), hG.isHermitian.eigenvalues₀ i * (Y i) ^ 2 := by
    simpa only [one_smul, one_pow, one_mul, probSpectralKappa_apply] using
      inner_scaled_eq_sum_eigenvalues₀_mul_sq hG.isHermitian 1 (s : EuclideanSpace ℝ (Fin d))
  have hsplit : probSpectralKappa G s =
      (∑ i ∈ S, hG.isHermitian.eigenvalues₀ i * (Y i) ^ 2) +
        ∑ i ∈ Sᶜ, hG.isHermitian.eigenvalues₀ i * (Y i) ^ 2 := by
    rw [hrayleigh, ← Finset.sum_add_sum_compl S]
  have hY_norm : ∑ i : Fin (Fintype.card (Fin d)), (Y i) ^ 2 = 1 := by
    have hn : ‖Y‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact norm_eq_of_mem_sphere s
    have hsq := EuclideanSpace.norm_sq_eq Y
    rw [hn, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hcompl_Y : ∑ i ∈ Sᶜ, (Y i) ^ 2 =
      1 - ‖(leadingEigenspace hG.isHermitian r).starProjection
        (s : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    rw [norm_starProjection_leadingEigenspace_sq hG.isHermitian r (s : EuclideanSpace ℝ (Fin d))]
    have h1 := Finset.sum_add_sum_compl S (fun i ↦ (Y i) ^ 2)
    linarith
  constructor
  · rw [hsplit]
    have hnn : 0 ≤ ∑ i ∈ Sᶜ, hG.isHermitian.eigenvalues₀ i * (Y i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hG.eigenvalues₀_nonneg i) (sq_nonneg _)
    linarith
  · rw [hsplit, ← hcompl_Y, Finset.mul_sum]
    gcongr with i hi
    have hir : ir ≤ i := by
      rw [Fin.le_def]
      have hnot : ¬ i.1 < r := by
        simpa [S] using Finset.mem_compl.mp hi
      exact not_lt.mp hnot
    exact hG.isHermitian.eigenvalues₀_antitone hir

end LowRankModel

end Papers.arxiv_2603_09937
