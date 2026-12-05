module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen, Emily J. King, Hungjui Yu,
   "Taylor Diagram and Wasserstein Distance for Model Evaluation", arXiv:2609.17950 (v1),
   https://arxiv.org/abs/2609.17950v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Quantile.Map

/-!
# Taylor Diagram, Quantile Correlation, and Wasserstein-Taylor Law of Cosines

This module formalizes the mathematical foundations of the classical Taylor diagram, the
$2$-Wasserstein quantile framework, the Irpino--Romano location-size-shape decomposition, the
Wasserstein-Taylor diagram law of cosines, and the normalized Taylor and Wasserstein-Taylor
diagrams from Sections 1, 2, 3, and 4.3 of Dongwei Chen, Emily J. King, and Hungjui Yu,
*Taylor Diagram and Wasserstein Distance for Model Evaluation* (`arXiv:2609.17950v1`).

## Main declarations

- `Papers.arxiv_2609_17950.centeredRMSE`, `Papers.arxiv_2609_17950.taylorAngle`,
  `Papers.arxiv_2609_17950.taylorAngle_eq_angle`: centered root-mean-square error $E(X', Y')$
  and azimuthal correlation angle $\theta = \arccos(\rho(X, Y))$ identified with
  `InnerProductGeometry.angle` in $\ell^2(\iota)$.
- `Papers.arxiv_2609_17950.empiricalCorrelation_eq_inner_div_norm`,
  `Papers.arxiv_2609_17950.cos_taylorAngle`: Equation (1.1)
  identifying product-moment correlation with the $\ell^2(N)$ cosine similarity of centered data.
- `Papers.arxiv_2609_17950.taylor_diagram_law_of_cosines`,
  `Papers.arxiv_2609_17950.taylor_diagram_law_of_cosines_cos`: Equation (1.2), the law of cosines
  $E^2 = \sigma_x^2 + \sigma_y^2 - 2\sigma_x\sigma_y\rho$ for the classical Taylor diagram.
- `Papers.arxiv_2609_17950.measureMean`, `Papers.arxiv_2609_17950.centerTranslation`,
  `Papers.arxiv_2609_17950.centeredMeasure`,
  `Papers.arxiv_2609_17950.centeredWasserstein`,
  `Papers.arxiv_2609_17950.measureVariance`, `Papers.arxiv_2609_17950.measureStdDev`,
  `Papers.arxiv_2609_17950.centeredQuantile`, `Papers.arxiv_2609_17950.wassersteinDist2`,
  `Papers.arxiv_2609_17950.integral_eq_integral_quantile`: mean $m_\mu$, centering translation
  $\tau_\mu(x) = x - m_\mu$, centered measure $\widetilde{\mu} = (\tau_\mu)_\# \mu$,
  inverse-transform sampling expectation formula, variance $\sigma_\mu^2$, standard deviation
  $\sigma_\mu$, centered quantile function $\widetilde{F}^{-1}$, and real-valued $2$-Wasserstein
  distance $W_2(\mu, \nu)$ bridged to `TauCeti.WassersteinSpace 2 ℝ`.
- `Papers.arxiv_2609_17950.quantileCovariance`, `Papers.arxiv_2609_17950.quantileCorr`,
  `Papers.arxiv_2609_17950.quantileCorr_eq_pearsonCorr`,
  `Papers.arxiv_2609_17950.quantileAngle`, `Papers.arxiv_2609_17950.quantileAngle_eq_angle`:
  $L^2(0, 1)$ inner product of centered quantile functions, quantile correlation coefficient
  $\rho_q(\mu, \nu) = \cos(\theta)$ (Equation (2.1)) bridged to
  `ProbabilityTheory.pearsonCorr` on `ProbabilityTheory.unitUniformMeasure`, and quantile angle
  identified with `InnerProductGeometry.angle` in $L^2(0, 1)$.
- `Papers.arxiv_2609_17950.wassersteinDist2_sq_irpino_romano`,
  `Papers.arxiv_2609_17950.wassersteinSpace_irpino_romano`,
  `wassersteinDist2_sq_eq_location_add_centered`: Equation (2.2), the Irpino--Romano decomposition
  $W_2^2(\mu, \nu) = (m_\mu - m_\nu)^2 + (\sigma_\mu - \sigma_\nu)^2 +
  2\sigma_\mu\sigma_\nu(1 - \rho_q) = (m_\mu - m_\nu)^2 + W_2^2(\widetilde{\mu}, \widetilde{\nu})$.
- `Papers.arxiv_2609_17950.wasserstein_taylor_law_of_cosines`,
  `Papers.arxiv_2609_17950.wasserstein_taylor_law_of_cosines_cos`,
  `Papers.arxiv_2609_17950.wassersteinSpace_taylor_law_of_cosines`: Lemma 3.1
  (`\label{WTaylorDiagram}`, Equation `\label{eqn:WTaylorDiagram}`), the law of cosines
  $W_2^2(\widetilde{\mu}, \widetilde{\nu}) =
  \sigma_\mu^2 + \sigma_\nu^2 - 2\sigma_\mu\sigma_\nu\cos(\theta) =
  \sigma_\mu^2 + \sigma_\nu^2 - 2\sigma_\mu\sigma_\nu\rho_q$.
- `Papers.arxiv_2609_17950.normalized_taylor_diagram_law_of_cosines`,
  `Papers.arxiv_2609_17950.normalized_wasserstein_taylor_law_of_cosines`,
  `Papers.arxiv_2609_17950.normalized_wassersteinSpace_taylor_law_of_cosines`: Equations (4.1)
  and (4.2) for the normalized Taylor and Wasserstein-Taylor
  diagrams.

## Source correspondence

From `Wasserstein.tex` (`arXiv:2609.17950v1`):

- `\label{eqn:defncorrcoeff1}` (lines 103--106): `empiricalCorrelation_eq_inner_div_norm`,
  `taylorAngle`, `cos_taylorAngle`, `taylorAngle_eq_angle`.
- `\label{TaylorDiagram}` (lines 112--117): `centeredRMSE`,
  `centeredRMSE_sq_eq_add_sub_two_mul_sampleCovariance`, `taylor_diagram_law_of_cosines`,
  `taylor_diagram_law_of_cosines_cos`.
- `\label{sec:preliminary}` (lines 174--221): `measureMean`, `centerTranslation`,
  `centeredMeasure`, `centeredWasserstein`, `measureVariance`, `measureStdDev`,
  `centeredQuantile`, `wassersteinDist2`, `integral_eq_integral_quantile`,
  `centeredQuantile_eq_sub_measureMean`, `measureMean_eq_integral_quantile`,
  `measureVariance_eq_integral_centeredQuantile_sq`,
  `measureVariance_eq_integral_quantile_sq_sub_measureMean_sq`,
  `wassersteinDist2_sq_eq_integral_quantile_sub_sq`, `toLp_quantile_eq_quantileLp`,
  `wassersteinDist2_eq_dist`.
- `\label{eqn:defncorrcoeff2}` (lines 225--228): `quantileCovariance`, `quantileCorr`,
  `quantileCorr_eq_pearsonCorr`, `quantileAngle`, `cos_quantileAngle`, `quantileAngle_eq_angle`,
  `quantileCorr_eq_inner_toLp_div`.
- `\label{eq:W2Decomposition}` (lines 230--233): `wassersteinDist2_sq_eq_location_add_centered`,
  `wassersteinDist2_sq_irpino_romano`, `wassersteinSpace_irpino_romano`.
- `\label{WTaylorDiagram}`, `\label{eqn:WTaylorDiagram}` (Lemma 3.1, lines 264--312):
  `wasserstein_taylor_law_of_cosines`, `wasserstein_taylor_law_of_cosines_cos`,
  `wassersteinSpace_taylor_law_of_cosines`.
- `\label{sec:normalized}`, `\label{eqn:normalizedWTaylor1}` (Section 4.3, lines 615--634):
  `normalized_taylor_diagram_law_of_cosines`, `normalized_taylor_diagram_law_of_cosines_cos`,
  `normalized_wasserstein_taylor_law_of_cosines`,
  `normalized_wasserstein_taylor_law_of_cosines_cos`,
  `normalized_wassersteinSpace_taylor_law_of_cosines`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.Statistics Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_17950

/-! ### 1. Classical Taylor Diagram and Finite-Sample Law of Cosines -/

section ClassicalTaylorDiagram

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The centered root-mean-square error
$E(X', Y') = \left(\frac{1}{N} \sum_{i=1}^N (x_i' - y_i')^2\right)^{1/2}$ between two finite data
sequences $X, Y : \iota \to \mathbb{R}$, where $x_i' = x_i - \overline{x}$ and
$y_i' = y_i - \overline{y}$ are the centered sequences (`ProbabilityTheory.centerVec`). -/
def centeredRMSE (x y : ι → ℝ) : ℝ :=
  √((∑ i : ι, (centerVec x i - centerVec y i) ^ 2) / (Fintype.card ι : ℝ))

/-- Definitional unfolding of `centeredRMSE`. -/
lemma centeredRMSE_def (x y : ι → ℝ) :
    centeredRMSE x y =
      √((∑ i : ι, (centerVec x i - centerVec y i) ^ 2) / (Fintype.card ι : ℝ)) := by
  rfl

@[grind =]
lemma centeredRMSE_apply (x y : ι → ℝ) :
    centeredRMSE x y =
      √((∑ i : ι, (centerVec x i - centerVec y i) ^ 2) / (Fintype.card ι : ℝ)) := by
  rfl

/-- Bridge expressing `centeredRMSE` via `ProbabilityTheory.sampleRMSE` on `Finset.univ`. -/
theorem centeredRMSE_eq_sampleRMSE (x y : ι → ℝ) :
    centeredRMSE x y = sampleRMSE Finset.univ (fun i ↦ centerVec x i - centerVec y i) := by
  rw [centeredRMSE_def, sampleRMSE_apply, Finset.card_univ]

/-- Bridge expressing `centeredRMSE` as $\frac{1}{\sqrt{N}} \|X' - Y'\|_{\ell^2(N)}$. -/
theorem centeredRMSE_eq_div_sqrt_card_mul_norm (x y : ι → ℝ) :
    centeredRMSE x y =
      1 / √(Fintype.card ι : ℝ) *
        ‖(WithLp.toLp 2 (centerVec x - centerVec y) : EuclideanSpace ℝ ι)‖ := by
  rw [centeredRMSE_def, EuclideanSpace.norm_eq]
  have hsum : (∑ i : ι, (centerVec x i - centerVec y i) ^ 2) / (Fintype.card ι : ℝ) =
      (1 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖(WithLp.toLp 2 (centerVec x - centerVec y)).ofLp i‖ ^ 2 := by
    rw [one_div_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (centerVec x i - centerVec y i) ^ 2 = ‖centerVec x i - centerVec y i‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Nonnegativity of `centeredRMSE`. -/
theorem centeredRMSE_nonneg (x y : ι → ℝ) : 0 ≤ centeredRMSE x y :=
  Real.sqrt_nonneg _

/-- Self-vanishing of `centeredRMSE`. -/
@[simp, grind =]
theorem centeredRMSE_self (x : ι → ℝ) : centeredRMSE x x = 0 := by
  simp [centeredRMSE_def]

/-- Symmetry of `centeredRMSE`. -/
theorem centeredRMSE_comm (x y : ι → ℝ) : centeredRMSE x y = centeredRMSE y x := by
  rw [centeredRMSE_def, centeredRMSE_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Squared `centeredRMSE` equals the average squared difference of the centered vectors. -/
@[simp, grind =]
theorem centeredRMSE_sq (x y : ι → ℝ) :
    centeredRMSE x y ^ 2 =
      (∑ i : ι, (centerVec x i - centerVec y i) ^ 2) / (Fintype.card ι : ℝ) := by
  rw [centeredRMSE_def,
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))]

/-- Reindexing along a bijection preserves `centeredRMSE`. -/
@[simp, grind =]
theorem centeredRMSE_comp_equiv (e : ι' ≃ ι) (x y : ι → ℝ) :
    centeredRMSE (x ∘ e) (y ∘ e) = centeredRMSE x y := by
  simp only [centeredRMSE_def, centerVec_comp_equiv, Function.comp_apply, Fintype.card_congr e]
  rw [e.sum_comp fun i ↦ (centerVec x i - centerVec y i) ^ 2]

/-- Shift invariance of `centeredRMSE` under adding constants to either sequence. -/
@[simp]
theorem centeredRMSE_add_const_left (x y : ι → ℝ) (c : ℝ) :
    centeredRMSE (fun i ↦ x i + c) y = centeredRMSE x y := by
  simp only [centeredRMSE_def, centerVec_add_const]

/-- Shift invariance of `centeredRMSE` under adding a constant to the second sequence. -/
@[simp]
theorem centeredRMSE_add_const_right (x y : ι → ℝ) (c : ℝ) :
    centeredRMSE x (fun i ↦ y i + c) = centeredRMSE x y := by
  simp only [centeredRMSE_def, centerVec_add_const]

/-- The azimuthal angle $\theta = \arccos(\rho(X, Y)) \in [0, \pi]$ in the classical Taylor
diagram, where $\rho(X, Y)$ is the product-moment correlation coefficient
`ProbabilityTheory.empiricalCorrelation x y`. -/
def taylorAngle (x y : ι → ℝ) : ℝ :=
  Real.arccos (empiricalCorrelation x y)

/-- Definitional unfolding of `taylorAngle`. -/
lemma taylorAngle_def (x y : ι → ℝ) :
    taylorAngle x y = Real.arccos (empiricalCorrelation x y) := by
  rfl

/-- The cosine of `taylorAngle x y` recovers the product-moment correlation coefficient
$\rho(X, Y) = \cos(\theta)$ (Equation (1.1)). -/
@[simp, grind =]
theorem cos_taylorAngle (x y : ι → ℝ) :
    Real.cos (taylorAngle x y) = empiricalCorrelation x y := by
  have h := abs_le.mp (abs_empiricalCorrelation_le_one x y)
  exact Real.cos_arccos h.1 h.2

/-- Equation (1.1): the product-moment correlation coefficient
$\rho(X, Y)$ equals the $\ell^2(N)$ cosine similarity
$\frac{\langle X', Y' \rangle_{\ell^2(N)}}{\|X'\|_{\ell^2(N)} \|Y'\|_{\ell^2(N)}}$ between the
centered vectors $X'$ and $Y'$. -/
theorem empiricalCorrelation_eq_inner_div_norm (x y : ι → ℝ) :
    empiricalCorrelation x y =
      ⟪(WithLp.toLp 2 (centerVec x) : EuclideanSpace ℝ ι),
        (WithLp.toLp 2 (centerVec y) : EuclideanSpace ℝ ι)⟫ /
        (‖(WithLp.toLp 2 (centerVec x) : EuclideanSpace ℝ ι)‖ *
          ‖(WithLp.toLp 2 (centerVec y) : EuclideanSpace ℝ ι)‖) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim (WithLp.toLp 2 (centerVec x) : EuclideanSpace ℝ ι) 0]
  · have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hnorm (z : ι → ℝ) :
        ‖(WithLp.toLp 2 (centerVec z) : EuclideanSpace ℝ ι)‖ =
          √(Fintype.card ι : ℝ) * sampleStdDev z := by
      rw [EuclideanSpace.norm_eq, sampleStdDev_def, sampleVariance_def,
        sampleCentralMoment_eq_sum_centerVec, ← Real.sqrt_mul hn_pos.le,
        mul_div_cancel₀ _ hn_pos.ne']
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hinner :
        ⟪(WithLp.toLp 2 (centerVec x) : EuclideanSpace ℝ ι),
          (WithLp.toLp 2 (centerVec y) : EuclideanSpace ℝ ι)⟫ =
          (Fintype.card ι : ℝ) * sampleCovariance x y := by
      rw [PiLp.inner_apply, sampleCovariance_eq_sum_centerVec,
        mul_div_cancel₀ _ hn_pos.ne']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    rw [hinner, hnorm x, hnorm y, empiricalCorrelation_def]
    have hmul :
        (√(Fintype.card ι : ℝ) * sampleStdDev x) * (√(Fintype.card ι : ℝ) * sampleStdDev y) =
          (Fintype.card ι : ℝ) * (sampleStdDev x * sampleStdDev y) := by
      calc
        (√(Fintype.card ι : ℝ) * sampleStdDev x) * (√(Fintype.card ι : ℝ) * sampleStdDev y)
          = (√(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ)) *
              (sampleStdDev x * sampleStdDev y) := by ring
        _ = (Fintype.card ι : ℝ) * (sampleStdDev x * sampleStdDev y) := by
            rw [Real.mul_self_sqrt hn_pos.le]
    rw [hmul, mul_div_mul_left _ _ hn_pos.ne']

/-- **Geometric identification of the Taylor angle** (Equation (1.1)):
`taylorAngle x y` equals the Euclidean angle `InnerProductGeometry.angle` in $\ell^2(\iota)$
between the centered data vectors $X'$ and $Y'$. -/
theorem taylorAngle_eq_angle (x y : ι → ℝ) :
    taylorAngle x y =
      InnerProductGeometry.angle
        (WithLp.toLp 2 (centerVec x) : EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (centerVec y) : EuclideanSpace ℝ ι) := by
  rw [taylorAngle_def, empiricalCorrelation_eq_inner_div_norm, InnerProductGeometry.angle]

/-- First expansion in Equation (1.2):
$E^2 = \sigma_x^2 + \sigma_y^2 - 2\,\frac{1}{N} \sum_{i=1}^N x_i' y_i'$. -/
theorem centeredRMSE_sq_eq_add_sub_two_mul_sampleCovariance (x y : ι → ℝ) :
    centeredRMSE x y ^ 2 =
      sampleStdDev x ^ 2 + sampleStdDev y ^ 2 - 2 * sampleCovariance x y := by
  rw [centeredRMSE_sq, sampleStdDev_sq, sampleStdDev_sq, sampleVariance_def,
    sampleCentralMoment_eq_sum_centerVec, sampleVariance_def,
    sampleCentralMoment_eq_sum_centerVec, sampleCovariance_eq_sum_centerVec]
  have hsum : ∑ i : ι, (centerVec x i - centerVec y i) ^ 2 =
      (∑ i : ι, centerVec x i ^ 2) + (∑ i : ι, centerVec y i ^ 2) -
        2 * ∑ i : ι, centerVec x i * centerVec y i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, sub_div, add_div, mul_div_assoc]

/-- **Classical Taylor diagram law of cosines** (Equation (1.2)):
$E(X', Y')^2 = \sigma_x^2 + \sigma_y^2 - 2 \sigma_x \sigma_y \rho(X, Y)$. -/
theorem taylor_diagram_law_of_cosines (x y : ι → ℝ) :
    centeredRMSE x y ^ 2 =
      sampleStdDev x ^ 2 + sampleStdDev y ^ 2 -
        2 * sampleStdDev x * sampleStdDev y * empiricalCorrelation x y := by
  rw [centeredRMSE_sq_eq_add_sub_two_mul_sampleCovariance]
  by_cases hxy : sampleStdDev x * sampleStdDev y = 0
  · have hcov : sampleCovariance x y = 0 := by
      have habs := abs_sampleCovariance_le x y
      rw [hxy] at habs
      exact abs_nonpos_iff.mp habs
    have hmul : 2 * sampleStdDev x * sampleStdDev y * empiricalCorrelation x y = 0 := by
      calc
        2 * sampleStdDev x * sampleStdDev y * empiricalCorrelation x y
          = 2 * (sampleStdDev x * sampleStdDev y) * empiricalCorrelation x y := by ring
        _ = 0 := by rw [hxy]; ring
    rw [hcov, hmul, mul_zero]
  · rw [empiricalCorrelation_def]
    have hmul :
        2 * sampleStdDev x * sampleStdDev y *
          (sampleCovariance x y / (sampleStdDev x * sampleStdDev y)) =
          2 * sampleCovariance x y := by
      calc
        2 * sampleStdDev x * sampleStdDev y *
            (sampleCovariance x y / (sampleStdDev x * sampleStdDev y))
          = 2 * ((sampleStdDev x * sampleStdDev y) *
              (sampleCovariance x y / (sampleStdDev x * sampleStdDev y))) := by ring
        _ = 2 * sampleCovariance x y := by rw [mul_div_cancel₀ _ hxy]
    rw [hmul]

/-- **Classical Taylor diagram law of cosines in angle form** (Equation (1.2)):
$E(X', Y')^2 = \sigma_x^2 + \sigma_y^2 - 2 \sigma_x \sigma_y \cos(\theta)$. -/
theorem taylor_diagram_law_of_cosines_cos (x y : ι → ℝ) :
    centeredRMSE x y ^ 2 =
      sampleStdDev x ^ 2 + sampleStdDev y ^ 2 -
        2 * sampleStdDev x * sampleStdDev y * Real.cos (taylorAngle x y) := by
  rw [cos_taylorAngle, taylor_diagram_law_of_cosines]

/-- **Normalized classical Taylor diagram law of cosines** (Section 4.3, Equation (4.1)):
for non-constant reference data with $\sigma_x > 0$,
$\left(\frac{E}{\sigma_x}\right)^2 = 1 + \left(\frac{\sigma_y}{\sigma_x}\right)^2 -
2 \frac{\sigma_y}{\sigma_x} \rho(X, Y)$. -/
theorem normalized_taylor_diagram_law_of_cosines {x : ι → ℝ} (hx : 0 < sampleStdDev x)
    (y : ι → ℝ) :
    (centeredRMSE x y / sampleStdDev x) ^ 2 =
      1 + (sampleStdDev y / sampleStdDev x) ^ 2 -
        2 * (sampleStdDev y / sampleStdDev x) * empiricalCorrelation x y := by
  have hx0 : sampleStdDev x ≠ 0 := hx.ne'
  rw [div_pow, taylor_diagram_law_of_cosines]
  field_simp [hx0]

/-- **Normalized classical Taylor diagram law of cosines in angle form** (Section 4.3,
Equation (4.1)): for non-constant reference data with $\sigma_x > 0$,
$\left(\frac{E}{\sigma_x}\right)^2 = 1 + \left(\frac{\sigma_y}{\sigma_x}\right)^2 -
2 \frac{\sigma_y}{\sigma_x} \cos(\theta)$. -/
theorem normalized_taylor_diagram_law_of_cosines_cos {x : ι → ℝ} (hx : 0 < sampleStdDev x)
    (y : ι → ℝ) :
    (centeredRMSE x y / sampleStdDev x) ^ 2 =
      1 + (sampleStdDev y / sampleStdDev x) ^ 2 -
        2 * (sampleStdDev y / sampleStdDev x) * Real.cos (taylorAngle x y) := by
  rw [cos_taylorAngle, normalized_taylor_diagram_law_of_cosines hx]

end ClassicalTaylorDiagram

/-! ### 2. Centered Measures, Quantile Moments, and Quantile Correlation -/

section MeasureQuantileFramework

private lemma isProbabilityMeasure_volume_Ioo :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [← ProbabilityTheory.unitUniformMeasure_eq_Ioo]
  infer_instance

/-- The mean $m_\mu = \int_{\mathbb{R}} x \, d\mu(x)$ of a Borel measure $\mu$ on $\mathbb{R}$. -/
def measureMean (μ : Measure ℝ) : ℝ :=
  ∫ x, x ∂μ

/-- Definitional unfolding of `measureMean`. -/
lemma measureMean_def (μ : Measure ℝ) :
    measureMean μ = ∫ x, x ∂μ := by
  rfl

/-- The centering translation map $\tau_\mu(x) = x - m_\mu$ associated with a measure $\mu$. -/
def centerTranslation (μ : Measure ℝ) (x : ℝ) : ℝ :=
  x - measureMean μ

/-- Definitional unfolding of `centerTranslation`. -/
lemma centerTranslation_def (μ : Measure ℝ) (x : ℝ) :
    centerTranslation μ x = x - measureMean μ := by
  rfl

@[simp, grind =]
lemma centerTranslation_apply (μ : Measure ℝ) (x : ℝ) :
    centerTranslation μ x = x - measureMean μ := by
  rfl

/-- `centerTranslation μ` is continuous. -/
@[fun_prop]
theorem continuous_centerTranslation (μ : Measure ℝ) :
    Continuous (centerTranslation μ) :=
  continuous_id.sub continuous_const

/-- `centerTranslation μ` is measurable. -/
@[fun_prop]
theorem measurable_centerTranslation (μ : Measure ℝ) :
    Measurable (centerTranslation μ) :=
  (continuous_centerTranslation μ).measurable

/-- `centerTranslation μ` is monotone nondecreasing. -/
theorem monotone_centerTranslation (μ : Measure ℝ) :
    Monotone (centerTranslation μ) :=
  fun _ _ h ↦ sub_le_sub_right h (measureMean μ)

/-- `centerTranslation μ` is an isometry on $\mathbb{R}$. -/
theorem isometry_centerTranslation (μ : Measure ℝ) :
    Isometry (centerTranslation μ) :=
  Isometry.of_dist_eq fun x y ↦ by
    simp [Real.dist_eq]

/-- The centered measure $\widetilde{\mu} := (\tau_\mu)_\# \mu$, defined as the pushforward of
$\mu$ along $\tau_\mu(x) = x - m_\mu$. -/
def centeredMeasure (μ : Measure ℝ) : Measure ℝ :=
  μ.map (centerTranslation μ)

/-- Definitional unfolding of `centeredMeasure`. -/
lemma centeredMeasure_def (μ : Measure ℝ) :
    centeredMeasure μ = μ.map (centerTranslation μ) := by
  rfl

/-- The centered measure of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureCenteredMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (centeredMeasure μ) :=
  ⟨by rw [centeredMeasure_def,
    Measure.map_apply (measurable_centerTranslation μ) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The centered measure of a measure with finite $p$-moment has finite $p$-moment. -/
theorem hasFiniteMoment_centeredMeasure {p : ℝ≥0∞} {μ : Measure ℝ}
    (hμ : TauCeti.HasFiniteMoment p μ) :
    TauCeti.HasFiniteMoment p (centeredMeasure μ) :=
  hμ.map (fun _ ↦ measurable_edist_right) (measurable_centerTranslation μ)
    (isometry_centerTranslation μ).lipschitzWith

/-- Canonical centering endomorphism on `TauCeti.WassersteinSpace 2 ℝ`, sending
$\mu \in \mathcal{P}_2(\mathbb{R})$ to $\widetilde{\mu} = (\tau_\mu)_\# \mu$. -/
def centeredWasserstein (μ : TauCeti.WassersteinSpace 2 ℝ) : TauCeti.WassersteinSpace 2 ℝ :=
  TauCeti.WassersteinSpace.mk
    ((μ : ProbabilityMeasure ℝ).map (centerTranslation ((μ : ProbabilityMeasure ℝ) : Measure ℝ)))
    (by
      rw [ProbabilityMeasure.toMeasure_map, ← centeredMeasure_def]
      exact hasFiniteMoment_centeredMeasure μ.hasFiniteMoment)

/-- Definitional unfolding of `centeredWasserstein`. -/
lemma centeredWasserstein_def (μ : TauCeti.WassersteinSpace 2 ℝ) :
    centeredWasserstein μ =
      TauCeti.WassersteinSpace.mk
        ((μ : ProbabilityMeasure ℝ).map
          (centerTranslation ((μ : ProbabilityMeasure ℝ) : Measure ℝ)))
        (by
          rw [ProbabilityMeasure.toMeasure_map, ← centeredMeasure_def]
          exact hasFiniteMoment_centeredMeasure μ.hasFiniteMoment) := by
  rfl

/-- Underlying measure of `centeredWasserstein μ`. -/
@[simp, grind =]
theorem coe_centeredWasserstein (μ : TauCeti.WassersteinSpace 2 ℝ) :
    ((centeredWasserstein μ : ProbabilityMeasure ℝ) : Measure ℝ) =
      centeredMeasure ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [centeredWasserstein_def, TauCeti.WassersteinSpace.coe_mk,
    ProbabilityMeasure.toMeasure_map, centeredMeasure_def]

/-- The variance $\sigma_\mu^2 = \int_{\mathbb{R}} (x - m_\mu)^2 \, d\mu(x)$ of a measure $\mu$
on $\mathbb{R}$. -/
def measureVariance (μ : Measure ℝ) : ℝ :=
  ∫ x, (x - measureMean μ) ^ 2 ∂μ

/-- Definitional unfolding of `measureVariance`. -/
lemma measureVariance_def (μ : Measure ℝ) :
    measureVariance μ = ∫ x, (x - measureMean μ) ^ 2 ∂μ := by
  rfl

/-- Bridge identifying `measureVariance μ` with `ProbabilityTheory.variance id μ`. -/
theorem measureVariance_eq_variance (μ : Measure ℝ) :
    measureVariance μ = Var[id; μ] := by
  rw [measureVariance_def, measureMean_def, variance_eq_integral aemeasurable_id]
  rfl

/-- Nonnegativity of `measureVariance`. -/
theorem measureVariance_nonneg (μ : Measure ℝ) : 0 ≤ measureVariance μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The standard deviation $\sigma_\mu = \sqrt{\sigma_\mu^2}$ of a measure $\mu$ on $\mathbb{R}$. -/
def measureStdDev (μ : Measure ℝ) : ℝ :=
  √(measureVariance μ)

/-- Definitional unfolding of `measureStdDev`. -/
lemma measureStdDev_def (μ : Measure ℝ) :
    measureStdDev μ = √(measureVariance μ) := by
  rfl

/-- Nonnegativity of `measureStdDev`. -/
theorem measureStdDev_nonneg (μ : Measure ℝ) : 0 ≤ measureStdDev μ :=
  Real.sqrt_nonneg _

/-- Squared `measureStdDev` recovers `measureVariance`. -/
@[simp, grind =]
theorem measureStdDev_sq (μ : Measure ℝ) :
    measureStdDev μ ^ 2 = measureVariance μ :=
  Real.sq_sqrt (measureVariance_nonneg μ)

/-- Positivity of `measureStdDev` is equivalent to positivity of `measureVariance`. -/
theorem measureStdDev_pos_iff (μ : Measure ℝ) :
    0 < measureStdDev μ ↔ 0 < measureVariance μ :=
  Real.sqrt_pos

/-- **Inverse transform sampling theorem** (Section 2, lines 207--210): for every
$\mu$-integrable function $g : \mathbb{R} \to \mathbb{R}$,
$\int_{\mathbb{R}} g(x) \, d\mu(x) = \int_0^1 g(F^{-1}(t)) \, dt$. -/
theorem integral_eq_integral_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg : Integrable g μ) :
    ∫ x, g x ∂μ = ∫ t in Ioo (0 : ℝ) 1, g (μ.quantile t) := by
  have hg' : AEStronglyMeasurable g ((volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile) := by
    simpa only [Measure.map_quantile_volume_Ioo] using hg.aestronglyMeasurable
  conv_lhs => rw [← Measure.map_quantile_volume_Ioo μ]
  exact integral_map (Measure.measurable_quantile μ).aemeasurable hg'

/-- Inverse transform sampling expressed against the canonical uniform measure
`ProbabilityTheory.unitUniformMeasure`. -/
theorem integral_eq_integral_quantile_unitUniformMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {g : ℝ → ℝ} (hg : Integrable g μ) :
    ∫ x, g x ∂μ = ∫ t, g (μ.quantile t) ∂ProbabilityTheory.unitUniformMeasure := by
  rw [ProbabilityTheory.unitUniformMeasure_eq_Ioo]
  exact integral_eq_integral_quantile hg

/-- Pullback integrability equivalence for inverse transform sampling. -/
theorem integrable_comp_quantile_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    Integrable (fun t ↦ g (μ.quantile t)) (volume.restrict (Ioo (0 : ℝ) 1)) ↔
      Integrable g μ := by
  have hg' : AEStronglyMeasurable g ((volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile) := by
    simpa only [Measure.map_quantile_volume_Ioo] using hg
  exact (integrable_map_measure hg' (Measure.measurable_quantile μ).aemeasurable).symm.trans
    (by rw [Measure.map_quantile_volume_Ioo])

/-- The quantile function $\widetilde{F}^{-1} : \mathbb{R} \to \mathbb{R}$ of the centered measure
$\widetilde{\mu} = (\tau_\mu)_\# \mu$. -/
def centeredQuantile (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (centeredMeasure μ).quantile t

/-- Definitional unfolding of `centeredQuantile`. -/
lemma centeredQuantile_def (μ : Measure ℝ) (t : ℝ) :
    centeredQuantile μ t = (centeredMeasure μ).quantile t := by
  rfl

/-- `centeredQuantile μ` is measurable. -/
@[fun_prop]
theorem measurable_centeredQuantile (μ : Measure ℝ) :
    Measurable (centeredQuantile μ) :=
  Measure.measurable_quantile (centeredMeasure μ)

/-- For any probability measure $\mu$ on $\mathbb{R}$ and any level $t \in (0, 1)$, the quantile
function of the centered measure $\widetilde{\mu}$ satisfies
$\widetilde{F}^{-1}(t) = F^{-1}(t) - m_\mu$. -/
theorem centeredQuantile_eq_sub_measureMean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    centeredQuantile μ t = μ.quantile t - measureMean μ := by
  rw [centeredQuantile_def, centeredMeasure_def,
    Measure.quantile_map_of_monotone (monotone_centerTranslation μ)
      (continuous_centerTranslation μ) ht0 ht1,
    centerTranslation_apply]

/-- Almost everywhere on $(0, 1)$, $\widetilde{F}^{-1}(t) = F^{-1}(t) - m_\mu$. -/
theorem centeredQuantile_ae_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    centeredQuantile μ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ μ.quantile t - measureMean μ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact centeredQuantile_eq_sub_measureMean μ ht.1 ht.2

/-- A probability measure $\mu \in \mathcal{P}_2(\mathbb{R})$ has its quantile function in
$L^2(0, 1)$. -/
theorem memLp_quantile_of_hasFiniteMoment_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    MemLp μ.quantile 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (TauCeti.hasFiniteMoment_iff_memLp_quantile μ).mp hμ

/-- A probability measure $\mu \in \mathcal{P}_2(\mathbb{R})$ has its quantile function in
$L^2(\mathrm{Unif}(0, 1))$. -/
theorem memLp_quantile_unitUniformMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    MemLp μ.quantile 2 ProbabilityTheory.unitUniformMeasure := by
  rw [ProbabilityTheory.unitUniformMeasure_eq_Ioo]
  exact memLp_quantile_of_hasFiniteMoment_two hμ

/-- Bridge identifying the $L^2(0, 1)$ class of `μ.quantile` with
`TauCeti.WassersteinSpace.quantileLp μ`. -/
theorem toLp_quantile_eq_quantileLp (μ : TauCeti.WassersteinSpace 2 ℝ) :
    (memLp_quantile_of_hasFiniteMoment_two μ.hasFiniteMoment).toLp
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile = μ.quantileLp := by
  refine Lp.ext ?_
  filter_upwards [(memLp_quantile_of_hasFiniteMoment_two μ.hasFiniteMoment).coeFn_toLp,
    μ.coeFn_quantileLp] with t h1 h2
  exact h1.trans h2.symm

/-- A probability measure $\mu \in \mathcal{P}_2(\mathbb{R})$ has the identity in $L^2(\mu)$. -/
theorem memLp_id_of_hasFiniteMoment_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    MemLp (id : ℝ → ℝ) 2 μ := by
  have hQ := memLp_quantile_of_hasFiniteMoment_two hμ
  rw [← Measure.map_quantile_volume_Ioo μ]
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (Measure.measurable_quantile μ).aemeasurable).mpr hQ

/-- A probability measure $\mu \in \mathcal{P}_2(\mathbb{R})$ has integrable identity. -/
theorem integrable_id_of_hasFiniteMoment_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    Integrable (id : ℝ → ℝ) μ :=
  (memLp_id_of_hasFiniteMoment_two hμ).integrable one_le_two

/-- A probability measure $\mu \in \mathcal{P}_2(\mathbb{R})$ has its centered quantile function
$\widetilde{F}^{-1}$ in $L^2(0, 1)$. -/
theorem memLp_centeredQuantile_of_hasFiniteMoment_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    MemLp (centeredQuantile μ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (TauCeti.hasFiniteMoment_iff_memLp_quantile (centeredMeasure μ)).mp
    (hasFiniteMoment_centeredMeasure hμ)

/-- A probability measure $\mu \in \mathcal{P}_2(\mathbb{R})$ has its centered quantile function
$\widetilde{F}^{-1}$ in $L^2(\mathrm{Unif}(0, 1))$. -/
theorem memLp_centeredQuantile_unitUniformMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    MemLp (centeredQuantile μ) 2 ProbabilityTheory.unitUniformMeasure := by
  rw [ProbabilityTheory.unitUniformMeasure_eq_Ioo]
  exact memLp_centeredQuantile_of_hasFiniteMoment_two hμ

/-- Section 2 identity (line 213): the mean $m_\mu$ of a probability measure $\mu$ equals the
integral $\int_0^1 F^{-1}(t) \, dt$ of its quantile function over $(0, 1)$. -/
theorem measureMean_eq_integral_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    measureMean μ = ∫ t in Ioo (0 : ℝ) 1, μ.quantile t :=
  (Measure.setIntegral_quantile_eq_integral μ).symm

/-- Mean expressed as expectation of `μ.quantile` under `ProbabilityTheory.unitUniformMeasure`. -/
theorem measureMean_eq_integral_quantile_unitUniformMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    measureMean μ = ∫ t, μ.quantile t ∂ProbabilityTheory.unitUniformMeasure := by
  rw [ProbabilityTheory.unitUniformMeasure_eq_Ioo, measureMean_eq_integral_quantile]

/-- For $\mu \in \mathcal{P}_2(\mathbb{R})$, the centered quantile function $\widetilde{F}^{-1}$
has mean zero over $(0, 1)$. -/
theorem integral_centeredQuantile_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ∫ t in Ioo (0 : ℝ) 1, centeredQuantile μ t = 0 := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Ioo
  have hQ : Integrable μ.quantile (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_quantile_of_hasFiniteMoment_two hμ).integrable one_le_two
  change ∫ t, centeredQuantile μ t ∂(volume.restrict (Ioo (0 : ℝ) 1)) = 0
  rw [integral_congr_ae (centeredQuantile_ae_eq μ),
    integral_sub hQ (integrable_const (measureMean μ)),
    integral_const, probReal_univ, one_smul,
    ← measureMean_eq_integral_quantile, sub_self]

/-- The centered measure $\widetilde{\mu}$ of $\mu \in \mathcal{P}_2(\mathbb{R})$ has mean zero:
$m_{\widetilde{\mu}} = 0$. -/
@[simp, grind =]
theorem measureMean_centeredMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    measureMean (centeredMeasure μ) = 0 := by
  rw [measureMean_eq_integral_quantile]
  exact integral_centeredQuantile_eq_zero hμ

/-- Centering preserves variance: $\sigma_{\widetilde{\mu}}^2 = \sigma_\mu^2$. -/
@[simp, grind =]
theorem measureVariance_centeredMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    measureVariance (centeredMeasure μ) = measureVariance μ := by
  rw [measureVariance_def, measureMean_centeredMeasure hμ]
  simp only [sub_zero, centeredMeasure_def]
  exact integral_map (measurable_centerTranslation μ).aemeasurable
    (continuous_id.pow 2).aestronglyMeasurable

/-- Centering preserves standard deviation: $\sigma_{\widetilde{\mu}} = \sigma_\mu$. -/
@[simp, grind =]
theorem measureStdDev_centeredMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    measureStdDev (centeredMeasure μ) = measureStdDev μ := by
  rw [measureStdDev_def, measureStdDev_def, measureVariance_centeredMeasure hμ]

/-- Centering is idempotent on $\mathcal{P}_2(\mathbb{R})$:
$\widetilde{\widetilde{\mu}} = \widetilde{\mu}$. -/
@[simp]
theorem centeredMeasure_centeredMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    centeredMeasure (centeredMeasure μ) = centeredMeasure μ := by
  rw [centeredMeasure_def]
  have hid : centerTranslation (centeredMeasure μ) = id := by
    ext x
    rw [centerTranslation_apply, measureMean_centeredMeasure hμ, sub_zero, id_eq]
  rw [hid, Measure.map_id]

/-- Section 2 identity (line 213): for a probability measure $\mu$ on $\mathbb{R}$, the variance
satisfies $\sigma_\mu^2 = \|\widetilde{F}^{-1}\|_{L^2(0, 1)}^2 =
\int_0^1 |\widetilde{F}^{-1}(t)|^2 \, dt$. -/
theorem measureVariance_eq_integral_centeredQuantile_sq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    measureVariance μ = ∫ t in Ioo (0 : ℝ) 1, centeredQuantile μ t ^ 2 := by
  have hmap : ∫ x, (x - measureMean μ) ^ 2 ∂μ =
      ∫ t, (μ.quantile t - measureMean μ) ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h1 :
        ∫ x, (x - measureMean μ) ^ 2 ∂(Measure.map μ.quantile (volume.restrict (Ioo (0 : ℝ) 1))) =
          ∫ t, (μ.quantile t - measureMean μ) ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1)) :=
      integral_map (Measure.measurable_quantile μ).aemeasurable
        ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
    rwa [Measure.map_quantile_volume_Ioo μ] at h1
  rw [measureVariance_def, hmap]
  change ∫ t, (μ.quantile t - measureMean μ) ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1)) =
    ∫ t, centeredQuantile μ t ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1))
  refine integral_congr_ae ?_
  filter_upwards [centeredQuantile_ae_eq μ] with t ht
  rw [ht]

/-- Section 2 identity (line 213): for $\mu \in \mathcal{P}_2(\mathbb{R})$,
$\sigma_\mu^2 = \int_0^1 |F^{-1}(t)|^2 \, dt - m_\mu^2$. -/
theorem measureVariance_eq_integral_quantile_sq_sub_measureMean_sq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    measureVariance μ = (∫ t in Ioo (0 : ℝ) 1, μ.quantile t ^ 2) - measureMean μ ^ 2 := by
  have hid := memLp_id_of_hasFiniteMoment_two hμ
  rw [measureVariance_eq_variance, variance_eq_sub hid, measureMean_def]
  congr 1
  conv_lhs => rw [← Measure.map_quantile_volume_Ioo μ]
  rw [integral_map (Measure.measurable_quantile μ).aemeasurable
    (continuous_id.pow 2).aestronglyMeasurable]
  rfl

/-- Bridge identifying `measureVariance μ` with
`Var[μ.quantile; ProbabilityTheory.unitUniformMeasure]`. -/
theorem measureVariance_eq_variance_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    measureVariance μ = Var[μ.quantile; ProbabilityTheory.unitUniformMeasure] := by
  have hQ : MemLp μ.quantile 2 ProbabilityTheory.unitUniformMeasure :=
    memLp_quantile_unitUniformMeasure hμ
  rw [variance_eq_integral hQ.aemeasurable, ← measureMean_eq_integral_quantile_unitUniformMeasure,
    ProbabilityTheory.unitUniformMeasure_eq_Ioo, measureVariance_eq_integral_centeredQuantile_sq]
  refine integral_congr_ae ?_
  filter_upwards [centeredQuantile_ae_eq μ] with t ht
  rw [ht]

/-- The real-valued $2$-Wasserstein distance $W_2(\mu, \nu)$ between two measures on $\mathbb{R}$,
defined as `(TauCeti.wassersteinEDist 2 μ ν).toReal`. -/
def wassersteinDist2 (μ ν : Measure ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 2 μ ν).toReal

/-- Definitional unfolding of `wassersteinDist2`. -/
lemma wassersteinDist2_def (μ ν : Measure ℝ) :
    wassersteinDist2 μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  rfl

/-- Nonnegativity of `wassersteinDist2`. -/
theorem wassersteinDist2_nonneg (μ ν : Measure ℝ) : 0 ≤ wassersteinDist2 μ ν :=
  ENNReal.toReal_nonneg

/-- Self-vanishing of `wassersteinDist2`. -/
@[simp, grind =]
theorem wassersteinDist2_self (μ : Measure ℝ) : wassersteinDist2 μ μ = 0 := by
  simp [wassersteinDist2_def]

/-- Symmetry of `wassersteinDist2`. -/
theorem wassersteinDist2_comm (μ ν : Measure ℝ) :
    wassersteinDist2 μ ν = wassersteinDist2 ν μ := by
  rw [wassersteinDist2_def, TauCeti.wassersteinEDist_comm measurable_edist, wassersteinDist2_def]

/-- For probability measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$, the extended $2$-Wasserstein
distance is finite. -/
theorem wassersteinEDist_two_ne_top {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    TauCeti.wassersteinEDist 2 μ ν ≠ ∞ := by
  rw [TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub one_le_two]
  exact ((memLp_quantile_of_hasFiniteMoment_two hμ).sub
    (memLp_quantile_of_hasFiniteMoment_two hν)).eLpNorm_lt_top.ne

/-- Bridge identifying `wassersteinDist2` on `TauCeti.WassersteinSpace 2 ℝ` with the canonical
metric distance `dist μ ν`. -/
theorem wassersteinDist2_eq_dist (μ ν : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinDist2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ) = dist μ ν := by
  rw [wassersteinDist2_def, TauCeti.WassersteinSpace.dist_def]

/-- Bridge identifying centered $2$-Wasserstein distance with
`dist (centeredWasserstein μ) (centeredWasserstein ν)` on `TauCeti.WassersteinSpace 2 ℝ`. -/
theorem wassersteinDist2_centeredMeasure_eq_dist (μ ν : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinDist2 (centeredMeasure ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
      (centeredMeasure ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) =
      dist (centeredWasserstein μ) (centeredWasserstein ν) := by
  rw [← coe_centeredWasserstein μ, ← coe_centeredWasserstein ν, wassersteinDist2_eq_dist]

/-- Triangle inequality for `wassersteinDist2` on $\mathcal{P}_2(\mathbb{R})$. -/
theorem wassersteinDist2_triangle {μ ν ρ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hρ : TauCeti.HasFiniteMoment 2 ρ) :
    wassersteinDist2 μ ρ ≤ wassersteinDist2 μ ν + wassersteinDist2 ν ρ := by
  rw [wassersteinDist2_def, wassersteinDist2_def, wassersteinDist2_def,
    ← ENNReal.toReal_add (wassersteinEDist_two_ne_top hμ hν) (wassersteinEDist_two_ne_top hν hρ)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨wassersteinEDist_two_ne_top hμ hν, wassersteinEDist_two_ne_top hν hρ⟩)
    (TauCeti.wassersteinEDist_triangle measurable_edist one_le_two μ ν ρ)

/-- The $L^2(0, 1)$ norm of `(memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp` equals the
standard deviation $\sigma_\mu$. -/
theorem norm_toLp_centeredQuantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ‖(memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ)‖ =
      measureStdDev μ := by
  set q := (memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ)
  have hsq : ‖q‖ ^ 2 = measureVariance μ := by
    rw [sq, ← real_inner_self_eq_norm_mul_norm, L2.inner_def,
      measureVariance_eq_integral_centeredQuantile_sq]
    change ∫ t, q t * q t ∂(volume.restrict (Ioo (0 : ℝ) 1)) =
      ∫ t, centeredQuantile μ t ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1))
    refine integral_congr_ae ?_
    filter_upwards [(memLp_centeredQuantile_of_hasFiniteMoment_two hμ).coeFn_toLp] with t ht
    rw [ht, sq]
  rw [measureStdDev_def, ← hsq, Real.sqrt_sq (norm_nonneg q)]

/-- For $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$, $W_2(\mu, \nu)$ equals the $L^2(0, 1)$ norm of the
difference of their quantile functions. -/
theorem wassersteinDist2_eq_norm_toLp_quantile_sub {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    wassersteinDist2 μ ν =
      ‖(memLp_quantile_of_hasFiniteMoment_two hμ).toLp μ.quantile -
        (memLp_quantile_of_hasFiniteMoment_two hν).toLp ν.quantile‖ := by
  have hsub := (memLp_quantile_of_hasFiniteMoment_two hμ).sub
    (memLp_quantile_of_hasFiniteMoment_two hν)
  rw [← MemLp.toLp_sub, Lp.norm_toLp, wassersteinDist2_def,
    TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub one_le_two]
  rfl

/-- For $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$, $W_2(\widetilde{\mu}, \widetilde{\nu})$ equals
the $L^2(0, 1)$ norm of the difference of their centered quantile functions. -/
theorem wassersteinDist2_centeredMeasure_eq_norm_toLp_centeredQuantile_sub
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) =
      ‖(memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ) -
        (memLp_centeredQuantile_of_hasFiniteMoment_two hν).toLp (centeredQuantile ν)‖ :=
  wassersteinDist2_eq_norm_toLp_quantile_sub (hasFiniteMoment_centeredMeasure hμ)
    (hasFiniteMoment_centeredMeasure hν)

/-- Section 2 identity (lines 218--220): for $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$W_2^2(\mu, \nu) = \int_0^1 (F^{-1}(t) - G^{-1}(t))^2 \, dt$. -/
theorem wassersteinDist2_sq_eq_integral_quantile_sub_sq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    wassersteinDist2 μ ν ^ 2 =
      ∫ t in Ioo (0 : ℝ) 1, (μ.quantile t - ν.quantile t) ^ 2 := by
  have hsub := (memLp_quantile_of_hasFiniteMoment_two hμ).sub
    (memLp_quantile_of_hasFiniteMoment_two hν)
  rw [wassersteinDist2_eq_norm_toLp_quantile_sub hμ hν, ← MemLp.toLp_sub,
    sq, ← real_inner_self_eq_norm_mul_norm, L2.inner_def]
  change ∫ t, hsub.toLp (μ.quantile - ν.quantile) t *
      hsub.toLp (μ.quantile - ν.quantile) t ∂(volume.restrict (Ioo (0 : ℝ) 1)) =
    ∫ t, (μ.quantile t - ν.quantile t) ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1))
  refine integral_congr_ae ?_
  filter_upwards [hsub.coeFn_toLp] with t ht
  rw [ht, Pi.sub_apply, sq]

/-- Squared metric identity on `TauCeti.WassersteinSpace 2 ℝ`:
$d(\mu, \nu)^2 = \int_0^1 (F^{-1}(t) - G^{-1}(t))^2 \, dt$. -/
theorem dist_sq_eq_integral_quantile_sub_sq (μ ν : TauCeti.WassersteinSpace 2 ℝ) :
    dist μ ν ^ 2 =
      ∫ t in Ioo (0 : ℝ) 1,
        (((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile t -
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ).quantile t) ^ 2 := by
  rw [← wassersteinDist2_eq_dist μ ν]
  exact wassersteinDist2_sq_eq_integral_quantile_sub_sq μ.hasFiniteMoment ν.hasFiniteMoment

/-- Closed-form quantile representation of the centered $2$-Wasserstein distance (lines 287--288):
for $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$W_2^2(\widetilde{\mu}, \widetilde{\nu}) =
\int_0^1 (\widetilde{F}^{-1}(t) - \widetilde{G}^{-1}(t))^2 \, dt$. -/
theorem wassersteinDist2_centeredMeasure_sq_eq_integral_centeredQuantile_sub_sq
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) ^ 2 =
      ∫ t in Ioo (0 : ℝ) 1, (centeredQuantile μ t - centeredQuantile ν t) ^ 2 :=
  wassersteinDist2_sq_eq_integral_quantile_sub_sq (hasFiniteMoment_centeredMeasure hμ)
    (hasFiniteMoment_centeredMeasure hν)

/-- The $L^2(0, 1)$ inner product
$\langle \widetilde{F}^{-1}, \widetilde{G}^{-1} \rangle_{L^2(0, 1)} =
\int_0^1 \widetilde{F}^{-1}(t) \widetilde{G}^{-1}(t) \, dt$ of the centered quantile functions of
$\mu$ and $\nu$. -/
def quantileCovariance (μ ν : Measure ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, centeredQuantile μ t * centeredQuantile ν t

/-- Definitional unfolding of `quantileCovariance`. -/
lemma quantileCovariance_def (μ ν : Measure ℝ) :
    quantileCovariance μ ν =
      ∫ t in Ioo (0 : ℝ) 1, centeredQuantile μ t * centeredQuantile ν t := by
  rfl

/-- Symmetry of `quantileCovariance`. -/
theorem quantileCovariance_comm (μ ν : Measure ℝ) :
    quantileCovariance μ ν = quantileCovariance ν μ := by
  simp only [quantileCovariance_def, mul_comm]

/-- Self-quantile covariance equals `measureVariance`. -/
@[simp, grind =]
theorem quantileCovariance_self (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    quantileCovariance μ μ = measureVariance μ := by
  rw [quantileCovariance_def, measureVariance_eq_integral_centeredQuantile_sq]
  simp_rw [sq]

/-- Bridge identifying `quantileCovariance μ ν` with the covariance of the quantile functions under
`ProbabilityTheory.unitUniformMeasure`. -/
theorem quantileCovariance_eq_covariance_quantile {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    quantileCovariance μ ν =
      cov[μ.quantile, ν.quantile; ProbabilityTheory.unitUniformMeasure] := by
  rw [covariance, ← measureMean_eq_integral_quantile_unitUniformMeasure,
    ← measureMean_eq_integral_quantile_unitUniformMeasure,
    ProbabilityTheory.unitUniformMeasure_eq_Ioo, quantileCovariance_def]
  change ∫ t, centeredQuantile μ t * centeredQuantile ν t ∂(volume.restrict (Ioo (0 : ℝ) 1)) =
    ∫ t, (μ.quantile t - measureMean μ) * (ν.quantile t - measureMean ν)
      ∂(volume.restrict (Ioo (0 : ℝ) 1))
  refine integral_congr_ae ?_
  filter_upwards [centeredQuantile_ae_eq μ, centeredQuantile_ae_eq ν] with t hμt hνt
  rw [hμt, hνt]

/-- For $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$, `quantileCovariance μ ν` is the Hilbert-space
inner product of the centered quantile functions in $L^2(0, 1)$. -/
theorem quantileCovariance_eq_inner_toLp {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    quantileCovariance μ ν =
      ⟪(memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ),
        (memLp_centeredQuantile_of_hasFiniteMoment_two hν).toLp (centeredQuantile ν)⟫ := by
  rw [L2.inner_def, quantileCovariance_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_centeredQuantile_of_hasFiniteMoment_two hμ).coeFn_toLp,
    (memLp_centeredQuantile_of_hasFiniteMoment_two hν).coeFn_toLp] with t hμt hνt
  simp [hμt, hνt, mul_comm]

/-- Cauchy--Schwarz inequality for `quantileCovariance`:
$|\langle \widetilde{F}^{-1}, \widetilde{G}^{-1} \rangle_{L^2(0, 1)}| \le \sigma_\mu \sigma_\nu$. -/
theorem abs_quantileCovariance_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    |quantileCovariance μ ν| ≤ measureStdDev μ * measureStdDev ν := by
  rw [quantileCovariance_eq_inner_toLp hμ hν, ← norm_toLp_centeredQuantile hμ,
    ← norm_toLp_centeredQuantile hν]
  exact abs_real_inner_le_norm _ _

/-- The quantile correlation coefficient $\rho_q(\mu, \nu)$ (Equation (2.1)), defined as the
cosine similarity
$\frac{\langle \widetilde{F}^{-1}, \widetilde{G}^{-1} \rangle_{L^2(0, 1)}}{\sigma_\mu \sigma_\nu}$
between the centered quantile functions of $\mu$ and $\nu$. -/
def quantileCorr (μ ν : Measure ℝ) : ℝ :=
  quantileCovariance μ ν / (measureStdDev μ * measureStdDev ν)

/-- Definitional unfolding of `quantileCorr`. -/
lemma quantileCorr_def (μ ν : Measure ℝ) :
    quantileCorr μ ν = quantileCovariance μ ν / (measureStdDev μ * measureStdDev ν) := by
  rfl

/-- Symmetry of `quantileCorr`. -/
theorem quantileCorr_comm (μ ν : Measure ℝ) :
    quantileCorr μ ν = quantileCorr ν μ := by
  rw [quantileCorr_def, quantileCorr_def, quantileCovariance_comm, mul_comm (measureStdDev μ)]

/-- Self-quantile correlation equals $1$ whenever $\sigma_\mu > 0$. -/
theorem quantileCorr_self {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : 0 < measureStdDev μ) :
    quantileCorr μ μ = 1 := by
  rw [quantileCorr_def, quantileCovariance_self, ← sq, measureStdDev_sq,
    div_self ((measureStdDev_pos_iff μ).mp hμ).ne']

/-- Quantile correlation is invariant under centering on $\mathcal{P}_2(\mathbb{R})$:
$\rho_q(\widetilde{\mu}, \widetilde{\nu}) = \rho_q(\mu, \nu)$. -/
@[simp]
theorem quantileCorr_centeredMeasure {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    quantileCorr (centeredMeasure μ) (centeredMeasure ν) = quantileCorr μ ν := by
  rw [quantileCorr_def, quantileCorr_def, quantileCovariance_def, quantileCovariance_def,
    measureStdDev_centeredMeasure hμ, measureStdDev_centeredMeasure hν]
  simp_rw [centeredQuantile_def, centeredMeasure_centeredMeasure hμ,
    centeredMeasure_centeredMeasure hν]

/-- Bridge identifying `quantileCorr μ ν` with `ProbabilityTheory.pearsonCorr` of the quantile
functions $F^{-1}, G^{-1}$ under `ProbabilityTheory.unitUniformMeasure`. -/
theorem quantileCorr_eq_pearsonCorr {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    quantileCorr μ ν =
      ProbabilityTheory.pearsonCorr μ.quantile ν.quantile ProbabilityTheory.unitUniformMeasure := by
  rw [quantileCorr_def, pearsonCorr_def, quantileCovariance_eq_covariance_quantile,
    measureStdDev_def, measureStdDev_def, measureVariance_eq_variance_quantile hμ,
    measureVariance_eq_variance_quantile hν]

/-- Equation (2.1): `quantileCorr μ ν` equals the $L^2(0, 1)$
cosine similarity
$\frac{\langle \widetilde{F}^{-1}, \widetilde{G}^{-1} \rangle_{L^2(0, 1)}}
{\|\widetilde{F}^{-1}\|_{L^2(0, 1)} \|\widetilde{G}^{-1}\|_{L^2(0, 1)}}$. -/
theorem quantileCorr_eq_inner_toLp_div {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    quantileCorr μ ν =
      ⟪(memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ),
        (memLp_centeredQuantile_of_hasFiniteMoment_two hν).toLp (centeredQuantile ν)⟫ /
        (‖(memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ)‖ *
          ‖(memLp_centeredQuantile_of_hasFiniteMoment_two hν).toLp (centeredQuantile ν)‖) := by
  rw [quantileCorr_def, quantileCovariance_eq_inner_toLp hμ hν,
    norm_toLp_centeredQuantile hμ, norm_toLp_centeredQuantile hν]

/-- For $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$, $|\rho_q(\mu, \nu)| \le 1$. -/
theorem abs_quantileCorr_le_one {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    |quantileCorr μ ν| ≤ 1 := by
  rw [quantileCorr_def]
  set d := measureStdDev μ * measureStdDev ν
  rcases eq_or_lt_of_le (mul_nonneg (measureStdDev_nonneg μ) (measureStdDev_nonneg ν)) with hd0 | hd
  · rw [show d = 0 from hd0.symm, div_zero, abs_zero]
    exact zero_le_one
  · rw [abs_div, abs_of_pos hd, div_le_one hd]
    exact abs_quantileCovariance_le hμ hν

/-- The angle $\theta = \arccos(\rho_q(\mu, \nu)) \in [0, \pi]$ between the centered quantile
functions $\widetilde{F}^{-1}$ and $\widetilde{G}^{-1}$ in $L^2(0, 1)$ (Equation (2.1), and
Lemma 3.1). -/
def quantileAngle (μ ν : Measure ℝ) : ℝ :=
  Real.arccos (quantileCorr μ ν)

/-- Definitional unfolding of `quantileAngle`. -/
lemma quantileAngle_def (μ ν : Measure ℝ) :
    quantileAngle μ ν = Real.arccos (quantileCorr μ ν) := by
  rfl

/-- Equation (2.1): for $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$\cos(\theta) = \rho_q(\mu, \nu)$. -/
@[simp, grind =]
theorem cos_quantileAngle {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    Real.cos (quantileAngle μ ν) = quantileCorr μ ν := by
  have h := abs_le.mp (abs_quantileCorr_le_one hμ hν)
  exact Real.cos_arccos h.1 h.2

/-- **Geometric identification of the quantile angle** (Equation (2.1)): `quantileAngle μ ν`
equals `InnerProductGeometry.angle` in
$L^2(0, 1)$ between $\widetilde{F}^{-1}$ and $\widetilde{G}^{-1}$. -/
theorem quantileAngle_eq_angle {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    quantileAngle μ ν =
      InnerProductGeometry.angle
        ((memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ))
        ((memLp_centeredQuantile_of_hasFiniteMoment_two hν).toLp (centeredQuantile ν)) := by
  rw [quantileAngle_def, quantileCorr_eq_inner_toLp_div hμ hν, InnerProductGeometry.angle]

/-! ### 3. Lemma 3.1: Wasserstein-Taylor Law of Cosines and Irpino--Romano Decomposition -/

/-- Expansion of the squared centered $2$-Wasserstein distance (lines 288--291):
for $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$W_2^2(\widetilde{\mu}, \widetilde{\nu}) = \sigma_\mu^2 + \sigma_\nu^2 -
2 \langle \widetilde{F}^{-1}, \widetilde{G}^{-1} \rangle_{L^2(0, 1)}$. -/
theorem wassersteinDist2_centeredMeasure_sq_eq_add_sub_two_mul_quantileCovariance
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) ^ 2 =
      measureStdDev μ ^ 2 + measureStdDev ν ^ 2 - 2 * quantileCovariance μ ν := by
  rw [wassersteinDist2_centeredMeasure_eq_norm_toLp_centeredQuantile_sub hμ hν,
    norm_sub_sq_real, norm_toLp_centeredQuantile hμ, norm_toLp_centeredQuantile hν,
    ← quantileCovariance_eq_inner_toLp hμ hν]
  ring

/-- **Lemma 3.1 (`\label{WTaylorDiagram}`, Equation `\label{eqn:WTaylorDiagram}`):
Wasserstein-Taylor diagram law of cosines**.
For any $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$W_2^2(\widetilde{\mu}, \widetilde{\nu}) =
\sigma_\mu^2 + \sigma_\nu^2 - 2 \sigma_\mu \sigma_\nu \rho_q(\mu, \nu)$. -/
theorem wasserstein_taylor_law_of_cosines {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) ^ 2 =
      measureStdDev μ ^ 2 + measureStdDev ν ^ 2 -
        2 * measureStdDev μ * measureStdDev ν * quantileCorr μ ν := by
  rw [wassersteinDist2_centeredMeasure_sq_eq_add_sub_two_mul_quantileCovariance hμ hν]
  by_cases hσ : measureStdDev μ * measureStdDev ν = 0
  · have hcov : quantileCovariance μ ν = 0 := by
      have habs := abs_quantileCovariance_le hμ hν
      rw [hσ] at habs
      exact abs_nonpos_iff.mp habs
    have hmul : 2 * measureStdDev μ * measureStdDev ν * quantileCorr μ ν = 0 := by
      calc
        2 * measureStdDev μ * measureStdDev ν * quantileCorr μ ν
          = 2 * (measureStdDev μ * measureStdDev ν) * quantileCorr μ ν := by ring
        _ = 0 := by rw [hσ]; ring
    rw [hcov, hmul, mul_zero]
  · rw [quantileCorr_def]
    have hmul :
        2 * measureStdDev μ * measureStdDev ν *
          (quantileCovariance μ ν / (measureStdDev μ * measureStdDev ν)) =
          2 * quantileCovariance μ ν := by
      calc
        2 * measureStdDev μ * measureStdDev ν *
            (quantileCovariance μ ν / (measureStdDev μ * measureStdDev ν))
          = 2 * ((measureStdDev μ * measureStdDev ν) *
              (quantileCovariance μ ν / (measureStdDev μ * measureStdDev ν))) := by ring
        _ = 2 * quantileCovariance μ ν := by rw [mul_div_cancel₀ _ hσ]
    rw [hmul]

/-- **Lemma 3.1 (`\label{WTaylorDiagram}`, Equation `\label{eqn:WTaylorDiagram}`) in angle form**:
for any $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$W_2^2(\widetilde{\mu}, \widetilde{\nu}) =
\sigma_\mu^2 + \sigma_\nu^2 - 2 \sigma_\mu \sigma_\nu \cos(\theta)$. -/
theorem wasserstein_taylor_law_of_cosines_cos {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) ^ 2 =
      measureStdDev μ ^ 2 + measureStdDev ν ^ 2 -
        2 * measureStdDev μ * measureStdDev ν * Real.cos (quantileAngle μ ν) := by
  rw [cos_quantileAngle hμ hν, wasserstein_taylor_law_of_cosines hμ hν]

/-- **Lemma 3.1 on `TauCeti.WassersteinSpace 2 ℝ`**:
for $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$d(\widetilde{\mu}, \widetilde{\nu})^2 =
\sigma_\mu^2 + \sigma_\nu^2 - 2 \sigma_\mu \sigma_\nu \rho_q(\mu, \nu)$. -/
theorem wassersteinSpace_taylor_law_of_cosines (μ ν : TauCeti.WassersteinSpace 2 ℝ) :
    dist (centeredWasserstein μ) (centeredWasserstein ν) ^ 2 =
      measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ) ^ 2 +
        measureStdDev ((ν : ProbabilityMeasure ℝ) : Measure ℝ) ^ 2 -
        2 * measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ) *
          measureStdDev ((ν : ProbabilityMeasure ℝ) : Measure ℝ) *
          quantileCorr ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
            ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [← wassersteinDist2_centeredMeasure_eq_dist μ ν]
  exact wasserstein_taylor_law_of_cosines μ.hasFiniteMoment ν.hasFiniteMoment

/-- **Location--centered decomposition of $W_2^2$** (Equation (2.2)):
for $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$W_2^2(\mu, \nu) = (m_\mu - m_\nu)^2 + W_2^2(\widetilde{\mu}, \widetilde{\nu})$. -/
theorem wassersteinDist2_sq_eq_location_add_centered {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    wassersteinDist2 μ ν ^ 2 =
      (measureMean μ - measureMean ν) ^ 2 +
        wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) ^ 2 := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Ioo
  rw [wassersteinDist2_sq_eq_integral_quantile_sub_sq hμ hν,
    wassersteinDist2_centeredMeasure_sq_eq_integral_centeredQuantile_sub_sq hμ hν]
  have hdiff_Lp : MemLp (fun t ↦ centeredQuantile μ t - centeredQuantile ν t) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_centeredQuantile_of_hasFiniteMoment_two hμ).sub
      (memLp_centeredQuantile_of_hasFiniteMoment_two hν)
  have hdiff_int : Integrable (fun t ↦ centeredQuantile μ t - centeredQuantile ν t)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hdiff_Lp.integrable one_le_two
  have hdiff_sq_int : Integrable (fun t ↦ (centeredQuantile μ t - centeredQuantile ν t) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hdiff_Lp.integrable_sq
  have hmean_zero :
      ∫ t, (centeredQuantile μ t - centeredQuantile ν t)
        ∂(volume.restrict (Ioo (0 : ℝ) 1)) = 0 := by
    rw [integral_sub
      ((memLp_centeredQuantile_of_hasFiniteMoment_two hμ).integrable one_le_two)
      ((memLp_centeredQuantile_of_hasFiniteMoment_two hν).integrable one_le_two),
      integral_centeredQuantile_eq_zero hμ,
      integral_centeredQuantile_eq_zero hν, sub_self]
  set c := measureMean μ - measureMean ν
  have hconst_add_int :
      Integrable (fun t ↦ c ^ 2 + (centeredQuantile μ t - centeredQuantile ν t) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (integrable_const (c ^ 2)).add hdiff_sq_int
  have hlin_int :
      Integrable (fun t ↦ 2 * c * (centeredQuantile μ t - centeredQuantile ν t))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hdiff_int.const_mul (2 * c)
  have hae : (fun t ↦ (μ.quantile t - ν.quantile t) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ (c ^ 2 + (centeredQuantile μ t - centeredQuantile ν t) ^ 2) +
        2 * c * (centeredQuantile μ t - centeredQuantile ν t) := by
    filter_upwards [centeredQuantile_ae_eq μ, centeredQuantile_ae_eq ν] with t hμt hνt
    rw [hμt, hνt]
    ring
  change ∫ t, (μ.quantile t - ν.quantile t) ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1)) =
    c ^ 2 +
      ∫ t, (centeredQuantile μ t - centeredQuantile ν t) ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1))
  rw [integral_congr_ae hae, integral_add hconst_add_int hlin_int,
    integral_add (integrable_const (c ^ 2)) hdiff_sq_int,
    integral_const, probReal_univ, one_smul, integral_const_mul, hmean_zero, mul_zero, add_zero]

/-- **Irpino--Romano location-size-shape decomposition of $W_2^2$** (Equation (2.2)): for $\mu,
\nu \in \mathcal{P}_2(\mathbb{R})$,
$W_2^2(\mu, \nu) = (m_\mu - m_\nu)^2 + (\sigma_\mu - \sigma_\nu)^2 +
2 \sigma_\mu \sigma_\nu (1 - \rho_q(\mu, \nu))$. -/
theorem wassersteinDist2_sq_irpino_romano {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    wassersteinDist2 μ ν ^ 2 =
      (measureMean μ - measureMean ν) ^ 2 + (measureStdDev μ - measureStdDev ν) ^ 2 +
        2 * measureStdDev μ * measureStdDev ν * (1 - quantileCorr μ ν) := by
  rw [wassersteinDist2_sq_eq_location_add_centered hμ hν,
    wasserstein_taylor_law_of_cosines hμ hν]
  ring

/-- **Irpino--Romano decomposition on `TauCeti.WassersteinSpace 2 ℝ`** (Equation (2.2)): for
$\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$d(\mu, \nu)^2 = (m_\mu - m_\nu)^2 + (\sigma_\mu - \sigma_\nu)^2 +
2 \sigma_\mu \sigma_\nu (1 - \rho_q(\mu, \nu)) =
(m_\mu - m_\nu)^2 + d(\widetilde{\mu}, \widetilde{\nu})^2$. -/
theorem wassersteinSpace_irpino_romano (μ ν : TauCeti.WassersteinSpace 2 ℝ) :
    dist μ ν ^ 2 =
      (measureMean ((μ : ProbabilityMeasure ℝ) : Measure ℝ) -
          measureMean ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) ^ 2 +
        (measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ) -
          measureStdDev ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) ^ 2 +
        2 * measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ) *
          measureStdDev ((ν : ProbabilityMeasure ℝ) : Measure ℝ) *
          (1 - quantileCorr ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
            ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) ∧
    dist μ ν ^ 2 =
      (measureMean ((μ : ProbabilityMeasure ℝ) : Measure ℝ) -
          measureMean ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) ^ 2 +
        dist (centeredWasserstein μ) (centeredWasserstein ν) ^ 2 := by
  rw [← wassersteinDist2_eq_dist μ ν, ← wassersteinDist2_centeredMeasure_eq_dist μ ν]
  exact ⟨wassersteinDist2_sq_irpino_romano μ.hasFiniteMoment ν.hasFiniteMoment,
    wassersteinDist2_sq_eq_location_add_centered μ.hasFiniteMoment ν.hasFiniteMoment⟩

/-! ### 4. Section 4.3: Normalized Wasserstein-Taylor Diagram -/

/-- **Normalized Wasserstein-Taylor diagram law of cosines** (Section 4.3, Equation (4.2)): for
$\mu, \nu \in \mathcal{P}_2(\mathbb{R})$ with
$\sigma_\mu > 0$,
$\left(\frac{W_2(\widetilde{\mu}, \widetilde{\nu})}{\sigma_\mu}\right)^2 =
1 + \left(\frac{\sigma_\nu}{\sigma_\mu}\right)^2 -
2 \frac{\sigma_\nu}{\sigma_\mu} \rho_q(\mu, \nu)$. -/
theorem normalized_wasserstein_taylor_law_of_cosines {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) (hσμ : 0 < measureStdDev μ) :
    (wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) / measureStdDev μ) ^ 2 =
      1 + (measureStdDev ν / measureStdDev μ) ^ 2 -
        2 * (measureStdDev ν / measureStdDev μ) * quantileCorr μ ν := by
  have hσμ0 : measureStdDev μ ≠ 0 := hσμ.ne'
  rw [div_pow, wasserstein_taylor_law_of_cosines hμ hν]
  field_simp [hσμ0]

/-- **Normalized Wasserstein-Taylor diagram law of cosines in angle form** (Section 4.3,
Equation (4.2)): for $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$
with $\sigma_\mu > 0$,
$\left(\frac{W_2(\widetilde{\mu}, \widetilde{\nu})}{\sigma_\mu}\right)^2 =
1 + \left(\frac{\sigma_\nu}{\sigma_\mu}\right)^2 - 2 \frac{\sigma_\nu}{\sigma_\mu} \cos(\theta)$. -/
theorem normalized_wasserstein_taylor_law_of_cosines_cos {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) (hσμ : 0 < measureStdDev μ) :
    (wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) / measureStdDev μ) ^ 2 =
      1 + (measureStdDev ν / measureStdDev μ) ^ 2 -
        2 * (measureStdDev ν / measureStdDev μ) * Real.cos (quantileAngle μ ν) := by
  rw [cos_quantileAngle hμ hν, normalized_wasserstein_taylor_law_of_cosines hμ hν hσμ]

/-- **Normalized Wasserstein-Taylor diagram law of cosines on `TauCeti.WassersteinSpace 2 ℝ`**
(Section 4.3, Equation (4.2)): for
$\mu, \nu \in \mathcal{P}_2(\mathbb{R})$ with $\sigma_\mu > 0$,
$\left(\frac{d(\widetilde{\mu}, \widetilde{\nu})}{\sigma_\mu}\right)^2 =
1 + \left(\frac{\sigma_\nu}{\sigma_\mu}\right)^2 -
2 \frac{\sigma_\nu}{\sigma_\mu} \rho_q(\mu, \nu)$. -/
theorem normalized_wassersteinSpace_taylor_law_of_cosines {μ ν : TauCeti.WassersteinSpace 2 ℝ}
    (hσμ : 0 < measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    (dist (centeredWasserstein μ) (centeredWasserstein ν) /
        measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) ^ 2 =
      1 + (measureStdDev ((ν : ProbabilityMeasure ℝ) : Measure ℝ) /
          measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) ^ 2 -
        2 * (measureStdDev ((ν : ProbabilityMeasure ℝ) : Measure ℝ) /
          measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) *
          quantileCorr ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
            ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [← wassersteinDist2_centeredMeasure_eq_dist μ ν]
  exact normalized_wasserstein_taylor_law_of_cosines μ.hasFiniteMoment ν.hasFiniteMoment hσμ

end MeasureQuantileFramework

end Papers.arxiv_2609_17950

end
