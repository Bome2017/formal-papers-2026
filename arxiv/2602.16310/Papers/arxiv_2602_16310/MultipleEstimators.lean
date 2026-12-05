module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhexiao Lin, Peter J. Bickel, Peng Ding,
   "Introducing the b-value: combining unbiased and biased estimators from a sensitivity
   analysis perspective", arXiv:2602.16310 (v1), https://arxiv.org/abs/2602.16310v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2602_16310.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Generalization to Multiple Estimators (Section 5: Setup, PW, and PT)

This module formalizes the multiple-estimator generalization of `arXiv:2602.16310v1` Section 5
(`sec:data_fusion`): combining one unbiased normal estimator $\hat\tau_0 \sim N(\tau, \sigma_0^2)$
with $K$ independent potentially biased estimators
$\hat\tau_j \sim N(\tau + \Delta_j, \sigma_j^2)$ ($j = 1, \dots, K$).

## Main declarations

- `multiDataLaw`, `gammaVec`, `gammaL1`, `diffCovMatrix`, `posDef_diffCovMatrix`: joint Gaussian
  model, variance ratio vector $\bm{\gamma}$, and positive-definite covariance matrix $\bm{V}$ of
  the standardized differences $(\hat\tau_j - \hat\tau_0)/\sigma_0$.
- `IsValidMultiDataCI`, `IsMonotoneMultiDataCI`, `multiDataBValue`: bias-aware confidence interval
  validity, monotonicity, and critical boundary b-value $\bm{b}^*(\zeta)$.
- `multiDataPWEstimator`, `multiDataPTEstimator`, `multiDataSTEstimator`: precision-weighted,
  pretest, and soft-thresholding combined point estimators, together with their $K = 1$ reduction
  to the univariate estimators of Section 2.2.
- `hasLaw_multiDataStdPW_diff`: orthogonal Gaussian decomposition showing independence of the
  standardized precision-weighted error and standardized estimator difference vector.
- `multiDataPWHalfLength`, `thm_L_PW_multi`: Theorem `prop:L_PW_multi` (existence, uniqueness,
  uniform coverage, and shortest symmetric centered CI for $\hat\tau_{\rm PW}$).
- `ptTruncVec`, `multiDataPTCoverageProb`, `multiDataPTHalfLength`, `thm_L_PT_multi`: Theorem
  `thm:L_PT_multi` (exact integral coverage formula, continuity, strict monotonicity, existence,
  uniqueness, uniform coverage, and shortest symmetric centered CI for $\hat\tau_{\rm PT}$).

## Source correspondence

Corresponds to Section 5 (`sec:data_fusion`, `ass:normal_multi_data`, `def:CI_multi_data`,
`asp:monotonicity_multi_data`, `def:b_multi_data`, `prop:L_PW_multi`, `eq:L_PT_multi`,
`thm:L_PT_multi`) and Appendix proofs (`Combine.tex` lines 2108–2199) of `arXiv:2602.16310v1`.
The soft-thresholding theorem `prop:L_ST_multi`, counterexample to literal coordinatewise
monotonicity, and positive $K = 2$ orthant monotonicity are formalized in
`Papers/arxiv_2602_16310/MultipleEstimatorsST.lean`.

## Formalization Notes

None in this module (the monotonicity erratum for `prop:L_ST_multi` is formalized in
`MultipleEstimatorsST.lean`).
-/

public section

namespace Papers.arxiv_2602_16310

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Setup, Covariance Structure, and Estimators -/

/-- Variance ratio vector $\gamma_j = \sigma_0^2 / \sigma_j^2$ for $j \in \mathrm{Fin}\,K$. -/
noncomputable def gammaVec {K : ℕ} (σ₀ : ℝ) (σ : Fin K → ℝ) : Fin K → ℝ :=
  fun j ↦ σ₀ ^ 2 / (σ j) ^ 2

theorem gammaVec_def {K : ℕ} (σ₀ : ℝ) (σ : Fin K → ℝ) :
    gammaVec σ₀ σ = fun j ↦ σ₀ ^ 2 / (σ j) ^ 2 := by rfl

/-- The $\ell_1$ norm $\|\bm{\gamma}\|_1 = \sum_{j=1}^K |\gamma_j|$. -/
noncomputable def gammaL1 {K : ℕ} (γ : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, |γ j|

theorem gammaL1_def {K : ℕ} (γ : Fin K → ℝ) :
    gammaL1 γ = ∑ j : Fin K, |γ j| := by rfl

/-- When every $\gamma_j \ge 0$, $\|\bm{\gamma}\|_1 = \sum_j \gamma_j$. -/
theorem gammaL1_eq_sum {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ j, 0 ≤ γ j) :
    gammaL1 γ = ∑ j : Fin K, γ j := by
  unfold gammaL1
  exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hγ j)

/-- Positivity of every entry of `gammaVec σ₀ σ` when $\sigma_0 > 0$ and $\sigma_j > 0$. -/
theorem gammaVec_pos {K : ℕ} {σ₀ : ℝ} {σ : Fin K → ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (j : Fin K) :
    0 < gammaVec σ₀ σ j := by
  unfold gammaVec; have := hσ j; positivity

/-- Covariance matrix $\bm{V}_{ij} = 1 + \gamma_i^{-1} \mathbf{1}(i = j)$ of the standardized
difference vector $(\hat\tau_1 - \hat\tau_0, \dots, \hat\tau_K - \hat\tau_0)^\top / \sigma_0$. -/
noncomputable def diffCovMatrix {K : ℕ} (γ : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ 1 + if i = j then (γ i)⁻¹ else 0

theorem diffCovMatrix_def {K : ℕ} (γ : Fin K → ℝ) :
    diffCovMatrix γ = Matrix.of fun i j ↦ 1 + if i = j then (γ i)⁻¹ else 0 := by rfl

/-- $\bm{V}$ is symmetric (Hermitian over $\mathbb{R}$). -/
theorem isHermitian_diffCovMatrix {K : ℕ} (γ : Fin K → ℝ) :
    (diffCovMatrix γ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, diffCovMatrix, Matrix.of_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Quadratic form identity $x^\top \bm{V} x = (\sum_i x_i)^2 + \sum_i \gamma_i^{-1} x_i^2$. -/
theorem dotProduct_diffCovMatrix_mulVec {K : ℕ} (γ : Fin K → ℝ) (x : Fin K → ℝ) :
    x ⬝ᵥ (diffCovMatrix γ).mulVec x =
      (∑ i : Fin K, x i) ^ 2 + ∑ i : Fin K, (γ i)⁻¹ * (x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, diffCovMatrix, Matrix.of_apply]
  have h1 : ∀ i : Fin K, ∑ j : Fin K, (1 + if i = j then (γ i)⁻¹ else 0) * x j =
      (∑ j : Fin K, x j) + (γ i)⁻¹ * x i := fun i ↦ by
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib, ite_mul, zero_mul]; simp
  simp_rw [h1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sq]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- $\bm{V}$ is positive definite whenever $\gamma_j > 0$ for all $j$. -/
theorem posDef_diffCovMatrix {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) :
    (diffCovMatrix γ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_diffCovMatrix γ, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_diffCovMatrix_mulVec]
  rcases Function.ne_iff.mp hx with ⟨i₀, hi₀⟩
  have hterm : 0 < (γ i₀)⁻¹ * (x i₀) ^ 2 := by
    have := hγ i₀; have := sq_pos_of_ne_zero hi₀; positivity
  have hsum : (γ i₀)⁻¹ * (x i₀) ^ 2 ≤ ∑ i : Fin K, (γ i)⁻¹ * (x i) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin K ↦ (γ i)⁻¹ * (x i) ^ 2)
      (fun i _ ↦ by have := hγ i; positivity) (Finset.mem_univ i₀)
  linarith [sq_nonneg (∑ i : Fin K, x i)]

/-- Canonical joint Gaussian law of independent $\hat\tau_0 \sim N(\tau, \sigma_0^2)$ and
$\hat\tau_j \sim N(\tau + \Delta_j, \sigma_j^2)$ ($j = 1, \dots, K$), valued in
$\mathbb{R} \times \mathbb{R}^K$ (`EuclideanSpace ℝ (Fin K)`), corresponding to
Assumption `ass:normal_multi_data`. -/
noncomputable def multiDataLaw {K : ℕ} (τ σ₀ : ℝ) (Δ σ : Fin K → ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin K)) :=
  (gaussianReal τ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).prod
    ((Measure.pi fun j : Fin K ↦ gaussianReal (τ + Δ j) ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩).map
      (WithLp.toLp 2))

theorem multiDataLaw_def {K : ℕ} (τ σ₀ : ℝ) (Δ σ : Fin K → ℝ) :
    multiDataLaw τ σ₀ Δ σ =
      (gaussianReal τ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).prod
        ((Measure.pi fun j : Fin K ↦ gaussianReal (τ + Δ j) ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩).map
          (WithLp.toLp 2)) := by rfl

/-- `1 + \|\bm{\gamma}\|_1 > 0` whenever $\gamma_j > 0$ for all $j$. -/
theorem one_add_gammaL1_pos {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ j, 0 ≤ γ j) :
    0 < 1 + gammaL1 γ := by
  rw [gammaL1_eq_sum hγ]
  have : 0 ≤ ∑ j : Fin K, γ j := Finset.sum_nonneg fun j _ ↦ hγ j
  linarith

/-- `multiDataLaw` is a probability measure. -/
instance isProbabilityMeasure_multiDataLaw {K : ℕ} (τ σ₀ : ℝ) (Δ σ : Fin K → ℝ) :
    IsProbabilityMeasure (multiDataLaw τ σ₀ Δ σ) := by
  unfold multiDataLaw
  have : IsProbabilityMeasure (gaussianReal τ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have : ∀ j : Fin K, IsProbabilityMeasure (gaussianReal (τ + Δ j) ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) :=
    fun j ↦ instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure
      (Measure.pi fun j : Fin K ↦ gaussianReal (τ + Δ j) ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) :=
    Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure
      ((Measure.pi fun j : Fin K ↦ gaussianReal (τ + Δ j) ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩).map
        (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).mpr
      inferInstance
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Uniform bias-aware confidence interval coverage condition for multiple estimators
(Definition `def:CI_multi_data`, equation `eq:coverage_multi_data`). -/
def IsValidMultiDataCI {K : ℕ} (τ σ₀ : ℝ) (σ b : Fin K → ℝ) (ζ : ℝ)
    (est : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (I : (Fin K → ℝ) → ℝ → ℝ → EuclideanSpace ℝ (Fin K) → Set ℝ) : Prop :=
  1 - ζ ≤ sInf {p : ℝ | ∃ Δ : Fin K → ℝ, (∀ j, |Δ j / σ₀| ≤ b j) ∧
    p = (multiDataLaw τ σ₀ Δ σ).real
      {x : ℝ × EuclideanSpace ℝ (Fin K) | est x.1 x.2 - τ ∈ I b ζ x.1 x.2}}

theorem IsValidMultiDataCI_def {K : ℕ} (τ σ₀ : ℝ) (σ b : Fin K → ℝ) (ζ : ℝ)
    (est : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (I : (Fin K → ℝ) → ℝ → ℝ → EuclideanSpace ℝ (Fin K) → Set ℝ) :
    IsValidMultiDataCI τ σ₀ σ b ζ est I =
      (1 - ζ ≤ sInf {p : ℝ | ∃ Δ : Fin K → ℝ, (∀ j, |Δ j / σ₀| ≤ b j) ∧
        p = (multiDataLaw τ σ₀ Δ σ).real
          {x : ℝ × EuclideanSpace ℝ (Fin K) | est x.1 x.2 - τ ∈ I b ζ x.1 x.2}}) := by rfl

/-- Monotonicity conditions on $\mathcal{I}(\bm{b}, \zeta)$ for multiple estimators
(Assumption `asp:monotonicity_multi_data`). -/
def IsMonotoneMultiDataCI {K : ℕ}
    (I : (Fin K → ℝ) → ℝ → ℝ → EuclideanSpace ℝ (Fin K) → Set ℝ) : Prop :=
  (∀ t₀ t ζ b b', (∀ j, 0 ≤ b j) → (∀ j, b j ≤ b' j) → I b ζ t₀ t ⊆ I b' ζ t₀ t) ∧
  (∀ t₀ t b ζ ζ', 0 < ζ' → ζ' ≤ ζ → ζ < 1 → I b ζ t₀ t ⊆ I b ζ' t₀ t)

/-- Critical boundary b-value $\bm{b}^*(\zeta) = \partial \{\bm{b} \ge \bm{0} :
0 \in \hat\tau - \mathcal{I}(\bm{b}, \zeta)\}$ in $\mathbb{R}^K$
(Definition `def:b_multi_data`, equation `eq:b_multi_data`). -/
def multiDataBValue {K : ℕ} (ζ : ℝ)
    (est : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (I : (Fin K → ℝ) → ℝ → ℝ → EuclideanSpace ℝ (Fin K) → Set ℝ)
    (t₀ : ℝ) (t : EuclideanSpace ℝ (Fin K)) : Set (Fin K → ℝ) :=
  frontier {b : Fin K → ℝ | (∀ j, 0 ≤ b j) ∧ est t₀ t ∈ I b ζ t₀ t}

theorem multiDataBValue_def {K : ℕ} (ζ : ℝ)
    (est : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (I : (Fin K → ℝ) → ℝ → ℝ → EuclideanSpace ℝ (Fin K) → Set ℝ)
    (t₀ : ℝ) (t : EuclideanSpace ℝ (Fin K)) :
    multiDataBValue ζ est I t₀ t =
      frontier {b : Fin K → ℝ | (∀ j, 0 ≤ b j) ∧ est t₀ t ∈ I b ζ t₀ t} := by rfl

/-- Multiple-estimator precision-weighted point estimator $\hat\tau_{\rm PW}$
(`sec:data_fusion`). -/
noncomputable def multiDataPWEstimator {K : ℕ} (t₀ : ℝ) (t : EuclideanSpace ℝ (Fin K))
    (γ : Fin K → ℝ) : ℝ :=
  t₀ + ∑ j : Fin K, γ j / (1 + gammaL1 γ) * (t j - t₀)

theorem multiDataPWEstimator_def {K : ℕ} (t₀ : ℝ) (t : EuclideanSpace ℝ (Fin K))
    (γ : Fin K → ℝ) :
    multiDataPWEstimator t₀ t γ =
      t₀ + ∑ j : Fin K, γ j / (1 + gammaL1 γ) * (t j - t₀) := by rfl

/-- Multiple-estimator pretest point estimator $\hat\tau_{\rm PT}$ (`sec:data_fusion`). -/
noncomputable def multiDataPTEstimator {K : ℕ} (t₀ : ℝ) (t : EuclideanSpace ℝ (Fin K))
    (σ₀ : ℝ) (γ : Fin K → ℝ) (α : ℝ) : ℝ :=
  t₀ + ∑ j : Fin K,
    if |t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)
    then γ j / (1 + gammaL1 γ) * (t j - t₀)
    else 0

theorem multiDataPTEstimator_def {K : ℕ} (t₀ : ℝ) (t : EuclideanSpace ℝ (Fin K))
    (σ₀ : ℝ) (γ : Fin K → ℝ) (α : ℝ) :
    multiDataPTEstimator t₀ t σ₀ γ α =
      t₀ + ∑ j : Fin K,
        if |t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)
        then γ j / (1 + gammaL1 γ) * (t j - t₀)
        else 0 := by rfl

/-- Multiple-estimator soft-thresholding point estimator $\hat\tau_{\rm ST}$
(`sec:data_fusion`). -/
noncomputable def multiDataSTEstimator {K : ℕ} (t₀ : ℝ) (t : EuclideanSpace ℝ (Fin K))
    (σ₀ : ℝ) (γ : Fin K → ℝ) (α : ℝ) : ℝ :=
  t₀ + ∑ j : Fin K, γ j / (1 + gammaL1 γ) *
    if |t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)
    then t j - t₀
    else √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2) * SignType.sign (t j - t₀)

theorem multiDataSTEstimator_def {K : ℕ} (t₀ : ℝ) (t : EuclideanSpace ℝ (Fin K))
    (σ₀ : ℝ) (γ : Fin K → ℝ) (α : ℝ) :
    multiDataSTEstimator t₀ t σ₀ γ α =
      t₀ + ∑ j : Fin K, γ j / (1 + gammaL1 γ) *
        if |t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)
        then t j - t₀
        else √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2) *
          SignType.sign (t j - t₀) := by rfl

/-- Alternative weighted-average form of $\hat\tau_{\rm PW}$ (`sec:data_fusion`). -/
theorem multiDataPWEstimator_eq_weighted_avg {K : ℕ} {σ₀ : ℝ} {σ : Fin K → ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (t₀ : ℝ) (t : EuclideanSpace ℝ (Fin K)) :
    multiDataPWEstimator t₀ t (gammaVec σ₀ σ) =
      (σ₀ ^ 2)⁻¹ / ((σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹) * t₀ +
        ∑ j : Fin K, ((σ j) ^ 2)⁻¹ / ((σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹) * t j := by
  have hγpos : ∀ j, 0 < gammaVec σ₀ σ j := gammaVec_pos h₀ hσ
  have hL1 : gammaL1 (gammaVec σ₀ σ) = ∑ j : Fin K, gammaVec σ₀ σ j :=
    gammaL1_eq_sum fun j ↦ (hγpos j).le
  have hden2 : 0 < (σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹ := by
    have h1 : 0 < (σ₀ ^ 2)⁻¹ := by positivity
    have h2 : 0 ≤ ∑ l : Fin K, ((σ l) ^ 2)⁻¹ :=
      Finset.sum_nonneg fun l _ ↦ by have := hσ l; positivity
    linarith
  have hscale : 1 + ∑ l : Fin K, gammaVec σ₀ σ l =
      σ₀ ^ 2 * ((σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ (by positivity), Finset.mul_sum]
    congr 1
  have hcoeff : ∀ j : Fin K,
      gammaVec σ₀ σ j / (1 + ∑ l : Fin K, gammaVec σ₀ σ l) =
        ((σ j) ^ 2)⁻¹ / ((σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹) := fun j ↦ by
    rw [hscale, gammaVec]
    have hσ0ne : σ₀ ^ 2 ≠ 0 := by positivity
    have hσjne : σ j ^ 2 ≠ 0 := by have := hσ j; positivity
    field_simp [hσ0ne, hσjne, hden2.ne']
  rw [multiDataPWEstimator, hL1]
  simp_rw [hcoeff, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum_coeff : 1 - ∑ j : Fin K, ((σ j) ^ 2)⁻¹ / ((σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹) =
      (σ₀ ^ 2)⁻¹ / ((σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹) := by
    rw [← Finset.sum_div]; field_simp [hden2.ne']; ring
  calc
    t₀ + (∑ x : Fin K, ((σ x) ^ 2)⁻¹ / ((σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹) * t x -
        (∑ i : Fin K, ((σ i) ^ 2)⁻¹ / ((σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹)) * t₀)
      = (1 - ∑ i : Fin K, ((σ i) ^ 2)⁻¹ / ((σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹)) * t₀ +
          ∑ x : Fin K, ((σ x) ^ 2)⁻¹ / ((σ₀ ^ 2)⁻¹ + ∑ l : Fin K, ((σ l) ^ 2)⁻¹) * t x := by ring
    _ = _ := by rw [hsum_coeff]

/-- Key identity $\sqrt{1 + \gamma_0^{-1}} \sigma_0 = \sqrt{\sigma_0^2 + \sigma_1^2}$. -/
private theorem sqrt_one_add_inv_gamma_mul {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    √(1 + (varianceRatio σ₀ σ₁)⁻¹) * σ₀ = diffStd σ₀ σ₁ := by
  rw [diffStd_eq_mul_sqrt h₀ h₁, mul_comm]
  have hγ : 0 < varianceRatio σ₀ σ₁ := varianceRatio_pos h₀ h₁
  congr 2; field_simp [hγ.ne']; ring

/-- For $K = 1$, `multiDataPWEstimator` reduces to `pwEstimator` (`sec:data_fusion`). -/
theorem multiDataPWEstimator_one {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (t₀ t₁ : ℝ) :
    multiDataPWEstimator t₀ (WithLp.toLp 2 ![t₁]) (gammaVec σ₀ ![σ₁]) =
      pwEstimator t₀ t₁ σ₀ σ₁ := by
  have hγ : 0 < σ₀ ^ 2 / σ₁ ^ 2 := by positivity
  rw [multiDataPWEstimator_def, pwEstimator_def, gammaL1_def, gammaVec_def, varianceRatio_def]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, abs_of_pos hγ]

/-- For $K = 1$, `multiDataPTEstimator` reduces to `ptEstimator` (`sec:data_fusion`). -/
theorem multiDataPTEstimator_one {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (t₀ t₁ α : ℝ) :
    multiDataPTEstimator t₀ (WithLp.toLp 2 ![t₁]) σ₀ (gammaVec σ₀ ![σ₁]) α =
      ptEstimator t₀ t₁ σ₀ σ₁ α := by
  have hγ : 0 < varianceRatio σ₀ σ₁ := varianceRatio_pos h₀ h₁
  have hth : √(1 + (varianceRatio σ₀ σ₁)⁻¹) * σ₀ = diffStd σ₀ σ₁ :=
    sqrt_one_add_inv_gamma_mul h₀ h₁
  rw [multiDataPTEstimator_def, ptEstimator_def, gammaL1_def, gammaVec_def]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, ← varianceRatio_def, hth, abs_of_pos hγ]

/-- For $K = 1$, `multiDataSTEstimator` reduces to `stEstimator` (`sec:data_fusion`). -/
theorem multiDataSTEstimator_one {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (t₀ t₁ α : ℝ) :
    multiDataSTEstimator t₀ (WithLp.toLp 2 ![t₁]) σ₀ (gammaVec σ₀ ![σ₁]) α =
      stEstimator t₀ t₁ σ₀ σ₁ α := by
  have hγ : 0 < varianceRatio σ₀ σ₁ := varianceRatio_pos h₀ h₁
  have hth : √(1 + (varianceRatio σ₀ σ₁)⁻¹) * σ₀ = diffStd σ₀ σ₁ :=
    sqrt_one_add_inv_gamma_mul h₀ h₁
  rw [multiDataSTEstimator_def, stEstimator_def, gammaL1_def, gammaVec_def]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, ← varianceRatio_def, hth, abs_of_pos hγ]
  split_ifs <;> ring

/-! ### Orthogonal Gaussian Decomposition (Section 5) -/

/-- Under `multiDataLaw`, the standardized precision-weighted error and the standardized
difference vector $(\hat\tau_1 - \hat\tau_0, \dots, \hat\tau_K - \hat\tau_0)^\top / \sigma_0$
are independent, with laws
$N(\frac{\sum_j \gamma_j (\Delta_j/\sigma_0)}{\sqrt{1 + \|\bm{\gamma}\|_1}}, 1)$ and
$N(\bm{\Delta}/\sigma_0, \bm{V})$. -/
theorem hasLaw_multiDataStdPW_diff {K : ℕ} {τ σ₀ : ℝ} {Δ σ : Fin K → ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) :
    HasLaw
      (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦
        (√(1 + gammaL1 (gammaVec σ₀ σ)) / σ₀ * (multiDataPWEstimator p.1 p.2 (gammaVec σ₀ σ) - τ),
          WithLp.toLp 2 fun j : Fin K ↦ (p.2 j - p.1) / σ₀))
      ((gaussianReal
          ((∑ j : Fin K, gammaVec σ₀ σ j * (Δ j / σ₀)) / √(1 + gammaL1 (gammaVec σ₀ σ))) 1).prod
        (multivariateGaussian (WithLp.toLp 2 fun j : Fin K ↦ Δ j / σ₀)
          (diffCovMatrix (gammaVec σ₀ σ))))
      (multiDataLaw τ σ₀ Δ σ) := by
  classical
  set γ := gammaVec σ₀ σ
  have hγpos : ∀ j, 0 < γ j := gammaVec_pos h₀ hσ
  have hL1 : gammaL1 γ = ∑ j : Fin K, γ j := gammaL1_eq_sum fun j ↦ (hγpos j).le
  set G : ℝ := 1 + ∑ j : Fin K, γ j
  have hGpos : 0 < G := by
    have : 0 ≤ ∑ j : Fin K, γ j := Finset.sum_nonneg fun j _ ↦ (hγpos j).le; linarith
  have hsqG : √G ^ 2 = G := Real.sq_sqrt hGpos.le
  have hsqG_pos : 0 < √G := Real.sqrt_pos.mpr hGpos
  -- Step 1: Identify `multiDataLaw` as the image of `N(0, I)` on `Option (Fin K)`.
  let stdM : Measure (EuclideanSpace ℝ (Option (Fin K))) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Option (Fin K))) 1
  let Φ : EuclideanSpace ℝ (Option (Fin K)) → ℝ × EuclideanSpace ℝ (Fin K) := fun z ↦
    (τ + σ₀ * z none, WithLp.toLp 2 fun j ↦ τ + Δ j + σ j * z (some j))
  have hΦ_meas : Measurable Φ := by
    refine (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Option (Fin K)) ↦
      τ + σ₀ * z none).prodMk ?_
    exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun j ↦ by fun_prop)
  have hΦ_law : stdM.map Φ = multiDataLaw τ σ₀ Δ σ := by
    let eOpt := MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin K) ↦ ℝ)
    have hpi_opt :
        ((Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)).prod
          (gaussianReal 0 1)).map eOpt.symm =
          Measure.pi fun _ : Option (Fin K) ↦ (gaussianReal 0 1 : Measure ℝ) :=
      Measure.pi_map_piOptionEquivProd (fun _ : Option (Fin K) ↦ (gaussianReal 0 1 : Measure ℝ))
    have hstd_eq : stdM =
        (Measure.pi fun _ : Option (Fin K) ↦ (gaussianReal 0 1 : Measure ℝ)).map
          (WithLp.toLp 2) := by
      simpa [stdM] using
        TauCeti.Probability.multivariateGaussian_one_eq_map_pi
          (0 : EuclideanSpace ℝ (Option (Fin K)))
    let Ψ : (Fin K → ℝ) × ℝ → ℝ × EuclideanSpace ℝ (Fin K) := fun q ↦
      (τ + σ₀ * q.2, WithLp.toLp 2 fun j ↦ τ + Δ j + σ j * q.1 j)
    have hcomp : Φ ∘ (WithLp.toLp 2) ∘ eOpt.symm = Ψ := by
      funext ⟨v, x⟩; ext <;> rfl
    rw [hstd_eq, ← hpi_opt, Measure.map_map (WithLp.measurable_toLp 2 _) eOpt.symm.measurable,
      Measure.map_map hΦ_meas ((WithLp.measurable_toLp 2 _).comp eOpt.symm.measurable)]
    change (((Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)).prod
        (gaussianReal 0 1)).map (Φ ∘ (WithLp.toLp 2) ∘ eOpt.symm)) = _
    rw [hcomp]
    let g₂ : (Fin K → ℝ) → Fin K → ℝ := fun v j ↦ τ + Δ j + σ j * v j
    have hg₂_meas : Measurable g₂ :=
      Measurable.of_eval fun j ↦
        measurable_const.add (measurable_const.mul (measurable_pi_apply j))
    let f₂ : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K) := (WithLp.toLp 2) ∘ g₂
    have hf₂_meas : Measurable f₂ := (WithLp.measurable_toLp 2 _).comp hg₂_meas
    have hΨ_swap : Ψ = Prod.map (fun x ↦ τ + σ₀ * x) f₂ ∘ Prod.swap := rfl
    rw [hΨ_swap, ← Measure.map_map ((by fun_prop : Measurable fun x : ℝ ↦ τ + σ₀ * x).prodMap
        hf₂_meas) measurable_swap, Measure.prod_swap,
      ← Measure.map_prod_map _ _ (by fun_prop) hf₂_meas]
    unfold multiDataLaw
    congr 1
    · rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp only [mul_zero, add_zero, mul_one]; rfl
    · rw [show f₂ = (WithLp.toLp 2) ∘ g₂ from rfl,
        ← Measure.map_map (WithLp.measurable_toLp 2 _) hg₂_meas]
      congr 1
      have hpi_g₂ :
          (Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)).map
            (fun (v : Fin K → ℝ) (j : Fin K) ↦ τ + Δ j + σ j * v j) =
            Measure.pi fun j : Fin K ↦ (gaussianReal 0 1).map (fun x ↦ τ + Δ j + σ j * x) :=
        Measure.pi_map_pi (fun j ↦ (by fun_prop : Measurable fun x : ℝ ↦ τ + Δ j + σ j * x)
          |>.aemeasurable)
      change (Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)).map
        (fun (v : Fin K → ℝ) (j : Fin K) ↦ τ + Δ j + σ j * v j) = _
      rw [hpi_g₂]
      congr 1; funext j
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp only [mul_zero, add_zero, mul_one]; rfl
  -- Step 2: Compose `T` with `Φ` to obtain an affine map on `Option (Fin K)`.
  let T : ℝ × EuclideanSpace ℝ (Fin K) → ℝ × EuclideanSpace ℝ (Fin K) := fun p ↦
    (√(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator p.1 p.2 γ - τ),
      WithLp.toLp 2 fun j : Fin K ↦ (p.2 j - p.1) / σ₀)
  have hT_meas : Measurable T := by
    refine Measurable.prodMk ?_ ?_
    · unfold multiDataPWEstimator
      refine measurable_const.mul ((measurable_fst.add ?_).sub measurable_const)
      exact Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((((EuclideanSpace.proj j).continuous.measurable).comp
          measurable_snd).sub measurable_fst)
    · exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun j ↦
        ((((EuclideanSpace.proj j).continuous.measurable).comp measurable_snd).sub
          measurable_fst).div_const _)
  refine ⟨hT_meas.aemeasurable, ?_⟩
  rw [← hΦ_law, Measure.map_map hT_meas hΦ_meas]
  let A : Matrix (Option (Fin K)) (Option (Fin K)) ℝ := Matrix.of fun o₁ o₂ ↦
    match o₁, o₂ with
    | none, none => 1 / √G
    | none, some j => √(γ j) / √G
    | some i, none => -1
    | some i, some j => if i = j then (√(γ j))⁻¹ else 0
  let μ₁ : ℝ := (∑ j : Fin K, γ j * (Δ j / σ₀)) / √G
  let μ₂ : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun j ↦ Δ j / σ₀
  let c : EuclideanSpace ℝ (Option (Fin K)) := WithLp.toLp 2 fun
    | none => μ₁
    | some j => Δ j / σ₀
  have hσ_div : ∀ j : Fin K, σ j / σ₀ = (√(γ j))⁻¹ := fun j ↦ by
    have hσj : 0 < σ j := hσ j
    have hγj : γ j = (σ₀ / σ j) ^ 2 := by unfold γ gammaVec; rw [div_pow]
    rw [hγj, Real.sqrt_sq (by positivity), inv_div]
  have hγ_mul_σ : ∀ j : Fin K, γ j * (σ j / σ₀) = √(γ j) := fun j ↦ by
    rw [hσ_div j]
    have hγj : 0 < γ j := hγpos j
    have hsq : √(γ j) ^ 2 = γ j := Real.sq_sqrt hγj.le
    have hne : √(γ j) ≠ 0 := (Real.sqrt_pos.mpr hγj).ne'
    field_simp [hne]; rw [hsq]
  let optionToProd : EuclideanSpace ℝ (Option (Fin K)) → ℝ × EuclideanSpace ℝ (Fin K) :=
    fun x ↦ (x none, WithLp.toLp 2 fun j ↦ x (some j))
  have hopt_meas : Measurable optionToProd :=
    ((EuclideanSpace.proj (none : Option (Fin K))).continuous.measurable).prodMk
      ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun j ↦
        (EuclideanSpace.proj (some j)).continuous.measurable))
  have hcomp_aff : T ∘ Φ = optionToProd ∘ (fun z ↦ A.toEuclideanLin z + c) := by
    funext z; ext
    · simp only [Function.comp_apply, T, Φ, optionToProd, multiDataPWEstimator, hL1, c, μ₁]
      change √G / σ₀ * (τ + σ₀ * z none + ∑ j : Fin K, γ j / G *
          (τ + Δ j + σ j * z (some j) - (τ + σ₀ * z none)) - τ) =
        (A.toEuclideanLin z) none + (∑ j : Fin K, γ j * (Δ j / σ₀)) / √G
      have hAz : (A.toEuclideanLin z) none =
          1 / √G * z none + ∑ j : Fin K, √(γ j) / √G * z (some j) := by
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, A, Fintype.sum_option]
      rw [hAz]
      have hterm : ∀ j : Fin K, γ j / G * (τ + Δ j + σ j * z (some j) - (τ + σ₀ * z none)) =
          γ j / G * Δ j + γ j / G * (σ j * z (some j)) - γ j / G * (σ₀ * z none) :=
        fun j ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hsum_z0 : ∑ x : Fin K, γ x / G * (σ₀ * z none) =
          (∑ x : Fin K, γ x) / G * (σ₀ * z none) := by
        rw [← Finset.sum_mul, Finset.sum_div]
      rw [hsum_z0]
      have hcoeff0 : σ₀ * z none - (∑ x : Fin K, γ x) / G * (σ₀ * z none) =
          (1 / G) * (σ₀ * z none) := by
        have : 1 - (∑ x : Fin K, γ x) / G = 1 / G := by
          field_simp [hGpos.ne']; dsimp only [G]; ring
        calc
          σ₀ * z none - (∑ x : Fin K, γ x) / G * (σ₀ * z none)
            = (1 - (∑ x : Fin K, γ x) / G) * (σ₀ * z none) := by ring
          _ = 1 / G * (σ₀ * z none) := by rw [this]
      have hsimp_inner :
          τ + σ₀ * z none + (∑ x : Fin K, γ x / G * Δ x +
            ∑ x : Fin K, γ x / G * (σ x * z (some x)) -
            (∑ x : Fin K, γ x) / G * (σ₀ * z none)) - τ =
          1 / G * (σ₀ * z none) + ∑ x : Fin K, γ x / G * Δ x +
            ∑ x : Fin K, γ x / G * (σ x * z (some x)) := by linarith [hcoeff0]
      rw [hsimp_inner, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hpart0 : √G / σ₀ * (1 / G * (σ₀ * z none)) = 1 / √G * z none := by
        field_simp [h₀.ne', hGpos.ne', hsqG_pos.ne']; rw [hsqG]
      have hpart1 : ∑ x : Fin K, √G / σ₀ * (γ x / G * Δ x) =
          (∑ x : Fin K, γ x * (Δ x / σ₀)) / √G := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [h₀.ne', hGpos.ne', hsqG_pos.ne']; rw [hsqG]; ring
      have hpart2 : ∑ x : Fin K, √G / σ₀ * (γ x / G * (σ x * z (some x))) =
          ∑ x : Fin K, √(γ x) / √G * z (some x) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : √G / σ₀ * (γ j / G * (σ j * z (some j))) =
            (√G / G) * (γ j * (σ j / σ₀)) * z (some j) := by ring
        rw [h1, hγ_mul_σ j]; field_simp [hGpos.ne', hsqG_pos.ne']; rw [hsqG]
      rw [hpart0, hpart1, hpart2]; ring
    · rename_i j
      change (τ + Δ j + σ j * z (some j) - (τ + σ₀ * z none)) / σ₀ =
        (A.toEuclideanLin z) (some j) + Δ j / σ₀
      have hAz : (A.toEuclideanLin z) (some j) = -z none + (√(γ j))⁻¹ * z (some j) := by
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, A, Fintype.sum_option]
      rw [hAz, ← hσ_div j]; field_simp [h₀.ne']; ring
  rw [hcomp_aff, ← Measure.map_map hopt_meas (by fun_prop)]
  -- Step 3: Compute `A * 1 * Aᵀ` and apply `map_affine_multivariateGaussian`.
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Option (Fin K))) (Matrix.PosSemidef.one) A c
  simp only [map_zero, zero_add, Matrix.mul_one] at haff
  rw [haff]
  let S : Matrix (Option (Fin K)) (Option (Fin K)) ℝ := Matrix.of fun o₁ o₂ ↦
    match o₁, o₂ with
    | none, none => 1
    | none, some _ => 0
    | some _, none => 0
    | some i, some j => diffCovMatrix γ i j
  have hAA : A * Aᵀ = S := by
    ext o₁ o₂
    cases o₁ with
    | none =>
      cases o₂ with
      | none =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, A, S,
          Matrix.of_apply]
        have hsq_j : ∀ j : Fin K, √(γ j) / √G * (√(γ j) / √G) = γ j / G := fun j ↦ by
          rw [div_mul_div_comm, Real.mul_self_sqrt (hγpos j).le, Real.mul_self_sqrt hGpos.le]
        simp_rw [hsq_j]
        rw [← Finset.sum_div, div_mul_div_comm, one_mul, Real.mul_self_sqrt hGpos.le, ← add_div]
        exact div_self hGpos.ne'
      | some j =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, A, S,
          Matrix.of_apply]
        have hsum : ∑ k : Fin K, √(γ k) / √G * (if j = k then (√(γ k))⁻¹ else 0) = 1 / √G := by
          simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          have hne : √(γ j) ≠ 0 := (Real.sqrt_pos.mpr (hγpos j)).ne'
          field_simp [hne, hsqG_pos.ne']
        rw [hsum]; ring
    | some i =>
      cases o₂ with
      | none =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, A, S,
          Matrix.of_apply]
        have hsum : ∑ k : Fin K, (if i = k then (√(γ k))⁻¹ else 0) * (√(γ k) / √G) = 1 / √G := by
          simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          have hne : √(γ i) ≠ 0 := (Real.sqrt_pos.mpr (hγpos i)).ne'
          field_simp [hne, hsqG_pos.ne']
        rw [hsum]; ring
      | some j =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, A, S,
          Matrix.of_apply, diffCovMatrix]
        have hsum : ∑ k : Fin K,
            (if i = k then (√(γ k))⁻¹ else 0) * (if j = k then (√(γ k))⁻¹ else 0) =
            if i = j then (γ i)⁻¹ else 0 := by
          simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          by_cases hij : i = j
          · subst hij; simp only [ite_true]
            rw [← mul_inv, Real.mul_self_sqrt (hγpos i).le]
          · simp [hij, Ne.symm hij]
        rw [hsum]; ring
  rw [hAA]
  -- Step 4: Block-diagonal covariance splits into independent product measure.
  have hS_psd : S.PosSemidef := by
    rw [← hAA]
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Option (Fin K)) (R := ℝ)).mul_mul_conjTranspose_same A
  let B₁ : Matrix Unit (Option (Fin K)) ℝ := Matrix.of fun _ o ↦
    match o with | none => 1 | some _ => 0
  let B₂ : Matrix (Fin K) (Option (Fin K)) ℝ := Matrix.of fun i o ↦
    match o with | none => 0 | some j => if i = j then 1 else 0
  have hcross : B₁ * S * B₂ᵀ = 0 := by
    ext _ j; simp [Matrix.mul_apply, Fintype.sum_option, B₁, B₂, S]
  have hindB : IndepFun (fun x : EuclideanSpace ℝ (Option (Fin K)) ↦ B₁.toEuclideanLin x)
      (fun x : EuclideanSpace ℝ (Option (Fin K)) ↦ B₂.toEuclideanLin x)
      (multivariateGaussian c S) :=
    (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff c hS_psd B₁ B₂).mpr hcross
  have hB₁_eq : ∀ x : EuclideanSpace ℝ (Option (Fin K)), (B₁.toEuclideanLin x) () = x none :=
    fun x ↦ by simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_option, B₁]
  have hB₂_eq : ∀ x : EuclideanSpace ℝ (Option (Fin K)),
      B₂.toEuclideanLin x = WithLp.toLp 2 fun j ↦ x (some j) := fun x ↦ by
    ext j; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_option, B₂]
  have hind : IndepFun (fun x : EuclideanSpace ℝ (Option (Fin K)) ↦ x none)
      (fun x : EuclideanSpace ℝ (Option (Fin K)) ↦ WithLp.toLp 2 fun j ↦ x (some j))
      (multivariateGaussian c S) := by
    have hcomp1 := hindB.comp (EuclideanSpace.proj ()).continuous.measurable measurable_id
    convert hcomp1 using 1
    · funext x; exact (hB₁_eq x).symm
    · funext x; exact (hB₂_eq x).symm
  have hlaw1 : HasLaw (fun x : EuclideanSpace ℝ (Option (Fin K)) ↦ x none)
      (gaussianReal μ₁ 1) (multivariateGaussian c S) := by
    have h1 := measurePreserving_eval_multivariateGaussian (μ := c) (i := none) hS_psd
    refine ⟨(EuclideanSpace.proj (none : Option (Fin K))).continuous.measurable.aemeasurable, ?_⟩
    simpa [c, S, μ₁, hL1] using h1.map_eq
  have hlaw2 : HasLaw
      (fun x : EuclideanSpace ℝ (Option (Fin K)) ↦ WithLp.toLp 2 fun j ↦ x (some j))
      (multivariateGaussian μ₂ (diffCovMatrix γ)) (multivariateGaussian c S) := by
    refine ⟨((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun j ↦
      (EuclideanSpace.proj (some j)).continuous.measurable)).aemeasurable, ?_⟩
    have h2 := TauCeti.Probability.map_comp_multivariateGaussian c hS_psd
      (fun j : Fin K ↦ some j)
    have hsub : S.submatrix (fun j : Fin K ↦ some j) (fun j : Fin K ↦ some j) =
        diffCovMatrix γ := by ext i j; rfl
    have hmean : (WithLp.toLp 2 fun j : Fin K ↦ c (some j)) = μ₂ := by ext j; rfl
    rw [hsub, hmean] at h2; exact h2
  have hprod := (indepFun_iff_hasLaw_prodMk_prod hlaw1 hlaw2).mp hind
  simpa only [optionToProd, μ₁, μ₂, G, hL1] using hprod.map_eq

/-! ### Theorem `prop:L_PW_multi`: Precision-Weighted Confidence Interval -/

/-- The critical value $\hat{L}_{\rm PW}(\bm{b}, \zeta, \bm{\gamma})$ solving
$\Phi(L - \frac{\langle \bm{\gamma}, \bm{b} \rangle}{\sqrt{1 + \|\bm{\gamma}\|_1}}) -
\Phi(-L - \frac{\langle \bm{\gamma}, \bm{b} \rangle}{\sqrt{1 + \|\bm{\gamma}\|_1}}) = 1 - \zeta$,
represented canonically via the folded normal quantile (Theorem `prop:L_PW_multi`). -/
noncomputable def multiDataPWHalfLength {K : ℕ} (b γ : Fin K → ℝ) (ζ : ℝ) : ℝ :=
  (TauCeti.Probability.foldedNormalMeasure
    ((∑ j : Fin K, γ j * b j) / √(1 + gammaL1 γ)) 1).quantile (1 - ζ)

theorem multiDataPWHalfLength_def {K : ℕ} (b γ : Fin K → ℝ) (ζ : ℝ) :
    multiDataPWHalfLength b γ ζ =
      (TauCeti.Probability.foldedNormalMeasure
        ((∑ j : Fin K, γ j * b j) / √(1 + gammaL1 γ)) 1).quantile (1 - ζ) := by rfl

/-- Exact coverage probability of the precision-weighted interval for any bias vector $\bm{\Delta}$
and half-length $L \ge 0$. -/
theorem measureReal_multiDataPWEstimator_eq {K : ℕ} {τ σ₀ : ℝ} {Δ σ : Fin K → ℝ} {L : ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (hL : 0 ≤ L) :
    (multiDataLaw τ σ₀ Δ σ).real
      {x : ℝ × EuclideanSpace ℝ (Fin K) |
        |multiDataPWEstimator x.1 x.2 (gammaVec σ₀ σ) - τ| ≤
          L * (1 + gammaL1 (gammaVec σ₀ σ)) ^ (-(1 : ℝ) / 2) * σ₀} =
      foldedNormalProb L
        ((∑ j : Fin K, gammaVec σ₀ σ j * (Δ j / σ₀)) /
          √(1 + gammaL1 (gammaVec σ₀ σ))) := by
  set γ := gammaVec σ₀ σ
  have hγpos : ∀ j, 0 < γ j := gammaVec_pos h₀ hσ
  have hGpos : 0 < 1 + gammaL1 γ := one_add_gammaL1_pos fun j ↦ (hγpos j).le
  have hsqG_pos : 0 < √(1 + gammaL1 γ) := Real.sqrt_pos.mpr hGpos
  have hrpow : (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) = (√(1 + gammaL1 γ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hGpos.le]; congr 1; ring
  have hlaw_pair := hasLaw_multiDataStdPW_diff (τ := τ) (Δ := Δ) h₀ hσ
  have hlaw_W : HasLaw
      (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦
        √(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator p.1 p.2 γ - τ))
      (gaussianReal ((∑ j : Fin K, γ j * (Δ j / σ₀)) / √(1 + gammaL1 γ)) 1)
      (multiDataLaw τ σ₀ Δ σ) := by
    have hfst : HasLaw (Prod.fst : ℝ × EuclideanSpace ℝ (Fin K) → ℝ)
        (gaussianReal ((∑ j : Fin K, γ j * (Δ j / σ₀)) / √(1 + gammaL1 γ)) 1)
        ((gaussianReal ((∑ j : Fin K, γ j * (Δ j / σ₀)) / √(1 + gammaL1 γ)) 1).prod
          (multivariateGaussian (WithLp.toLp 2 fun j : Fin K ↦ Δ j / σ₀) (diffCovMatrix γ))) :=
      ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
    exact hfst.comp hlaw_pair
  have hset : {x : ℝ × EuclideanSpace ℝ (Fin K) |
        |multiDataPWEstimator x.1 x.2 γ - τ| ≤ L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀} =
      (fun x : ℝ × EuclideanSpace ℝ (Fin K) ↦
        √(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator x.1 x.2 γ - τ)) ⁻¹'
          {w : ℝ | |w| ≤ L} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, abs_mul, abs_of_pos (div_pos hsqG_pos h₀), hrpow]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h (div_pos hsqG_pos h₀).le
      calc
        √(1 + gammaL1 γ) / σ₀ * |multiDataPWEstimator x.1 x.2 γ - τ|
          ≤ √(1 + gammaL1 γ) / σ₀ * (L * (√(1 + gammaL1 γ))⁻¹ * σ₀) := this
        _ = L := by field_simp [h₀.ne', hsqG_pos.ne']
    · intro h
      have hpos : 0 < (√(1 + gammaL1 γ))⁻¹ * σ₀ := by positivity
      have := mul_le_mul_of_nonneg_left h hpos.le
      calc
        |multiDataPWEstimator x.1 x.2 γ - τ|
          = (√(1 + gammaL1 γ))⁻¹ * σ₀ *
              (√(1 + gammaL1 γ) / σ₀ * |multiDataPWEstimator x.1 x.2 γ - τ|) := by
            field_simp [h₀.ne', hsqG_pos.ne']
        _ ≤ (√(1 + gammaL1 γ))⁻¹ * σ₀ * L := this
        _ = L * (√(1 + gammaL1 γ))⁻¹ * σ₀ := by ring
  rw [hset, Measure.real, ← Measure.map_apply_of_aemeasurable hlaw_W.aemeasurable
    (isClosed_le continuous_abs continuous_const).measurableSet, hlaw_W.map_eq]
  exact measureReal_abs_le_gaussianReal_one _ hL

/-- Worst-case coverage probability of $\hat\tau_{\rm PW}$ over $|\Delta_j / \sigma_0| \le b_j$
equals $H(L, \langle \bm{\gamma}, \bm{b} \rangle / \sqrt{1 + \|\bm{\gamma}\|_1})$. -/
theorem sInf_coverage_multiDataPW {K : ℕ} {τ σ₀ : ℝ} {σ b : Fin K → ℝ} {L : ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (hb : ∀ j, 0 ≤ b j) (hL : 0 ≤ L) :
    sInf {p : ℝ | ∃ Δ : Fin K → ℝ, (∀ j, |Δ j / σ₀| ≤ b j) ∧
      p = (multiDataLaw τ σ₀ Δ σ).real
        {x : ℝ × EuclideanSpace ℝ (Fin K) |
          |multiDataPWEstimator x.1 x.2 (gammaVec σ₀ σ) - τ| ≤
            L * (1 + gammaL1 (gammaVec σ₀ σ)) ^ (-(1 : ℝ) / 2) * σ₀}} =
      foldedNormalProb L
        ((∑ j : Fin K, gammaVec σ₀ σ j * b j) / √(1 + gammaL1 (gammaVec σ₀ σ))) := by
  set γ := gammaVec σ₀ σ
  have hγpos : ∀ j, 0 < γ j := gammaVec_pos h₀ hσ
  have hsqG_pos : 0 < √(1 + gammaL1 γ) :=
    Real.sqrt_pos.mpr (one_add_gammaL1_pos fun j ↦ (hγpos j).le)
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ?_
    · rintro p ⟨Δ, _, rfl⟩; exact measureReal_nonneg
    · refine ⟨fun j ↦ σ₀ * b j, fun j ↦ by
          rw [mul_div_cancel_left₀ _ h₀.ne', abs_of_nonneg (hb j)], ?_⟩
      rw [measureReal_multiDataPWEstimator_eq h₀ hσ hL]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_cancel_left₀ _ h₀.ne']
  · refine le_csInf ⟨_, fun _ ↦ 0, fun j ↦ by simp [hb j], rfl⟩ ?_
    rintro p ⟨Δ, hΔ, rfl⟩
    rw [measureReal_multiDataPWEstimator_eq h₀ hσ hL]
    refine foldedNormalProb_le_of_abs_le hL ?_
    have hnum : |∑ j : Fin K, γ j * (Δ j / σ₀)| ≤ ∑ j : Fin K, γ j * b j := calc
      |∑ j : Fin K, γ j * (Δ j / σ₀)|
        ≤ ∑ j : Fin K, |γ j * (Δ j / σ₀)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin K, γ j * |Δ j / σ₀| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_pos (hγpos j)]
      _ ≤ ∑ j : Fin K, γ j * b j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hΔ j) (hγpos j).le
    have hnonneg : 0 ≤ ∑ j : Fin K, γ j * b j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγpos j).le (hb j)
    rw [abs_div, abs_div, abs_of_pos hsqG_pos, abs_of_nonneg hnonneg]
    exact div_le_div_of_nonneg_right hnum hsqG_pos.le

/-- **Theorem `prop:L_PW_multi`** (`Combine.tex:916-924`): for $\zeta \in (0, 1)$, $\sigma_0 > 0$,
$\sigma_j > 0$, and $b_j \ge 0$, $\hat{L}_{\rm PW} > 0$ is the unique nonnegative solution to
$H(L, \langle \bm{\gamma}, \bm{b} \rangle / \sqrt{1 + \|\bm{\gamma}\|_1}) = 1 - \zeta$, and
$[\hat\tau_{\rm PW} - \hat{L}_{\rm PW}(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0,
  \hat\tau_{\rm PW} + \hat{L}_{\rm PW}(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0]$
is the shortest symmetric centered confidence interval satisfying `IsValidMultiDataCI`. -/
theorem thm_L_PW_multi {K : ℕ} {τ σ₀ ζ : ℝ} {σ b : Fin K → ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (hb : ∀ j, 0 ≤ b j)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    let γ := gammaVec σ₀ σ
    let Lhat := multiDataPWHalfLength b γ ζ
    let μb := (∑ j : Fin K, γ j * b j) / √(1 + gammaL1 γ)
    0 < Lhat ∧
    foldedNormalProb Lhat μb = 1 - ζ ∧
    (∀ L : ℝ, 0 ≤ L → foldedNormalProb L μb = 1 - ζ → L = Lhat) ∧
    IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataPWEstimator t₀ t γ)
      (fun b' ζ' _ _ ↦
        Icc (-(multiDataPWHalfLength b' γ ζ' * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
            (multiDataPWHalfLength b' γ ζ' * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)) ∧
    (∀ c : ℝ, 0 ≤ c →
      IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataPWEstimator t₀ t γ)
        (fun _ _ _ _ ↦ Icc (-c) c) →
      Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ ≤ c) := by
  intro γ Lhat μb
  have hu : 1 - ζ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpos : 0 < Lhat :=
    TauCeti.Probability.quantile_foldedNormalMeasure_pos one_pos hu
  have heq : foldedNormalProb Lhat μb = 1 - ζ := by
    rw [foldedNormalProb_eq_cdf hpos.le]
    exact TauCeti.Probability.cdf_quantile_foldedNormalMeasure one_pos hu
  have huniq : ∀ L : ℝ, 0 ≤ L → foldedNormalProb L μb = 1 - ζ → L = Lhat :=
    fun L _ hLeq ↦ (strictMono_foldedNormalProb_left μb).injective (hLeq.trans heq.symm)
  have hγpos : ∀ j, 0 < γ j := gammaVec_pos h₀ hσ
  have hGpos : 0 < 1 + gammaL1 γ := one_add_gammaL1_pos fun j ↦ (hγpos j).le
  have hscale_pos : 0 < (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ := by
    have : 0 < (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hGpos _; positivity
  have hvalid : IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataPWEstimator t₀ t γ)
      (fun b' ζ' _ _ ↦
        Icc (-(multiDataPWHalfLength b' γ ζ' * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
            (multiDataPWHalfLength b' γ ζ' * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)) := by
    unfold IsValidMultiDataCI
    have hset_eq : {x : ℝ × EuclideanSpace ℝ (Fin K) |
          multiDataPWEstimator x.1 x.2 γ - τ ∈
            Icc (-(Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
                (Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)} =
        {x : ℝ × EuclideanSpace ℝ (Fin K) |
          |multiDataPWEstimator x.1 x.2 γ - τ| ≤
            Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀} := by
      ext x; simp [abs_le]
    change 1 - ζ ≤ sInf {p : ℝ | ∃ Δ : Fin K → ℝ, (∀ j, |Δ j / σ₀| ≤ b j) ∧
      p = (multiDataLaw τ σ₀ Δ σ).real
        {x : ℝ × EuclideanSpace ℝ (Fin K) |
          multiDataPWEstimator x.1 x.2 γ - τ ∈
            Icc (-(Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
                (Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)}}
    simp_rw [hset_eq]
    rw [sInf_coverage_multiDataPW h₀ hσ hb hpos.le, heq]
  have hshort : ∀ c : ℝ, 0 ≤ c →
      IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataPWEstimator t₀ t γ)
        (fun _ _ _ _ ↦ Icc (-c) c) →
      Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ ≤ c := by
    intro c hc hvalc
    let L := c / ((1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)
    have hLnonneg : 0 ≤ L := div_nonneg hc hscale_pos.le
    have hc_eq : c = L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ := by
      dsimp only [L]; field_simp [hscale_pos.ne']
    have hset_eq : {x : ℝ × EuclideanSpace ℝ (Fin K) |
          multiDataPWEstimator x.1 x.2 γ - τ ∈ Icc (-c) c} =
        {x : ℝ × EuclideanSpace ℝ (Fin K) |
          |multiDataPWEstimator x.1 x.2 γ - τ| ≤
            L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀} := by
      ext x; rw [hc_eq]; simp [abs_le]
    unfold IsValidMultiDataCI at hvalc
    rw [hset_eq, sInf_coverage_multiDataPW h₀ hσ hb hLnonneg] at hvalc
    have hLL : Lhat ≤ L := by
      by_contra hlt; push Not at hlt
      linarith [strictMono_foldedNormalProb_left μb hlt]
    have := mul_le_mul_of_nonneg_right hLL hscale_pos.le
    linarith [hc_eq]
  exact ⟨hpos, heq, huniq, hvalid, hshort⟩

/-! ### Shared Conditioning and Uniform-Convergence Helpers for PT and ST -/

/-- General conditioning formula: under `multiDataLaw`, if a standardized estimator error equals
$W - g(U)$ where $(W, U)$ is the orthogonal pair from `hasLaw_multiDataStdPW_diff`, then
$\mathrm{P}(|W - g(U)| \le L) =
\int_{\mathbb{R}^K} H(L, \mu_W - g(u)) \phi_{\bm{t}, \bm{V}}(u)\,du$. -/
theorem measureReal_stdError_eq_integral {K : ℕ} {τ σ₀ : ℝ} {Δ σ : Fin K → ℝ} {L : ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (hL : 0 ≤ L)
    {g : EuclideanSpace ℝ (Fin K) → ℝ} (hg : Measurable g) :
    let γ := gammaVec σ₀ σ
    let t : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun j ↦ Δ j / σ₀
    let μW : ℝ := (∑ j : Fin K, γ j * (Δ j / σ₀)) / √(1 + gammaL1 γ)
    (multiDataLaw τ σ₀ Δ σ).real
      {x : ℝ × EuclideanSpace ℝ (Fin K) |
        |√(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator x.1 x.2 γ - τ) -
          g (WithLp.toLp 2 fun j : Fin K ↦ (x.2 j - x.1) / σ₀)| ≤ L} =
      ∫ u : EuclideanSpace ℝ (Fin K),
        foldedNormalProb L (μW - g u) *
          TauCeti.Probability.multivariateGaussianPDFReal t (diffCovMatrix γ) u := by
  intro γ t μW
  have hγpos : ∀ j, 0 < γ j := gammaVec_pos h₀ hσ
  have hV : (diffCovMatrix γ).PosDef := posDef_diffCovMatrix hγpos
  have hlaw := hasLaw_multiDataStdPW_diff (τ := τ) (Δ := Δ) h₀ hσ
  let S : Set (ℝ × EuclideanSpace ℝ (Fin K)) := {q | |q.1 - g q.2| ≤ L}
  have hS : MeasurableSet S :=
    (isClosed_le ((continuous_fst.sub continuous_snd).abs) continuous_const).measurableSet.preimage
      (measurable_fst.prodMk (hg.comp measurable_snd))
  have hpre : {x : ℝ × EuclideanSpace ℝ (Fin K) |
      |√(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator x.1 x.2 γ - τ) -
        g (WithLp.toLp 2 fun j : Fin K ↦ (x.2 j - x.1) / σ₀)| ≤ L} =
      (fun x : ℝ × EuclideanSpace ℝ (Fin K) ↦
        (√(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator x.1 x.2 γ - τ),
          WithLp.toLp 2 fun j : Fin K ↦ (x.2 j - x.1) / σ₀)) ⁻¹' S := rfl
  have hmap : (multiDataLaw τ σ₀ Δ σ).real
      {x : ℝ × EuclideanSpace ℝ (Fin K) |
        |√(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator x.1 x.2 γ - τ) -
          g (WithLp.toLp 2 fun j : Fin K ↦ (x.2 j - x.1) / σ₀)| ≤ L} =
      ((gaussianReal μW 1).prod (multivariateGaussian t (diffCovMatrix γ))).real S := by
    rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS,
      hlaw.map_eq, Measure.real]
  rw [hmap]
  have htonelli :
      ((gaussianReal μW 1).prod (multivariateGaussian t (diffCovMatrix γ))) S =
      ∫⁻ u : EuclideanSpace ℝ (Fin K),
        (gaussianReal μW 1) ((fun w : ℝ ↦ (w, u)) ⁻¹' S)
          ∂(multivariateGaussian t (diffCovMatrix γ)) :=
    Measure.prod_apply_symm hS
  have hslice : ∀ u : EuclideanSpace ℝ (Fin K),
      (gaussianReal μW 1) ((fun w : ℝ ↦ (w, u)) ⁻¹' S) =
        ENNReal.ofReal (foldedNormalProb L (μW - g u)) := fun u ↦ by
    have hshift : (gaussianReal μW 1) {w : ℝ | |w - g u| ≤ L} =
        (gaussianReal (μW - g u) 1) {z : ℝ | |z| ≤ L} := by
      have hadd := gaussianReal_map_add_const (μ := μW) (v := 1) (-g u)
      have heq : {w : ℝ | |w - g u| ≤ L} = (fun w : ℝ ↦ w + (-g u)) ⁻¹' {z : ℝ | |z| ≤ L} := by
        ext w; simp [sub_eq_add_neg]
      rw [heq, ← Measure.map_apply (by fun_prop)
        (isClosed_le continuous_abs continuous_const).measurableSet, hadd]
      simp [sub_eq_add_neg]
    change (gaussianReal μW 1) {w : ℝ | |w - g u| ≤ L} = _
    rw [hshift, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    congr 1; exact measureReal_abs_le_gaussianReal_one (μW - g u) hL
  rw [Measure.real, htonelli]
  simp_rw [hslice]
  have hf_meas : Measurable fun u : EuclideanSpace ℝ (Fin K) ↦ foldedNormalProb L (μW - g u) :=
    continuous_foldedNormalProb.measurable.comp
      (measurable_const.prodMk (measurable_const.sub hg))
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ foldedNormalProb_nonneg hL _)
    hf_meas.aestronglyMeasurable, TauCeti.Probability.multivariateGaussian_eq_withDensity hV t,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF t (diffCovMatrix γ))
      (ae_of_all _ fun u ↦
        TauCeti.Probability.multivariateGaussianPDF_lt_top t (diffCovMatrix γ) u)]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by
    simp [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm])

/-- Rewriting an integral against `multivariateGaussianPDFReal t V` as an expectation under the
centered Gaussian `multivariateGaussian 0 V` by translating `u = z + t`. -/
theorem integral_mul_multivariateGaussianPDFReal_eq_centered {K : ℕ}
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (t : EuclideanSpace ℝ (Fin K))
    (f : EuclideanSpace ℝ (Fin K) → ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin K),
        f u * TauCeti.Probability.multivariateGaussianPDFReal t V u) =
      ∫ z : EuclideanSpace ℝ (Fin K), f (z + t) ∂(multivariateGaussian 0 V) := by
  have htrans : (multivariateGaussian 0 V).map (fun z ↦ z + t) = multivariateGaussian t V := by
    simpa using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin K)) hV.posSemidef (1 : Matrix (Fin K) (Fin K) ℝ) t
  have hint_eq : (∫ z : EuclideanSpace ℝ (Fin K), f (z + t) ∂(multivariateGaussian 0 V)) =
      ∫ u : EuclideanSpace ℝ (Fin K), f u ∂(multivariateGaussian t V) := by
    rw [← htrans]
    simpa [MeasurableEquiv.coe_addRight] using
      (integral_map_equiv (μ := multivariateGaussian 0 V) (MeasurableEquiv.addRight t) f).symm
  rw [hint_eq, TauCeti.Probability.multivariateGaussian_eq_withDensity hV t,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF t V)
      (ae_of_all _ fun u ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top t V u)]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by
    simp [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm])

/-- A hyperplane `{z : EuclideanSpace ℝ (Fin K) | z j = c}` has measure zero under any
nondegenerate multivariate Gaussian `multivariateGaussian 0 V`. -/
theorem multivariateGaussian_coord_eq_zero {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hV : V.PosDef) (j : Fin K) (c : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) V
      {z : EuclideanSpace ℝ (Fin K) | z j = c} = 0 := by
  have hdiag : 0 < V j j := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hV).2 (x := Pi.single j 1) (fun heq ↦ by
      have := congrFun heq j; simp at this)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin K))) (i := j) hV.posSemidef
  have hpre : {z : EuclideanSpace ℝ (Fin K) | z j = c} =
      (fun z : EuclideanSpace ℝ (Fin K) ↦ z j) ⁻¹' {c} := rfl
  have heval_meas : Measurable (fun z : EuclideanSpace ℝ (Fin K) ↦ z j) :=
    (EuclideanSpace.proj j).continuous.measurable
  rw [hpre, ← Measure.map_apply heval_meas (measurableSet_singleton c), hmp.map_eq]
  have hv : (V j j).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hdiag).ne'
  have : NullSingletonClass (gaussianReal ((0 : EuclideanSpace ℝ (Fin K)) j) (V j j).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  exact measure_singleton c

/-- Abstract existence, uniqueness, validity, and optimality of the smallest $L \ge 0$ solving
$\inf_{t \in B} p(L, t) = 1 - \zeta$ for a continuous coverage function
$p : \mathbb{R} \times E \to \mathbb{R}$ on a compact nonempty set $B$ that vanishes at $L = 0$,
is strictly increasing in $L$, and tends pointwise to $1$ as $L \to +\infty$. -/
theorem existsUnique_inf_coverage_eq {E : Type*} [TopologicalSpace E]
    {B : Set E} (hB_comp : IsCompact B) (hB_ne : B.Nonempty)
    {p : ℝ → E → ℝ}
    (hp_cont : Continuous fun q : ℝ × E ↦ p q.1 q.2)
    (hp_zero : ∀ t ∈ B, p 0 t = 0)
    (hp_strict : ∀ t ∈ B, StrictMono fun L ↦ p L t)
    (hp_tendsto : ∀ t ∈ B, Tendsto (fun L ↦ p L t) atTop (𝓝 1))
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    let infP : ℝ → ℝ := fun L ↦ sInf ((p L) '' B)
    let Lhat : ℝ := sInf {L : ℝ | 0 ≤ L ∧ 1 - ζ ≤ infP L}
    Continuous infP ∧
    StrictMono infP ∧
    infP 0 = 0 ∧
    Tendsto infP atTop (𝓝 1) ∧
    0 < Lhat ∧
    infP Lhat = 1 - ζ ∧
    (∀ L : ℝ, 0 ≤ L → infP L = 1 - ζ → L = Lhat) ∧
    (∀ L : ℝ, 0 ≤ L → 1 - ζ ≤ infP L → Lhat ≤ L) := by
  intro infP Lhat
  have hmin : ∀ L : ℝ, ∃ t₀ ∈ B, infP L = p L t₀ := fun L ↦ by
    have hcontL : ContinuousOn (p L) B :=
      (hp_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    rcases hB_comp.exists_isMinOn hB_ne hcontL with ⟨t₀, ht₀, hmin_t₀⟩
    refine ⟨t₀, ht₀, le_antisymm ?_ (le_csInf (hB_ne.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin_t₀ ht)⟩
    exact csInf_le ⟨p L t₀, fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin_t₀ ht⟩ ⟨t₀, ht₀, rfl⟩
  have hinf_le : ∀ L : ℝ, ∀ t ∈ B, infP L ≤ p L t := fun L t ht ↦ by
    rcases hmin L with ⟨t₀, _, ht₀⟩
    exact csInf_le ⟨p L t₀, fun _ ⟨s, hs, h⟩ ↦ h ▸ ht₀ ▸
      csInf_le (hB_comp.image (hp_cont.comp (continuous_const.prodMk continuous_id))).bddBelow
        ⟨s, hs, rfl⟩⟩ ⟨t, ht, rfl⟩
  have hinf0 : infP 0 = 0 := by
    rcases hmin 0 with ⟨t₀, ht₀, h⟩; rw [h, hp_zero t₀ ht₀]
  have hstrict : StrictMono infP := fun L₁ L₂ hlt ↦ by
    rcases hmin L₂ with ⟨t₂, ht₂, h2⟩
    exact (hinf_le L₁ t₂ ht₂).trans_lt ((hp_strict t₂ ht₂ hlt).trans_eq h2.symm)
  have hcont : Continuous infP := by
    rw [continuous_iff_continuousAt]; intro L₀; rw [Metric.continuousAt_iff]; intro ε hε
    have hopen : ∀ t ∈ B, ∃ δ > 0, ∃ V : Set E, IsOpen V ∧ t ∈ V ∧
        ∀ L s, |L - L₀| < δ → s ∈ V → |p L s - p L₀ s| < ε := fun t _ ↦ by
      have hnhds : (fun q : ℝ × E ↦ p q.1 q.2) ⁻¹' Metric.ball (p L₀ t) (ε / 2) ∈ 𝓝 (L₀, t) :=
        (hp_cont.continuousAt (x := (L₀, t))) (Metric.ball_mem_nhds _ (by linarith))
      rcases mem_nhds_prod_iff.mp hnhds with ⟨U, hU, V, hV, hUV⟩
      rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hball⟩
      rcases mem_nhds_iff.mp hV with ⟨W, hWV, hWopen, htW⟩
      refine ⟨δ, hδ, W, hWopen, htW, fun L s hL hs ↦ ?_⟩
      have hmem1 : (L, s) ∈ U ×ˢ V := ⟨hball (by simpa [Real.dist_eq] using hL), hWV hs⟩
      have hmem2 : (L₀, s) ∈ U ×ˢ V := ⟨hball (Metric.mem_ball_self hδ), hWV hs⟩
      have hd1 : |p L s - p L₀ t| < ε / 2 := by simpa [Real.dist_eq] using hUV hmem1
      have hd2 : |p L₀ s - p L₀ t| < ε / 2 := by simpa [Real.dist_eq] using hUV hmem2
      have htri := abs_add_le (p L s - p L₀ t) (p L₀ t - p L₀ s)
      rw [sub_add_sub_cancel, abs_sub_comm (p L₀ t)] at htri
      linarith
    choose δ hδ V hVopen htV hbound using fun t : B ↦ hopen t.1 t.2
    rcases hB_comp.elim_finite_subcover V hVopen
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, htV ⟨x, hx⟩⟩) with ⟨s, hs⟩
    have hs_ne : s.Nonempty := by
      rcases hB_ne with ⟨x, hx⟩; rcases mem_iUnion₂.mp (hs hx) with ⟨t, ht, _⟩; exact ⟨t, ht⟩
    let δ₀ : ℝ := s.inf' hs_ne δ
    refine ⟨δ₀, (Finset.lt_inf'_iff hs_ne).mpr fun t _ ↦ hδ t, fun L hL ↦ ?_⟩
    have hunif : ∀ x ∈ B, |p L x - p L₀ x| < ε := fun x hx ↦ by
      rcases mem_iUnion₂.mp (hs hx) with ⟨t, ht, hxt⟩
      exact hbound t L x (lt_of_lt_of_le (by simpa [Real.dist_eq] using hL)
        (Finset.inf'_le δ ht)) hxt
    rcases hmin L with ⟨t₁, ht₁, h1⟩; rcases hmin L₀ with ⟨t₀, ht₀, h0⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_lt.mp (hunif t₁ ht₁)).1, hinf_le L₀ t₁ ht₁],
      by linarith [(abs_lt.mp (hunif t₀ ht₀)).2, hinf_le L t₀ ht₀]⟩
  have htend : Tendsto infP atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hopen : ∀ t ∈ B, ∃ N : ℝ, ∃ V : Set E, IsOpen V ∧ t ∈ V ∧
        ∀ s ∈ V, 1 - ε / 2 < p N s := fun t ht ↦ by
      rcases eventually_atTop.mp ((hp_tendsto t ht).eventually
        (Ioi_mem_nhds (show (1 - ε / 2 : ℝ) < 1 by linarith))) with ⟨N, hN⟩
      exact ⟨N, p N ⁻¹' Ioi (1 - ε / 2),
        isOpen_Ioi.preimage (hp_cont.comp (continuous_const.prodMk continuous_id)),
        hN N le_rfl, fun _ hs ↦ hs⟩
    choose N V hVopen htV hbound using fun t : B ↦ hopen t.1 t.2
    rcases hB_comp.elim_finite_subcover V hVopen
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, htV ⟨x, hx⟩⟩) with ⟨s, hs⟩
    have hs_ne : s.Nonempty := by
      rcases hB_ne with ⟨x, hx⟩; rcases mem_iUnion₂.mp (hs hx) with ⟨t, ht, _⟩; exact ⟨t, ht⟩
    refine ⟨s.sup' hs_ne N, fun L hL ↦ ?_⟩
    rcases hmin L with ⟨t₀, ht₀, h0⟩
    rcases mem_iUnion₂.mp (hs ht₀) with ⟨t, ht, ht₀V⟩
    have hge : 1 - ε / 2 < infP L :=
      (hbound t t₀ ht₀V).trans_le (((hp_strict t₀ ht₀).monotone
        ((Finset.le_sup' N ht).trans hL)).trans_eq h0.symm)
    have hle1 : infP L ≤ 1 := by
      by_contra hgt1; push Not at hgt1
      rcases eventually_atTop.mp ((hp_tendsto t₀ ht₀).eventually
        (Iio_mem_nhds (show (1 : ℝ) < 1 + (infP L - 1) / 2 by linarith))) with ⟨M₀, hM₀⟩
      have h1 := (hp_strict t₀ ht₀).monotone (le_max_left L M₀)
      have h2 := hM₀ (max L M₀) (le_max_right L M₀)
      linarith
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  rcases eventually_atTop.mp (htend.eventually
    (Ioi_mem_nhds (show (1 - ζ : ℝ) < 1 by linarith))) with ⟨M, hM⟩
  have hMgt : 1 - ζ < infP (max M 1) := hM (max M 1) (le_max_left M 1)
  have hmem : 1 - ζ ∈ Icc (infP 0) (infP (max M 1)) := ⟨by linarith [hinf0], hMgt.le⟩
  rcases intermediate_value_Icc (show (0 : ℝ) ≤ max M 1 by positivity) hcont.continuousOn hmem with
    ⟨L₀, ⟨hL₀0, _⟩, hL₀eq⟩
  have hL₀pos : 0 < L₀ := lt_of_le_of_ne hL₀0 (fun h ↦ by subst h; linarith [hinf0])
  have hLhat_eq : Lhat = L₀ := le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hL₀pos.le, hL₀eq.ge⟩)
    (le_csInf ⟨L₀, hL₀pos.le, hL₀eq.ge⟩ fun L ⟨_, hLge⟩ ↦ by
      by_contra hlt; push Not at hlt; linarith [hstrict hlt])
  refine ⟨hcont, hstrict, hinf0, htend, hLhat_eq ▸ hL₀pos, hLhat_eq ▸ hL₀eq,
    fun L _ hLeq ↦ hstrict.injective (hLeq.trans (hLhat_eq ▸ hL₀eq).symm),
    fun L hL hLge ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hL, hLge⟩⟩

/-! ### Theorem `thm:L_PT_multi`: Pretest Confidence Interval -/

/-- Coordinatewise pretest truncation vector
$u'_j = u_j \mathbf{1}(|u_j| > (1 + \gamma_j^{-1})^{1/2} c_{\alpha/2})$ (`thm:L_PT_multi`). -/
noncomputable def ptTruncVec {K : ℕ} (γ : Fin K → ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin K)) : Fin K → ℝ :=
  fun j ↦ if √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |u j| then u j else 0

theorem ptTruncVec_def {K : ℕ} (γ : Fin K → ℝ) (α : ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    ptTruncVec γ α u = fun j ↦
      if √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |u j| then u j else 0 := by rfl

/-- Measurability of `ptTruncVec γ α` in `u`. -/
theorem measurable_ptTruncVec {K : ℕ} (γ : Fin K → ℝ) (α : ℝ) (j : Fin K) :
    Measurable (fun u : EuclideanSpace ℝ (Fin K) ↦ ptTruncVec γ α u j) := by
  unfold ptTruncVec
  have hproj : Measurable fun u : EuclideanSpace ℝ (Fin K) ↦ u j :=
    (EuclideanSpace.proj j).continuous.measurable
  exact Measurable.ite
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hproj))
    hproj measurable_const

/-- Explicit integral formula for the multiple-estimator pretest coverage probability
$\mathrm{P}_{\bm{\Delta}/\sigma_0 = \bm{t}}(|\hat\tau_{\rm PT} - \tau| \le
L(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0)$ (Theorem `thm:L_PT_multi`). -/
noncomputable def multiDataPTCoverageProb {K : ℕ} (γ : Fin K → ℝ) (α L : ℝ)
    (t : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∫ u : EuclideanSpace ℝ (Fin K),
    foldedNormalProb L ((∑ j : Fin K, γ j * (t j - ptTruncVec γ α u j)) / √(1 + gammaL1 γ)) *
      TauCeti.Probability.multivariateGaussianPDFReal t (diffCovMatrix γ) u

theorem multiDataPTCoverageProb_def {K : ℕ} (γ : Fin K → ℝ) (α L : ℝ)
    (t : EuclideanSpace ℝ (Fin K)) :
    multiDataPTCoverageProb γ α L t =
      ∫ u : EuclideanSpace ℝ (Fin K),
        foldedNormalProb L
          ((∑ j : Fin K, γ j * (t j - ptTruncVec γ α u j)) / √(1 + gammaL1 γ)) *
          TauCeti.Probability.multivariateGaussianPDFReal t (diffCovMatrix γ) u := by rfl

/-- Exact coverage probability identity for $\hat\tau_{\rm PT}$ (Theorem `thm:L_PT_multi`). -/
theorem measureReal_multiDataPTEstimator_eq {K : ℕ} {τ σ₀ α L : ℝ} {Δ σ : Fin K → ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (hL : 0 ≤ L) :
    (multiDataLaw τ σ₀ Δ σ).real
      {x : ℝ × EuclideanSpace ℝ (Fin K) |
        |multiDataPTEstimator x.1 x.2 σ₀ (gammaVec σ₀ σ) α - τ| ≤
          L * (1 + gammaL1 (gammaVec σ₀ σ)) ^ (-(1 : ℝ) / 2) * σ₀} =
      multiDataPTCoverageProb (gammaVec σ₀ σ) α L (WithLp.toLp 2 fun j ↦ Δ j / σ₀) := by
  set γ := gammaVec σ₀ σ
  have hγpos : ∀ j, 0 < γ j := gammaVec_pos h₀ hσ
  have hGpos : 0 < 1 + gammaL1 γ := one_add_gammaL1_pos fun j ↦ (hγpos j).le
  have hsqG_pos : 0 < √(1 + gammaL1 γ) := Real.sqrt_pos.mpr hGpos
  have hrpow : (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) = (√(1 + gammaL1 γ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hGpos.le]; congr 1; ring
  let g : EuclideanSpace ℝ (Fin K) → ℝ := fun u ↦
    (∑ j : Fin K, γ j * ptTruncVec γ α u j) / √(1 + gammaL1 γ)
  have hg : Measurable g :=
    (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (measurable_ptTruncVec γ α j)).div_const _
  have hdiff_id : ∀ x : ℝ × EuclideanSpace ℝ (Fin K),
      √(1 + gammaL1 γ) / σ₀ * (multiDataPTEstimator x.1 x.2 σ₀ γ α - τ) =
        √(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator x.1 x.2 γ - τ) -
          g (WithLp.toLp 2 fun j : Fin K ↦ (x.2 j - x.1) / σ₀) := fun ⟨t₀, t⟩ ↦ by
    have hpt_sub : multiDataPTEstimator t₀ t σ₀ γ α =
        multiDataPWEstimator t₀ t γ -
          ∑ j : Fin K, γ j / (1 + gammaL1 γ) * σ₀ *
            ptTruncVec γ α (WithLp.toLp 2 fun j ↦ (t j - t₀) / σ₀) j := by
      unfold multiDataPTEstimator multiDataPWEstimator ptTruncVec
      have hterm : ∀ j : Fin K,
          (if |t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)
            then γ j / (1 + gammaL1 γ) * (t j - t₀) else 0) =
          γ j / (1 + gammaL1 γ) * (t j - t₀) -
            γ j / (1 + gammaL1 γ) * σ₀ *
              (if √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |(t j - t₀) / σ₀|
                then (t j - t₀) / σ₀ else 0) := fun j ↦ by
        have hcond : (|t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)) ↔
            ¬ (√(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |(t j - t₀) / σ₀|) := by
          rw [not_lt, abs_div, abs_of_pos h₀, div_le_iff₀ h₀]
          constructor <;> intro h <;> linarith
        by_cases hc : √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |(t j - t₀) / σ₀|
        · have hc' : ¬ (|t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)) :=
            fun h ↦ hcond.mp h hc
          simp only [hc, hc', ite_true, ite_false]; field_simp [h₀.ne']; ring
        · have hc' : |t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2) :=
            hcond.mpr hc
          simp only [hc, hc', ite_true, ite_false, mul_zero, sub_zero]
      calc
        t₀ + ∑ j : Fin K,
            (if |t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)
              then γ j / (1 + gammaL1 γ) * (t j - t₀) else 0)
          = t₀ + ∑ j : Fin K, (γ j / (1 + gammaL1 γ) * (t j - t₀) -
              γ j / (1 + gammaL1 γ) * σ₀ *
                (if √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |(t j - t₀) / σ₀|
                  then (t j - t₀) / σ₀ else 0)) := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = _ := by rw [Finset.sum_sub_distrib]; ring
    rw [hpt_sub]
    dsimp only [g]
    have hmul : √(1 + gammaL1 γ) / σ₀ *
        (∑ j : Fin K, γ j / (1 + gammaL1 γ) * σ₀ *
          ptTruncVec γ α (WithLp.toLp 2 fun j ↦ (t j - t₀) / σ₀) j) =
        (∑ j : Fin K, γ j * ptTruncVec γ α (WithLp.toLp 2 fun j ↦ (t j - t₀) / σ₀) j) /
          √(1 + gammaL1 γ) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : √(1 + gammaL1 γ) ^ 2 = 1 + gammaL1 γ := Real.sq_sqrt hGpos.le
      field_simp [h₀.ne', hGpos.ne', hsqG_pos.ne']; rw [hsq]
    linarith [show √(1 + gammaL1 γ) / σ₀ *
        (multiDataPWEstimator t₀ t γ -
          (∑ j : Fin K, γ j / (1 + gammaL1 γ) * σ₀ *
            ptTruncVec γ α (WithLp.toLp 2 fun j ↦ (t j - t₀) / σ₀) j) - τ) =
        √(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator t₀ t γ - τ) -
          √(1 + gammaL1 γ) / σ₀ *
            (∑ j : Fin K, γ j / (1 + gammaL1 γ) * σ₀ *
              ptTruncVec γ α (WithLp.toLp 2 fun j ↦ (t j - t₀) / σ₀) j) by ring]
  have hset : {x : ℝ × EuclideanSpace ℝ (Fin K) |
        |multiDataPTEstimator x.1 x.2 σ₀ γ α - τ| ≤ L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀} =
      {x : ℝ × EuclideanSpace ℝ (Fin K) |
        |√(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator x.1 x.2 γ - τ) -
          g (WithLp.toLp 2 fun j : Fin K ↦ (x.2 j - x.1) / σ₀)| ≤ L} := by
    ext x
    simp only [mem_ofPred_eq, ← hdiff_id x, abs_mul, abs_of_pos (div_pos hsqG_pos h₀), hrpow]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h (div_pos hsqG_pos h₀).le
      calc
        √(1 + gammaL1 γ) / σ₀ * |multiDataPTEstimator x.1 x.2 σ₀ γ α - τ|
          ≤ √(1 + gammaL1 γ) / σ₀ * (L * (√(1 + gammaL1 γ))⁻¹ * σ₀) := this
        _ = L := by field_simp [h₀.ne', hsqG_pos.ne']
    · intro h
      have hpos : 0 < (√(1 + gammaL1 γ))⁻¹ * σ₀ := by positivity
      have := mul_le_mul_of_nonneg_left h hpos.le
      calc
        |multiDataPTEstimator x.1 x.2 σ₀ γ α - τ|
          = (√(1 + gammaL1 γ))⁻¹ * σ₀ *
              (√(1 + gammaL1 γ) / σ₀ * |multiDataPTEstimator x.1 x.2 σ₀ γ α - τ|) := by
            field_simp [h₀.ne', hsqG_pos.ne']
        _ ≤ (√(1 + gammaL1 γ))⁻¹ * σ₀ * L := this
        _ = L * (√(1 + gammaL1 γ))⁻¹ * σ₀ := by ring
  rw [hset, measureReal_stdError_eq_integral h₀ hσ hL hg]
  unfold multiDataPTCoverageProb
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have harg : (∑ j : Fin K, γ j * (Δ j / σ₀)) / √(1 + gammaL1 γ) - g u =
      (∑ j : Fin K, γ j * (Δ j / σ₀ - ptTruncVec γ α u j)) / √(1 + gammaL1 γ) := by
    dsimp only [g]; rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change foldedNormalProb L ((∑ j : Fin K, γ j * (Δ j / σ₀)) / √(1 + gammaL1 γ) - g u) * _ = _
  rw [harg]

/-- Finite sums of functions continuous at a point are continuous at that point. -/
private theorem continuousAt_finset_sum_aux {ι X : Type*} [TopologicalSpace X] {x : X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | @insert a t ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a t, f i y) = fun y ↦ f a y + ∑ i ∈ t, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `multiDataPTCoverageProb γ α` jointly in `(L, t)`. -/
theorem continuous_multiDataPTCoverageProb {K : ℕ} {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) (α : ℝ) :
    Continuous fun q : ℝ × EuclideanSpace ℝ (Fin K) ↦
      multiDataPTCoverageProb γ α q.1 q.2 := by
  have hV : (diffCovMatrix γ).PosDef := posDef_diffCovMatrix hγ
  have hrew : ∀ q : ℝ × EuclideanSpace ℝ (Fin K),
      multiDataPTCoverageProb γ α q.1 q.2 =
        ∫ z : EuclideanSpace ℝ (Fin K),
          foldedNormalProb q.1
            ((∑ j : Fin K, γ j * (q.2 j - ptTruncVec γ α (z + q.2) j)) / √(1 + gammaL1 γ))
          ∂(multivariateGaussian 0 (diffCovMatrix γ)) := fun q ↦
    integral_mul_multivariateGaussianPDFReal_eq_centered hV q.2 _
  simp_rw [hrew]
  rw [continuous_iff_continuousAt]
  intro ⟨L₀, t₀⟩
  refine continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · refine Eventually.of_forall fun ⟨L, t⟩ ↦ ?_
    exact (continuous_foldedNormalProb.measurable.comp (measurable_const.prodMk
      ((Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_const.sub
        ((measurable_ptTruncVec γ α j).comp (measurable_id.add measurable_const)))).div_const _)))
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun ⟨L, t⟩ ↦ ae_of_all _ fun z ↦ ?_
    set μ := (∑ j : Fin K, γ j * (t j - ptTruncVec γ α (z + t) j)) / √(1 + gammaL1 γ)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (foldedNormalProb_lt_one L μ).le⟩
    rw [foldedNormalProb_def]
    linarith [stdNormalCdf_pos (L - μ), stdNormalCdf_lt_one (-L - μ)]
  · let c : Fin K → ℝ := fun j ↦ √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2)
    have hae : ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (diffCovMatrix γ)),
        ∀ j : Fin K, |z j + t₀ j| ≠ c j := by
      rw [ae_all_iff]; intro j
      have h1 : ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (diffCovMatrix γ)),
          z j ≠ c j - t₀ j := by
        rw [ae_iff]; simp only [not_not]; exact multivariateGaussian_coord_eq_zero hV j _
      have h2 : ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (diffCovMatrix γ)),
          z j ≠ -c j - t₀ j := by
        rw [ae_iff]; simp only [not_not]; exact multivariateGaussian_coord_eq_zero hV j _
      filter_upwards [h1, h2] with z hz1 hz2 heq
      rcases eq_or_eq_neg_of_abs_eq heq with h | h
      · exact hz1 (by linarith)
      · exact hz2 (by linarith)
    filter_upwards [hae] with z hz
    refine continuous_foldedNormalProb.continuousAt.comp
      (continuousAt_fst.prodMk (ContinuousAt.div_const ?_ _))
    refine continuousAt_finset_sum_aux Finset.univ fun j _ ↦ continuousAt_const.mul ?_
    have hproj : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin K) ↦ q.2 j :=
      (EuclideanSpace.proj j).continuous.comp continuous_snd
    refine hproj.continuousAt.sub ?_
    have hsum_cont : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin K) ↦ z j + q.2 j :=
      continuous_const.add hproj
    rcases lt_or_gt_of_ne (hz j) with hlt | hgt
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ × EuclideanSpace ℝ (Fin K) ↦ (0 : ℝ))
        (L₀, t₀)).congr ?_
      filter_upwards [hsum_cont.abs.continuousAt.eventually (Iio_mem_nhds hlt)] with q hq
      have hnot : ¬ (√(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |z j + q.2 j|) :=
        not_lt.mpr hq.le
      simp only [ptTruncVec, PiLp.add_apply, hnot, ite_false]
    · refine hsum_cont.continuousAt.congr ?_
      filter_upwards [hsum_cont.abs.continuousAt.eventually (Ioi_mem_nhds hgt)] with q hq
      have hpos : √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |z j + q.2 j| := hq
      simp only [ptTruncVec, PiLp.add_apply, hpos, ite_true]

/-- `multiDataPTCoverageProb` vanishes at $L = 0$. -/
@[simp]
theorem multiDataPTCoverageProb_zero {K : ℕ} (γ : Fin K → ℝ) (α : ℝ)
    (t : EuclideanSpace ℝ (Fin K)) :
    multiDataPTCoverageProb γ α 0 t = 0 := by
  simp [multiDataPTCoverageProb]

/-- Strict monotonicity of `multiDataPTCoverageProb` in $L \in \mathbb{R}$. -/
theorem strictMono_multiDataPTCoverageProb {K : ℕ} {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) (α : ℝ) (t : EuclideanSpace ℝ (Fin K)) :
    StrictMono fun L ↦ multiDataPTCoverageProb γ α L t := by
  intro L₁ L₂ hlt
  dsimp only
  have hV : (diffCovMatrix γ).PosDef := posDef_diffCovMatrix hγ
  rw [multiDataPTCoverageProb_def, multiDataPTCoverageProb_def,
    integral_mul_multivariateGaussianPDFReal_eq_centered hV t,
    integral_mul_multivariateGaussianPDFReal_eq_centered hV t]
  have hint : ∀ L : ℝ, Integrable (fun z : EuclideanSpace ℝ (Fin K) ↦
      foldedNormalProb L ((∑ j : Fin K, γ j * (t j - ptTruncVec γ α (z + t) j)) /
        √(1 + gammaL1 γ))) (multivariateGaussian 0 (diffCovMatrix γ)) := fun L ↦ by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z ↦ ?_)
    · exact (continuous_foldedNormalProb.measurable.comp (measurable_const.prodMk
        ((Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_const.sub
          ((measurable_ptTruncVec γ α j).comp (measurable_id.add measurable_const)))).div_const _)))
        |>.aestronglyMeasurable
    · set μ := (∑ j : Fin K, γ j * (t j - ptTruncVec γ α (z + t) j)) / √(1 + gammaL1 γ)
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, (foldedNormalProb_lt_one L μ).le⟩
      rw [foldedNormalProb_def]
      linarith [stdNormalCdf_pos (L - μ), stdNormalCdf_lt_one (-L - μ)]
  have hdiff_pos : 0 < ∫ z : EuclideanSpace ℝ (Fin K),
      (foldedNormalProb L₂ ((∑ j : Fin K, γ j * (t j - ptTruncVec γ α (z + t) j)) /
          √(1 + gammaL1 γ)) -
        foldedNormalProb L₁ ((∑ j : Fin K, γ j * (t j - ptTruncVec γ α (z + t) j)) /
          √(1 + gammaL1 γ))) ∂(multivariateGaussian 0 (diffCovMatrix γ)) := by
    let d : EuclideanSpace ℝ (Fin K) → ℝ := fun z ↦
      foldedNormalProb L₂ ((∑ j : Fin K, γ j * (t j - ptTruncVec γ α (z + t) j)) /
          √(1 + gammaL1 γ)) -
        foldedNormalProb L₁ ((∑ j : Fin K, γ j * (t j - ptTruncVec γ α (z + t) j)) /
          √(1 + gammaL1 γ))
    have hd_pos : ∀ z, 0 < d z := fun z ↦ sub_pos.mpr (strictMono_foldedNormalProb_left _ hlt)
    have hd_int : Integrable d (multivariateGaussian 0 (diffCovMatrix γ)) :=
      (hint L₂).sub (hint L₁)
    have hnonneg : 0 ≤ ∫ z, d z ∂(multivariateGaussian 0 (diffCovMatrix γ)) :=
      integral_nonneg fun z ↦ (hd_pos z).le
    refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
    have hae := (integral_eq_zero_iff_of_nonneg (fun z ↦ (hd_pos z).le) hd_int).mp hzero.symm
    have hfalse : ∀ᵐ _ : EuclideanSpace ℝ (Fin K)
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (diffCovMatrix γ)), False := by
      filter_upwards [hae] with z hz
      exact (hd_pos z).ne' hz
    have hmeas := ae_iff.mp hfalse
    simp at hmeas
  rw [integral_sub (hint L₂) (hint L₁)] at hdiff_pos
  linarith

/-- `multiDataPTCoverageProb γ α L t → 1` as $L \to +\infty$. -/
theorem tendsto_multiDataPTCoverageProb_atTop {K : ℕ} {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) (α : ℝ) (t : EuclideanSpace ℝ (Fin K)) :
    Tendsto (fun L ↦ multiDataPTCoverageProb γ α L t) atTop (𝓝 1) := by
  have hV : (diffCovMatrix γ).PosDef := posDef_diffCovMatrix hγ
  simp_rw [multiDataPTCoverageProb_def, integral_mul_multivariateGaussianPDFReal_eq_centered hV t]
  have h1 : (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin K), (1 : ℝ)
      ∂(multivariateGaussian 0 (diffCovMatrix γ)) := by simp
  rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) (ae_of_all _ fun z ↦ tendsto_foldedNormalProb_left_atTop _)
  · refine Eventually.of_forall fun L ↦ ?_
    exact (continuous_foldedNormalProb.measurable.comp (measurable_const.prodMk
      ((Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_const.sub
        ((measurable_ptTruncVec γ α j).comp (measurable_id.add measurable_const)))).div_const _)))
      |>.aestronglyMeasurable
  · refine eventually_atTop.mpr ⟨0, fun L hL ↦ ae_of_all _ fun z ↦ ?_⟩
    rw [Real.norm_of_nonneg (foldedNormalProb_nonneg hL _)]
    exact (foldedNormalProb_lt_one _ _).le

/-- The pretest critical value $\hat{L}_{\rm PT}(\bm{b}, \zeta, \bm{\gamma}, \alpha)$
(equation `eq:L_PT_multi`). -/
noncomputable def multiDataPTHalfLength {K : ℕ} (b γ : Fin K → ℝ) (ζ α : ℝ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ 1 - ζ ≤
    sInf ((multiDataPTCoverageProb γ α L) ''
      {t : EuclideanSpace ℝ (Fin K) | ∀ j, |t j| ≤ b j})}

theorem multiDataPTHalfLength_def {K : ℕ} (b γ : Fin K → ℝ) (ζ α : ℝ) :
    multiDataPTHalfLength b γ ζ α =
      sInf {L : ℝ | 0 ≤ L ∧ 1 - ζ ≤
        sInf ((multiDataPTCoverageProb γ α L) ''
          {t : EuclideanSpace ℝ (Fin K) | ∀ j, |t j| ≤ b j})} := by rfl

/-- Compactness of the bias hyperrectangle $\{t \in \mathbb{R}^K : \forall j, |t_j| \le b_j\}$. -/
theorem isCompact_biasBox {K : ℕ} (b : Fin K → ℝ) :
    IsCompact {t : EuclideanSpace ℝ (Fin K) | ∀ j, |t j| ≤ b j} := by
  have heq : {t : EuclideanSpace ℝ (Fin K) | ∀ j, |t j| ≤ b j} =
      (PiLp.homeomorph 2 (fun _ : Fin K ↦ ℝ)).symm ''
        Set.univ.pi (fun j : Fin K ↦ Icc (-b j) (b j)) := by
    ext t
    simp only [mem_ofPred_eq, mem_image, mem_univ_pi, mem_Icc, abs_le]
    exact ⟨fun h ↦ ⟨t.ofLp, h, rfl⟩, fun ⟨v, hv, hv'⟩ ↦ hv' ▸ hv⟩
  rw [heq]
  exact (isCompact_univ_pi fun j ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 (fun _ : Fin K ↦ ℝ)).symm.continuous

/-- Nonemptiness of the bias hyperrectangle when $b_j \ge 0$ for all $j$. -/
theorem nonempty_biasBox {K : ℕ} {b : Fin K → ℝ} (hb : ∀ j, 0 ≤ b j) :
    ({t : EuclideanSpace ℝ (Fin K) | ∀ j, |t j| ≤ b j}).Nonempty :=
  ⟨0, fun j ↦ by simp [hb j]⟩

/-- **Theorem `thm:L_PT_multi`** (`Combine.tex:933-948`): for $\zeta \in (0, 1)$, $\sigma_0 > 0$,
$\sigma_j > 0$, and $b_j \ge 0$, $\hat{L}_{\rm PT} > 0$ is the unique nonnegative solution to
$\inf_{\bm{\Delta} : |\Delta_j/\sigma_0| \le b_j}
  \mathrm{P}_{\bm{\Delta}}(|\hat\tau_{\rm PT} - \tau| \le L(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0)
  = 1 - \zeta$,
and $[\hat\tau_{\rm PT} - \hat{L}_{\rm PT}(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0,
  \hat\tau_{\rm PT} + \hat{L}_{\rm PT}(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0]$
is the shortest symmetric centered confidence interval satisfying `IsValidMultiDataCI`. -/
theorem thm_L_PT_multi {K : ℕ} {τ σ₀ ζ α : ℝ} {σ b : Fin K → ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (hb : ∀ j, 0 ≤ b j)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    let γ := gammaVec σ₀ σ
    let Lhat := multiDataPTHalfLength b γ ζ α
    let infCov : ℝ → ℝ := fun L ↦
      sInf {p : ℝ | ∃ Δ : Fin K → ℝ, (∀ j, |Δ j / σ₀| ≤ b j) ∧
        p = (multiDataLaw τ σ₀ Δ σ).real
          {x : ℝ × EuclideanSpace ℝ (Fin K) |
            |multiDataPTEstimator x.1 x.2 σ₀ γ α - τ| ≤
              L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀}}
    0 < Lhat ∧
    infCov Lhat = 1 - ζ ∧
    (∀ L : ℝ, 0 ≤ L → infCov L = 1 - ζ → L = Lhat) ∧
    IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataPTEstimator t₀ t σ₀ γ α)
      (fun b' ζ' _ _ ↦
        Icc (-(multiDataPTHalfLength b' γ ζ' α * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
            (multiDataPTHalfLength b' γ ζ' α * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)) ∧
    (∀ c : ℝ, 0 ≤ c →
      IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataPTEstimator t₀ t σ₀ γ α)
        (fun _ _ _ _ ↦ Icc (-c) c) →
      Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ ≤ c) := by
  intro γ Lhat infCov
  have hγpos : ∀ j, 0 < γ j := gammaVec_pos h₀ hσ
  have hGpos : 0 < 1 + gammaL1 γ := one_add_gammaL1_pos fun j ↦ (hγpos j).le
  have hscale_pos : 0 < (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ := by
    have : 0 < (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hGpos _; positivity
  have hinf_eq : ∀ L : ℝ, 0 ≤ L →
      infCov L = sInf ((multiDataPTCoverageProb γ α L) ''
        {t : EuclideanSpace ℝ (Fin K) | ∀ j, |t j| ≤ b j}) := fun L hL ↦ by
    dsimp only [infCov]; congr 1; ext p; simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨Δ, hΔ, rfl⟩
      exact ⟨WithLp.toLp 2 fun j ↦ Δ j / σ₀, fun j ↦ hΔ j,
        (measureReal_multiDataPTEstimator_eq h₀ hσ hL).symm⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun j ↦ σ₀ * t j, fun j ↦ by rw [mul_div_cancel_left₀ _ h₀.ne']; exact ht j, ?_⟩
      rw [measureReal_multiDataPTEstimator_eq h₀ hσ hL]
      have ht_eq : (WithLp.toLp 2 fun j ↦ σ₀ * t j / σ₀) = t := by
        apply PiLp.ext; intro j; exact mul_div_cancel_left₀ _ h₀.ne'
      rw [ht_eq]
  rcases existsUnique_inf_coverage_eq (isCompact_biasBox b) (nonempty_biasBox hb)
      (continuous_multiDataPTCoverageProb hγpos α)
      (fun t _ ↦ multiDataPTCoverageProb_zero γ α t)
      (fun t _ ↦ strictMono_multiDataPTCoverageProb hγpos α t)
      (fun t _ ↦ tendsto_multiDataPTCoverageProb_atTop hγpos α t) hζ0 hζ1 with
    ⟨_, _, _, _, hLpos, hLeq, hLuniq, hLmin⟩
  have hinfLhat : infCov Lhat = 1 - ζ := by rw [hinf_eq Lhat hLpos.le]; exact hLeq
  have huniq : ∀ L : ℝ, 0 ≤ L → infCov L = 1 - ζ → L = Lhat := fun L hL hcov ↦ by
    rw [hinf_eq L hL] at hcov; exact hLuniq L hL hcov
  have hvalid : IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataPTEstimator t₀ t σ₀ γ α)
      (fun b' ζ' _ _ ↦
        Icc (-(multiDataPTHalfLength b' γ ζ' α * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
            (multiDataPTHalfLength b' γ ζ' α * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)) := by
    unfold IsValidMultiDataCI
    have hset_eq : {x : ℝ × EuclideanSpace ℝ (Fin K) |
          multiDataPTEstimator x.1 x.2 σ₀ γ α - τ ∈
            Icc (-(Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
                (Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)} =
        {x : ℝ × EuclideanSpace ℝ (Fin K) |
          |multiDataPTEstimator x.1 x.2 σ₀ γ α - τ| ≤
            Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀} := by
      ext x; simp [abs_le]
    change 1 - ζ ≤ sInf {p : ℝ | ∃ Δ : Fin K → ℝ, (∀ j, |Δ j / σ₀| ≤ b j) ∧
      p = (multiDataLaw τ σ₀ Δ σ).real
        {x : ℝ × EuclideanSpace ℝ (Fin K) |
          multiDataPTEstimator x.1 x.2 σ₀ γ α - τ ∈
            Icc (-(Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
                (Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)}}
    simp_rw [hset_eq]; exact hinfLhat.ge
  have hshort : ∀ c : ℝ, 0 ≤ c →
      IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataPTEstimator t₀ t σ₀ γ α)
        (fun _ _ _ _ ↦ Icc (-c) c) →
      Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ ≤ c := by
    intro c hc hvalc
    let L := c / ((1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)
    have hLnonneg : 0 ≤ L := div_nonneg hc hscale_pos.le
    have hc_eq : c = L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ := by
      dsimp only [L]; field_simp [hscale_pos.ne']
    have hset_eq : {x : ℝ × EuclideanSpace ℝ (Fin K) |
          multiDataPTEstimator x.1 x.2 σ₀ γ α - τ ∈ Icc (-c) c} =
        {x : ℝ × EuclideanSpace ℝ (Fin K) |
          |multiDataPTEstimator x.1 x.2 σ₀ γ α - τ| ≤
            L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀} := by
      ext x; rw [hc_eq]; simp [abs_le]
    unfold IsValidMultiDataCI at hvalc
    rw [hset_eq] at hvalc
    change 1 - ζ ≤ infCov L at hvalc
    rw [hinf_eq L hLnonneg] at hvalc
    have hLL : Lhat ≤ L := hLmin L hLnonneg hvalc
    have := mul_le_mul_of_nonneg_right hLL hscale_pos.le
    linarith [hc_eq]
  exact ⟨hLpos, hinfLhat, huniq, hvalid, hshort⟩

end Papers.arxiv_2602_16310
