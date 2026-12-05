module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo J. Moreira, Geert Ridder, Mahrad
   Sharifvaghefi, "Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV
   Regression", arXiv:2603.21004 (v1), https://arxiv.org/abs/2603.21004. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.GaussianTotalVariation
public import Papers.arxiv_2603_21004.TestStatistics
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Total Variation Bounds and Exponential Power Lower Bound for the CLR Test

This module formalizes the first part of Section 3 of Moreira, Ridder,
and Sharifvaghefi (`arXiv:2603.21004v1`) under standard Lean axioms:

1. **Null and alternative normal density convex hulls (`\eqref{eq:null_hypothesis}`,
   `\eqref{eq:alt_hypothesis}`)**: `rotatedNormalDensity`, `nullDensityHull`, `altDensityHull`,
   and the minimum total variation distance `minHullTVDist` between $\mathcal{C}_0$ and
   $\mathcal{C}_1(d)$.
2. **Mahalanobis separation and extreme-point total variation (`\eqref{eq:TV_normal}`)**:
   `mahalanobisSepSq` $\delta^2(\mu_i, \mu_j, \Delta)$, exact equivalence with the rotated
   covariance Mahalanobis form, closed-form normal and $\chi^2_1$ CDF expressions for
   $D_{\mathrm{TV}}(\phi_{0,\mu_i}, \phi_{\Delta,\mu_j})$, and the sharp Schur-complement lower
   bound $\delta^2(\mu_i, \mu_j, \Delta) \ge \Delta^2 \mu_j' \Sigma_{11}^{-1} \mu_j$ with
   attainment $\delta_{\min}^2 = d$.
3. **Lemma 1**: `minHullTVDist_le_cdf_chiSquared`.
4. **Proposition 1**: `clr_power_lower_bound`.

## Source correspondence

Corresponds to `Low_Power_arxiv.tex` Section 3, equations
`\eqref{eq:null_hypothesis}`--`\eqref{eq:TV_normal}`,
Lemma 1, and Proposition 1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_21004

section DensityHulls

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normal density $\phi_{\Delta,\mu}(\cdot)$ of $\mathrm{vec}(R_0)$ with mean
$\mathrm{vec}(\mu a_\Delta')$ and covariance matrix $\Sigma_0$. -/
def rotatedNormalDensity (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin 2 × ι) → ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (vecOuter μ (aVec Δ)) (rotatedCov S β₀)

lemma rotatedNormalDensity_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) :
    rotatedNormalDensity S β₀ Δ μ =
      TauCeti.Probability.multivariateGaussianPDFReal
        (vecOuter μ (aVec Δ)) (rotatedCov S β₀) := by
  unfold rotatedNormalDensity; rfl

@[simp, grind =]
lemma rotatedNormalDensity_apply (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ (Fin 2 × ι)) :
    rotatedNormalDensity S β₀ Δ μ r₀ =
      TauCeti.Probability.multivariateGaussianPDFReal
        (vecOuter μ (aVec Δ)) (rotatedCov S β₀) r₀ := by
  rfl

/-- Convex hull $\mathcal{C}_0$ of normal densities under the null hypothesis $\Delta = 0$
from `\eqref{eq:null_hypothesis}`. -/
def nullDensityHull (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2 × ι) → ℝ) :=
  convexHull ℝ {f | ∃ μ : EuclideanSpace ℝ ι, f = rotatedNormalDensity S β₀ 0 μ}

lemma nullDensityHull_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    nullDensityHull S β₀ =
      convexHull ℝ {f | ∃ μ : EuclideanSpace ℝ ι, f = rotatedNormalDensity S β₀ 0 μ} := by
  unfold nullDensityHull; rfl

/-- Convex hull $\mathcal{C}_1(d)$ of normal densities under the alternative hypothesis
$\Delta^2 \mu' \Sigma_{11}^{-1} \mu \ge d$ from `\eqref{eq:alt_hypothesis}`. -/
def altDensityHull (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ d : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2 × ι) → ℝ) :=
  convexHull ℝ {f | ∃ (Δ : ℝ) (μ : EuclideanSpace ℝ ι),
    Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μ ≥ d ∧
      f = rotatedNormalDensity S β₀ Δ μ}

lemma altDensityHull_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ d : ℝ) :
    altDensityHull S β₀ d =
      convexHull ℝ {f | ∃ (Δ : ℝ) (μ : EuclideanSpace ℝ ι),
        Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μ ≥ d ∧
          f = rotatedNormalDensity S β₀ Δ μ} := by
  unfold altDensityHull; rfl

/-- Minimum total variation distance between $\mathcal{C}_0$ and $\mathcal{C}_1(d)$ from
`\eqref{eq:TV_distance}`. -/
def minHullTVDist (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ d : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f ∈ nullDensityHull S β₀, ∃ g ∈ altDensityHull S β₀ d,
    r = (1 / 2 : ℝ) * tvDist (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x))}

lemma minHullTVDist_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ d : ℝ) :
    minHullTVDist S β₀ d =
      sInf {r : ℝ | ∃ f ∈ nullDensityHull S β₀, ∃ g ∈ altDensityHull S β₀ d,
        r = (1 / 2 : ℝ) * tvDist (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (g x))} := by
  unfold minHullTVDist; rfl

theorem withDensity_rotatedNormalDensity {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ}
    (hS : S.PosDef) (β₀ Δ : ℝ) (μ : EuclideanSpace ℝ ι) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (rotatedNormalDensity S β₀ Δ μ x)) =
      multivariateGaussian (vecOuter μ (aVec Δ)) (rotatedCov S β₀) := by
  simpa only [rotatedNormalDensity_def, TauCeti.Probability.multivariateGaussianPDF_def] using
    (TauCeti.Probability.multivariateGaussian_eq_withDensity
      (posDef_rotatedCov hS β₀) (vecOuter μ (aVec Δ))).symm

theorem isProbDensity_rotatedNormalDensity {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ}
    (hS : S.PosDef) (β₀ Δ : ℝ) (μ : EuclideanSpace ℝ ι) :
    Measurable (rotatedNormalDensity S β₀ Δ μ) ∧
      (∀ x, 0 ≤ rotatedNormalDensity S β₀ Δ μ x) ∧
      Integrable (rotatedNormalDensity S β₀ Δ μ) volume ∧
      ∫ x, rotatedNormalDensity S β₀ Δ μ x ∂volume = 1 := by
  have hm : Measurable (rotatedNormalDensity S β₀ Δ μ) := by
    rw [rotatedNormalDensity_def]
    exact TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _
  have hnn : ∀ x, 0 ≤ rotatedNormalDensity S β₀ Δ μ x := fun x ↦ by
    rw [rotatedNormalDensity_apply]
    exact TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ x
  have hwith := withDensity_rotatedNormalDensity hS β₀ Δ μ
  have hprob : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (rotatedNormalDensity S β₀ Δ μ x)) := by
    rw [hwith]; infer_instance
  have hlt : ∫⁻ x, ENNReal.ofReal (rotatedNormalDensity S β₀ Δ μ x) ∂volume ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ]; exact measure_ne_top _ _
  have hint : Integrable (rotatedNormalDensity S β₀ Δ μ) volume := by
    simpa only [ENNReal.toReal_ofReal (hnn _)] using
      integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hlt
  have hone : ∫ x, rotatedNormalDensity S β₀ Δ μ x ∂volume = 1 := by
    have h1 : (volume.withDensity fun x ↦
        ENNReal.ofReal (rotatedNormalDensity S β₀ Δ μ x)).real univ = 1 := by
      rw [hwith, probReal_univ]
    rw [withDensity_real_apply_eq_integral hm.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) MeasurableSet.univ.nullMeasurableSet,
      setIntegral_univ] at h1
    simpa only [ENNReal.toReal_ofReal (hnn _)] using h1
  exact ⟨hm, hnn, hint, hone⟩

private lemma convex_isProbDensity {X : Type*} [MeasurableSpace X] (ν : Measure X) :
    Convex ℝ {f : X → ℝ | Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f ν ∧ ∫ x, f x ∂ν = 1} := by
  rintro f₁ ⟨hm₁, hnn₁, hint₁, hone₁⟩ f₂ ⟨hm₂, hnn₂, hint₂, hone₂⟩ a b ha hb hab
  refine ⟨(hm₁.const_smul a).add (hm₂.const_smul b),
    fun x ↦ add_nonneg (mul_nonneg ha (hnn₁ x)) (mul_nonneg hb (hnn₂ x)),
    (hint₁.smul a).add (hint₂.smul b), ?_⟩
  have hsplit : ∫ x, (a • f₁ + b • f₂) x ∂ν = a * ∫ x, f₁ x ∂ν + b * ∫ x, f₂ x ∂ν := by
    simp only [Pi.add_apply]
    rw [integral_add (hint₁.smul a) (hint₂.smul b)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  rw [hsplit, hone₁, hone₂]
  linarith

/-- Every density in `nullDensityHull` is a measurable probability density. -/
theorem isProbDensity_of_mem_nullDensityHull {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ}
    (hS : S.PosDef) (β₀ : ℝ) {f : EuclideanSpace ℝ (Fin 2 × ι) → ℝ}
    (hf : f ∈ nullDensityHull S β₀) :
    Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x ∂volume = 1 := by
  rw [nullDensityHull_def] at hf
  exact convexHull_min (by rintro _ ⟨μ, rfl⟩; exact isProbDensity_rotatedNormalDensity hS β₀ 0 μ)
    (convex_isProbDensity volume) hf

/-- Every density in `altDensityHull` is a measurable probability density. -/
theorem isProbDensity_of_mem_altDensityHull {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ}
    (hS : S.PosDef) (β₀ d : ℝ) {g : EuclideanSpace ℝ (Fin 2 × ι) → ℝ}
    (hg : g ∈ altDensityHull S β₀ d) :
    Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧ ∫ x, g x ∂volume = 1 := by
  rw [altDensityHull_def] at hg
  exact convexHull_min
    (by rintro _ ⟨Δ, μ, _, rfl⟩; exact isProbDensity_rotatedNormalDensity hS β₀ Δ μ)
    (convex_isProbDensity volume) hg

/-- `nullDensityHull` is always nonempty. -/
theorem nullDensityHull_nonempty (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    (nullDensityHull S β₀).Nonempty :=
  ⟨rotatedNormalDensity S β₀ 0 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩

end DensityHulls

section MahalanobisSeparation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Mahalanobis separation
$\delta^2(\mu_i, \mu_j, \Delta) = \Delta^2 \mu_j' \Sigma^{11} \mu_j +
  2 \Delta (\mu_j - \mu_i)' \Sigma^{21} \mu_j +
  (\mu_j - \mu_i)' \Sigma^{22} (\mu_j - \mu_i)$. -/
def mahalanobisSepSq (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μᵢ μⱼ : EuclideanSpace ℝ ι) (Δ : ℝ) : ℝ :=
  Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigmaInv11 S β₀)⁻¹ μⱼ +
    2 * Δ * ⟪μⱼ - μᵢ, (sigmaInv21 S β₀).toEuclideanLin μⱼ⟫ +
    ProbabilityTheory.mahalanobisForm (sigmaInv22 S β₀)⁻¹ (μⱼ - μᵢ)

lemma mahalanobisSepSq_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μᵢ μⱼ : EuclideanSpace ℝ ι) (Δ : ℝ) :
    mahalanobisSepSq S β₀ μᵢ μⱼ Δ =
      Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigmaInv11 S β₀)⁻¹ μⱼ +
        2 * Δ * ⟪μⱼ - μᵢ, (sigmaInv21 S β₀).toEuclideanLin μⱼ⟫ +
        ProbabilityTheory.mahalanobisForm (sigmaInv22 S β₀)⁻¹ (μⱼ - μᵢ) := by
  unfold mahalanobisSepSq; rfl

private lemma sigmaInv12_transpose_eq_sigmaInv21 {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ}
    (hS : S.PosDef) (β₀ : ℝ) :
    (sigmaInv12 S β₀)ᵀ = sigmaInv21 S β₀ := by
  have hS11_invT : (sigma11 S β₀)⁻¹ᵀ = (sigma11 S β₀)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posDef_sigma11 hS β₀).inv.isHermitian.eq
  have hInv22T : (sigmaInv22 S β₀)ᵀ = sigmaInv22 S β₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posDef_sigmaInv22 hS β₀).isHermitian.eq
  rw [sigmaInv12_def, sigmaInv21_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_neg, hS11_invT, hInv22T, ← sigma21_eq_transpose hS β₀]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private lemma inner_toEuclideanLin_left (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Exact equality between `mahalanobisSepSq` and the rotated covariance Mahalanobis quadratic
form on the mean difference $\mathrm{vec}(\mu_j a_\Delta') - \mathrm{vec}(\mu_i a_0')$. -/
theorem mahalanobisSepSq_eq_mahalanobisForm_rotatedCov
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μᵢ μⱼ : EuclideanSpace ℝ ι) (Δ : ℝ) :
    mahalanobisSepSq S β₀ μᵢ μⱼ Δ =
      ProbabilityTheory.mahalanobisForm (rotatedCov S β₀)
        (vecOuter μⱼ (aVec Δ) - vecOuter μᵢ (aVec 0)) := by
  have hInv11 : (sigmaInv11 S β₀)⁻¹⁻¹ = sigmaInv11 S β₀ :=
    Matrix.nonsing_inv_nonsing_inv _ (posDef_sigmaInv11 hS β₀).det_pos.ne'.isUnit
  have hInv22 : (sigmaInv22 S β₀)⁻¹⁻¹ = sigmaInv22 S β₀ :=
    Matrix.nonsing_inv_nonsing_inv _ (posDef_sigmaInv22 hS β₀).det_pos.ne'.isUnit
  have hinv_blk := reindexFinTwoBlock_rotatedCov_inv_eq hS β₀
  have h00 : ∀ i j, (rotatedCov S β₀)⁻¹ (0, i) (0, j) = sigmaInv11 S β₀ i j := fun i j ↦ by
    simpa using congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ M (Sum.inl i) (Sum.inl j)) hinv_blk
  have h01 : ∀ i j, (rotatedCov S β₀)⁻¹ (0, i) (1, j) = sigmaInv12 S β₀ i j := fun i j ↦ by
    simpa using congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ M (Sum.inl i) (Sum.inr j)) hinv_blk
  have h10 : ∀ i j, (rotatedCov S β₀)⁻¹ (1, i) (0, j) = sigmaInv21 S β₀ i j := fun i j ↦ by
    simpa using congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ M (Sum.inr i) (Sum.inl j)) hinv_blk
  have h11 : ∀ i j, (rotatedCov S β₀)⁻¹ (1, i) (1, j) = sigmaInv22 S β₀ i j := fun i j ↦ by
    simpa using congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ M (Sum.inr i) (Sum.inr j)) hinv_blk
  let d : EuclideanSpace ℝ (Fin 2 × ι) := vecOuter μⱼ (aVec Δ) - vecOuter μᵢ (aVec 0)
  have hd0 : ∀ i : ι, d (0, i) = Δ * μⱼ i := fun i ↦ by simp [d, vecOuter_apply, aVec_def]
  have hd1 : ∀ i : ι, d (1, i) = μⱼ i - μᵢ i := fun i ↦ by simp [d, vecOuter_apply, aVec_def]
  have hform_rhs : ProbabilityTheory.mahalanobisForm (rotatedCov S β₀) d =
      ⟪Δ • μⱼ, (sigmaInv11 S β₀).toEuclideanLin (Δ • μⱼ)⟫ +
        ⟪Δ • μⱼ, (sigmaInv12 S β₀).toEuclideanLin (μⱼ - μᵢ)⟫ +
        ⟪μⱼ - μᵢ, (sigmaInv21 S β₀).toEuclideanLin (Δ • μⱼ)⟫ +
        ⟪μⱼ - μᵢ, (sigmaInv22 S β₀).toEuclideanLin (μⱼ - μᵢ)⟫ := by
    rw [ProbabilityTheory.mahalanobisForm_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul,
      PiLp.sub_apply]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, h00, h01, h10, h11, hd0, hd1, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    rw [← add_assoc]
  have h12_eq : ⟪Δ • μⱼ, (sigmaInv12 S β₀).toEuclideanLin (μⱼ - μᵢ)⟫ =
      ⟪μⱼ - μᵢ, (sigmaInv21 S β₀).toEuclideanLin (Δ • μⱼ)⟫ := by
    rw [← sigmaInv12_transpose_eq_sigmaInv21 hS β₀,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  rw [mahalanobisSepSq_def, ProbabilityTheory.mahalanobisForm_def,
    ProbabilityTheory.mahalanobisForm_def, hInv11, hInv22]
  change Δ ^ 2 * ⟪μⱼ, (sigmaInv11 S β₀).toEuclideanLin μⱼ⟫ +
      2 * Δ * ⟪μⱼ - μᵢ, (sigmaInv21 S β₀).toEuclideanLin μⱼ⟫ +
      ⟪μⱼ - μᵢ, (sigmaInv22 S β₀).toEuclideanLin (μⱼ - μᵢ)⟫ =
    ProbabilityTheory.mahalanobisForm (rotatedCov S β₀) d
  rw [hform_rhs, h12_eq]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Nonnegativity of `mahalanobisSepSq` for positive-definite `S`. -/
theorem mahalanobisSepSq_nonneg {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μᵢ μⱼ : EuclideanSpace ℝ ι) (Δ : ℝ) :
    0 ≤ mahalanobisSepSq S β₀ μᵢ μⱼ Δ := by
  rw [mahalanobisSepSq_eq_mahalanobisForm_rotatedCov hS β₀ μᵢ μⱼ Δ]
  exact ProbabilityTheory.mahalanobisForm_nonneg (posDef_rotatedCov hS β₀) _

/-- Closed-form total variation distance between extreme-point normal densities
$\phi_{0,\mu_i}$ and $\phi_{\Delta,\mu_j}$ from `\eqref{eq:TV_normal}`. -/
theorem tvDist_rotatedNormalDensity_eq {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ : ℝ) (μᵢ μⱼ : EuclideanSpace ℝ ι) (Δ : ℝ) :
    (1 / 2 : ℝ) * tvDist
        (volume.withDensity fun x ↦ ENNReal.ofReal (rotatedNormalDensity S β₀ 0 μᵢ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (rotatedNormalDensity S β₀ Δ μⱼ x)) =
      2 * cdf (gaussianReal 0 1) (Real.sqrt (mahalanobisSepSq S β₀ μᵢ μⱼ Δ) / 2) - 1 ∧
    (1 / 2 : ℝ) * tvDist
        (volume.withDensity fun x ↦ ENNReal.ofReal (rotatedNormalDensity S β₀ 0 μᵢ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (rotatedNormalDensity S β₀ Δ μⱼ x)) =
      cdf (TauCeti.Probability.chiSquaredMeasure 1) (mahalanobisSepSq S β₀ μᵢ μⱼ Δ / 4) := by
  have hS0 : (rotatedCov S β₀).PosDef := posDef_rotatedCov hS β₀
  have hdist : gaussianMahalanobisDist (rotatedCov S β₀)
      (vecOuter μᵢ (aVec 0)) (vecOuter μⱼ (aVec Δ)) =
      Real.sqrt (mahalanobisSepSq S β₀ μᵢ μⱼ Δ) := by
    rw [gaussianMahalanobisDist_def, mahalanobisSepSq_eq_mahalanobisForm_rotatedCov hS β₀ μᵢ μⱼ Δ]
  have hdist_sq : gaussianMahalanobisDist (rotatedCov S β₀)
      (vecOuter μᵢ (aVec 0)) (vecOuter μⱼ (aVec Δ)) ^ 2 =
      mahalanobisSepSq S β₀ μᵢ μⱼ Δ := by
    rw [hdist, Real.sq_sqrt (mahalanobisSepSq_nonneg hS β₀ μᵢ μⱼ Δ)]
  rw [withDensity_rotatedNormalDensity hS β₀ 0 μᵢ, withDensity_rotatedNormalDensity hS β₀ Δ μⱼ]
  exact ⟨by rw [tvDist_multivariateGaussian_eq_cdf_gaussianReal hS0, hdist],
    by rw [tvDist_multivariateGaussian_eq_cdf_chiSquared hS0, hdist_sq]⟩

/-- Completing-the-square identity and lower bound
$\delta^2(\mu_i, \mu_j, \Delta) \ge \Delta^2 \mu_j' \Sigma_{11}^{-1} \mu_j$. -/
theorem mahalanobisSepSq_ge {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μᵢ μⱼ : EuclideanSpace ℝ ι) (Δ : ℝ) :
    mahalanobisSepSq S β₀ μᵢ μⱼ Δ =
      Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μⱼ +
        ‖(CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
          ((μⱼ - μᵢ) - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μⱼ)‖ ^ 2 ∧
      Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μⱼ ≤
        mahalanobisSepSq S β₀ μᵢ μⱼ Δ := by
  have hS11 : (sigma11 S β₀).PosDef := posDef_sigma11 hS β₀
  have hInv11_inv : (sigmaInv11 S β₀)⁻¹⁻¹ = sigmaInv11 S β₀ :=
    Matrix.nonsing_inv_nonsing_inv _ (posDef_sigmaInv11 hS β₀).det_pos.ne'.isUnit
  have hInv22_inv : (sigmaInv22 S β₀)⁻¹⁻¹ = sigmaInv22 S β₀ :=
    Matrix.nonsing_inv_nonsing_inv _ (posDef_sigmaInv22 hS β₀).det_pos.ne'.isUnit
  let Q₂₂ := CFC.sqrt (sigmaInv22 S β₀)
  have hQ₂₂T : Q₂₂ᵀ = Q₂₂ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (sigmaInv22 S β₀))).isHermitian.eq
  have hQ₂₂_sq : Q₂₂ * Q₂₂ = sigmaInv22 S β₀ :=
    CFC.sqrt_mul_sqrt_self _ (posDef_sigmaInv22 hS β₀).posSemidef.nonneg
  have hquad_Q : ∀ u v : EuclideanSpace ℝ ι,
      ⟪Q₂₂.toEuclideanLin u, Q₂₂.toEuclideanLin v⟫ =
        ⟪u, (sigmaInv22 S β₀).toEuclideanLin v⟫ := fun u v ↦ by
    rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hQ₂₂T, hQ₂₂_sq]
  let w := μⱼ - μᵢ
  let C := sigma21 S β₀ * (sigma11 S β₀)⁻¹
  let v := C.toEuclideanLin μⱼ
  have hterm1 : (sigmaInv22 S β₀).toEuclideanLin v = -(sigmaInv21 S β₀).toEuclideanLin μⱼ := by
    ext i
    simp only [v, C, sigmaInv21_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.neg_mulVec, WithLp.ofLp_neg,
      WithLp.ofLp_toLp, Matrix.mul_assoc, neg_neg]
  have hCT : Cᵀ = (sigma11 S β₀)⁻¹ * sigma12 S β₀ := by
    have hS11_invT : (sigma11 S β₀)⁻¹ᵀ = (sigma11 S β₀)⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS11.inv.isHermitian.eq
    dsimp [C]
    rw [Matrix.transpose_mul, hS11_invT, sigma21_eq_transpose hS β₀, Matrix.transpose_transpose]
  have hterm2 : ⟪v, (sigmaInv22 S β₀).toEuclideanLin v⟫ =
      ⟪μⱼ, (sigmaInv11 S β₀).toEuclideanLin μⱼ⟫ -
        ⟪μⱼ, (sigma11 S β₀)⁻¹.toEuclideanLin μⱼ⟫ := by
    have hmat : Cᵀ * sigmaInv22 S β₀ * C = sigmaInv11 S β₀ - (sigma11 S β₀)⁻¹ := by
      rw [hCT, sigmaInv11_eq_woodbury hS β₀]
      dsimp [C]; simp only [Matrix.mul_assoc, add_sub_cancel_left]
    calc
      ⟪C.toEuclideanLin μⱼ, (sigmaInv22 S β₀).toEuclideanLin (C.toEuclideanLin μⱼ)⟫
          = ⟪μⱼ, (Cᵀ * sigmaInv22 S β₀ * C).toEuclideanLin μⱼ⟫ := by
              rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply,
                ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
      _ = ⟪μⱼ, (sigmaInv11 S β₀ - (sigma11 S β₀)⁻¹).toEuclideanLin μⱼ⟫ := by rw [hmat]
      _ = ⟪μⱼ, (sigmaInv11 S β₀).toEuclideanLin μⱼ⟫ -
            ⟪μⱼ, (sigma11 S β₀)⁻¹.toEuclideanLin μⱼ⟫ := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, inner_sub_right]
  have hsymm : ⟪Q₂₂.toEuclideanLin v, Q₂₂.toEuclideanLin w⟫ =
      ⟪Q₂₂.toEuclideanLin w, Q₂₂.toEuclideanLin v⟫ := real_inner_comm _ _
  have hnorm_exp : ‖Q₂₂.toEuclideanLin (w - Δ • v)‖ ^ 2 =
      ⟪w, (sigmaInv22 S β₀).toEuclideanLin w⟫ +
        2 * Δ * ⟪w, (sigmaInv21 S β₀).toEuclideanLin μⱼ⟫ +
        Δ ^ 2 * (⟪μⱼ, (sigmaInv11 S β₀).toEuclideanLin μⱼ⟫ -
          ⟪μⱼ, (sigma11 S β₀)⁻¹.toEuclideanLin μⱼ⟫) := by
    rw [← real_inner_self_eq_norm_sq, map_sub, map_smul, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hsymm, hquad_Q w w, hquad_Q w v, hquad_Q v v, hterm2, hterm1,
      inner_neg_right]
    ring
  have heq : mahalanobisSepSq S β₀ μᵢ μⱼ Δ =
      Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μⱼ +
        ‖Q₂₂.toEuclideanLin (w - Δ • v)‖ ^ 2 := by
    rw [mahalanobisSepSq_def, ProbabilityTheory.mahalanobisForm_def,
      ProbabilityTheory.mahalanobisForm_def, ProbabilityTheory.mahalanobisForm_def,
      hInv11_inv, hInv22_inv, hnorm_exp]
    change Δ ^ 2 * ⟪μⱼ, (sigmaInv11 S β₀).toEuclideanLin μⱼ⟫ +
        2 * Δ * ⟪w, (sigmaInv21 S β₀).toEuclideanLin μⱼ⟫ +
        ⟪w, (sigmaInv22 S β₀).toEuclideanLin w⟫ =
      Δ ^ 2 * ⟪μⱼ, (sigma11 S β₀)⁻¹.toEuclideanLin μⱼ⟫ +
        (⟪w, (sigmaInv22 S β₀).toEuclideanLin w⟫ +
          2 * Δ * ⟪w, (sigmaInv21 S β₀).toEuclideanLin μⱼ⟫ +
          Δ ^ 2 * (⟪μⱼ, (sigmaInv11 S β₀).toEuclideanLin μⱼ⟫ -
            ⟪μⱼ, (sigma11 S β₀)⁻¹.toEuclideanLin μⱼ⟫))
    ring
  exact ⟨heq, by linarith [sq_nonneg ‖Q₂₂.toEuclideanLin (w - Δ • v)‖]⟩

/-- Attainment $\delta_{\min}^2 = d$ of the constrained minimum Mahalanobis separation. -/
theorem exists_mahalanobisSepSq_eq [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ (μᵢ μⱼ : EuclideanSpace ℝ ι) (Δ : ℝ),
      Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μⱼ ≥ d ∧
        mahalanobisSepSq S β₀ μᵢ μⱼ Δ = d := by
  let i₀ : ι := Classical.arbitrary ι
  let μⱼ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have hμⱼ_ne : μⱼ ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (congrArg WithLp.ofLp h0) i₀; simp [μⱼ] at h1
  have hc_pos : 0 < ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μⱼ :=
    ProbabilityTheory.mahalanobisForm_pos_of_ne_zero (posDef_sigma11 hS β₀) hμⱼ_ne
  let Δ : ℝ := Real.sqrt (d / ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μⱼ)
  let μᵢ : EuclideanSpace ℝ ι :=
    μⱼ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μⱼ
  have hΔ_sq : Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μⱼ = d := by
    dsimp [Δ]; rw [Real.sq_sqrt (div_nonneg hd hc_pos.le), div_mul_cancel₀ _ hc_pos.ne']
  refine ⟨μᵢ, μⱼ, Δ, hΔ_sq.ge, ?_⟩
  rw [(mahalanobisSepSq_ge hS β₀ μᵢ μⱼ Δ).1, hΔ_sq]
  have hzero : (μⱼ - μᵢ) - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μⱼ = 0 := by
    dsimp [μᵢ]; abel
  rw [hzero]; simp

/-- `altDensityHull` is nonempty whenever $\iota$ is nonempty, $S$ is positive definite, and
$d \ge 0$. -/
theorem altDensityHull_nonempty [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (altDensityHull S β₀ d).Nonempty := by
  obtain ⟨_, μⱼ, Δ, hge, _⟩ := exists_mahalanobisSepSq_eq hS β₀ hd
  exact ⟨rotatedNormalDensity S β₀ Δ μⱼ, subset_convexHull ℝ _ ⟨Δ, μⱼ, hge, rfl⟩⟩

end MahalanobisSeparation

section LemmaOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 1**:
Under Assumption NA, the minimum total variation distance between $\mathcal{C}_0$ and
$\mathcal{C}_1(d)$ satisfies
$\min_{f \in \mathcal{C}_0,\, g \in \mathcal{C}_1(d)} D_{\mathrm{TV}}(f, g)
  \le F_{\chi^2_1}(d / 4)$. -/
theorem minHullTVDist_le_cdf_chiSquared [Nonempty ι]
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    minHullTVDist S β₀ d ≤ cdf (TauCeti.Probability.chiSquaredMeasure 1) (d / 4) := by
  obtain ⟨μᵢ, μⱼ, Δ, hge, heq⟩ := exists_mahalanobisSepSq_eq hS β₀ hd
  have hbdd : BddBelow {r : ℝ | ∃ f ∈ nullDensityHull S β₀, ∃ g ∈ altDensityHull S β₀ d,
      r = (1 / 2 : ℝ) * tvDist (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x))} :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact mul_nonneg (by positivity) tvDist_nonneg⟩
  rw [minHullTVDist_def]
  calc
    sInf {r : ℝ | ∃ f ∈ nullDensityHull S β₀, ∃ g ∈ altDensityHull S β₀ d,
        r = (1 / 2 : ℝ) * tvDist (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (g x))}
        ≤ (1 / 2 : ℝ) * tvDist
            (volume.withDensity fun x ↦ ENNReal.ofReal (rotatedNormalDensity S β₀ 0 μᵢ x))
            (volume.withDensity fun x ↦ ENNReal.ofReal (rotatedNormalDensity S β₀ Δ μⱼ x)) :=
          csInf_le hbdd ⟨_, subset_convexHull ℝ _ ⟨μᵢ, rfl⟩,
            _, subset_convexHull ℝ _ ⟨Δ, μⱼ, hge, rfl⟩, rfl⟩
    _ = cdf (TauCeti.Probability.chiSquaredMeasure 1) (mahalanobisSepSq S β₀ μᵢ μⱼ Δ / 4) :=
          (tvDist_rotatedNormalDensity_eq hS β₀ μᵢ μⱼ Δ).2
    _ = cdf (TauCeti.Probability.chiSquaredMeasure 1) (d / 4) := by rw [heq]

end LemmaOne

section PropositionOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem chiSqQuantile_nonneg (k : ℝ) (hk : 0 ≤ k) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ chiSqQuantile k α := by
  rw [chiSqQuantile_def]
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · have hae : ∀ᵐ y ∂TauCeti.Probability.chiSquaredMeasure 0, y ∈ Set.Ici (0 : ℝ) := by
      rw [TauCeti.Probability.chiSquaredMeasure_zero]; simp
    exact ordConnected_Ici.quantile_mem hae (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)
  · have hae : ∀ᵐ y ∂TauCeti.Probability.chiSquaredMeasure k, y ∈ Set.Ici (0 : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hk_pos] with y hy
      exact hy.le
    exact ordConnected_Ici.quantile_mem hae (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)

private lemma gaussianReal_zero_one_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  have hint_exp : ∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * Z ω)) P := fun u ↦ by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (u * x)) (P.map Z) := by
      rw [hZ.map_eq]; exact ProbabilityTheory.integrable_exp_mul_gaussianReal u
    exact (integrable_map_measure h1.1 hZ.aemeasurable).mp h1
  have hsubG : ProbabilityTheory.HasSubgaussianMGF Z 1 P :=
    ⟨hint_exp, fun u ↦ by rw [ProbabilityTheory.mgf_gaussianReal hZ u]; simp⟩
  have hpos : P.real {ω | t ≤ Z ω} ≤ Real.exp (-t ^ 2 / 2) := by simpa using hsubG.measure_ge_le ht
  have hneg : P.real {ω | t ≤ -Z ω} ≤ Real.exp (-t ^ 2 / 2) := by
    simpa using hsubG.neg.measure_ge_le ht
  have hsub : {ω | t ≤ |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω} := fun ω hω ↦ by
    rcases le_abs.mp (show t ≤ |Z ω| from hω) with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc
    P.real {ω | t ≤ |Z ω|} ≤ P.real ({ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ Z ω} + P.real {ω | t ≤ -Z ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / 2) + Real.exp (-t ^ 2 / 2) := add_le_add hpos hneg
    _ = 2 * Real.exp (-t ^ 2 / 2) := by ring

private lemma hasLaw_coord_multivariateGaussian_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1) P) (i : ι) :
    HasLaw (fun ω ↦ U ω i) (gaussianReal 0 1) P := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) (S := (1 : Matrix ι ι ℝ)) Matrix.PosSemidef.one (i := i)
  simpa using (HasLaw.mk (by fun_prop) hmp.map_eq).fun_comp hU

private lemma hasLaw_inner_unit_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1) P)
    (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    HasLaw (fun ω ↦ ⟪u, U ω⟫) (gaussianReal 0 1) P := by
  let L : Matrix Unit ι ℝ := Matrix.of (fun _ i ↦ u i)
  have hcov : L * (1 : Matrix ι ι ℝ) * Lᵀ = (1 : Matrix Unit Unit ℝ) := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq]
    have hnorm := EuclideanSpace.real_norm_sq_eq u
    rw [hu, one_pow] at hnorm
    simpa [L, sq] using hnorm.symm
  have hmap1 : HasLaw (fun ω ↦ L.toEuclideanLin (U ω))
      (multivariateGaussian (0 : EuclideanSpace ℝ Unit) (1 : Matrix Unit Unit ℝ)) P := by
    have h := (HasLaw.mk (by fun_prop)
      (TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι)
        Matrix.PosSemidef.one L 0)).fun_comp hU
    simpa only [Function.comp_def, map_zero, add_zero, hcov] using h
  have hfun : (fun ω ↦ (L.toEuclideanLin (U ω)) ()) = fun ω ↦ ⟪u, U ω⟫ := funext fun ω ↦ by
    simp [L, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, mul_comm]
  simpa only [hfun] using hasLaw_coord_multivariateGaussian_one hmap1 ()

/-- **Proposition 1**:
Under Assumption NA, for any $\alpha \in (0, 1)$ and $d = \Delta^2 \mu' \Sigma_{11}^{-1} \mu$,
$$\Pr\bigl[LR > c_\alpha(T)\bigr] \ge 1 - 2k\exp\!\left(-\frac{x}{4k}\right)
  - 2k\exp\!\left(-\frac{x}{8k}\right) - 2\exp\!\left(-\frac{x^2}{128 d}\right),$$
where $x = \max\{0, d - q_{1-\alpha}(k)\}$. -/
theorem clr_power_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (μ : EuclideanSpace ℝ ι)
    {vecR : Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hR : HasLaw vecR (multivariateGaussian (vecOuter μ (aVec (β₀ + Δ))) S) P) :
    let k : ℝ := Fintype.card ι
    let d : ℝ := Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μ
    let q : ℝ := chiSqQuantile k α
    let x : ℝ := max 0 (d - q)
    1 - 2 * k * Real.exp (-x / (4 * k)) - 2 * k * Real.exp (-x / (8 * k)) -
        2 * Real.exp (-x ^ 2 / (128 * d)) ≤
      P.real {ω | condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
        (sufficientStat S β₀ (vecR ω)) < lrStat S β₀ (vecR ω)} := by
  intro k d q x
  have : IsProbabilityMeasure P := hR.isProbabilityMeasure
  have hk_nn : 0 ≤ k := Nat.cast_nonneg _
  have hd_nn : 0 ≤ d :=
    mul_nonneg (sq_nonneg Δ) (ProbabilityTheory.mahalanobisForm_nonneg (posDef_sigma11 hS β₀) μ)
  have hq_nn : 0 ≤ q := chiSqQuantile_nonneg k hk_nn hα
  by_cases hxq_nonpos : d ≤ q
  · have hx0 : x = 0 := max_eq_left (sub_nonpos.mpr hxq_nonpos)
    have hrhs_nonpos :
        1 - 2 * k * Real.exp (-x / (4 * k)) - 2 * k * Real.exp (-x / (8 * k)) -
          2 * Real.exp (-x ^ 2 / (128 * d)) ≤ 0 := by
      rw [hx0]
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      linarith
    exact hrhs_nonpos.trans measureReal_nonneg
  · push Not at hxq_nonpos
    have hd_pos : 0 < d := hq_nn.trans_lt hxq_nonpos
    have hx_eq : x = d - q := max_eq_right (sub_pos.mpr hxq_nonpos).le
    have hx_pos : 0 < x := hx_eq ▸ sub_pos.mpr hxq_nonpos
    have hcard_ne : Fintype.card ι ≠ 0 := fun hc0 ↦ by
      have hemp : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc0
      have hμ0 : μ = 0 := Subsingleton.elim _ _
      simp [d, hμ0] at hd_pos
    have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard_ne)
    have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard_ne)
    let vecR' : Ω → EuclideanSpace ℝ (Fin 2 × ι) := hR.aemeasurable.mk vecR
    have hvecR'_meas : Measurable vecR' := hR.aemeasurable.measurable_mk
    have hvecR'_ae : vecR =ᵐ[P] vecR' := hR.aemeasurable.ae_eq_mk
    have hR' : HasLaw vecR' (multivariateGaussian (vecOuter μ (aVec (β₀ + Δ))) S) P :=
      hR.congr hvecR'_ae.symm
    let mS : EuclideanSpace ℝ ι := Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)
    have hmS_sq : ‖mS‖ ^ 2 = d := by
      dsimp [mS, d]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        ← ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt (posDef_sigma11 hS β₀)]
    have hmS_pos : 0 < ‖mS‖ := by
      by_contra h0; push Not at h0
      have h0' : ‖mS‖ = 0 := le_antisymm h0 (norm_nonneg mS)
      rw [h0', sq, mul_zero] at hmS_sq; linarith
    let US : Ω → EuclideanSpace ℝ ι := fun ω ↦ pivotalStat S β₀ (vecR' ω) - mS
    have hUS_meas : Measurable US :=
      ((measurable_pivotalStat S β₀).comp hvecR'_meas).sub measurable_const
    have hUS_law : HasLaw US (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1) P := by
      have hpiv := hasLaw_pivotalStat hS β₀ Δ μ hR'
      have haff := (HasLaw.mk (by fun_prop)
        (TauCeti.Probability.map_affine_multivariateGaussian mS Matrix.PosSemidef.one
          (1 : Matrix ι ι ℝ) (-mS))).fun_comp hpiv
      have hfun : (fun ω ↦ (1 : Matrix ι ι ℝ).toEuclideanLin (pivotalStat S β₀ (vecR' ω)) + -mS) =
          US := by ext ω i; simp [US, sub_eq_add_neg]
      have hid_mS : (1 : Matrix ι ι ℝ).toEuclideanLin mS = mS := by
        ext i; simp [Matrix.toEuclideanLin]
      simpa only [Function.comp_def, hfun, hid_mS, add_neg_cancel, Matrix.mul_one,
        Matrix.transpose_one] using haff
    let W : Ω → EuclideanSpace ℝ ι := fun ω ↦
      ((CFC.sqrt (quadCovMatrix S (β₀ + Δ)))⁻¹ * kronRowMat (bVec (β₀ + Δ))).toEuclideanLin
        (vecR' ω)
    have hW_meas : Measurable W := by dsimp [W]; fun_prop
    have hW_law : HasLaw W (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1) P := by
      have hlin : HasLaw (fun ω ↦ (kronRowMat (bVec (β₀ + Δ))).toEuclideanLin (vecR' ω))
          (multivariateGaussian 0 (quadCovMatrix S (β₀ + Δ))) P := by
        refine (HasLaw.mk (by fun_prop) ?_).fun_comp hR'
        have hmean : (kronRowMat (bVec (β₀ + Δ))).toEuclideanLin
            (vecOuter μ (aVec (β₀ + Δ))) = 0 := by
          rw [kronRowMat_toEuclideanLin_vecOuter, bVec_zero, bVec_one, aVec_zero, aVec_one]; simp
        have hcov : kronRowMat (bVec (β₀ + Δ)) * S * (kronRowMat (bVec (β₀ + Δ)))ᵀ =
            quadCovMatrix S (β₀ + Δ) := by
          rw [kronRowMat_def, quadCovMatrix_def]; ext i j
          simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, eq_comm]
        simpa only [add_zero, hmean, hcov] using
          TauCeti.Probability.map_affine_multivariateGaussian (vecOuter μ (aVec (β₀ + Δ)))
            hS.posSemidef (kronRowMat (bVec (β₀ + Δ))) 0
      have hwh := (HasLaw.mk (by fun_prop)
        (ProbabilityTheory.map_inv_cfcSqrt_multivariateGaussian
          (posDef_quadCovMatrix hS (β₀ + Δ)) (0 : EuclideanSpace ℝ ι))).fun_comp hlin
      have hfun : (fun ω ↦ ((CFC.sqrt (quadCovMatrix S (β₀ + Δ)))⁻¹).toEuclideanLin
          ((kronRowMat (bVec (β₀ + Δ))).toEuclideanLin (vecR' ω))) = W := by
        ext ω i; simp [W, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      simpa only [Function.comp_def, hfun, map_zero] using hwh
    have hQstar_eq : ∀ ω, quadObj S (β₀ + Δ) (vecR' ω) = ∑ i : ι, (W ω i) ^ 2 := fun ω ↦ by
      rw [quadObj_def,
        ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt (posDef_quadCovMatrix hS (β₀ + Δ)),
        EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; simp [W, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    let B₁ : Set Ω := {ω | x / 2 ≤ quadObj S (β₀ + Δ) (vecR' ω)}
    let B₂ : Set Ω := {ω | ⟪mS, US ω⟫ ≤ -x / 4}
    have hB₁_meas : MeasurableSet B₁ := by
      have hm : Measurable (fun ω ↦ quadObj S (β₀ + Δ) (vecR' ω)) := by
        simp_rw [hQstar_eq]; fun_prop
      exact measurableSet_le measurable_const hm
    have hB₂_meas : MeasurableSet B₂ := measurableSet_le (by fun_prop) measurable_const
    let E' : Set Ω := {ω | condCriticalValue
      (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
      (sufficientStat S β₀ (vecR' ω)) < lrStat S β₀ (vecR' ω)}
    have hsub_compl : (B₁ ∪ B₂)ᶜ ⊆ E' := by
      intro ω hω
      rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
      have h1 : quadObj S (β₀ + Δ) (vecR' ω) < x / 2 := not_le.mp hω.1
      have h2 : -x / 4 < ⟪mS, US ω⟫ := not_le.mp hω.2
      have hQ0 : d + 2 * ⟪mS, US ω⟫ ≤ quadObj S β₀ (vecR' ω) := by
        have hpiv_eq : pivotalStat S β₀ (vecR' ω) = mS + US ω := by simp [US]
        rw [quadObj_beta0_eq_arStat hS β₀, arStat_def, hpiv_eq, norm_add_sq_real, hmS_sq]
        linarith [sq_nonneg ‖US ω‖]
      have hdiff_gt : q < quadObj S β₀ (vecR' ω) - quadObj S (β₀ + Δ) (vecR' ω) := by linarith
      calc
        condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
            (sufficientStat S β₀ (vecR' ω))
            ≤ q := condCriticalValue_lr_le_chiSqQuantile hS β₀ hα _
        _ < quadObj S β₀ (vecR' ω) - quadObj S (β₀ + Δ) (vecR' ω) := hdiff_gt
        _ ≤ lrStat S β₀ (vecR' ω) := quadObj_sub_le_lrStat hS β₀ (β₀ + Δ) (vecR' ω)
    have hB₁_le : P.real B₁ ≤ 2 * k * Real.exp (-x / (4 * k)) := by
      let t₁ : ℝ := Real.sqrt (x / (2 * k))
      have ht₁_nn : 0 ≤ t₁ := Real.sqrt_nonneg _
      have ht₁_sq : t₁ ^ 2 = x / (2 * k) := Real.sq_sqrt (by positivity)
      have hB₁_sub : B₁ ⊆ ⋃ i : ι, {ω | t₁ ≤ |W ω i|} := by
        intro ω hω; rw [Set.mem_iUnion]; by_contra hall; push Not at hall
        have hsum_lt : ∑ i : ι, (W ω i) ^ 2 < x / 2 := by
          have hterm : ∀ i : ι, (W ω i) ^ 2 < x / (2 * k) := fun i ↦ by
            have hi : |(W ω).ofLp i| < t₁ := not_le.mp (hall i)
            have hsq : |W ω i| ^ 2 < t₁ ^ 2 :=
              sq_lt_sq.mpr (by rwa [abs_abs, abs_of_nonneg ht₁_nn])
            rwa [sq_abs, ht₁_sq] at hsq
          calc
            ∑ i : ι, (W ω i) ^ 2 < ∑ _ : ι, (x / (2 * k)) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
            _ = k * (x / (2 * k)) := by simp [k]
            _ = x / 2 := by field_simp [hk_pos.ne']
        have hge : x / 2 ≤ ∑ i : ι, (W ω i) ^ 2 := by
          simpa only [B₁, Set.mem_ofPred_eq, hQstar_eq] using hω
        linarith
      have hi_le : ∀ i : ι, P.real {ω | t₁ ≤ |W ω i|} ≤ 2 * Real.exp (-x / (4 * k)) := fun i ↦ by
        have htail := gaussianReal_zero_one_abs_ge_le
          (hasLaw_coord_multivariateGaussian_one hW_law i) ht₁_nn
        have hexp_eq : -t₁ ^ 2 / 2 = -x / (4 * k) := by rw [ht₁_sq]; ring
        rwa [hexp_eq] at htail
      calc
        P.real B₁ ≤ P.real (⋃ i : ι, {ω | t₁ ≤ |W ω i|}) := measureReal_mono hB₁_sub
        _ ≤ ∑ i : ι, P.real {ω | t₁ ≤ |W ω i|} := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ : ι, 2 * Real.exp (-x / (4 * k)) := Finset.sum_le_sum fun i _ ↦ hi_le i
        _ = 2 * k * Real.exp (-x / (4 * k)) := by simp [k, mul_assoc, mul_left_comm]
    have hB₂_le : P.real B₂ ≤ 2 * Real.exp (-x ^ 2 / (128 * d)) := by
      let u : EuclideanSpace ℝ ι := ‖mS‖⁻¹ • mS
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmS_pos),
          inv_mul_cancel₀ hmS_pos.ne']
      have hmS_eq : mS = ‖mS‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hmS_pos.ne']
      let Z : Ω → ℝ := fun ω ↦ ⟪u, US ω⟫
      have hZ_law : HasLaw Z (gaussianReal 0 1) P :=
        hasLaw_inner_unit_multivariateGaussian hUS_law u hu_norm
      let t₂ : ℝ := x / (4 * ‖mS‖)
      have ht₂_nn : 0 ≤ t₂ := by positivity
      have hB₂_sub : B₂ ⊆ {ω | t₂ ≤ |Z ω|} := fun ω hω ↦ by
        have h1 : ‖mS‖ * Z ω ≤ -x / 4 := by
          have h1' : ⟪mS, US ω⟫ ≤ -x / 4 := hω
          rwa [hmS_eq, real_inner_smul_left] at h1'
        have h2 : t₂ ≤ -Z ω := by dsimp [t₂]; rw [div_le_iff₀ (by positivity)]; linarith
        exact h2.trans (neg_le_abs _)
      have hexp_le : -t₂ ^ 2 / 2 ≤ -x ^ 2 / (128 * d) := by
        have ht₂_sq : -t₂ ^ 2 / 2 = -x ^ 2 / (32 * d) := by
          dsimp [t₂]; rw [div_pow, mul_pow, hmS_sq]; ring
        rw [ht₂_sq, neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith))
      calc
        P.real B₂ ≤ P.real {ω | t₂ ≤ |Z ω|} := measureReal_mono hB₂_sub
        _ ≤ 2 * Real.exp (-t₂ ^ 2 / 2) := gaussianReal_zero_one_abs_ge_le hZ_law ht₂_nn
        _ ≤ 2 * Real.exp (-x ^ 2 / (128 * d)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
    have hE_eq : P.real {ω | condCriticalValue
        (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α
        (sufficientStat S β₀ (vecR ω)) < lrStat S β₀ (vecR ω)} = P.real E' := by
      refine measureReal_congr ?_
      filter_upwards [hvecR'_ae] with ω hω; simp [E', hω]
    have hmid_nn : 0 ≤ 2 * k * Real.exp (-x / (8 * k)) := by positivity
    rw [hE_eq]
    calc
      1 - 2 * k * Real.exp (-x / (4 * k)) - 2 * k * Real.exp (-x / (8 * k)) -
          2 * Real.exp (-x ^ 2 / (128 * d))
          ≤ 1 - P.real B₁ - P.real B₂ := by linarith
      _ ≤ 1 - P.real (B₁ ∪ B₂) := by linarith [measureReal_union_le (μ := P) B₁ B₂]
      _ = P.real (B₁ ∪ B₂)ᶜ := (probReal_compl_eq_one_sub (hB₁_meas.union hB₂_meas)).symm
      _ ≤ P.real E' := measureReal_mono hsub_compl

end PropositionOne

end Papers.arxiv_2603_21004

end
