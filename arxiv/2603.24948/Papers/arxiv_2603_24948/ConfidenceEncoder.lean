module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenwen Zhou, Xiaodong Feng, Ling Guo, and Hao Wu, "Latent representation learning based model
correction and uncertainty quantification for PDEs", arXiv:2603.24948 (v1),
https://arxiv.org/abs/2603.24948v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_24948/README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Confidence-Aware Encoder and KL Regularization for LVM-GP

This module formalizes the Confidence-Aware Encoder of the Latent Variable Model–Gaussian Process
(LVM-GP) framework, its induced multivariate Gaussian distribution, Gaussian-process prior
preservation, and the closed-form Kullback–Leibler divergence regularizer together with its
Monte Carlo estimator.

Given an input point `x ∈ ℝᵈ`, a confidence gate `m(x) ∈ [0, 1]ᴹ`, a deterministic feature map
`z̄(x) ∈ ℝᴹ`, and a Gaussian-process latent prior `z₀(x, ω) ∈ ℝᴹ`, the encoder forms the affine
interpolation
`z₁(x, ω) = diag(m(x)) z̄(x) + diag(1 - m(x)) z₀(x, ω)`.
When `z₀(x, ·) ~ N(0, I_M)`, the induced marginal law is
`q_E(z₁ | x) = N(diag(m(x)) z̄(x), diag(1 - m(x))²)`,
and the process `z₁` remains a Gaussian process whenever `z₀` is one.

For strictly sub-unit confidence (`∀ i, m(x)_i < 1`), the pointwise relative entropy against the
isotropic standard Gaussian prior `N(0, I_M)` is finite and evaluates in closed form to
`(1 / 2) * ∑ i, ((m(x)_i * z̄(x)_i)² + (1 - m(x)_i)² - 1 - 2 * log (1 - m(x)_i))`.
If any coordinate saturates (`∃ i, m(x)_i = 1`), the covariance becomes singular and the KL
divergence equals `∞`, preventing latent variance collapse. Conversely, the KL divergence vanishes
precisely when `m(x) = 0`. Moreover, the empirical log-density difference estimator is exactly
unbiased under `q_E(· | x)`.

## Main declarations

* `Papers.arxiv_2603_24948.ConfidenceEncoder`: confidence-aware encoder bundling
  `confidence : ℝᵈ → ℝᴹ` (valued in `[0, 1]ᴹ`) and `feature : ℝᵈ → ℝᴹ`.
* `Papers.arxiv_2603_24948.ConfidenceEncoder.encode`, `encode_def`, `encode_apply`,
  `encode_eq_feature_of_confidence_one`, `encode_eq_prior_of_confidence_zero`: latent encoding map
  and its unfolding, coordinatewise, and boundary characterizations.
* `Papers.arxiv_2603_24948.ConfidenceEncoder.meanVec`, `meanVec_def`, `meanVec_apply`,
  `covMatrix`, `covMatrix_def`, `covMatrix_apply`, `covMatrix_posSemidef`,
  `covMatrix_posDef`, `inducedLaw`, `inducedLaw_def`: induced Gaussian mean, diagonal covariance,
  and distribution `q_E(z₁ | x)`.
* `Papers.arxiv_2603_24948.ConfidenceEncoder.law_encode_general_cov`,
  `law_encode_eq_inducedLaw`, `isGaussianProcess_encode`: pushforward Gaussian law for general and
  unit-diagonal prior covariance, and preservation of Gaussian processes.
* `Papers.arxiv_2603_24948.ConfidenceEncoder.pointwiseKL`, `pointwiseKL_def`,
  `pointwiseKL_ne_top`, `toReal_pointwiseKL_eq`, `pointwiseKL_eq_top_of_confidence_one`,
  `pointwiseKL_eq_zero_iff`: closed-form KL divergence, collapse-prevention divergence at
  `m_i = 1`, and zero-KL characterization.
* `Papers.arxiv_2603_24948.ConfidenceEncoder.ennrealRegLoss`, `ennrealRegLoss_def`,
  `ennrealRegLoss_eq_top_of_measurableSet`, `ennrealRegLoss_eq_top_of_confidence_one`,
  `measurable_pointwiseKL`, `ennrealRegLoss_eq_zero_iff`, `ennrealRegLoss_eq_ofReal_regLoss`,
  `ennrealRegLoss_ne_top`, `toReal_ennrealRegLoss_eq_regLoss`: extended-nonnegative domain KL
  regularizer guarding `ENNReal.toReal ⊤ = 0`, domain-level collapse prevention, zero-KL
  characterization, and finite-domain bridge to `regLoss`.
* `Papers.arxiv_2603_24948.ConfidenceEncoder.regLoss`, `regLoss_def`, `regLoss_nonneg`,
  `regLoss_eq_zero_iff`, `empiricalPointwiseKL`, `empiricalPointwiseKL_def`,
  `empiricalRegLoss`, `empiricalRegLoss_def`, `integrable_empiricalPointwiseKL`,
  `integral_empiricalPointwiseKL_eq_pointwiseKL`, `integral_empiricalRegLoss_eq`:
  real-valued domain-averaged KL regularizer, Monte Carlo log-density ratio estimator, and exact
  single-point and multi-sample unbiasedness.
* `Papers.arxiv_2603_24948.exampleEncoder`, `exampleEncoder_confidence`, `exampleEncoder_feature`,
  `exampleEncoder_confidence_lt_one`, `exampleEncoder_pointwiseKL_ne_top`,
  `toReal_exampleEncoder_pointwiseKL`: concrete non-degenerate witness on `d = 1, M = 2`.
* `Papers.arxiv_2603_24948.example2DEncoder`, `example2DEncoder_confidence`,
  `example2DEncoder_feature`, `example2DEncoder_confidence_lt_one`,
  `continuous_example2DEncoder_confidence`, `continuous_example2DEncoder_feature`,
  `example2DEncoder_pointwiseKL_ne_top`, `example2DEncoder_ennrealRegLoss_ne_top`,
  `toReal_example2DEncoder_ennrealRegLoss`, `example2DEncoder_regLoss_pos`: spatially varying
  non-degenerate witness on `ℝ²` (`d = 2, M = 2`).

## Source correspondence

* `\label{eq:encoder_z_method}` (lines 161–171, 219–229 of `LVM_GP_CM_modified_version.tex`):
  `Papers.arxiv_2603_24948.ConfidenceEncoder`, `ConfidenceEncoder.encode`, `encode_def`,
  `encode_apply`, `encode_eq_feature_of_confidence_one`,
  `encode_eq_prior_of_confidence_zero`, `isGaussianProcess_encode`.
* Induced encoder law `q_E(z₁ | x)` (lines 201–203, 368–371):
  `ConfidenceEncoder.meanVec`, `meanVec_def`, `ConfidenceEncoder.covMatrix`, `covMatrix_def`,
  `covMatrix_apply`, `ConfidenceEncoder.inducedLaw`, `inducedLaw_def`,
  `law_encode_general_cov`, `law_encode_eq_inducedLaw`.
* `\label{eq:reg loss}` (lines 195–203, 372–385):
  `ConfidenceEncoder.pointwiseKL`, `pointwiseKL_def`, `pointwiseKL_ne_top`, `toReal_pointwiseKL_eq`,
  `pointwiseKL_eq_top_of_confidence_one`, `pointwiseKL_eq_zero_iff`,
  `ConfidenceEncoder.ennrealRegLoss`, `ennrealRegLoss_def`,
  `ennrealRegLoss_eq_top_of_confidence_one`, `ennrealRegLoss_eq_zero_iff`,
  `toReal_ennrealRegLoss_eq_regLoss`, `ConfidenceEncoder.regLoss`, `regLoss_def`, `regLoss_nonneg`,
  `regLoss_eq_zero_iff`, `ConfidenceEncoder.empiricalPointwiseKL`, `empiricalPointwiseKL_def`,
  `ConfidenceEncoder.empiricalRegLoss`, `empiricalRegLoss_def`,
  `integral_empiricalPointwiseKL_eq_pointwiseKL`, `integral_empiricalRegLoss_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2603_24948

/-! ### 1. Confidence-Aware Encoder -/

/-- A **confidence-aware encoder** mapping spatial coordinates `x ∈ ℝᵈ` to a confidence vector
`m(x) ∈ [0, 1]ᴹ` and a deterministic latent feature vector `z̄(x) ∈ ℝᴹ`. -/
@[ext]
structure ConfidenceEncoder (d M : ℕ) where
  /-- Coordinatewise confidence gate `m(x) ∈ [0, 1]ᴹ`. -/
  confidence : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)
  /-- Deterministic latent feature map `z̄(x) ∈ ℝᴹ`. -/
  feature : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)
  /-- Every confidence coordinate lies in the closed unit interval `[0, 1]`. -/
  confidence_mem_Icc : ∀ x i, confidence x i ∈ Set.Icc (0 : ℝ) 1

namespace ConfidenceEncoder

variable {d M : ℕ}

/-- Every confidence coordinate is nonnegative. -/
theorem confidence_nonneg (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    0 ≤ E.confidence x i :=
  (E.confidence_mem_Icc x i).1

/-- Every confidence coordinate is at most `1`. -/
theorem confidence_le_one (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    E.confidence x i ≤ 1 :=
  (E.confidence_mem_Icc x i).2

/-- The complementary prior weight `1 - m(x)_i` is nonnegative. -/
theorem one_sub_confidence_nonneg (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin M) : 0 ≤ 1 - E.confidence x i :=
  sub_nonneg.mpr (E.confidence_le_one x i)

/-- The **encoded latent field** `z₁(x, ω) = diag(m(x)) z̄(x) + diag(1 - m(x)) z₀(x, ω)`
interpolating between the deterministic feature `z̄(x)` and the prior field `z₀(x, ω)`. -/
def encode {Ω_E : Type*} (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) : EuclideanSpace ℝ (Fin M) :=
  (Matrix.diagonal (E.confidence x)).toEuclideanLin (E.feature x) +
    (Matrix.diagonal (fun i ↦ 1 - E.confidence x i)).toEuclideanLin (z₀ x ω)

/-- Unfolding lemma for `ConfidenceEncoder.encode`. -/
theorem encode_def {Ω_E : Type*} (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    E.encode z₀ x ω =
      (Matrix.diagonal (E.confidence x)).toEuclideanLin (E.feature x) +
        (Matrix.diagonal (fun i ↦ 1 - E.confidence x i)).toEuclideanLin (z₀ x ω) :=
  rfl

/-- Coordinatewise evaluation of the confidence-aware encoder:
`z₁(x, ω)_i = m(x)_i * z̄(x)_i + (1 - m(x)_i) * z₀(x, ω)_i`. -/
@[simp]
theorem encode_apply {Ω_E : Type*} (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) (i : Fin M) :
    E.encode z₀ x ω i =
      E.confidence x i * E.feature x i + (1 - E.confidence x i) * z₀ x ω i := by
  simp [encode, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- At full confidence (`m(x) = 1`), the encoder outputs the deterministic feature `z̄(x)`. -/
theorem encode_eq_feature_of_confidence_one {Ω_E : Type*} (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) (h : ∀ i, E.confidence x i = 1) :
    E.encode z₀ x ω = E.feature x := by
  ext i
  simp [encode_apply, h i]

/-- At zero confidence (`m(x) = 0`), the encoder falls back to the latent prior `z₀(x, ω)`. -/
theorem encode_eq_prior_of_confidence_zero {Ω_E : Type*} (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) (h : ∀ i, E.confidence x i = 0) :
    E.encode z₀ x ω = z₀ x ω := by
  ext i
  simp [encode_apply, h i]

/-! ### 2. Induced Gaussian Law and GP Prior Preservation -/

/-- The mean vector `diag(m(x)) z̄(x)` of the induced encoder distribution `q_E(z₁ | x)`. -/
def meanVec (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin M) :=
  (Matrix.diagonal (E.confidence x)).toEuclideanLin (E.feature x)

/-- Unfolding lemma for `ConfidenceEncoder.meanVec`. -/
theorem meanVec_def (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) :
    E.meanVec x = (Matrix.diagonal (E.confidence x)).toEuclideanLin (E.feature x) :=
  rfl

/-- Coordinatewise evaluation of `meanVec`. -/
@[simp]
theorem meanVec_apply (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    E.meanVec x i = E.confidence x i * E.feature x i := by
  simp [meanVec, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- The diagonal covariance matrix `diag(1 - m(x))²` of the induced encoder distribution
`q_E(z₁ | x)`. -/
def covMatrix (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun i ↦ (1 - E.confidence x i) ^ 2)

/-- Unfolding lemma for `ConfidenceEncoder.covMatrix`. -/
theorem covMatrix_def (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) :
    E.covMatrix x = Matrix.diagonal (fun i ↦ (1 - E.confidence x i) ^ 2) :=
  rfl

/-- Coordinatewise evaluation of `ConfidenceEncoder.covMatrix`. -/
@[simp]
theorem covMatrix_apply (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin M) :
    E.covMatrix x i j = if i = j then (1 - E.confidence x i) ^ 2 else 0 := by
  simp [covMatrix, Matrix.diagonal_apply]

/-- The induced covariance matrix `diag(1 - m(x))²` is always positive semidefinite. -/
theorem covMatrix_posSemidef (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) :
    (E.covMatrix x).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sq_nonneg (1 - E.confidence x i)

/-- The induced covariance matrix `diag(1 - m(x))²` is positive definite whenever every confidence
coordinate is strictly less than `1`. -/
theorem covMatrix_posDef (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d))
    (h : ∀ i, E.confidence x i < 1) : (E.covMatrix x).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ sq_pos_of_pos (sub_pos.mpr (h i))

/-- The **induced encoder distribution**
`q_E(z₁ | x) = N(diag(m(x)) z̄(x), diag(1 - m(x))²)` on `ℝᴹ`. -/
def inducedLaw (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin M)) :=
  multivariateGaussian (E.meanVec x) (E.covMatrix x)

/-- Unfolding lemma for `ConfidenceEncoder.inducedLaw`. -/
theorem inducedLaw_def (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) :
    E.inducedLaw x = multivariateGaussian (E.meanVec x) (E.covMatrix x) :=
  rfl

/-- The induced encoder distribution `q_E(z₁ | x)` is a probability measure. -/
instance isProbabilityMeasure_inducedLaw (E : ConfidenceEncoder d M)
    (x : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (E.inducedLaw x) := by
  unfold inducedLaw
  infer_instance

/-- **General-covariance pushforward law**: if the latent prior `z₀(x, ·)` has centered
multivariate Gaussian law `N(0, K_{xx})` under `P` with `K_{xx}` positive semidefinite, then
the encoded latent vector `z₁(x, ·)` has law `N(meanVec(x), D K_{xx} D)` where
`D = diag(1 - m(x))`. -/
theorem law_encode_general_cov {Ω_E : Type*} [MeasurableSpace Ω_E] {P : Measure Ω_E}
    (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) {Kxx : Matrix (Fin M) (Fin M) ℝ} (hK : Kxx.PosSemidef)
    (hz₀ : HasLaw (z₀ x) (multivariateGaussian 0 Kxx) P) :
    P.map (fun ω ↦ E.encode z₀ x ω) =
      multivariateGaussian (E.meanVec x)
        (Matrix.diagonal (fun i ↦ 1 - E.confidence x i) * Kxx *
          Matrix.diagonal (fun i ↦ 1 - E.confidence x i)) := by
  set D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i ↦ 1 - E.confidence x i)
  have hcomp : (fun ω ↦ E.encode z₀ x ω) =
      (fun v : EuclideanSpace ℝ (Fin M) ↦ D.toEuclideanLin v + E.meanVec x) ∘ z₀ x := by
    funext ω
    simp only [Function.comp_apply, encode, meanVec, D, add_comm]
  have hmeas :
      Measurable (fun v : EuclideanSpace ℝ (Fin M) ↦ D.toEuclideanLin v + E.meanVec x) := by
    change Measurable (fun v : EuclideanSpace ℝ (Fin M) ↦
      D.toEuclideanLin.toContinuousLinearMap v + E.meanVec x)
    fun_prop
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hz₀.aemeasurable,
    hz₀.map_eq, map_affine_multivariateGaussian 0 hK D (E.meanVec x)]
  simp [D]

/-- **Unit-diagonal prior pushforward law**: when `z₀(x, ·) ~ N(0, I_M)` under `P`, the encoded
latent vector `z₁(x, ·)` has law `E.inducedLaw x = N(diag(m(x)) z̄(x), diag(1 - m(x))²)`. -/
theorem law_encode_eq_inducedLaw {Ω_E : Type*} [MeasurableSpace Ω_E] {P : Measure Ω_E}
    (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d))
    (hz₀ : HasLaw (z₀ x) (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)) P) :
    P.map (fun ω ↦ E.encode z₀ x ω) = E.inducedLaw x := by
  rw [E.law_encode_general_cov z₀ x Matrix.PosSemidef.one hz₀, inducedLaw, covMatrix]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, sq]

/-- **Gaussian process preservation**: if `z₀` is a Gaussian process on `ℝᵈ` valued in `ℝᴹ`, then
the confidence-aware encoded field `E.encode z₀` is also a Gaussian process. -/
theorem isGaussianProcess_encode {Ω_E : Type*} [MeasurableSpace Ω_E] {P : Measure Ω_E}
    (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (hz₀ : IsGaussianProcess z₀ P) :
    IsGaussianProcess (E.encode z₀) P := by
  let L : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    fun x ↦ (Matrix.diagonal (fun i ↦ 1 - E.confidence x i)).toEuclideanLin.toContinuousLinearMap
  have hlin : IsGaussianProcess (fun x ω ↦ L x (z₀ x ω)) P := hz₀.comp_left L
  refine ⟨fun I ↦ ?_⟩
  have hI := hlin.hasGaussianLaw I
  set c : I → EuclideanSpace ℝ (Fin M) := fun x ↦ E.meanVec x.1
  have hEq : (fun ω ↦ I.restrict (E.encode z₀ · ω)) =
      (fun f : I → EuclideanSpace ℝ (Fin M) ↦ c + f) ∘
        (fun ω ↦ I.restrict (fun x ↦ L x (z₀ x ω))) := by
    funext ω
    ext x i
    simp [c, L, Finset.restrict_def, encode, meanVec]
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact (measurable_const_add c).comp_aemeasurable hI.aemeasurable
  · rw [hEq, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_add c).aemeasurable
      hI.aemeasurable]
    have := hI.isGaussian_map
    infer_instance

/-! ### 3. Closed-Form KL Regularization and Collapse Prevention -/

/-- The **pointwise KL divergence** `D_KL(q_E(z₁ | x) ‖ N(0, I_M))` between the induced encoder
distribution at `x` and the isotropic standard Gaussian prior `N(0, I_M)`. -/
def pointwiseKL (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  klDiv (E.inducedLaw x) (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ))

/-- Unfolding lemma for `ConfidenceEncoder.pointwiseKL`. -/
theorem pointwiseKL_def (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d)) :
    E.pointwiseKL x =
      klDiv (E.inducedLaw x) (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)) :=
  rfl

/-- Whenever every confidence coordinate at `x` is strictly less than `1`, the pointwise KL
divergence `D_KL(q_E(z₁ | x) ‖ N(0, I_M))` is finite. -/
theorem pointwiseKL_ne_top (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d))
    (h : ∀ i, E.confidence x i < 1) : E.pointwiseKL x ≠ ⊤ :=
  klDiv_multivariateGaussian_ne_top (E.covMatrix_posDef x h) Matrix.PosDef.one

/-- **Closed-form pointwise KL divergence**: whenever `∀ i, m(x)_i < 1`,
`D_KL(q_E(z₁ | x) ‖ N(0, I_M))` equals
`(1 / 2) * ∑ i, ((m(x)_i * z̄(x)_i)² + (1 - m(x)_i)² - 1 - 2 * log (1 - m(x)_i))`. -/
theorem toReal_pointwiseKL_eq (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d))
    (h : ∀ i, E.confidence x i < 1) :
    (E.pointwiseKL x).toReal =
      (1 / 2 : ℝ) * ∑ i : Fin M,
        ((E.confidence x i * E.feature x i) ^ 2 + (1 - E.confidence x i) ^ 2 - 1 -
          2 * Real.log (1 - E.confidence x i)) := by
  have hpos : ∀ i : Fin M, 0 < 1 - E.confidence x i := fun i ↦ sub_pos.mpr (h i)
  have hdet_pos : 0 < (E.covMatrix x).det := (E.covMatrix_posDef x h).det_pos
  have hlog : Real.log ((1 : Matrix (Fin M) (Fin M) ℝ).det / (E.covMatrix x).det) =
      ∑ i : Fin M, -(2 * Real.log (1 - E.confidence x i)) := by
    rw [Matrix.det_one, covMatrix, Matrix.det_diagonal, Real.log_div one_ne_zero (by
      rw [← Matrix.det_diagonal]; exact hdet_pos.ne'), Real.log_one, zero_sub,
      Real.log_prod (fun i _ ↦ (sq_pos_of_pos (hpos i)).ne'), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_pow]
    push_cast
    ring
  have htr : ((1 : Matrix (Fin M) (Fin M) ℝ)⁻¹ * E.covMatrix x).trace =
      ∑ i : Fin M, (1 - E.confidence x i) ^ 2 := by
    simp [covMatrix, Matrix.trace_diagonal]
  have hnorm : ⟪(0 : EuclideanSpace ℝ (Fin M)) - E.meanVec x,
      (1 : Matrix (Fin M) (Fin M) ℝ)⁻¹.toEuclideanLin (0 - E.meanVec x)⟫ =
      ∑ i : Fin M, (E.confidence x i * E.feature x i) ^ 2 := by
    have hone : (1 : Matrix (Fin M) (Fin M) ℝ)⁻¹.toEuclideanLin (E.meanVec x) = E.meanVec x := by
      ext i
      simp
    rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg, hone,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, meanVec_apply]
  have hcard : (Fintype.card (Fin M) : ℝ) = ∑ _i : Fin M, (1 : ℝ) := by simp
  rw [pointwiseKL, inducedLaw,
    toReal_klDiv_multivariateGaussian (E.meanVec x) 0 (E.covMatrix_posDef x h) Matrix.PosDef.one,
    hlog, htr, hnorm, hcard]
  have hsum : (∑ i : Fin M, -(2 * Real.log (1 - E.confidence x i))) -
      (∑ _i : Fin M, (1 : ℝ)) + (∑ i : Fin M, (1 - E.confidence x i) ^ 2) +
      (∑ i : Fin M, (E.confidence x i * E.feature x i) ^ 2) =
      ∑ i : Fin M, ((E.confidence x i * E.feature x i) ^ 2 + (1 - E.confidence x i) ^ 2 - 1 -
        2 * Real.log (1 - E.confidence x i)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, one_div]

/-- **Degeneracy / collapse prevention**: if any coordinate saturates to `m(x)_i = 1`, the induced
Gaussian distribution `q_E(z₁ | x)` becomes singular with respect to Lebesgue measure (and hence
with respect to `N(0, I_M)`), so its KL divergence is `∞`. -/
theorem pointwiseKL_eq_top_of_confidence_one (E : ConfidenceEncoder d M)
    (x : EuclideanSpace ℝ (Fin d)) (h : ∃ i, E.confidence x i = 1) :
    E.pointwiseKL x = ⊤ := by
  obtain ⟨i, hi⟩ := h
  have hnotPosDef : ¬ (E.covMatrix x).PosDef := by
    rw [covMatrix, Matrix.posDef_diagonal_iff]
    push Not
    exact ⟨i, by simp [hi]⟩
  have hsing : E.inducedLaw x ⟂ₘ (volume : Measure (EuclideanSpace ℝ (Fin M))) :=
    mutuallySingular_multivariateGaussian_volume hnotPosDef (E.meanVec x)
  have hnotac : ¬ (E.inducedLaw x ≪
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) (1 : Matrix (Fin M) (Fin M) ℝ)) := by
    intro hac
    have hac_vol : E.inducedLaw x ≪ (volume : Measure (EuclideanSpace ℝ (Fin M))) :=
      hac.trans (multivariateGaussian_absolutelyContinuous_volume 0 Matrix.PosDef.one)
    have hzero : E.inducedLaw x = 0 :=
      Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac_vol hsing
    exact (IsProbabilityMeasure.ne_zero (E.inducedLaw x)) hzero
  exact klDiv_of_not_ac hnotac

/-- Elementary scalar strict-positivity lemma for the Gaussian variance KL term:
for `t > 0`, `t ^ 2 - 1 - 2 * log t ≥ 0`, with equality iff `t = 1`. -/
private lemma sq_sub_one_sub_two_log_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ t ^ 2 - 1 - 2 * Real.log t := by
  have h1 : Real.log (t ^ 2) ≤ t ^ 2 - 1 := Real.log_le_sub_one_of_pos (sq_pos_of_pos ht)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

private lemma sq_sub_one_sub_two_log_eq_zero_iff {t : ℝ} (ht : 0 < t) :
    t ^ 2 - 1 - 2 * Real.log t = 0 ↔ t = 1 := by
  constructor
  · intro h
    have hlog : Real.log (t ^ 2) = t ^ 2 - 1 := by
      rw [Real.log_pow]
      push_cast
      linarith
    have hsq : t ^ 2 = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos (sq_pos_of_pos ht) hne]
    nlinarith
  · rintro rfl
    simp

/-- **Zero-KL characterization**: under non-degenerate confidence (`∀ i, m(x)_i < 1`), the
pointwise KL divergence `D_KL(q_E(z₁ | x) ‖ N(0, I_M))` vanishes if and only if the confidence
gate is identically zero (`∀ i, m(x)_i = 0`). -/
theorem pointwiseKL_eq_zero_iff (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d))
    (h : ∀ i, E.confidence x i < 1) :
    E.pointwiseKL x = 0 ↔ ∀ i, E.confidence x i = 0 := by
  have hne : E.pointwiseKL x ≠ ⊤ := E.pointwiseKL_ne_top x h
  have hzero_iff : E.pointwiseKL x = 0 ↔ (E.pointwiseKL x).toReal = 0 := by
    rw [ENNReal.toReal_eq_zero_iff]
    simp [hne]
  rw [hzero_iff, E.toReal_pointwiseKL_eq x h]
  have hterm_nonneg : ∀ i : Fin M,
      0 ≤ (E.confidence x i * E.feature x i) ^ 2 + (1 - E.confidence x i) ^ 2 - 1 -
        2 * Real.log (1 - E.confidence x i) := fun i ↦ by
    have h1 := sq_nonneg (E.confidence x i * E.feature x i)
    have h2 := sq_sub_one_sub_two_log_nonneg (sub_pos.mpr (h i))
    linarith
  constructor
  · intro hzero
    have hsum0 : ∑ i : Fin M,
        ((E.confidence x i * E.feature x i) ^ 2 + (1 - E.confidence x i) ^ 2 - 1 -
          2 * Real.log (1 - E.confidence x i)) = 0 := by linarith
    have heach : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        (E.confidence x i * E.feature x i) ^ 2 + (1 - E.confidence x i) ^ 2 - 1 -
          2 * Real.log (1 - E.confidence x i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i).mp hsum0
    intro i
    have hi := heach i (Finset.mem_univ i)
    have h1 := sq_nonneg (E.confidence x i * E.feature x i)
    have h2 := sq_sub_one_sub_two_log_nonneg (sub_pos.mpr (h i))
    have hvar0 : (1 - E.confidence x i) ^ 2 - 1 - 2 * Real.log (1 - E.confidence x i) = 0 := by
      linarith
    have hsub1 : 1 - E.confidence x i = 1 :=
      (sq_sub_one_sub_two_log_eq_zero_iff (sub_pos.mpr (h i))).mp hvar0
    linarith
  · intro hm0
    have hsum : ∑ i : Fin M,
        ((E.confidence x i * E.feature x i) ^ 2 + (1 - E.confidence x i) ^ 2 - 1 -
          2 * Real.log (1 - E.confidence x i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hm0 i]
    rw [hsum, mul_zero]

/-! ### 4. Domain-Averaged KL Regularizer and Monte Carlo Estimator -/

/-- The **extended-nonnegative domain KL regularizer**
`L_reg^∞ = ∫⁻ x, D_KL(q_E(z₁ | x) ‖ N(0, I_M)) ∂μ_Ω`, valued in `ℝ≥0∞` so that positive-measure
saturation regions (`∃ i, m(x)_i = 1`) diverge to `⊤` rather than collapsing to `0` under
`ENNReal.toReal ⊤ = 0`. -/
def ennrealRegLoss (E : ConfidenceEncoder d M)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∫⁻ x, E.pointwiseKL x ∂μ_Ω

/-- Unfolding lemma for `ConfidenceEncoder.ennrealRegLoss`. -/
theorem ennrealRegLoss_def (E : ConfidenceEncoder d M)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d))) :
    E.ennrealRegLoss μ_Ω = ∫⁻ x, E.pointwiseKL x ∂μ_Ω :=
  rfl

private lemma measurableSet_confidence_one (E : ConfidenceEncoder d M)
    (hm : Measurable E.confidence) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∃ i, E.confidence x i = 1} := by
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∃ i, E.confidence x i = 1} =
      ⋃ i : Fin M, (fun x ↦ E.confidence x i) ⁻¹' {1} := by
    ext x
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hi : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ E.confidence x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp hm
  exact hi (measurableSet_singleton 1)

/-- **Domain-level collapse prevention on a measurable witness**: if a measurable set `S` of
positive `μ_Ω`-measure satisfies `∃ i, m(x)_i = 1` at every `x ∈ S`, then
`E.ennrealRegLoss μ_Ω = ⊤`. -/
theorem ennrealRegLoss_eq_top_of_measurableSet (E : ConfidenceEncoder d M)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d))) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hpos : 0 < μ_Ω S) (h1 : ∀ x ∈ S, ∃ i, E.confidence x i = 1) :
    E.ennrealRegLoss μ_Ω = ⊤ := by
  have hle : S.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) ≤ E.pointwiseKL := fun x ↦ by
    by_cases hx : x ∈ S
    · simp [hx, E.pointwiseKL_eq_top_of_confidence_one x (h1 x hx)]
    · simp [hx]
  have htop : ∫⁻ x, S.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) x ∂μ_Ω = ⊤ := by
    rw [lintegral_indicator hS, setLIntegral_const, ENNReal.top_mul hpos.ne']
  rw [ennrealRegLoss_def, ← top_le_iff, ← htop]
  exact lintegral_mono hle

/-- **Domain-level collapse prevention**: if `E.confidence` is measurable and the saturation set
`{x | ∃ i, m(x)_i = 1}` has positive `μ_Ω`-measure, then `E.ennrealRegLoss μ_Ω = ⊤`. -/
theorem ennrealRegLoss_eq_top_of_confidence_one (E : ConfidenceEncoder d M)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d))) (hm : Measurable E.confidence)
    (hpos : 0 < μ_Ω {x | ∃ i, E.confidence x i = 1}) :
    E.ennrealRegLoss μ_Ω = ⊤ :=
  E.ennrealRegLoss_eq_top_of_measurableSet μ_Ω (E.measurableSet_confidence_one hm) hpos
    fun _ hx ↦ hx

/-- When both `E.confidence` and `E.feature` are measurable, `E.pointwiseKL` is measurable. -/
theorem measurable_pointwiseKL (E : ConfidenceEncoder d M)
    (hm : Measurable E.confidence) (hf : Measurable E.feature) :
    Measurable E.pointwiseKL := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ∃ i, E.confidence x i = 1}
  have hS : MeasurableSet S := E.measurableSet_confidence_one hm
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    if x ∈ S then ⊤ else
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ i : Fin M,
        ((E.confidence x i * E.feature x i) ^ 2 + (1 - E.confidence x i) ^ 2 - 1 -
          2 * Real.log (1 - E.confidence x i)))
  have hEq : E.pointwiseKL = g := by
    ext x
    by_cases hx : x ∈ S
    · simp [g, hx, E.pointwiseKL_eq_top_of_confidence_one x hx]
    · have hlt : ∀ i, E.confidence x i < 1 := fun i ↦
        lt_of_le_of_ne (E.confidence_le_one x i) fun h1 ↦ hx ⟨i, h1⟩
      have hne : E.pointwiseKL x ≠ ⊤ := E.pointwiseKL_ne_top x hlt
      simp only [g, hx, ↓reduceIte]
      rw [← ENNReal.ofReal_toReal hne, E.toReal_pointwiseKL_eq x hlt]
  rw [hEq]
  refine Measurable.ite hS measurable_const (ENNReal.measurable_ofReal.comp ?_)
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul (1 / 2 : ℝ)
  have hmi : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ E.confidence x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp hm
  have hfi : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ E.feature x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp hf
  have hsub : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - E.confidence x i) :=
    measurable_const.sub hmi
  exact (((((hmi.mul hfi).pow_const 2).add (hsub.pow_const 2)).sub measurable_const).sub
    ((Real.measurable_log.comp hsub).const_mul 2))

/-- **Zero-KL characterization on the domain**: for measurable `E.confidence` and `E.feature`,
`E.ennrealRegLoss μ_Ω = 0` if and only if the confidence gate vanishes `μ_Ω`-almost everywhere. -/
theorem ennrealRegLoss_eq_zero_iff (E : ConfidenceEncoder d M)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d)))
    (hm : Measurable E.confidence) (hf : Measurable E.feature) :
    E.ennrealRegLoss μ_Ω = 0 ↔ ∀ᵐ x ∂μ_Ω, ∀ i, E.confidence x i = 0 := by
  rw [ennrealRegLoss_def, lintegral_eq_zero_iff (E.measurable_pointwiseKL hm hf)]
  constructor
  · intro hae
    filter_upwards [hae] with x hx
    have hlt : ∀ i, E.confidence x i < 1 := fun i ↦
      lt_of_le_of_ne (E.confidence_le_one x i) fun h1 ↦ by
        have htop := E.pointwiseKL_eq_top_of_confidence_one x ⟨i, h1⟩
        rw [hx] at htop
        exact ENNReal.zero_ne_top htop
    exact (E.pointwiseKL_eq_zero_iff x hlt).mp hx
  · intro hae
    filter_upwards [hae] with x hx
    have hlt : ∀ i, E.confidence x i < 1 := fun i ↦ by rw [hx i]; norm_num
    exact (E.pointwiseKL_eq_zero_iff x hlt).mpr hx

/-- The **real-valued domain-averaged KL regularizer**
`L_reg = ∫ x, (D_KL(q_E(z₁ | x) ‖ N(0, I_M))).toReal ∂μ_Ω`. Whenever `E.pointwiseKL` is finite
`μ_Ω`-almost everywhere and `(E.pointwiseKL ·).toReal` is `μ_Ω`-integrable, this coincides with
`(E.ennrealRegLoss μ_Ω).toReal`. On positive-measure saturation sets (`∃ i, m(x)_i = 1`),
`E.ennrealRegLoss μ_Ω = ⊤` guards against the totalized default `ENNReal.toReal ⊤ = 0`. -/
def regLoss (E : ConfidenceEncoder d M) (μ_Ω : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x, (E.pointwiseKL x).toReal ∂μ_Ω

/-- Unfolding lemma for `ConfidenceEncoder.regLoss`. -/
theorem regLoss_def (E : ConfidenceEncoder d M) (μ_Ω : Measure (EuclideanSpace ℝ (Fin d))) :
    E.regLoss μ_Ω = ∫ x, (E.pointwiseKL x).toReal ∂μ_Ω :=
  rfl

/-- The domain-averaged KL regularizer is always nonnegative. -/
theorem regLoss_nonneg (E : ConfidenceEncoder d M) (μ_Ω : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ E.regLoss μ_Ω :=
  integral_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- When `m(x)_i < 1` holds `μ_Ω`-almost everywhere and `(E.pointwiseKL ·).toReal` is
`μ_Ω`-integrable, `E.ennrealRegLoss μ_Ω` equals `ENNReal.ofReal (E.regLoss μ_Ω)`. -/
theorem ennrealRegLoss_eq_ofReal_regLoss (E : ConfidenceEncoder d M)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d)))
    (h_lt : ∀ᵐ x ∂μ_Ω, ∀ i, E.confidence x i < 1)
    (hint : Integrable (fun x ↦ (E.pointwiseKL x).toReal) μ_Ω) :
    E.ennrealRegLoss μ_Ω = ENNReal.ofReal (E.regLoss μ_Ω) := by
  have hae : E.pointwiseKL =ᵐ[μ_Ω] fun x ↦ ENNReal.ofReal (E.pointwiseKL x).toReal := by
    filter_upwards [h_lt] with x hx
    exact (ENNReal.ofReal_toReal (E.pointwiseKL_ne_top x hx)).symm
  rw [ennrealRegLoss_def, lintegral_congr_ae hae, regLoss_def,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]

/-- When `m(x)_i < 1` holds `μ_Ω`-almost everywhere and `(E.pointwiseKL ·).toReal` is
`μ_Ω`-integrable, `E.ennrealRegLoss μ_Ω` is finite. -/
theorem ennrealRegLoss_ne_top (E : ConfidenceEncoder d M)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d)))
    (h_lt : ∀ᵐ x ∂μ_Ω, ∀ i, E.confidence x i < 1)
    (hint : Integrable (fun x ↦ (E.pointwiseKL x).toReal) μ_Ω) :
    E.ennrealRegLoss μ_Ω ≠ ⊤ := by
  rw [E.ennrealRegLoss_eq_ofReal_regLoss μ_Ω h_lt hint]
  exact ENNReal.ofReal_ne_top

/-- When `m(x)_i < 1` holds `μ_Ω`-almost everywhere and `(E.pointwiseKL ·).toReal` is
`μ_Ω`-integrable, `(E.ennrealRegLoss μ_Ω).toReal` recovers `E.regLoss μ_Ω`. -/
theorem toReal_ennrealRegLoss_eq_regLoss (E : ConfidenceEncoder d M)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d)))
    (h_lt : ∀ᵐ x ∂μ_Ω, ∀ i, E.confidence x i < 1)
    (hint : Integrable (fun x ↦ (E.pointwiseKL x).toReal) μ_Ω) :
    (E.ennrealRegLoss μ_Ω).toReal = E.regLoss μ_Ω := by
  rw [E.ennrealRegLoss_eq_ofReal_regLoss μ_Ω h_lt hint,
    ENNReal.toReal_ofReal (E.regLoss_nonneg μ_Ω)]

/-- **Zero-KL characterization for `regLoss`**: when `m(x)_i < 1` holds `μ_Ω`-almost everywhere
and `(E.pointwiseKL ·).toReal` is `μ_Ω`-integrable, `E.regLoss μ_Ω = 0` if and only if the
confidence gate vanishes `μ_Ω`-almost everywhere. -/
theorem regLoss_eq_zero_iff (E : ConfidenceEncoder d M)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d)))
    (h_lt : ∀ᵐ x ∂μ_Ω, ∀ i, E.confidence x i < 1)
    (hint : Integrable (fun x ↦ (E.pointwiseKL x).toReal) μ_Ω) :
    E.regLoss μ_Ω = 0 ↔ ∀ᵐ x ∂μ_Ω, ∀ i, E.confidence x i = 0 := by
  rw [regLoss_def, integral_eq_zero_iff_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hint]
  constructor
  · intro hae
    filter_upwards [h_lt, hae] with x hlt hx
    have h0 : E.pointwiseKL x = 0 := by
      have hx' : (E.pointwiseKL x).toReal = 0 := hx
      rw [← ENNReal.ofReal_toReal (E.pointwiseKL_ne_top x hlt), hx', ENNReal.ofReal_zero]
    exact (E.pointwiseKL_eq_zero_iff x hlt).mp h0
  · intro hae
    filter_upwards [h_lt, hae] with x hlt hx
    have h0 : E.pointwiseKL x = 0 := (E.pointwiseKL_eq_zero_iff x hlt).mpr hx
    simp [h0]

/-- The **empirical pointwise log-density ratio**
`log q_E(z | x) - log p(z)` using the multivariate Gaussian densities of `q_E(· | x)` and
`N(0, I_M)`. -/
def empiricalPointwiseKL (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin M)) : ℝ :=
  Real.log (multivariateGaussianPDFReal (E.meanVec x) (E.covMatrix x) z) -
    Real.log (multivariateGaussianPDFReal 0 (1 : Matrix (Fin M) (Fin M) ℝ) z)

/-- Unfolding lemma for `ConfidenceEncoder.empiricalPointwiseKL`. -/
theorem empiricalPointwiseKL_def (E : ConfidenceEncoder d M) (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin M)) :
    E.empiricalPointwiseKL x z =
      Real.log (multivariateGaussianPDFReal (E.meanVec x) (E.covMatrix x) z) -
        Real.log (multivariateGaussianPDFReal 0 (1 : Matrix (Fin M) (Fin M) ℝ) z) :=
  rfl

/-- The **empirical Monte Carlo KL regularizer**
`(1 / N) * ∑ i, (log q_E(z_i | x_i) - log p(z_i))` over `N` samples `(x_i, z_i)`. -/
def empiricalRegLoss {N : ℕ} (E : ConfidenceEncoder d M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin M)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, E.empiricalPointwiseKL (x i) (z i)

/-- Unfolding lemma for `ConfidenceEncoder.empiricalRegLoss`. -/
theorem empiricalRegLoss_def {N : ℕ} (E : ConfidenceEncoder d M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin M)) :
    E.empiricalRegLoss x z =
      (1 / (N : ℝ)) * ∑ i : Fin N, E.empiricalPointwiseKL (x i) (z i) :=
  rfl

private lemma empiricalPointwiseKL_ae_llr (E : ConfidenceEncoder d M)
    (x : EuclideanSpace ℝ (Fin d)) (h : ∀ i, E.confidence x i < 1) :
    E.empiricalPointwiseKL x =ᵐ[E.inducedLaw x]
      llr (E.inducedLaw x) (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  have hS₁ : (E.covMatrix x).PosDef := E.covMatrix_posDef x h
  have hS₂ : (1 : Matrix (Fin M) (Fin M) ℝ).PosDef := Matrix.PosDef.one
  have hae_vol :
      llr (E.inducedLaw x) (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)) =ᵐ[volume]
        E.empiricalPointwiseKL x := by
    have hac₂ := volume_absolutelyContinuous_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin M)) hS₂
    have hdiv : (E.inducedLaw x).rnDeriv
        (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)) =ᵐ[volume]
        fun z ↦ (E.inducedLaw x).rnDeriv volume z /
          (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).rnDeriv volume z :=
      hac₂.ae_le (Measure.rnDeriv_eq_div
        (multivariateGaussian_absolutelyContinuous_volume (E.meanVec x) hS₁)
        (multivariateGaussian_absolutelyContinuous_volume 0 hS₂))
    filter_upwards [hdiv, rnDeriv_multivariateGaussian hS₁ (E.meanVec x),
      rnDeriv_multivariateGaussian hS₂ (0 : EuclideanSpace ℝ (Fin M))] with z hz h₁ h₂
    have hp₁ : 0 < multivariateGaussianPDFReal (E.meanVec x) (E.covMatrix x) z :=
      multivariateGaussianPDFReal_pos hS₁.det_pos (E.meanVec x) z
    have hp₂ : 0 < multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin M))
        (1 : Matrix (Fin M) (Fin M) ℝ) z :=
      multivariateGaussianPDFReal_pos hS₂.det_pos 0 z
    rw [llr, inducedLaw] at *
    rw [hz, h₁, h₂, ENNReal.toReal_div, toReal_multivariateGaussianPDF,
      toReal_multivariateGaussianPDF, Real.log_div hp₁.ne' hp₂.ne', empiricalPointwiseKL]
  exact Filter.EventuallyEq.symm
    ((multivariateGaussian_absolutelyContinuous_volume (E.meanVec x) hS₁).ae_le hae_vol)

/-- Whenever `∀ i, m(x)_i < 1`, the empirical log-density ratio `z ↦ log q_E(z | x) - log p(z)`
is integrable under `q_E(· | x)`. -/
theorem integrable_empiricalPointwiseKL (E : ConfidenceEncoder d M)
    (x : EuclideanSpace ℝ (Fin d)) (h : ∀ i, E.confidence x i < 1) :
    Integrable (E.empiricalPointwiseKL x) (E.inducedLaw x) := by
  rw [inducedLaw_def]
  exact (integrable_congr (E.empiricalPointwiseKL_ae_llr x h)).mpr
    (integrable_llr_multivariateGaussian (E.meanVec x) 0 (E.covMatrix_posDef x h)
      Matrix.PosDef.one)

/-- **Exact unbiasedness of the empirical log-density ratio**: whenever `∀ i, m(x)_i < 1`,
integrating `log q_E(z | x) - log p(z)` against `z ~ q_E(· | x)` recovers the exact pointwise KL
divergence `(E.pointwiseKL x).toReal`. -/
theorem integral_empiricalPointwiseKL_eq_pointwiseKL (E : ConfidenceEncoder d M)
    (x : EuclideanSpace ℝ (Fin d)) (h : ∀ i, E.confidence x i < 1) :
    ∫ z, E.empiricalPointwiseKL x z ∂(E.inducedLaw x) = (E.pointwiseKL x).toReal := by
  have hac : E.inducedLaw x ≪
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) (1 : Matrix (Fin M) (Fin M) ℝ) :=
    multivariateGaussian_absolutelyContinuous_multivariateGaussian (E.meanVec x) 0
      (E.covMatrix_posDef x h) Matrix.PosDef.one
  rw [integral_congr_ae (E.empiricalPointwiseKL_ae_llr x h), pointwiseKL_def,
    toReal_klDiv_of_measure_eq hac (by simp)]

/-- **Multi-sample expectation unbiasedness of `empiricalRegLoss`**: for any batch
`pts : Fin N → ℝᵈ` with non-degenerate confidence (`∀ k i, m(pts k)_i < 1`) and latent draws
`Z k` with marginal law `E.inducedLaw (pts k)` under `P` (in particular for `N > 0` and
probability measure `P`), the expectation of `E.empiricalRegLoss pts` equals the sample average
`(1 / N) * ∑ k, (E.pointwiseKL (pts k)).toReal`. -/
theorem integral_empiricalRegLoss_eq {N : ℕ} {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} (E : ConfidenceEncoder d M)
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (h : ∀ k i, E.confidence (pts k) i < 1)
    (Z : Fin N → Ω_prob → EuclideanSpace ℝ (Fin M))
    (hZ : ∀ k, HasLaw (Z k) (E.inducedLaw (pts k)) P) :
    ∫ ω, E.empiricalRegLoss pts (fun k ↦ Z k ω) ∂P =
      (1 / (N : ℝ)) * ∑ k : Fin N, (E.pointwiseKL (pts k)).toReal := by
  have hint : ∀ k : Fin N, Integrable (fun ω ↦ E.empiricalPointwiseKL (pts k) (Z k ω)) P :=
    fun k ↦ (hZ k).integrable_fun_comp (E.integrable_empiricalPointwiseKL (pts k) (h k))
  have hterm : ∀ k : Fin N,
      ∫ ω, E.empiricalPointwiseKL (pts k) (Z k ω) ∂P = (E.pointwiseKL (pts k)).toReal :=
    fun k ↦ by
      have hcomp := (hZ k).integral_comp
        (E.integrable_empiricalPointwiseKL (pts k) (h k)).aestronglyMeasurable
      change ∫ ω, E.empiricalPointwiseKL (pts k) (Z k ω) ∂P = _ at hcomp
      rw [hcomp, E.integral_empiricalPointwiseKL_eq_pointwiseKL (pts k) (h k)]
  simp_rw [empiricalRegLoss_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint k]
  simp_rw [hterm]

end ConfidenceEncoder

/-! ### 5. Concrete Non-Degenerate Witnesses (`d = 1, M = 2` and `d = 2, M = 2`) -/

/-- A concrete non-degenerate confidence-aware encoder on `d = 1, M = 2` with constant confidence
`m(x) = (1/2, 1/4)` and deterministic feature `z̄(x) = (1, -1)`. -/
def exampleEncoder : ConfidenceEncoder 1 2 where
  confidence := fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 4]
  feature := fun _ ↦ WithLp.toLp 2 ![1, -1]
  confidence_mem_Icc := fun _ i ↦ by
    fin_cases i <;> norm_num

/-- Evaluation of `exampleEncoder.confidence`. -/
@[simp]
theorem exampleEncoder_confidence (x : EuclideanSpace ℝ (Fin 1)) :
    exampleEncoder.confidence x = WithLp.toLp 2 ![1 / 2, 1 / 4] :=
  rfl

/-- Evaluation of `exampleEncoder.feature`. -/
@[simp]
theorem exampleEncoder_feature (x : EuclideanSpace ℝ (Fin 1)) :
    exampleEncoder.feature x = WithLp.toLp 2 ![1, -1] :=
  rfl

/-- Every confidence coordinate of `exampleEncoder` is strictly less than `1`. -/
theorem exampleEncoder_confidence_lt_one (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    exampleEncoder.confidence x i < 1 := by
  fin_cases i <;> simp <;> norm_num

/-- The pointwise KL divergence of `exampleEncoder` is finite everywhere. -/
theorem exampleEncoder_pointwiseKL_ne_top (x : EuclideanSpace ℝ (Fin 1)) :
    exampleEncoder.pointwiseKL x ≠ ⊤ :=
  exampleEncoder.pointwiseKL_ne_top x (exampleEncoder_confidence_lt_one x)

/-- Exact closed-form evaluation of `exampleEncoder.pointwiseKL x`:
`(1 / 2) * (-7 / 8 - 2 * log (1 / 2) - 2 * log (3 / 4))`. -/
theorem toReal_exampleEncoder_pointwiseKL (x : EuclideanSpace ℝ (Fin 1)) :
    (exampleEncoder.pointwiseKL x).toReal =
      (1 / 2 : ℝ) * (-7 / 8 - 2 * Real.log (1 / 2) - 2 * Real.log (3 / 4)) := by
  rw [exampleEncoder.toReal_pointwiseKL_eq x (exampleEncoder_confidence_lt_one x),
    Fin.sum_univ_two]
  simp only [exampleEncoder_confidence, exampleEncoder_feature, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num
  ring

/-- A concrete spatially varying confidence-aware encoder on `ℝ²` (`d = 2, M = 2`) with
confidence `m(x) = (1 / (2 + x₀²), 1 / (3 + x₁²))` and feature `z̄(x) = (x₀ + 1, x₁ - 1)`. -/
def example2DEncoder : ConfidenceEncoder 2 2 where
  confidence := fun x ↦ WithLp.toLp 2 ![1 / (2 + x 0 ^ 2), 1 / (3 + x 1 ^ 2)]
  feature := fun x ↦ WithLp.toLp 2 ![x 0 + 1, x 1 - 1]
  confidence_mem_Icc := fun x i ↦ by
    fin_cases i
    · change 1 / (2 + x 0 ^ 2) ∈ Set.Icc (0 : ℝ) 1
      have hpos : (0 : ℝ) < 2 + x 0 ^ 2 := by nlinarith [sq_nonneg (x 0)]
      refine ⟨div_nonneg zero_le_one hpos.le, div_le_one_of_le₀ (by linarith [sq_nonneg (x 0)])
        hpos.le⟩
    · change 1 / (3 + x 1 ^ 2) ∈ Set.Icc (0 : ℝ) 1
      have hpos : (0 : ℝ) < 3 + x 1 ^ 2 := by nlinarith [sq_nonneg (x 1)]
      refine ⟨div_nonneg zero_le_one hpos.le, div_le_one_of_le₀ (by linarith [sq_nonneg (x 1)])
        hpos.le⟩

/-- Evaluation of `example2DEncoder.confidence`. -/
@[simp]
theorem example2DEncoder_confidence (x : EuclideanSpace ℝ (Fin 2)) :
    example2DEncoder.confidence x =
      WithLp.toLp 2 ![1 / (2 + x 0 ^ 2), 1 / (3 + x 1 ^ 2)] :=
  rfl

/-- Evaluation of `example2DEncoder.feature`. -/
@[simp]
theorem example2DEncoder_feature (x : EuclideanSpace ℝ (Fin 2)) :
    example2DEncoder.feature x = WithLp.toLp 2 ![x 0 + 1, x 1 - 1] :=
  rfl

/-- Every confidence coordinate of `example2DEncoder` is strictly less than `1`. -/
theorem example2DEncoder_confidence_lt_one (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    example2DEncoder.confidence x i < 1 := by
  fin_cases i
  · change 1 / (2 + x 0 ^ 2) < 1
    have h2 : (1 : ℝ) < 2 + x 0 ^ 2 := by nlinarith [sq_nonneg (x 0)]
    exact (div_lt_one (by positivity)).mpr h2
  · change 1 / (3 + x 1 ^ 2) < 1
    have h3 : (1 : ℝ) < 3 + x 1 ^ 2 := by nlinarith [sq_nonneg (x 1)]
    exact (div_lt_one (by positivity)).mpr h3

/-- The spatially varying confidence map `example2DEncoder.confidence` is continuous on `ℝ²`. -/
theorem continuous_example2DEncoder_confidence : Continuous example2DEncoder.confidence := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / (2 + x 0 ^ 2)
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    exact continuous_const.div (continuous_const.add (h0.pow 2)) fun x ↦
      by nlinarith [sq_nonneg (x 0)]
  · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / (3 + x 1 ^ 2)
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact continuous_const.div (continuous_const.add (h1.pow 2)) fun x ↦
      by nlinarith [sq_nonneg (x 1)]

/-- The spatially varying feature map `example2DEncoder.feature` is continuous on `ℝ²`. -/
theorem continuous_example2DEncoder_feature : Continuous example2DEncoder.feature := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + 1
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add continuous_const
  · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - 1
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).sub continuous_const

/-- The pointwise KL divergence of `example2DEncoder` is finite everywhere on `ℝ²`. -/
theorem example2DEncoder_pointwiseKL_ne_top (x : EuclideanSpace ℝ (Fin 2)) :
    example2DEncoder.pointwiseKL x ≠ ⊤ :=
  example2DEncoder.pointwiseKL_ne_top x (example2DEncoder_confidence_lt_one x)

private lemma integrable_example2DEncoder_pointwiseKL_closedBall :
    Integrable (fun x ↦ (example2DEncoder.pointwiseKL x).toReal)
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  have hcont : Continuous (fun x ↦ (example2DEncoder.pointwiseKL x).toReal) := by
    have heq : (fun x ↦ (example2DEncoder.pointwiseKL x).toReal) = fun x ↦
        (1 / 2 : ℝ) * ∑ i : Fin 2,
          ((example2DEncoder.confidence x i * example2DEncoder.feature x i) ^ 2 +
            (1 - example2DEncoder.confidence x i) ^ 2 - 1 -
            2 * Real.log (1 - example2DEncoder.confidence x i)) := by
      ext x
      exact example2DEncoder.toReal_pointwiseKL_eq x (example2DEncoder_confidence_lt_one x)
    rw [heq]
    have hterm : ∀ i : Fin 2, Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        (example2DEncoder.confidence x i * example2DEncoder.feature x i) ^ 2 +
          (1 - example2DEncoder.confidence x i) ^ 2 - 1 -
          2 * Real.log (1 - example2DEncoder.confidence x i) := fun i ↦ by
      have hci : Continuous (fun x ↦ example2DEncoder.confidence x i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
          continuous_example2DEncoder_confidence
      have hfi : Continuous (fun x ↦ example2DEncoder.feature x i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
          continuous_example2DEncoder_feature
      have hsub : Continuous (fun x ↦ 1 - example2DEncoder.confidence x i) :=
        continuous_const.sub hci
      have hpos : ∀ x, 1 - example2DEncoder.confidence x i ≠ 0 := fun x ↦
        (sub_pos.mpr (example2DEncoder_confidence_lt_one x i)).ne'
      exact (((((hci.mul hfi).pow 2).add (hsub.pow 2)).sub continuous_const).sub
        (continuous_const.mul (hsub.log hpos)))
    have hsum : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin 2,
          ((example2DEncoder.confidence x i * example2DEncoder.feature x i) ^ 2 +
            (1 - example2DEncoder.confidence x i) ^ 2 - 1 -
            2 * Real.log (1 - example2DEncoder.confidence x i)) := by
      simp_rw [Fin.sum_univ_two]
      exact (hterm 0).add (hterm 1)
    exact continuous_const.mul hsum
  exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- The extended-nonnegative domain KL regularizer of `example2DEncoder` on the closed unit ball
in `ℝ²` is finite. -/
theorem example2DEncoder_ennrealRegLoss_ne_top :
    example2DEncoder.ennrealRegLoss
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≠ ⊤ :=
  example2DEncoder.ennrealRegLoss_ne_top _
    (.of_forall example2DEncoder_confidence_lt_one)
    integrable_example2DEncoder_pointwiseKL_closedBall

/-- On the closed unit ball in `ℝ²`, the extended-nonnegative and real-valued domain KL
regularizers of `example2DEncoder` coincide. -/
theorem toReal_example2DEncoder_ennrealRegLoss :
    (example2DEncoder.ennrealRegLoss
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal =
      example2DEncoder.regLoss
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  example2DEncoder.toReal_ennrealRegLoss_eq_regLoss _
    (.of_forall example2DEncoder_confidence_lt_one)
    integrable_example2DEncoder_pointwiseKL_closedBall

/-- The domain KL regularizer of `example2DEncoder` on the closed unit ball in `ℝ²` is strictly
positive. -/
theorem example2DEncoder_regLoss_pos :
    0 < example2DEncoder.regLoss
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  refine lt_of_le_of_ne (example2DEncoder.regLoss_nonneg _) ?_
  intro hzero
  have hae := (example2DEncoder.regLoss_eq_zero_iff _
    (.of_forall example2DEncoder_confidence_lt_one)
    integrable_example2DEncoder_pointwiseKL_closedBall).mp hzero.symm
  have hball_pos : 0 < (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      Set.univ := by
    rw [Measure.restrict_apply_univ]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one)
      (measure_mono Metric.ball_subset_closedBall)
  have hnonempty :
      ({x | ∀ i, example2DEncoder.confidence x i = 0} :
        Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hzero_ae : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)),
        False := by
      filter_upwards [hae] with x hx
      have hx' : x ∈ ({x | ∀ i, example2DEncoder.confidence x i = 0} :
          Set (EuclideanSpace ℝ (Fin 2))) := hx
      rw [hemp] at hx'
      exact hx'
    rw [ae_iff] at hzero_ae
    simp only [not_false_eq_true, Set.ofPred_true] at hzero_ae
    exact hball_pos.ne' hzero_ae
  obtain ⟨x, hx⟩ := hnonempty
  have h0 : example2DEncoder.confidence x 0 = 0 := hx 0
  change 1 / (2 + x 0 ^ 2) = 0 at h0
  have hpos0 : (0 : ℝ) < 1 / (2 + x 0 ^ 2) := by positivity
  exact hpos0.ne' h0

end Papers.arxiv_2603_24948
