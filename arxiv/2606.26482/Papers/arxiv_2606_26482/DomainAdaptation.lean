module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2606_26482.GaussianClosedForms
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.PosDefMap

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.GeometricMean

/-!
# Domain Adaptation via Optimal Transport between Gaussian Mixtures

This module formalizes Section 6 ("Domain Adaptation via Optimal Transport between Mixtures") of
Luo and Zhang (*Minkowski-Type Wasserstein Metrics and Barycenters for Location-Scale Mixtures with
Application to Domain Adaptation*, `arXiv:2606.26482v1`) under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Fitting mixture models** (Section 6.1, Algorithms 1 and 2, `\label{alg:GMM for unlabel}`,
  `\label{alg:GMM for label}`): `gmmDensity`, `gmmLogLikelihood`, `gmmPosteriorResp`,
  `isPosWeightVec_gmmPosteriorResp`, `emResp`, `isPosWeightVec_emResp`, `emStep`, `emIterate`,
  `isPosWeightVec_emStep_weights`, `posSemidef_emStep_cov`, `posDef_emStep_cov`,
  `emIterate_preserves`, `conditionalEM`, `isWeightVec_conditionalEM_weights`,
  `isOneHotSimplex_conditionalEM_labels`.
- **Optimal transport between Gaussian mixtures** (Section 6.2): `gmmOTCostMatrix`,
  `gmmOTObjective`, `IsOptimalGMMOTPlan`, `exists_isOptimalGMMOTPlan`,
  `gmmOTObjective_eq_phi_weightedPhiAdmissibleMixtureDist`, `gmmOTObjective_diagGaussian_eq`.
- **Maximum a posteriori classifier** (Section 6.3.1): `propagatedTargetLabel`,
  `isWeightVec_propagatedTargetLabel`, `mapClassScore`, `isWeightVec_mapClassScore`,
  `IsMAPClassifier`, `exists_isMAPClassifier`.
- **Conditional mean mapping** (Section 6.3.2): `stochasticAssignProb`,
  `stochasticAssignProb_nonneg`, `sum_stochasticAssignProb_eq_one`, `condMeanMap`,
  `integral_condMeanMap_eq_target_mean`, `integral_condMeanMap_eq_integral_snd_mixturePlan`.
- **Stochastic mapping** (Section 6.3.3): `stochasticTransportKernel`,
  `isMarkovKernel_stochasticTransportKernel`, `bind_stochasticTransportKernel_eq`.
- **Importance weighted mapping** (Section 6.3.4): `IsMAPSourceComponent`,
  `exists_isMAPSourceComponent`, `importanceWeightedMeasure`, `importanceWeightedMeasure_univ_le`,
  `importanceWeightedMeasure_univ_zero`, `importanceWeightedMeasure_mono`.
- **Concrete non-vacuity witness**: `domainAdaptation_gmm_fin_two_witness`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 6
  (`\label{sec:Domain Adaptation via Optimal Transport between Mixtures}`, lines 1182–1314).
  In Algorithm 1 (line 1207), the printed weight update `\lambda_j \leftarrow \pi_k / n_d` contains
  a minor index typo `\pi_k` for `\pi_j`; `emStep` formalizes the intended update `\pi_j / n_d`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Ring Topology

private lemma measure_finset_sum_apply {Ω α : Type*} [MeasurableSpace Ω]
    (s : Finset α) (μ : α → Measure Ω) (t : Set Ω) :
    (∑ a ∈ s, μ a) t = ∑ a ∈ s, μ a t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lintegral_finset_sum' {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ≥0∞} (hf : ∀ a ∈ s, Measurable (f a)) :
    ∫⁻ x, (∑ a ∈ s, f a x) ∂μ = ∑ a ∈ s, ∫⁻ x, f a x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma integrable_finset_sum' {Ω α E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (s : Finset α) {f : α → Ω → E}
    (hf : ∀ a ∈ s, Integrable (f a) μ) : Integrable (fun x ↦ ∑ a ∈ s, f a x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum' {Ω α E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset α) {f : α → Ω → E}
    (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ x, (∑ a ∈ s, f a x) ∂μ = ∑ a ∈ s, ∫ x, f a x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma integrable_finset_sum_measure' {Ω α E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (s : Finset α) {μ : α → Measure Ω} {f : Ω → E}
    (hf : ∀ a ∈ s, Integrable f (μ a)) : Integrable f (∑ a ∈ s, μ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact integrable_add_measure.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)⟩

private lemma integral_finset_sum_measure' {Ω α E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset α) {μ : α → Measure Ω} {f : Ω → E}
    (hf : ∀ a ∈ s, Integrable f (μ a)) :
    ∫ x, f x ∂(∑ a ∈ s, μ a) = ∑ a ∈ s, ∫ x, f x ∂μ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure' s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-! ### 1. Gaussian Mixture Densities, Posterior Responsibilities, and EM Algorithms -/

section FittingMixtureModels

variable {ι I J : Type*} [Fintype ι] [DecidableEq ι]

/-- Density of a finite Gaussian mixture with weights `lam`, means `m`, and covariances `S`. -/
def gmmDensity [Fintype J] (lam : J → ℝ) (m : J → EuclideanSpace ℝ ι)
    (S : J → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j, lam j * multivariateGaussianPDFReal (m j) (S j) x

theorem gmmDensity_def [Fintype J] (lam : J → ℝ) (m : J → EuclideanSpace ℝ ι)
    (S : J → Matrix ι ι ℝ) :
    gmmDensity lam m S = fun x ↦ ∑ j, lam j * multivariateGaussianPDFReal (m j) (S j) x := by rfl

@[simp]
theorem gmmDensity_apply [Fintype J] (lam : J → ℝ) (m : J → EuclideanSpace ℝ ι)
    (S : J → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    gmmDensity lam m S x = ∑ j, lam j * multivariateGaussianPDFReal (m j) (S j) x := by rfl

/-- Nonnegativity of `gmmDensity` when the mixture weights are nonnegative. -/
theorem gmmDensity_nonneg [Fintype J] {lam : J → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (m : J → EuclideanSpace ℝ ι) (S : J → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ gmmDensity lam m S x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (multivariateGaussianPDFReal_nonneg (m j) (S j) x)

/-- Strict positivity of `gmmDensity` for strictly positive weights and positive-definite
covariance matrices. -/
theorem gmmDensity_pos [Fintype J] {lam : J → ℝ} (hlam : IsPosWeightVec lam)
    (m : J → EuclideanSpace ℝ ι) {S : J → Matrix ι ι ℝ} (hS : ∀ j, (S j).PosDef)
    (x : EuclideanSpace ℝ ι) : 0 < gmmDensity lam m S x := by
  have hne : (Finset.univ : Finset J).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 := hlam.sum_eq_one; simp [hempty] at h0
  exact Finset.sum_pos
    (fun j _ ↦ mul_pos (hlam.pos j) (multivariateGaussianPDFReal_pos (hS j).det_pos (m j) x)) hne

/-- Measurability of `gmmDensity`. -/
theorem measurable_gmmDensity [Fintype J] (lam : J → ℝ) (m : J → EuclideanSpace ℝ ι)
    (S : J → Matrix ι ι ℝ) : Measurable (gmmDensity lam m S) := by
  rw [gmmDensity_def]
  exact Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_multivariateGaussianPDFReal (m j) (S j))

/-- A finite Gaussian mixture with positive-definite covariances has Lebesgue density
`ENNReal.ofReal ∘ gmmDensity`. -/
theorem gmmMeasure_eq_withDensity [Fintype J] {lam : J → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (m : J → EuclideanSpace ℝ ι) {S : J → Matrix ι ι ℝ} (hS : ∀ j, (S j).PosDef) :
    (∑ j, ENNReal.ofReal (lam j) • multivariateGaussian (m j) (S j)) =
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (fun x ↦ ENNReal.ofReal (gmmDensity lam m S x)) := by
  ext s hs
  rw [measure_finset_sum_apply, withDensity_apply _ hs]
  have hmeas : ∀ j, Measurable fun x ↦
      ENNReal.ofReal (lam j) * multivariateGaussianPDF (m j) (S j) x := fun j ↦
    measurable_const.mul (measurable_multivariateGaussianPDF (m j) (S j))
  calc
    ∑ j, (ENNReal.ofReal (lam j) • multivariateGaussian (m j) (S j)) s
        = ∑ j, ∫⁻ x in s, ENNReal.ofReal (lam j) *
            multivariateGaussianPDF (m j) (S j) x ∂volume := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_apply, smul_eq_mul, multivariateGaussian_eq_withDensity (hS j) (m j),
            withDensity_apply _ hs,
            lintegral_const_mul _ (measurable_multivariateGaussianPDF (m j) (S j))]
    _ = ∫⁻ x in s, ∑ j, ENNReal.ofReal (lam j) *
          multivariateGaussianPDF (m j) (S j) x ∂volume :=
          (lintegral_finset_sum' _ fun j _ ↦ hmeas j).symm
    _ = ∫⁻ x in s, ENNReal.ofReal (gmmDensity lam m S x) ∂volume := by
          refine setLIntegral_congr_fun hs fun x _ ↦ ?_
          rw [gmmDensity_apply, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
              mul_nonneg (hlam j) (multivariateGaussianPDFReal_nonneg (m j) (S j) x)]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [multivariateGaussianPDF_def, ENNReal.ofReal_mul (hlam j)]

/-- Log-likelihood of a dataset `X` under a finite Gaussian mixture model. -/
def gmmLogLikelihood [Fintype I] [Fintype J] (X : I → EuclideanSpace ℝ ι)
    (lam : J → ℝ) (m : J → EuclideanSpace ℝ ι) (S : J → Matrix ι ι ℝ) : ℝ :=
  ∑ i, Real.log (gmmDensity lam m S (X i))

theorem gmmLogLikelihood_def [Fintype I] [Fintype J] (X : I → EuclideanSpace ℝ ι)
    (lam : J → ℝ) (m : J → EuclideanSpace ℝ ι) (S : J → Matrix ι ι ℝ) :
    gmmLogLikelihood X lam m S = ∑ i, Real.log (gmmDensity lam m S (X i)) := by rfl

/-- Posterior responsibility of component `j` at point `x` in a Gaussian mixture model. -/
def gmmPosteriorResp [Fintype J] (lam : J → ℝ) (m : J → EuclideanSpace ℝ ι)
    (S : J → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (j : J) : ℝ :=
  lam j * multivariateGaussianPDFReal (m j) (S j) x / gmmDensity lam m S x

theorem gmmPosteriorResp_def [Fintype J] (lam : J → ℝ) (m : J → EuclideanSpace ℝ ι)
    (S : J → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    gmmPosteriorResp lam m S x =
      fun j ↦ lam j * multivariateGaussianPDFReal (m j) (S j) x / gmmDensity lam m S x := by rfl

theorem gmmPosteriorResp_apply [Fintype J] (lam : J → ℝ) (m : J → EuclideanSpace ℝ ι)
    (S : J → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (j : J) :
    gmmPosteriorResp lam m S x j =
      lam j * multivariateGaussianPDFReal (m j) (S j) x / gmmDensity lam m S x := by rfl

/-- At every point `x`, `gmmPosteriorResp` defines a strictly positive simplex vector when `lam` is
strictly positive and every component covariance matrix is positive definite. -/
theorem isPosWeightVec_gmmPosteriorResp [Fintype J] {lam : J → ℝ} (hlam : IsPosWeightVec lam)
    (m : J → EuclideanSpace ℝ ι) {S : J → Matrix ι ι ℝ} (hS : ∀ j, (S j).PosDef)
    (x : EuclideanSpace ℝ ι) : IsPosWeightVec (gmmPosteriorResp lam m S x) := by
  have hden : 0 < gmmDensity lam m S x := gmmDensity_pos hlam m hS x
  refine (isPosWeightVec_iff _).2 ⟨fun j ↦ div_pos
      (mul_pos (hlam.pos j) (multivariateGaussianPDFReal_pos (hS j).det_pos (m j) x)) hden, ?_⟩
  simp_rw [gmmPosteriorResp_apply, ← Finset.sum_div, ← gmmDensity_apply]
  exact div_self hden.ne'

/-- Expectation-step posterior responsibility `π_{i,j}` for sample `X i` and component `j`. -/
def emResp [Fintype J] (X : I → EuclideanSpace ℝ ι) (lam : J → ℝ) (m : J → EuclideanSpace ℝ ι)
    (S : J → Matrix ι ι ℝ) (i : I) (j : J) : ℝ :=
  gmmPosteriorResp lam m S (X i) j

theorem emResp_def [Fintype J] (X : I → EuclideanSpace ℝ ι) (lam : J → ℝ)
    (m : J → EuclideanSpace ℝ ι) (S : J → Matrix ι ι ℝ) (i : I) :
    emResp X lam m S i = gmmPosteriorResp lam m S (X i) := by rfl

theorem emResp_apply [Fintype J] (X : I → EuclideanSpace ℝ ι) (lam : J → ℝ)
    (m : J → EuclideanSpace ℝ ι) (S : J → Matrix ι ι ℝ) (i : I) (j : J) :
    emResp X lam m S i j =
      lam j * multivariateGaussianPDFReal (m j) (S j) (X i) / gmmDensity lam m S (X i) := by rfl

/-- For every sample `i`, the E-step responsibilities form a strictly positive simplex vector. -/
theorem isPosWeightVec_emResp [Fintype J] (X : I → EuclideanSpace ℝ ι) {lam : J → ℝ}
    (hlam : IsPosWeightVec lam) (m : J → EuclideanSpace ℝ ι) {S : J → Matrix ι ι ℝ}
    (hS : ∀ j, (S j).PosDef) (i : I) : IsPosWeightVec (emResp X lam m S i) :=
  isPosWeightVec_gmmPosteriorResp hlam m hS (X i)

/-- One Expectation-Maximization (EM) update step returning updated mixture weights, means, and
covariance matrices `(lam', m', S')`. The weight update uses the component total responsibility
`π_j / n_d` (correcting the minor index typo `\pi_k` for `\pi_j` in the source pseudocode). -/
def emStep [Fintype I] [Fintype J] (X : I → EuclideanSpace ℝ ι) (lam : J → ℝ)
    (m : J → EuclideanSpace ℝ ι) (S : J → Matrix ι ι ℝ) :
    (J → ℝ) × (J → EuclideanSpace ℝ ι) × (J → Matrix ι ι ℝ) :=
  let resp := emResp X lam m S
  let tot := fun j ↦ ∑ i, resp i j
  let m' := fun j ↦ (tot j)⁻¹ • ∑ i, resp i j • X i
  (fun j ↦ tot j / (Fintype.card I : ℝ), m',
   fun j ↦ (tot j)⁻¹ • ∑ i, resp i j • Matrix.of fun a b ↦ (X i - m' j) a * (X i - m' j) b)

theorem emStep_def [Fintype I] [Fintype J] (X : I → EuclideanSpace ℝ ι) (lam : J → ℝ)
    (m : J → EuclideanSpace ℝ ι) (S : J → Matrix ι ι ℝ) :
    emStep X lam m S =
      (fun j ↦ (∑ i, emResp X lam m S i j) / (Fintype.card I : ℝ),
       fun j ↦ (∑ i, emResp X lam m S i j)⁻¹ • ∑ i, emResp X lam m S i j • X i,
       fun j ↦ (∑ i, emResp X lam m S i j)⁻¹ • ∑ i, emResp X lam m S i j •
           Matrix.of fun a b ↦
             (X i - (∑ k, emResp X lam m S k j)⁻¹ • ∑ k, emResp X lam m S k j • X k) a *
             (X i - (∑ k, emResp X lam m S k j)⁻¹ • ∑ k, emResp X lam m S k j • X k) b) := by rfl

/-- Iterated EM algorithm performing `n_iter` consecutive `emStep` updates. -/
def emIterate [Fintype I] [Fintype J] (X : I → EuclideanSpace ℝ ι) :
    ℕ → (J → ℝ) × (J → EuclideanSpace ℝ ι) × (J → Matrix ι ι ℝ) →
      (J → ℝ) × (J → EuclideanSpace ℝ ι) × (J → Matrix ι ι ℝ)
  | 0, params => params
  | n + 1, params => emIterate X n (emStep X params.1 params.2.1 params.2.2)

@[simp]
theorem emIterate_zero [Fintype I] [Fintype J] (X : I → EuclideanSpace ℝ ι)
    (params : (J → ℝ) × (J → EuclideanSpace ℝ ι) × (J → Matrix ι ι ℝ)) :
    emIterate X 0 params = params := by rfl

@[simp]
theorem emIterate_succ [Fintype I] [Fintype J] (X : I → EuclideanSpace ℝ ι) (n : ℕ)
    (params : (J → ℝ) × (J → EuclideanSpace ℝ ι) × (J → Matrix ι ι ℝ)) :
    emIterate X (n + 1) params = emIterate X n (emStep X params.1 params.2.1 params.2.2) := by rfl

/-- Updated EM weights belong to the strictly positive simplex whenever the sample is nonempty,
`lam` is strictly positive, and all covariance matrices are positive definite. -/
theorem isPosWeightVec_emStep_weights [Fintype I] [Nonempty I] [Fintype J]
    (X : I → EuclideanSpace ℝ ι) {lam : J → ℝ} (hlam : IsPosWeightVec lam)
    (m : J → EuclideanSpace ℝ ι) {S : J → Matrix ι ι ℝ} (hS : ∀ j, (S j).PosDef) :
    IsPosWeightVec (emStep X lam m S).1 := by
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hresp : ∀ i, IsPosWeightVec (emResp X lam m S i) := isPosWeightVec_emResp X hlam m hS
  rw [emStep_def, isPosWeightVec_iff]
  refine ⟨fun j ↦ div_pos (Finset.sum_pos (fun i _ ↦ (hresp i).pos j) Finset.univ_nonempty) hcard,
    ?_⟩
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [(hresp _).sum_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self hcard.ne'

private lemma dotProduct_outer_self_mulVec {κ : Type*} [Fintype κ] (u z : κ → ℝ) :
    star z ⬝ᵥ (Matrix.of fun a b ↦ u a * u b) *ᵥ z = (∑ a, z a * u a) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma posSemidef_outer_self {κ : Type*} [Finite κ] (u : κ → ℝ) :
    (Matrix.of fun a b ↦ u a * u b).PosSemidef := by
  let _ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨by ext a b; simp [Matrix.conjTranspose_apply, mul_comm],
    fun z ↦ by rw [dotProduct_outer_self_mulVec]; exact sq_nonneg _⟩

private lemma posSemidef_finset_sum {κ α : Type*} (s : Finset α) {f : α → Matrix κ κ ℝ}
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Every updated covariance matrix produced by `emStep` is positive semidefinite. -/
theorem posSemidef_emStep_cov [Fintype I] [Fintype J] (X : I → EuclideanSpace ℝ ι)
    {lam : J → ℝ} (hlam : ∀ j, 0 ≤ lam j) (m : J → EuclideanSpace ℝ ι)
    (S : J → Matrix ι ι ℝ) (j : J) : ((emStep X lam m S).2.2 j).PosSemidef := by
  have hresp_nn : ∀ i, 0 ≤ emResp X lam m S i j := fun i ↦
    div_nonneg (mul_nonneg (hlam j) (multivariateGaussianPDFReal_nonneg (m j) (S j) (X i)))
      (gmmDensity_nonneg hlam m S (X i))
  have htot_nn : 0 ≤ ∑ i, emResp X lam m S i j := Finset.sum_nonneg fun i _ ↦ hresp_nn i
  rw [emStep_def]
  exact (posSemidef_finset_sum Finset.univ fun i _ ↦
    (posSemidef_outer_self _).smul (hresp_nn i)).smul (inv_nonneg.mpr htot_nn)

/-- Under an affine-spanning dataset (not contained in any proper affine hyperplane), every updated
covariance matrix from `emStep` remains strictly positive definite. -/
theorem posDef_emStep_cov [Fintype I] [Nonempty I] [Fintype J] (X : I → EuclideanSpace ℝ ι)
    {lam : J → ℝ} (hlam : IsPosWeightVec lam) (m : J → EuclideanSpace ℝ ι)
    {S : J → Matrix ι ι ℝ} (hS : ∀ j, (S j).PosDef)
    (hspan : ∀ v : ι → ℝ, v ≠ 0 → ∃ i₁ i₂ : I, ∑ a, v a * (X i₁ a - X i₂ a) ≠ 0) (j : J) :
    ((emStep X lam m S).2.2 j).PosDef := by
  have hpsd := posSemidef_emStep_cov X (fun k ↦ (hlam.pos k).le) m S j
  have hresp_pos : ∀ i, 0 < emResp X lam m S i j := fun i ↦
    (isPosWeightVec_emResp X hlam m hS i).pos j
  have htot_pos : 0 < ∑ i, emResp X lam m S i j :=
    Finset.sum_pos (fun i _ ↦ hresp_pos i) Finset.univ_nonempty
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun v hv ↦ ?_⟩
  set m' := (∑ k, emResp X lam m S k j)⁻¹ • ∑ k, emResp X lam m S k j • X k
  have hquad : star v ⬝ᵥ (emStep X lam m S).2.2 j *ᵥ v =
      (∑ i, emResp X lam m S i j)⁻¹ *
        ∑ i, emResp X lam m S i j * (∑ a, v a * (X i - m') a) ^ 2 := by
    rw [emStep_def]
    dsimp only
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    exact dotProduct_outer_self_mulVec (fun a ↦ (X i - m') a) v
  rw [hquad]
  obtain ⟨i₁, i₂, hne⟩ := hspan v hv
  obtain ⟨i₀, hi₀⟩ : ∃ i : I, ∑ a, v a * (X i - m') a ≠ 0 := by
    by_contra hall; push Not at hall; apply hne
    have hdiff : ∑ a, v a * (X i₁ a - X i₂ a) =
        (∑ a, v a * (X i₁ - m') a) - (∑ a, v a * (X i₂ - m') a) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        change v a * (X i₁ a - X i₂ a) = v a * (X i₁ a - m' a) - v a * (X i₂ a - m' a); ring
    rw [hdiff, hall i₁, hall i₂, sub_self]
  exact mul_pos (inv_pos.mpr htot_pos)
    (Finset.sum_pos' (fun i _ ↦ mul_nonneg (hresp_pos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hresp_pos i₀) (sq_pos_of_ne_zero hi₀)⟩)

/-- Iterating `emStep` on an affinely spanning nonempty dataset preserves strictly positive weights
and positive-definite covariance matrices for every iteration count. -/
theorem emIterate_preserves [Fintype I] [Nonempty I] [Fintype J] (X : I → EuclideanSpace ℝ ι)
    (hspan : ∀ v : ι → ℝ, v ≠ 0 → ∃ i₁ i₂ : I, ∑ a, v a * (X i₁ a - X i₂ a) ≠ 0) :
    ∀ (n : ℕ) {lam : J → ℝ} {m : J → EuclideanSpace ℝ ι} {S : J → Matrix ι ι ℝ},
      IsPosWeightVec lam → (∀ j, (S j).PosDef) →
        IsPosWeightVec (emIterate X n (lam, m, S)).1 ∧
          ∀ j, ((emIterate X n (lam, m, S)).2.2 j).PosDef
  | 0, _, _, _, hlam, hS => ⟨hlam, hS⟩
  | n + 1, _, _, _, hlam, hS =>
    emIterate_preserves X hspan n
      (isPosWeightVec_emStep_weights X hlam _ hS) (posDef_emStep_cov X hlam _ hS hspan)

/-- Conditional EM algorithm for labeled datasets: partitions the dataset by class `ℓ : Fin L`,
runs `emIterate` on each class subset, assigns one-hot label `Pi.single ℓ 1`, and rescales each
class's weights by the empirical class proportion `|X_ℓ| / |I|`. -/
def conditionalEM {J_sub : Type*} {L : ℕ} [Fintype I] [Fintype J_sub]
    (X : I → EuclideanSpace ℝ ι) (y : I → Fin L) (n_iter : ℕ)
    (init : Fin L → (J_sub → ℝ) × (J_sub → EuclideanSpace ℝ ι) × (J_sub → Matrix ι ι ℝ)) :
    (Fin L × J_sub → ℝ) × (Fin L × J_sub → EuclideanSpace ℝ ι) ×
      (Fin L × J_sub → Matrix ι ι ℝ) × (Fin L × J_sub → Fin L → ℝ) :=
  let fitted (ℓ : Fin L) := emIterate (fun i : {i : I // y i = ℓ} ↦ X i.1) n_iter (init ℓ)
  (fun p ↦ (fitted p.1).1 p.2 * (Fintype.card {i : I // y i = p.1} : ℝ) / (Fintype.card I : ℝ),
   fun p ↦ (fitted p.1).2.1 p.2,
   fun p ↦ (fitted p.1).2.2 p.2,
   fun p ↦ Pi.single p.1 (1 : ℝ))

theorem conditionalEM_def {J_sub : Type*} {L : ℕ} [Fintype I] [Fintype J_sub]
    (X : I → EuclideanSpace ℝ ι) (y : I → Fin L) (n_iter : ℕ)
    (init : Fin L → (J_sub → ℝ) × (J_sub → EuclideanSpace ℝ ι) × (J_sub → Matrix ι ι ℝ)) :
    conditionalEM X y n_iter init =
      (fun p ↦ (emIterate (fun i : {i : I // y i = p.1} ↦ X i.1) n_iter (init p.1)).1 p.2 *
          (Fintype.card {i : I // y i = p.1} : ℝ) / (Fintype.card I : ℝ),
       fun p ↦ (emIterate (fun i : {i : I // y i = p.1} ↦ X i.1) n_iter (init p.1)).2.1 p.2,
       fun p ↦ (emIterate (fun i : {i : I // y i = p.1} ↦ X i.1) n_iter (init p.1)).2.2 p.2,
       fun p ↦ Pi.single p.1 (1 : ℝ)) := by rfl

/-- Rescaled weights produced by `conditionalEM` form a valid probability simplex vector whenever
the dataset is nonempty, every class is nonempty and affinely spanning, and each class initializer
has strictly positive weights and positive-definite covariances. -/
theorem isWeightVec_conditionalEM_weights {J_sub : Type*} {L : ℕ} [Fintype I] [Nonempty I]
    [Fintype J_sub] (X : I → EuclideanSpace ℝ ι) (y : I → Fin L) (n_iter : ℕ)
    (init : Fin L → (J_sub → ℝ) × (J_sub → EuclideanSpace ℝ ι) × (J_sub → Matrix ι ι ℝ))
    (hclass_ne : ∀ ℓ : Fin L, Nonempty {i : I // y i = ℓ})
    (hclass_span : ∀ ℓ : Fin L, ∀ v : ι → ℝ, v ≠ 0 →
      ∃ i₁ i₂ : {i : I // y i = ℓ}, ∑ a, v a * (X i₁.1 a - X i₂.1 a) ≠ 0)
    (hinit_w : ∀ ℓ : Fin L, IsPosWeightVec (init ℓ).1)
    (hinit_S : ∀ ℓ : Fin L, ∀ j, ((init ℓ).2.2 j).PosDef) :
    IsWeightVec (conditionalEM X y n_iter init).1 := by
  have hpres : ∀ ℓ : Fin L,
      IsPosWeightVec (emIterate (fun i : {i : I // y i = ℓ} ↦ X i.1) n_iter (init ℓ)).1 :=
    fun ℓ ↦ by
      have : Nonempty {i : I // y i = ℓ} := hclass_ne ℓ
      exact (emIterate_preserves (fun i : {i : I // y i = ℓ} ↦ X i.1) (hclass_span ℓ)
        n_iter (hinit_w ℓ) (hinit_S ℓ)).1
  have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  rw [conditionalEM_def]
  refine ⟨fun p ↦ div_nonneg (mul_nonneg ((hpres p.1).pos p.2).le (Nat.cast_nonneg _))
      hcard_pos.le, ?_⟩
  rw [Fintype.sum_prod_type]
  have hsum_class : ∀ ℓ : Fin L,
      ∑ j : J_sub, (emIterate (fun i : {i : I // y i = ℓ} ↦ X i.1) n_iter (init ℓ)).1 j *
          (Fintype.card {i : I // y i = ℓ} : ℝ) / (Fintype.card I : ℝ) =
        (Fintype.card {i : I // y i = ℓ} : ℝ) / (Fintype.card I : ℝ) := fun ℓ ↦ by
    rw [← Finset.sum_div, ← Finset.sum_mul, (hpres ℓ).sum_eq_one, one_mul]
  simp_rw [hsum_class, ← Finset.sum_div]
  have hpart_nat : ∑ ℓ : Fin L, Fintype.card {i : I // y i = ℓ} = Fintype.card I := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := y) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ] at hfib
    rw [hfib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Fintype.card_subtype _
  have hpart : ∑ ℓ : Fin L, (Fintype.card {i : I // y i = ℓ} : ℝ) = (Fintype.card I : ℝ) := by
    exact_mod_cast hpart_nat
  rw [hpart, div_self hcard_pos.ne']

/-- Every component label emitted by `conditionalEM` is a one-hot simplex vector. -/
theorem isOneHotSimplex_conditionalEM_labels {J_sub : Type*} {L : ℕ} [Fintype I] [Fintype J_sub]
    (X : I → EuclideanSpace ℝ ι) (y : I → Fin L) (n_iter : ℕ)
    (init : Fin L → (J_sub → ℝ) × (J_sub → EuclideanSpace ℝ ι) × (J_sub → Matrix ι ι ℝ))
    (p : Fin L × J_sub) : IsOneHotSimplex ((conditionalEM X y n_iter init).2.2.2 p) :=
  isOneHotSimplex_single p.1

end FittingMixtureModels

/-! ### 2. Optimal Transport between Gaussian Mixtures -/

section GMMOptimalTransport

variable {ι J₀ J₁ : Type*}

/-- Component-to-component optimal transport cost matrix
`C j₀ j₁ = φ (W_φ^{λ, η}(μ₀ j₀, μ₁ j₁))`. -/
def gmmOTCostMatrix [Fintype ι] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    (μ₀ : J₀ → Measure (EuclideanSpace ℝ ι)) (μ₁ : J₁ → Measure (EuclideanSpace ℝ ι))
    (j₀ : J₀) (j₁ : J₁) : ℝ :=
  φ (weightedPhiWassersteinDist hφ hlam heta (μ₀ j₀) (μ₁ j₁))

theorem gmmOTCostMatrix_def [Fintype ι] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    (μ₀ : J₀ → Measure (EuclideanSpace ℝ ι)) (μ₁ : J₁ → Measure (EuclideanSpace ℝ ι)) :
    gmmOTCostMatrix hφ hlam heta μ₀ μ₁ =
      fun j₀ j₁ ↦ φ (weightedPhiWassersteinDist hφ hlam heta (μ₀ j₀) (μ₁ j₁)) := by rfl

@[simp]
theorem gmmOTCostMatrix_apply [Fintype ι] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    (μ₀ : J₀ → Measure (EuclideanSpace ℝ ι)) (μ₁ : J₁ → Measure (EuclideanSpace ℝ ι))
    (j₀ : J₀) (j₁ : J₁) :
    gmmOTCostMatrix hφ hlam heta μ₀ μ₁ j₀ j₁ =
      φ (weightedPhiWassersteinDist hφ hlam heta (μ₀ j₀) (μ₁ j₁)) := by rfl

/-- Discrete linear-program objective `∑ j₀, ∑ j₁, C j₀ j₁ * w j₀ j₁` for GMM optimal transport. -/
def gmmOTObjective [Fintype J₀] [Fintype J₁] (C : J₀ → J₁ → ℝ) (w : J₀ → J₁ → ℝ) : ℝ :=
  ∑ j₀, ∑ j₁, C j₀ j₁ * w j₀ j₁

theorem gmmOTObjective_def [Fintype J₀] [Fintype J₁] (C : J₀ → J₁ → ℝ) :
    gmmOTObjective C = fun w ↦ ∑ j₀, ∑ j₁, C j₀ j₁ * w j₀ j₁ := by rfl

@[simp]
theorem gmmOTObjective_apply [Fintype J₀] [Fintype J₁] (C : J₀ → J₁ → ℝ) (w : J₀ → J₁ → ℝ) :
    gmmOTObjective C w = ∑ j₀, ∑ j₁, C j₀ j₁ * w j₀ j₁ := by rfl

/-- A discrete coupling `w ∈ Π(lam₀, lam₁)` is an optimal GMM-OT plan for cost matrix `C` if it
minimizes `gmmOTObjective C` over all discrete couplings between `lam₀` and `lam₁`. -/
def IsOptimalGMMOTPlan [Fintype J₀] [Fintype J₁]
    (lam₀ : J₀ → ℝ) (lam₁ : J₁ → ℝ) (C : J₀ → J₁ → ℝ) (w : J₀ → J₁ → ℝ) : Prop :=
  IsDiscreteCoupling lam₀ lam₁ w ∧
    IsMinOn (gmmOTObjective C) {w' | IsDiscreteCoupling lam₀ lam₁ w'} w

theorem isOptimalGMMOTPlan_def [Fintype J₀] [Fintype J₁]
    (lam₀ : J₀ → ℝ) (lam₁ : J₁ → ℝ) (C : J₀ → J₁ → ℝ) (w : J₀ → J₁ → ℝ) :
    IsOptimalGMMOTPlan lam₀ lam₁ C w =
      (IsDiscreteCoupling lam₀ lam₁ w ∧
        IsMinOn (gmmOTObjective C) {w' | IsDiscreteCoupling lam₀ lam₁ w'} w) := by rfl

theorem isOptimalGMMOTPlan_iff [Fintype J₀] [Fintype J₁]
    (lam₀ : J₀ → ℝ) (lam₁ : J₁ → ℝ) (C : J₀ → J₁ → ℝ) (w : J₀ → J₁ → ℝ) :
    IsOptimalGMMOTPlan lam₀ lam₁ C w ↔
      IsDiscreteCoupling lam₀ lam₁ w ∧
        IsMinOn (gmmOTObjective C) {w' | IsDiscreteCoupling lam₀ lam₁ w'} w := by rfl

/-- Existence of an optimal discrete matching plan `w* ∈ Π(lam₀, lam₁)` for any cost matrix `C`. -/
theorem exists_isOptimalGMMOTPlan [Fintype J₀] [Fintype J₁]
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀) {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁)
    (C : J₀ → J₁ → ℝ) : ∃ w : J₀ → J₁ → ℝ, IsOptimalGMMOTPlan lam₀ lam₁ C w := by
  have hcomp := isCompact_setOf_isDiscreteCoupling lam₀ lam₁
  have hne : {w : J₀ → J₁ → ℝ | IsDiscreteCoupling lam₀ lam₁ w}.Nonempty :=
    ⟨fun j₀ j₁ ↦ lam₀ j₀ * lam₁ j₁, isDiscreteCoupling_mul hlam₀ hlam₁⟩
  have hcont : Continuous (gmmOTObjective C) := by rw [gmmOTObjective_def]; fun_prop
  obtain ⟨w, hw_mem, hw_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  exact ⟨w, hw_mem, hw_min⟩

private lemma mem_mixtureFamily_of_fintype {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {A : Set (Measure Ω)} {lam : J → ℝ} (hlam : IsWeightVec lam)
    {μ : J → Measure Ω} (hμ : ∀ j, μ j ∈ A) :
    (∑ j, ENNReal.ofReal (lam j) • μ j) ∈ mixtureFamily A := by
  have hne : Nonempty J := by
    by_contra h; rw [not_nonempty_iff] at h
    have h0 := hlam.sum_eq_one; simp at h0
  have : NeZero (Fintype.card J) := ⟨Fintype.card_ne_zero⟩
  let e := (Fintype.equivFin J).symm
  refine mem_mixtureFamily_iff.mpr
    ⟨Fintype.card J, inferInstance, fun k ↦ μ (e k), fun k ↦ lam (e k), fun k ↦ hμ (e k),
      ⟨fun k ↦ hlam.nonneg (e k), by simpa [e] using (Equiv.sum_comp e lam).trans hlam.sum_eq_one⟩,
      (Equiv.sum_comp e fun j ↦ ENNReal.ofReal (lam j) • μ j).symm⟩

/-- For any identifiable mixture family `A` with finite weighted `φ`-moments, the optimal discrete
GMM-OT objective equals `φ` applied to the admissible mixture distance
`weightedPhiAdmissibleMixtureDist`. -/
theorem gmmOTObjective_eq_phi_weightedPhiAdmissibleMixtureDist [Fintype ι] [Fintype J₀] [Fintype J₁]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    {A : Set (Measure (EuclideanSpace ℝ ι))} (hId : IsIdentifiableMixtureFamily A)
    (hA : ∀ μ ∈ A, @HasFinitePhiMoment (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace φ μ)
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀) {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁)
    {μ₀ : J₀ → Measure (EuclideanSpace ℝ ι)} (hμ₀ : ∀ j₀, μ₀ j₀ ∈ A)
    {μ₁ : J₁ → Measure (EuclideanSpace ℝ ι)} (hμ₁ : ∀ j₁, μ₁ j₁ ∈ A)
    {w : J₀ → J₁ → ℝ}
    (hw : IsOptimalGMMOTPlan lam₀ lam₁ (gmmOTCostMatrix hφ hlam heta μ₀ μ₁) w) :
    gmmOTObjective (gmmOTCostMatrix hφ hlam heta μ₀ μ₁) w =
      φ (weightedPhiAdmissibleMixtureDist hφ hlam heta A
        (∑ j₀, ENNReal.ofReal (lam₀ j₀) • μ₀ j₀)
        (∑ j₁, ENNReal.ofReal (lam₁ j₁) • μ₁ j₁)) := by
  let ν₀ : mixtureFamily A :=
    ⟨∑ j₀, ENNReal.ofReal (lam₀ j₀) • μ₀ j₀, mem_mixtureFamily_of_fintype hlam₀ hμ₀⟩
  let ν₁ : mixtureFamily A :=
    ⟨∑ j₁, ENNReal.ofReal (lam₁ j₁) • μ₁ j₁, mem_mixtureFamily_of_fintype hlam₁ hμ₁⟩
  let W : A → A → ℝ := fun a b ↦
    @phiWassersteinDist (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace φ a.1 b.1
  let a₀ : J₀ → A := fun j₀ ↦ ⟨μ₀ j₀, hμ₀ j₀⟩
  let a₁ : J₁ → A := fun j₁ ↦ ⟨μ₁ j₁, hμ₁ j₁⟩
  have hW_nn : ∀ a b : A, 0 ≤ W a b := fun a b ↦
    @phiWassersteinDist_nonneg (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace φ a.1 b.1
  have hW_eq : ∀ j₀ j₁,
      W (a₀ j₀) (a₁ j₁) = weightedPhiWassersteinDist hφ hlam heta (μ₀ j₀) (μ₁ j₁) :=
    fun j₀ j₁ ↦ (weightedPhiWassersteinDist_def hφ hlam heta (μ₀ j₀) (μ₁ j₁)).symm
  have hmin_comm :
      IsMinOn (fun w' : J₀ → J₁ → ℝ ↦ ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (W (a₀ j₀) (a₁ j₁)))
        {w' | IsDiscreteCoupling lam₀ lam₁ w'} w := by
    intro w' hw'
    have hle := hw.2 hw'
    simp only [gmmOTObjective_apply, gmmOTCostMatrix_apply] at hle
    simpa only [hW_eq, mul_comm] using hle
  have hdisc_eq :
      discreteMixtureDist W φ lam₀ a₀ lam₁ a₁ =
        Real.invNonneg φ (gmmOTObjective (gmmOTCostMatrix hφ hlam heta μ₀ μ₁) w) := by
    rw [(isMinOn_discreteMixtureObj_iff_eq hφ hW_nn hlam₀ hlam₁ a₀ a₁ hw.1).1 hmin_comm]
    congr 1; rw [gmmOTObjective_apply]
    exact Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by
      rw [gmmOTCostMatrix_apply, hW_eq, mul_comm]
  have hobj_nn : 0 ≤ gmmOTObjective (gmmOTCostMatrix hφ hlam heta μ₀ μ₁) w :=
    Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
      mul_nonneg (hφ.bijOn.mapsTo (hW_eq j₀ j₁ ▸ hW_nn (a₀ j₀) (a₁ j₁))) (hw.1.nonneg j₀ j₁)
  have hmw :
      weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀.1 ν₁.1 = mixtureDist A W φ ν₀ ν₁ := by
    rw [weightedPhiAdmissibleMixtureDist_def]
    exact @admissibleMixtureDist_eq_mixtureDist (EuclideanSpace ℝ ι)
      (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace
      (weightedPhiMetricSpace_polishSpace hφ hlam heta) _
      (weightedPhiMetricSpace_borelSpace hφ hlam heta) A hId φ hφ hA ν₀ ν₁
  have hmix : mixtureDist A W φ ν₀ ν₁ = discreteMixtureDist W φ lam₀ a₀ lam₁ a₁ :=
    mixtureDist_eq_discreteMixtureDist hId W φ ν₀ ν₁ hlam₀ rfl hlam₁ rfl
  change gmmOTObjective _ w = φ (weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀.1 ν₁.1)
  rw [hmw, hmix, hdisc_eq, Real.apply_invNonneg hφ.bijOn hobj_nn]

private lemma geometricMean_ringInverse_eq_diagonal_of_isDiag [Fintype ι] [DecidableEq ι]
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (hd₀ : S₀.IsDiag) (hd₁ : S₁.IsDiag) :
    TauCeti.geometricMean S₀⁻¹ʳ S₁ = Matrix.diagonal fun i ↦ Real.sqrt (S₁ i i / S₀ i i) := by
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (S₁ i i / S₀ i i)
  have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Real.sqrt_nonneg _
  have hD_mul : D * S₀ * D = S₁ := by
    rw [← (Matrix.isDiag_iff_diagonal_diag S₀).mp hd₀,
      ← (Matrix.isDiag_iff_diagonal_diag S₁).mp hd₁]
    simp only [D, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    have h0 : 0 < S₀ i i := hS₀.diag_pos; have h1 : 0 < S₁ i i := hS₁.diag_pos
    calc
      Real.sqrt (S₁ i i / S₀ i i) * S₀.diag i * Real.sqrt (S₁ i i / S₀ i i)
          = (Real.sqrt (S₁ i i / S₀ i i) * Real.sqrt (S₁ i i / S₀ i i)) * S₀ i i := by
            simp [Matrix.diag_apply]; ring
      _ = (S₁ i i / S₀ i i) * S₀ i i := by rw [Real.mul_self_sqrt (div_nonneg h1.le h0.le)]
      _ = S₁.diag i := by simp [Matrix.diag_apply, div_mul_cancel₀ _ h0.ne']
  have hG_mul : TauCeti.geometricMean S₀⁻¹ʳ S₁ * S₀ * TauCeti.geometricMean S₀⁻¹ʳ S₁ = S₁ := by
    have hH := (Matrix.isHermitian_geometricMean (a := S₀⁻¹ʳ) (b := S₁)).eq
    have hmul := hS₀.mul_mul_conjTranspose_geometricMean hS₁.posSemidef
    rwa [hH] at hmul
  obtain ⟨_, _, huniq⟩ := hS₀.existsUnique_posSemidef_mul_mul hS₁.posSemidef
  exact (huniq _ ⟨(hS₀.posDef_geometricMean_ringInverse hS₁).posSemidef, hG_mul⟩).trans
    (huniq _ ⟨hD_psd, hD_mul⟩).symm

/-- Diagonal Gaussian mixture specialization combining mixture identifiability with the exact
diagonal Gaussian transport cost formula. -/
theorem gmmOTObjective_diagGaussian_eq [Fintype ι] [DecidableEq ι] [Fintype J₀] [Fintype J₁]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    (hA : ∀ μ ∈ {ν : Measure (EuclideanSpace ℝ ι) |
        ∃ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ),
          S.IsDiag ∧ S.PosDef ∧ ν = multivariateGaussian m S},
      @HasFinitePhiMoment (EuclideanSpace ℝ ι) _
        (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace φ μ)
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀) {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁)
    (m₀ : J₀ → EuclideanSpace ℝ ι) {S₀ : J₀ → Matrix ι ι ℝ}
    (hd₀ : ∀ j₀, (S₀ j₀).IsDiag) (hS₀ : ∀ j₀, (S₀ j₀).PosDef)
    (m₁ : J₁ → EuclideanSpace ℝ ι) {S₁ : J₁ → Matrix ι ι ℝ}
    (hd₁ : ∀ j₁, (S₁ j₁).IsDiag) (hS₁ : ∀ j₁, (S₁ j₁).PosDef)
    (hint : ∀ j₀ j₁ i, Integrable (fun z : ℝ ↦ φ (eta i * |z|))
      (gaussianReal (m₀ j₀ i - m₁ j₁ i)
        (((1 - TauCeti.geometricMean (S₀ j₀)⁻¹ʳ (S₁ j₁)) * S₀ j₀ *
          (1 - TauCeti.geometricMean (S₀ j₀)⁻¹ʳ (S₁ j₁))) i i).toNNReal))
    {w : J₀ → J₁ → ℝ}
    (hw : IsOptimalGMMOTPlan lam₀ lam₁
      (gmmOTCostMatrix hφ hlam heta
        (fun j₀ ↦ multivariateGaussian (m₀ j₀) (S₀ j₀))
        (fun j₁ ↦ multivariateGaussian (m₁ j₁) (S₁ j₁))) w) :
    let A := {ν : Measure (EuclideanSpace ℝ ι) |
      ∃ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ),
        S.IsDiag ∧ S.PosDef ∧ ν = multivariateGaussian m S}
    let μ₀ : J₀ → Measure (EuclideanSpace ℝ ι) := fun j₀ ↦ multivariateGaussian (m₀ j₀) (S₀ j₀)
    let μ₁ : J₁ → Measure (EuclideanSpace ℝ ι) := fun j₁ ↦ multivariateGaussian (m₁ j₁) (S₁ j₁)
    gmmOTObjective (gmmOTCostMatrix hφ hlam heta μ₀ μ₁) w =
        φ (weightedPhiAdmissibleMixtureDist hφ hlam heta A
          (∑ j₀, ENNReal.ofReal (lam₀ j₀) • μ₀ j₀)
          (∑ j₁, ENNReal.ofReal (lam₁ j₁) • μ₁ j₁)) ∧
      gmmOTObjective (gmmOTCostMatrix hφ hlam heta μ₀ μ₁) w =
        ∑ j₀, ∑ j₁,
          (∑ i : ι, lam i * ∫ z : ℝ, φ (eta i * |z|)
            ∂gaussianReal (m₀ j₀ i - m₁ j₁ i)
              (((1 - TauCeti.geometricMean (S₀ j₀)⁻¹ʳ (S₁ j₁)) * S₀ j₀ *
                (1 - TauCeti.geometricMean (S₀ j₀)⁻¹ʳ (S₁ j₁))) i i).toNNReal) * w j₀ j₁ := by
  intro A μ₀ μ₁
  refine ⟨gmmOTObjective_eq_phi_weightedPhiAdmissibleMixtureDist hφ hlam heta
      isIdentifiableMixtureFamily_multivariateGaussian_diagPosDef hA hlam₀ hlam₁
      (fun j₀ ↦ ⟨m₀ j₀, S₀ j₀, hd₀ j₀, hS₀ j₀, rfl⟩)
      (fun j₁ ↦ ⟨m₁ j₁, S₁ j₁, hd₁ j₁, hS₁ j₁, rfl⟩) hw, ?_⟩
  rw [gmmOTObjective_apply]
  refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have hdiag : (TauCeti.geometricMean (S₀ j₀)⁻¹ʳ (S₁ j₁)).IsDiag := by
    rw [geometricMean_ringInverse_eq_diagonal_of_isDiag (hS₀ j₀) (hS₁ j₁) (hd₀ j₀) (hd₁ j₁)]
    exact Matrix.isDiag_diagonal _
  rw [gmmOTCostMatrix_apply,
    weightedPhiWasserstein_gaussian_diagonal_eq hφ hlam heta (m₀ j₀) (m₁ j₁)
      (hS₀ j₀) (hS₁ j₁) hdiag (hint j₀ j₁)]

end GMMOptimalTransport

/-! ### 3. Maximum a Posteriori Classifier `h_MAP` -/

section MAPClassifier

variable {ι J₀ J₁ Λ : Type*}

/-- Propagated soft label vector of the `j₁`-th target component under discrete coupling `w` and
source component label vectors `yS`. -/
def propagatedTargetLabel [Fintype J₀] (lam₁ : J₁ → ℝ) (w : J₀ → J₁ → ℝ)
    (yS : J₀ → Λ → ℝ) (j₁ : J₁) (y : Λ) : ℝ :=
  (lam₁ j₁)⁻¹ * ∑ j₀, w j₀ j₁ * yS j₀ y

theorem propagatedTargetLabel_def [Fintype J₀] (lam₁ : J₁ → ℝ) (w : J₀ → J₁ → ℝ)
    (yS : J₀ → Λ → ℝ) (j₁ : J₁) :
    propagatedTargetLabel lam₁ w yS j₁ = fun y ↦ (lam₁ j₁)⁻¹ * ∑ j₀, w j₀ j₁ * yS j₀ y := by rfl

@[simp]
theorem propagatedTargetLabel_apply [Fintype J₀] (lam₁ : J₁ → ℝ) (w : J₀ → J₁ → ℝ)
    (yS : J₀ → Λ → ℝ) (j₁ : J₁) (y : Λ) :
    propagatedTargetLabel lam₁ w yS j₁ y = (lam₁ j₁)⁻¹ * ∑ j₀, w j₀ j₁ * yS j₀ y := by rfl

/-- Propagated target component labels form a valid probability simplex vector whenever `w` is a
discrete coupling, `lam₁ j₁ > 0`, and every source component label vector lies in the simplex. -/
theorem isWeightVec_propagatedTargetLabel [Fintype J₀] [Fintype J₁] [Fintype Λ]
    {lam₀ : J₀ → ℝ} {lam₁ : J₁ → ℝ} {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w)
    {j₁ : J₁} (hlam₁ : 0 < lam₁ j₁) {yS : J₀ → Λ → ℝ} (hyS : ∀ j₀, IsWeightVec (yS j₀)) :
    IsWeightVec (propagatedTargetLabel lam₁ w yS j₁) := by
  refine ⟨fun y ↦ mul_nonneg (inv_nonneg.mpr hlam₁.le)
      (Finset.sum_nonneg fun j₀ _ ↦ mul_nonneg (hw.nonneg j₀ j₁) ((hyS j₀).nonneg y)), ?_⟩
  simp_rw [propagatedTargetLabel_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ j₀, ∑ y : Λ, w j₀ j₁ * yS j₀ y = w j₀ j₁ := fun j₀ ↦ by
    rw [← Finset.mul_sum, (hyS j₀).sum_eq_one, mul_one]
  simp_rw [hinner, hw.sum_fst j₁, inv_mul_cancel₀ hlam₁.ne']

/-- Posterior class score vector at a target sample `x`, obtained by weighting the propagated
target component labels by the target GMM posterior responsibilities. -/
def mapClassScore [Fintype ι] [DecidableEq ι] [Fintype J₀] [Fintype J₁]
    (lam₁ : J₁ → ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (yS : J₀ → Λ → ℝ) (x : EuclideanSpace ℝ ι) (y : Λ) : ℝ :=
  ∑ j₁, gmmPosteriorResp lam₁ m₁ S₁ x j₁ * propagatedTargetLabel lam₁ w yS j₁ y

theorem mapClassScore_def [Fintype ι] [DecidableEq ι] [Fintype J₀] [Fintype J₁]
    (lam₁ : J₁ → ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (yS : J₀ → Λ → ℝ) (x : EuclideanSpace ℝ ι) :
    mapClassScore lam₁ m₁ S₁ w yS x =
      fun y ↦ ∑ j₁, gmmPosteriorResp lam₁ m₁ S₁ x j₁ *
        propagatedTargetLabel lam₁ w yS j₁ y := by rfl

theorem mapClassScore_apply [Fintype ι] [DecidableEq ι] [Fintype J₀] [Fintype J₁]
    (lam₁ : J₁ → ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (yS : J₀ → Λ → ℝ) (x : EuclideanSpace ℝ ι) (y : Λ) :
    mapClassScore lam₁ m₁ S₁ w yS x y =
      ∑ j₁, gmmPosteriorResp lam₁ m₁ S₁ x j₁ * propagatedTargetLabel lam₁ w yS j₁ y := by rfl

/-- At every point `x`, `mapClassScore` defines a probability distribution over labels `Λ`. -/
theorem isWeightVec_mapClassScore [Fintype ι] [DecidableEq ι] [Fintype J₀] [Fintype J₁] [Fintype Λ]
    {lam₀ : J₀ → ℝ} {lam₁ : J₁ → ℝ} (hlam₁ : IsPosWeightVec lam₁)
    (m₁ : J₁ → EuclideanSpace ℝ ι) {S₁ : J₁ → Matrix ι ι ℝ} (hS₁ : ∀ j₁, (S₁ j₁).PosDef)
    {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w) {yS : J₀ → Λ → ℝ}
    (hyS : ∀ j₀, IsWeightVec (yS j₀)) (x : EuclideanSpace ℝ ι) :
    IsWeightVec (mapClassScore lam₁ m₁ S₁ w yS x) := by
  have hpost := isPosWeightVec_gmmPosteriorResp hlam₁ m₁ hS₁ x
  have hprop : ∀ j₁, IsWeightVec (propagatedTargetLabel lam₁ w yS j₁) := fun j₁ ↦
    isWeightVec_propagatedTargetLabel hw (hlam₁.pos j₁) hyS
  refine ⟨fun y ↦ Finset.sum_nonneg fun j₁ _ ↦
      mul_nonneg (hpost.pos j₁).le ((hprop j₁).nonneg y), ?_⟩
  simp_rw [mapClassScore_apply]; rw [Finset.sum_comm]
  have hinner : ∀ j₁, ∑ y : Λ,
      gmmPosteriorResp lam₁ m₁ S₁ x j₁ * propagatedTargetLabel lam₁ w yS j₁ y =
      gmmPosteriorResp lam₁ m₁ S₁ x j₁ := fun j₁ ↦ by
    rw [← Finset.mul_sum, (hprop j₁).sum_eq_one, mul_one]
  simp_rw [hinner, hpost.sum_eq_one]

/-- A target classifier `h` is a maximum a posteriori (MAP) classifier if `h x` maximizes
`mapClassScore lam₁ m₁ S₁ w yS x` over all labels `y' : Λ` at every point `x`. -/
def IsMAPClassifier [Fintype ι] [DecidableEq ι] [Fintype J₀] [Fintype J₁]
    (lam₁ : J₁ → ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (yS : J₀ → Λ → ℝ) (h : EuclideanSpace ℝ ι → Λ) : Prop :=
  ∀ (x : EuclideanSpace ℝ ι) (y' : Λ),
    mapClassScore lam₁ m₁ S₁ w yS x y' ≤ mapClassScore lam₁ m₁ S₁ w yS x (h x)

theorem isMAPClassifier_def [Fintype ι] [DecidableEq ι] [Fintype J₀] [Fintype J₁]
    (lam₁ : J₁ → ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (yS : J₀ → Λ → ℝ) (h : EuclideanSpace ℝ ι → Λ) :
    IsMAPClassifier lam₁ m₁ S₁ w yS h =
      ∀ (x : EuclideanSpace ℝ ι) (y' : Λ),
        mapClassScore lam₁ m₁ S₁ w yS x y' ≤ mapClassScore lam₁ m₁ S₁ w yS x (h x) := by rfl

@[simp, grind =]
theorem isMAPClassifier_iff [Fintype ι] [DecidableEq ι] [Fintype J₀] [Fintype J₁]
    (lam₁ : J₁ → ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (yS : J₀ → Λ → ℝ) (h : EuclideanSpace ℝ ι → Λ) :
    IsMAPClassifier lam₁ m₁ S₁ w yS h ↔
      ∀ (x : EuclideanSpace ℝ ι) (y' : Λ),
        mapClassScore lam₁ m₁ S₁ w yS x y' ≤ mapClassScore lam₁ m₁ S₁ w yS x (h x) := by rfl

/-- Existence of a MAP classifier for any nonempty finite label set `Λ`. -/
theorem exists_isMAPClassifier [Fintype ι] [DecidableEq ι] [Fintype J₀] [Fintype J₁]
    [Finite Λ] [Nonempty Λ] (lam₁ : J₁ → ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι)
    (S₁ : J₁ → Matrix ι ι ℝ) (w : J₀ → J₁ → ℝ) (yS : J₀ → Λ → ℝ) :
    ∃ h : EuclideanSpace ℝ ι → Λ, IsMAPClassifier lam₁ m₁ S₁ w yS h := by
  have := Fintype.ofFinite Λ
  have hex : ∀ x : EuclideanSpace ℝ ι, ∃ y : Λ, ∀ y' : Λ,
      mapClassScore lam₁ m₁ S₁ w yS x y' ≤ mapClassScore lam₁ m₁ S₁ w yS x y := fun x ↦ by
    obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ
      (mapClassScore lam₁ m₁ S₁ w yS x) Finset.univ_nonempty
    exact ⟨y, fun y' ↦ hy y' (Finset.mem_univ y')⟩
  exact ⟨fun x ↦ (hex x).choose, fun x ↦ (hex x).choose_spec⟩

end MAPClassifier

/-! ### 4. Conditional Mean Mapping `T_mean` -/

section ConditionalMeanMapping

variable {ι J₀ J₁ : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditional assignment probability `P_{j₀, j₁}(x)` of transporting source point `x` via the
component pair `(j₀, j₁)`. -/
def stochasticAssignProb [Fintype J₀] (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (w : J₀ → J₁ → ℝ) (x : EuclideanSpace ℝ ι) (j₀ : J₀) (j₁ : J₁) : ℝ :=
  w j₀ j₁ * multivariateGaussianPDFReal (m₀ j₀) (S₀ j₀) x / gmmDensity lam₀ m₀ S₀ x

theorem stochasticAssignProb_def [Fintype J₀] (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (w : J₀ → J₁ → ℝ) (x : EuclideanSpace ℝ ι) :
    stochasticAssignProb lam₀ m₀ S₀ w x =
      fun j₀ j₁ ↦
        w j₀ j₁ * multivariateGaussianPDFReal (m₀ j₀) (S₀ j₀) x / gmmDensity lam₀ m₀ S₀ x := by rfl

theorem stochasticAssignProb_apply [Fintype J₀] (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (w : J₀ → J₁ → ℝ) (x : EuclideanSpace ℝ ι) (j₀ : J₀) (j₁ : J₁) :
    stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁ =
      w j₀ j₁ * multivariateGaussianPDFReal (m₀ j₀) (S₀ j₀) x / gmmDensity lam₀ m₀ S₀ x := by rfl

/-- Measurability of `x ↦ stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁`. -/
theorem measurable_stochasticAssignProb [Fintype J₀] (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (w : J₀ → J₁ → ℝ) (j₀ : J₀) (j₁ : J₁) :
    Measurable fun x ↦ stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁ := by
  simp_rw [stochasticAssignProb_apply]
  exact (measurable_const.mul (measurable_multivariateGaussianPDFReal (m₀ j₀) (S₀ j₀))).div
    (measurable_gmmDensity lam₀ m₀ S₀)

/-- Nonnegativity of `stochasticAssignProb` when source weights and coupling entries are
nonnegative. -/
theorem stochasticAssignProb_nonneg [Fintype J₀] {lam₀ : J₀ → ℝ} (hlam₀ : ∀ j₀, 0 ≤ lam₀ j₀)
    (m₀ : J₀ → EuclideanSpace ℝ ι) (S₀ : J₀ → Matrix ι ι ℝ) {w : J₀ → J₁ → ℝ}
    (hw : ∀ j₀ j₁, 0 ≤ w j₀ j₁) (x : EuclideanSpace ℝ ι) (j₀ : J₀) (j₁ : J₁) :
    0 ≤ stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁ :=
  div_nonneg (mul_nonneg (hw j₀ j₁) (multivariateGaussianPDFReal_nonneg (m₀ j₀) (S₀ j₀) x))
    (gmmDensity_nonneg hlam₀ m₀ S₀ x)

/-- At every point `x`, the conditional assignment probabilities `stochasticAssignProb` sum to
`1` over all component pairs `(j₀, j₁)`. -/
theorem sum_stochasticAssignProb_eq_one [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ}
    (hlam₀ : IsPosWeightVec lam₀) {lam₁ : J₁ → ℝ} (m₀ : J₀ → EuclideanSpace ℝ ι)
    {S₀ : J₀ → Matrix ι ι ℝ} (hS₀ : ∀ j₀, (S₀ j₀).PosDef) {w : J₀ → J₁ → ℝ}
    (hw : IsDiscreteCoupling lam₀ lam₁ w) (x : EuclideanSpace ℝ ι) :
    ∑ j₀, ∑ j₁, stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁ = 1 := by
  have hden : 0 < gmmDensity lam₀ m₀ S₀ x := gmmDensity_pos hlam₀ m₀ hS₀ x
  simp_rw [stochasticAssignProb_apply, ← Finset.sum_div, ← Finset.sum_mul, hw.sum_snd,
    ← gmmDensity_apply]
  exact div_self hden.ne'

/-- Conditional mean (barycentric projection) mapping `T_mean` between Gaussian mixtures. -/
def condMeanMap [Fintype J₀] [Fintype J₁] (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ j₀, ∑ j₁, stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁ •
    affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x

theorem condMeanMap_def [Fintype J₀] [Fintype J₁] (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) :
    condMeanMap lam₀ m₀ S₀ m₁ S₁ w =
      fun x ↦ ∑ j₀, ∑ j₁, stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁ •
        affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x := by rfl

@[simp]
theorem condMeanMap_apply [Fintype J₀] [Fintype J₁] (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (x : EuclideanSpace ℝ ι) :
    condMeanMap lam₀ m₀ S₀ m₁ S₁ w x =
      ∑ j₀, ∑ j₁, stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁ •
        affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x := by rfl

private lemma integrable_affineGeometricMean_multivariateGaussian (m₀ m₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef) :
    Integrable (affineGeometricMean S₀ S₁ m₀ m₁) (multivariateGaussian m₀ S₀) := by
  have hid : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      ((multivariateGaussian m₀ S₀).map (affineGeometricMean S₀ S₁ m₀ m₁)) := by
    rw [map_affineGeometricMean_multivariateGaussian m₀ m₁ hS₀ hS₁]
    exact IsGaussian.integrable_id
  exact (integrable_map_measure aestronglyMeasurable_id
    (measurable_affineGeometricMean S₀ S₁ m₀ m₁).aemeasurable).mp hid

private lemma integral_affineGeometricMean_multivariateGaussian (m₀ m₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef) :
    ∫ x, affineGeometricMean S₀ S₁ m₀ m₁ x ∂multivariateGaussian m₀ S₀ = m₁ := by
  have hmap := integral_map (μ := multivariateGaussian m₀ S₀)
    (measurable_affineGeometricMean S₀ S₁ m₀ m₁).aemeasurable
    (f := fun y : EuclideanSpace ℝ ι ↦ y) aestronglyMeasurable_id
  rw [map_affineGeometricMean_multivariateGaussian m₀ m₁ hS₀ hS₁,
    integral_id_multivariateGaussian] at hmap
  exact hmap.symm

/-- Integrating the conditional mean mapping `T_mean` against the source Gaussian mixture recovers
the exact mean vector of the target Gaussian mixture. -/
theorem integral_condMeanMap_eq_target_mean [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ}
    (hlam₀ : IsPosWeightVec lam₀) {lam₁ : J₁ → ℝ} (m₀ : J₀ → EuclideanSpace ℝ ι)
    {S₀ : J₀ → Matrix ι ι ℝ} (hS₀ : ∀ j₀, (S₀ j₀).PosDef) (m₁ : J₁ → EuclideanSpace ℝ ι)
    {S₁ : J₁ → Matrix ι ι ℝ} (hS₁ : ∀ j₁, (S₁ j₁).PosSemidef) {w : J₀ → J₁ → ℝ}
    (hw : IsDiscreteCoupling lam₀ lam₁ w) :
    ∫ x, condMeanMap lam₀ m₀ S₀ m₁ S₁ w x
        ∂(∑ j₀, ENNReal.ofReal (lam₀ j₀) • multivariateGaussian (m₀ j₀) (S₀ j₀)) =
      ∑ j₁, lam₁ j₁ • m₁ j₁ := by
  rw [gmmMeasure_eq_withDensity (fun j₀ ↦ (hlam₀.pos j₀).le) m₀ hS₀,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gmmDensity lam₀ m₀ S₀).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpoint : ∀ x : EuclideanSpace ℝ ι,
      (ENNReal.ofReal (gmmDensity lam₀ m₀ S₀ x)).toReal • condMeanMap lam₀ m₀ S₀ m₁ S₁ w x =
        ∑ j₀, ∑ j₁, w j₀ j₁ • ((multivariateGaussianPDF (m₀ j₀) (S₀ j₀) x).toReal •
          affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x) := fun x ↦ by
    have hden : 0 < gmmDensity lam₀ m₀ S₀ x := gmmDensity_pos hlam₀ m₀ hS₀ x
    rw [ENNReal.toReal_ofReal hden.le, condMeanMap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ by
      rw [stochasticAssignProb_apply, toReal_multivariateGaussianPDF, smul_smul, smul_smul,
        mul_div_cancel₀ _ hden.ne']
  simp_rw [hpoint]
  have hint_term : ∀ j₀ j₁, Integrable (fun x : EuclideanSpace ℝ ι ↦
      w j₀ j₁ • ((multivariateGaussianPDF (m₀ j₀) (S₀ j₀) x).toReal •
        affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x)) volume := fun j₀ j₁ ↦ by
    have hgauss := integrable_affineGeometricMean_multivariateGaussian
      (m₀ j₀) (m₁ j₁) (hS₀ j₀) (hS₁ j₁)
    rw [multivariateGaussian_eq_withDensity (hS₀ j₀) (m₀ j₀)] at hgauss
    exact ((integrable_withDensity_iff_integrable_smul'
      (measurable_multivariateGaussianPDF (m₀ j₀) (S₀ j₀))
      (Filter.Eventually.of_forall fun x ↦ multivariateGaussianPDF_lt_top (m₀ j₀) (S₀ j₀) x)).mp
      hgauss).smul (w j₀ j₁)
  rw [integral_finset_sum' _ fun j₀ _ ↦ integrable_finset_sum' _ fun j₁ _ ↦ hint_term j₀ j₁]
  have hinner : ∀ j₀,
      ∫ x, (∑ j₁, w j₀ j₁ • ((multivariateGaussianPDF (m₀ j₀) (S₀ j₀) x).toReal •
          affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x)) ∂volume =
        ∑ j₁, w j₀ j₁ • m₁ j₁ := fun j₀ ↦ by
    rw [integral_finset_sum' _ fun j₁ _ ↦ hint_term j₀ j₁]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_smul]
    congr 1
    rw [← integral_withDensity_eq_integral_toReal_smul
      (measurable_multivariateGaussianPDF (m₀ j₀) (S₀ j₀))
      (Filter.Eventually.of_forall fun x ↦ multivariateGaussianPDF_lt_top (m₀ j₀) (S₀ j₀) x),
      ← multivariateGaussian_eq_withDensity (hS₀ j₀) (m₀ j₀),
      integral_affineGeometricMean_multivariateGaussian (m₀ j₀) (m₁ j₁) (hS₀ j₀) (hS₁ j₁)]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j₁ _ ↦ by rw [← Finset.sum_smul, hw.sum_fst j₁]

/-- Integrating `T_mean` against the source Gaussian mixture equals the second-coordinate
expectation under the mixture transport plan built from the pairwise affine Gaussian maps. -/
theorem integral_condMeanMap_eq_integral_snd_mixturePlan [Fintype J₀] [Fintype J₁]
    {lam₀ : J₀ → ℝ} (hlam₀ : IsPosWeightVec lam₀) {lam₁ : J₁ → ℝ} (m₀ : J₀ → EuclideanSpace ℝ ι)
    {S₀ : J₀ → Matrix ι ι ℝ} (hS₀ : ∀ j₀, (S₀ j₀).PosDef) (m₁ : J₁ → EuclideanSpace ℝ ι)
    {S₁ : J₁ → Matrix ι ι ℝ} (hS₁ : ∀ j₁, (S₁ j₁).PosSemidef) {w : J₀ → J₁ → ℝ}
    (hw : IsDiscreteCoupling lam₀ lam₁ w) :
    ∫ x, condMeanMap lam₀ m₀ S₀ m₁ S₁ w x
        ∂(∑ j₀, ENNReal.ofReal (lam₀ j₀) • multivariateGaussian (m₀ j₀) (S₀ j₀)) =
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, z.2
        ∂(∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) •
          graphPlan (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁))
            (multivariateGaussian (m₀ j₀) (S₀ j₀))) := by
  rw [integral_condMeanMap_eq_target_mean hlam₀ m₀ hS₀ m₁ hS₁ hw]
  have hpair_meas : ∀ j₀ j₁, Measurable fun x : EuclideanSpace ℝ ι ↦
      (x, affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x) := fun j₀ j₁ ↦
    measurable_id.prodMk (measurable_affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁))
  have hint_graph : ∀ j₀ j₁,
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2)
        (graphPlan (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁))
          (multivariateGaussian (m₀ j₀) (S₀ j₀))) := fun j₀ j₁ ↦ by
    rw [graphPlan_def]
    exact (integrable_map_measure continuous_snd.aestronglyMeasurable
      (hpair_meas j₀ j₁).aemeasurable).2
      (integrable_affineGeometricMean_multivariateGaussian (m₀ j₀) (m₁ j₁) (hS₀ j₀) (hS₁ j₁))
  have hint_smul : ∀ j₀ j₁,
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2)
        (ENNReal.ofReal (w j₀ j₁) •
          graphPlan (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁))
            (multivariateGaussian (m₀ j₀) (S₀ j₀))) := fun j₀ j₁ ↦
    (hint_graph j₀ j₁).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure' _ fun j₀ _ ↦
      integrable_finset_sum_measure' _ fun j₁ _ ↦ hint_smul j₀ j₁]
  have hrow : ∀ j₀,
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, z.2
          ∂(∑ j₁, ENNReal.ofReal (w j₀ j₁) •
            graphPlan (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁))
              (multivariateGaussian (m₀ j₀) (S₀ j₀))) =
        ∑ j₁, w j₀ j₁ • m₁ j₁ := fun j₀ ↦ by
    rw [integral_finset_sum_measure' _ fun j₁ _ ↦ hint_smul j₀ j₁]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw.nonneg j₀ j₁), graphPlan_def,
      integral_map (hpair_meas j₀ j₁).aemeasurable continuous_snd.aestronglyMeasurable]
    exact congrArg (w j₀ j₁ • ·)
      (integral_affineGeometricMean_multivariateGaussian (m₀ j₀) (m₁ j₁) (hS₀ j₀) (hS₁ j₁))
  simp_rw [hrow]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j₁ _ ↦ by rw [← Finset.sum_smul, hw.sum_fst j₁]

end ConditionalMeanMapping

/-! ### 5. Stochastic Mapping `T_rand` -/

section StochasticMapping

variable {ι J₀ J₁ : Type*} [Fintype ι] [DecidableEq ι] [Fintype J₀] [Fintype J₁]

/-- Stochastic transport Markov kernel `T_rand` sending a source point `x` to the discrete
distribution placing probability `stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁` on the affine image
`affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x`. -/
def stochasticTransportKernel (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun x :=
    ∑ j₀, ∑ j₁, ENNReal.ofReal (stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁) •
      Measure.dirac (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heval : (fun x ↦
        (∑ j₀, ∑ j₁, ENNReal.ofReal (stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁) •
          Measure.dirac (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x)) s) =
        fun x ↦ ∑ j₀, ∑ j₁, ENNReal.ofReal (stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁) *
          s.indicator 1 (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x) := by
      funext x; simp [smul_apply, Measure.dirac_apply' _ hs]
    rw [heval]
    refine Finset.measurable_sum _ fun j₀ _ ↦ Finset.measurable_sum _ fun j₁ _ ↦ ?_
    exact (measurable_stochasticAssignProb lam₀ m₀ S₀ w j₀ j₁).ennreal_ofReal.mul
      ((measurable_const.indicator hs).comp
        (measurable_affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁)))

theorem stochasticTransportKernel_def (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) :
    (stochasticTransportKernel lam₀ m₀ S₀ m₁ S₁ w :
        EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι)) =
      fun x ↦ ∑ j₀, ∑ j₁, ENNReal.ofReal (stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁) •
        Measure.dirac (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x) := by rfl

@[simp]
theorem stochasticTransportKernel_apply (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (x : EuclideanSpace ℝ ι) :
    stochasticTransportKernel lam₀ m₀ S₀ m₁ S₁ w x =
      ∑ j₀, ∑ j₁, ENNReal.ofReal (stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁) •
        Measure.dirac (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x) := by rfl

/-- `stochasticTransportKernel` is a Markov kernel whenever `lam₀` is strictly positive, every
source covariance matrix is positive definite, and `w` is a discrete coupling. -/
theorem isMarkovKernel_stochasticTransportKernel {lam₀ : J₀ → ℝ} (hlam₀ : IsPosWeightVec lam₀)
    {lam₁ : J₁ → ℝ} (m₀ : J₀ → EuclideanSpace ℝ ι) {S₀ : J₀ → Matrix ι ι ℝ}
    (hS₀ : ∀ j₀, (S₀ j₀).PosDef) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w) :
    IsMarkovKernel (stochasticTransportKernel lam₀ m₀ S₀ m₁ S₁ w) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [stochasticTransportKernel_apply]
  simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hnn : ∀ j₀ j₁, 0 ≤ stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁ :=
    stochasticAssignProb_nonneg (fun j₀ ↦ (hlam₀.pos j₀).le) m₀ S₀ hw.nonneg x
  have hsum : ∑ j₀, ∑ j₁, ENNReal.ofReal (stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁) =
      ENNReal.ofReal (∑ j₀, ∑ j₁, stochasticAssignProb lam₀ m₀ S₀ w x j₀ j₁) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦ hnn j₀ j₁]
    exact Finset.sum_congr rfl fun j₀ _ ↦
      (ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦ hnn j₀ j₁).symm
  rw [hsum, sum_stochasticAssignProb_eq_one hlam₀ m₀ hS₀ hw x, ENNReal.ofReal_one]

/-- Pushing forward the source Gaussian mixture through the stochastic transport Markov kernel
`T_rand` recovers the target Gaussian mixture exactly. -/
theorem bind_stochasticTransportKernel_eq {lam₀ : J₀ → ℝ} (hlam₀ : IsPosWeightVec lam₀)
    {lam₁ : J₁ → ℝ} (m₀ : J₀ → EuclideanSpace ℝ ι) {S₀ : J₀ → Matrix ι ι ℝ}
    (hS₀ : ∀ j₀, (S₀ j₀).PosDef) (m₁ : J₁ → EuclideanSpace ℝ ι) {S₁ : J₁ → Matrix ι ι ℝ}
    (hS₁ : ∀ j₁, (S₁ j₁).PosSemidef) {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w) :
    (∑ j₀, ENNReal.ofReal (lam₀ j₀) • multivariateGaussian (m₀ j₀) (S₀ j₀)).bind
        (stochasticTransportKernel lam₀ m₀ S₀ m₁ S₁ w) =
      ∑ j₁, ENNReal.ofReal (lam₁ j₁) • multivariateGaussian (m₁ j₁) (S₁ j₁) := by
  ext s hs
  have hms : Measurable fun x ↦ stochasticTransportKernel lam₀ m₀ S₀ m₁ S₁ w x s :=
    (Measure.measurable_coe hs).comp (stochasticTransportKernel lam₀ m₀ S₀ m₁ S₁ w).measurable
  rw [Measure.bind_apply hs (stochasticTransportKernel lam₀ m₀ S₀ m₁ S₁ w).measurable.aemeasurable,
    gmmMeasure_eq_withDensity (fun j₀ ↦ (hlam₀.pos j₀).le) m₀ hS₀,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gmmDensity lam₀ m₀ S₀).ennreal_ofReal hms]
  have hpoint : ∀ x : EuclideanSpace ℝ ι,
      ENNReal.ofReal (gmmDensity lam₀ m₀ S₀ x) *
          stochasticTransportKernel lam₀ m₀ S₀ m₁ S₁ w x s =
        ∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) *
          (multivariateGaussianPDF (m₀ j₀) (S₀ j₀) x *
            s.indicator 1 (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x)) := fun x ↦ by
    have hden : 0 < gmmDensity lam₀ m₀ S₀ x := gmmDensity_pos hlam₀ m₀ hS₀ x
    rw [stochasticTransportKernel_apply]
    simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, stochasticAssignProb_apply,
      ← ENNReal.ofReal_mul hden.le, mul_div_cancel₀ _ hden.ne',
      ENNReal.ofReal_mul (hw.nonneg j₀ j₁), multivariateGaussianPDF_def]
  simp only [Pi.mul_apply]
  rw [lintegral_congr fun x ↦ hpoint x]
  have hmeas_term : ∀ j₀ j₁, Measurable fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (w j₀ j₁) *
        (multivariateGaussianPDF (m₀ j₀) (S₀ j₀) x *
          s.indicator 1 (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x)) := fun j₀ j₁ ↦
    measurable_const.mul ((measurable_multivariateGaussianPDF (m₀ j₀) (S₀ j₀)).mul
      ((measurable_const.indicator hs).comp
        (measurable_affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁))))
  rw [lintegral_finset_sum' _ fun j₀ _ ↦ Finset.measurable_sum _ fun j₁ _ ↦ hmeas_term j₀ j₁]
  have hinner : ∀ j₀,
      ∫⁻ x, (∑ j₁, ENNReal.ofReal (w j₀ j₁) *
          (multivariateGaussianPDF (m₀ j₀) (S₀ j₀) x *
            s.indicator 1 (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x))) ∂volume =
        ∑ j₁, ENNReal.ofReal (w j₀ j₁) * multivariateGaussian (m₁ j₁) (S₁ j₁) s := fun j₀ ↦ by
    rw [lintegral_finset_sum' _ fun j₁ _ ↦ hmeas_term j₀ j₁]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    have h_ind_base : Measurable (s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞)) :=
      measurable_const.indicator hs
    have h_ind : Measurable fun x : EuclideanSpace ℝ ι ↦
        s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞)
          (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x) :=
      h_ind_base.comp (measurable_affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁))
    have h_prod : Measurable fun x : EuclideanSpace ℝ ι ↦
        multivariateGaussianPDF (m₀ j₀) (S₀ j₀) x *
          s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞)
            (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x) :=
      (measurable_multivariateGaussianPDF (m₀ j₀) (S₀ j₀)).mul h_ind
    have hpair :
        ∫⁻ x, multivariateGaussianPDF (m₀ j₀) (S₀ j₀) x *
            s.indicator 1 (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x) ∂volume =
          multivariateGaussian (m₁ j₁) (S₁ j₁) s := by
      have hwd := lintegral_withDensity_eq_lintegral_mul (volume : Measure (EuclideanSpace ℝ ι))
        (measurable_multivariateGaussianPDF (m₀ j₀) (S₀ j₀)) h_ind
      simp only [Pi.mul_apply] at hwd
      rw [← hwd, ← multivariateGaussian_eq_withDensity (hS₀ j₀) (m₀ j₀),
        ← lintegral_map h_ind_base
          (measurable_affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁)),
        map_affineGeometricMean_multivariateGaussian (m₀ j₀) (m₁ j₁) (hS₀ j₀) (hS₁ j₁),
        lintegral_indicator_one hs]
    rw [lintegral_const_mul _ h_prod, hpair]
  simp_rw [hinner]
  rw [Finset.sum_comm, measure_finset_sum_apply]
  exact Finset.sum_congr rfl fun j₁ _ ↦ by
    rw [← Finset.sum_mul, smul_apply, smul_eq_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun j₀ _ ↦ hw.nonneg j₀ j₁, hw.sum_fst j₁]

end StochasticMapping

/-! ### 6. Importance Weighted Mapping `T_weight` -/

section ImportanceWeightedMapping

variable {ι J₀ J₁ : Type*} [Fintype ι] [DecidableEq ι]

/-- A source component `j₀` is a MAP source component for `x` if it maximizes the source GMM
posterior responsibility `gmmPosteriorResp lam₀ m₀ S₀ x`. -/
def IsMAPSourceComponent [Fintype J₀] (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (j₀ : J₀) : Prop :=
  ∀ j' : J₀, gmmPosteriorResp lam₀ m₀ S₀ x j' ≤ gmmPosteriorResp lam₀ m₀ S₀ x j₀

theorem isMAPSourceComponent_def [Fintype J₀] (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (j₀ : J₀) :
    IsMAPSourceComponent lam₀ m₀ S₀ x j₀ =
      ∀ j' : J₀, gmmPosteriorResp lam₀ m₀ S₀ x j' ≤ gmmPosteriorResp lam₀ m₀ S₀ x j₀ := by rfl

@[simp, grind =]
theorem isMAPSourceComponent_iff [Fintype J₀] (lam₀ : J₀ → ℝ) (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (j₀ : J₀) :
    IsMAPSourceComponent lam₀ m₀ S₀ x j₀ ↔
      ∀ j' : J₀, gmmPosteriorResp lam₀ m₀ S₀ x j' ≤ gmmPosteriorResp lam₀ m₀ S₀ x j₀ := by rfl

/-- Existence of a MAP source component for any nonempty finite component index type `J₀`. -/
theorem exists_isMAPSourceComponent [Fintype J₀] [Nonempty J₀] (lam₀ : J₀ → ℝ)
    (m₀ : J₀ → EuclideanSpace ℝ ι) (S₀ : J₀ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ∃ j₀ : J₀, IsMAPSourceComponent lam₀ m₀ S₀ x j₀ := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
    (gmmPosteriorResp lam₀ m₀ S₀ x) Finset.univ_nonempty
  exact ⟨j₀, fun j' ↦ hj₀ j' (Finset.mem_univ j')⟩

/-- Importance-weighted atomic target measure `T_weight` associated with selected source component
`j₀`, sparsity threshold `τ`, and source point `x`. -/
def importanceWeightedMeasure [Fintype J₁] (m₀ : J₀ → EuclideanSpace ℝ ι) (S₀ : J₀ → Matrix ι ι ℝ)
    (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (τ : ℝ) (j₀ : J₀) (x : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  ∑ j₁ : J₁, (Set.Ici τ).indicator
    (fun _ ↦ ENNReal.ofReal (w j₀ j₁) •
      Measure.dirac (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x))
    (w j₀ j₁)

theorem importanceWeightedMeasure_def [Fintype J₁] (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (τ : ℝ) (j₀ : J₀) :
    importanceWeightedMeasure m₀ S₀ m₁ S₁ w τ j₀ =
      fun x ↦ ∑ j₁ : J₁, (Set.Ici τ).indicator
        (fun _ ↦ ENNReal.ofReal (w j₀ j₁) •
          Measure.dirac (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x))
        (w j₀ j₁) := by rfl

@[simp]
theorem importanceWeightedMeasure_apply [Fintype J₁] (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) (τ : ℝ) (j₀ : J₀) (x : EuclideanSpace ℝ ι) :
    importanceWeightedMeasure m₀ S₀ m₁ S₁ w τ j₀ x =
      ∑ j₁ : J₁, (Set.Ici τ).indicator
        (fun _ ↦ ENNReal.ofReal (w j₀ j₁) •
          Measure.dirac (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x))
        (w j₀ j₁) := by rfl

/-- Total mass of `importanceWeightedMeasure` is bounded above by the selected source component's
weight `lam₀ j₀`. -/
theorem importanceWeightedMeasure_univ_le [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ} {lam₁ : J₁ → ℝ}
    (m₀ : J₀ → EuclideanSpace ℝ ι) (S₀ : J₀ → Matrix ι ι ℝ)
    (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w)
    (τ : ℝ) (j₀ : J₀) (x : EuclideanSpace ℝ ι) :
    importanceWeightedMeasure m₀ S₀ m₁ S₁ w τ j₀ x Set.univ ≤ ENNReal.ofReal (lam₀ j₀) := by
  rw [importanceWeightedMeasure_apply, measure_finset_sum_apply]
  calc
    ∑ j₁ : J₁,
        ((Set.Ici τ).indicator
          (fun _ ↦ ENNReal.ofReal (w j₀ j₁) •
            Measure.dirac (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x))
          (w j₀ j₁)) Set.univ
        ≤ ∑ j₁ : J₁, ENNReal.ofReal (w j₀ j₁) := by
          refine Finset.sum_le_sum fun j₁ _ ↦ ?_
          by_cases hτ : w j₀ j₁ ∈ Set.Ici τ
          · simp [Set.indicator_of_mem hτ, smul_apply]
          · simp [Set.indicator_of_notMem hτ]
    _ = ENNReal.ofReal (∑ j₁ : J₁, w j₀ j₁) :=
          (ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦ hw.nonneg j₀ j₁).symm
    _ = ENNReal.ofReal (lam₀ j₀) := by rw [hw.sum_snd j₀]

/-- When the sparsity threshold `τ = 0`, `importanceWeightedMeasure` has total mass exactly equal
to `lam₀ j₀`. -/
theorem importanceWeightedMeasure_univ_zero [Fintype J₀] [Fintype J₁]
    {lam₀ : J₀ → ℝ} {lam₁ : J₁ → ℝ} (m₀ : J₀ → EuclideanSpace ℝ ι) (S₀ : J₀ → Matrix ι ι ℝ)
    (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w)
    (j₀ : J₀) (x : EuclideanSpace ℝ ι) :
    importanceWeightedMeasure m₀ S₀ m₁ S₁ w 0 j₀ x Set.univ = ENNReal.ofReal (lam₀ j₀) := by
  rw [importanceWeightedMeasure_apply, measure_finset_sum_apply]
  have hterm : ∀ j₁ : J₁,
      ((Set.Ici (0 : ℝ)).indicator
        (fun _ ↦ ENNReal.ofReal (w j₀ j₁) •
          Measure.dirac (affineGeometricMean (S₀ j₀) (S₁ j₁) (m₀ j₀) (m₁ j₁) x))
        (w j₀ j₁)) Set.univ = ENNReal.ofReal (w j₀ j₁) := fun j₁ ↦ by
    have hmem : w j₀ j₁ ∈ Set.Ici (0 : ℝ) := hw.nonneg j₀ j₁
    simp [Set.indicator_of_mem hmem, smul_apply]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦ hw.nonneg j₀ j₁, hw.sum_snd j₀]

/-- `importanceWeightedMeasure` is antitone with respect to the sparsity threshold `τ`. -/
theorem importanceWeightedMeasure_mono [Fintype J₁] (m₀ : J₀ → EuclideanSpace ℝ ι)
    (S₀ : J₀ → Matrix ι ι ℝ) (m₁ : J₁ → EuclideanSpace ℝ ι) (S₁ : J₁ → Matrix ι ι ℝ)
    (w : J₀ → J₁ → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (j₀ : J₀) (x : EuclideanSpace ℝ ι) :
    importanceWeightedMeasure m₀ S₀ m₁ S₁ w τ₂ j₀ x ≤
      importanceWeightedMeasure m₀ S₀ m₁ S₁ w τ₁ j₀ x := by
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  simp only [importanceWeightedMeasure_apply, measure_finset_sum_apply]
  refine Finset.sum_le_sum fun j₁ _ ↦ ?_
  by_cases h2 : w j₀ j₁ ∈ Set.Ici τ₂
  · have h1 : w j₀ j₁ ∈ Set.Ici τ₁ := hτ.trans h2
    simp [Set.indicator_of_mem h2, Set.indicator_of_mem h1]
  · simp [Set.indicator_of_notMem h2]

end ImportanceWeightedMapping

/-! ### 7. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Concrete two-component, two-class Gaussian mixture domain adaptation witness on
`EuclideanSpace ℝ (Fin 2)` instantiating `IsOptimalGMMOTPlan`, `IsMAPClassifier`,
`bind_stochasticTransportKernel_eq`, and `importanceWeightedMeasure_univ_zero` on a genuinely
shifted target domain. -/
theorem domainAdaptation_gmm_fin_two_witness :
    let φ : ℝ → ℝ := fun t ↦ (1 : ℝ) * t ^ 2
    let hφ : Real.IsMatkowskiMinkowski φ := by
      have h2 := Real.isMatkowskiMinkowski_rpow (p := (2 : ℝ)) (by norm_num)
      have hsq : Real.IsMatkowskiMinkowski (fun t : ℝ ↦ t ^ 2) := by
        simpa only [Real.rpow_two] using h2
      exact Real.isMatkowskiMinkowski_smul hsq one_pos
    let lam : Fin 2 → ℝ := fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹
    let hlam : IsPosWeightVec lam := isPosWeightVec_uniform
    let eta : Fin 2 → ℝ := fun _ ↦ 1
    let heta : ∀ i, 0 < eta i := fun _ ↦ one_pos
    let lam₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let lam₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let m₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 2]
    let m₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 1 1, EuclideanSpace.single 0 2 + EuclideanSpace.single 1 1]
    let S₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let S₁ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let μ₀ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun j₀ ↦ multivariateGaussian (m₀ j₀) (S₀ j₀)
    let μ₁ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun j₁ ↦ multivariateGaussian (m₁ j₁) (S₁ j₁)
    let w : Fin 2 → Fin 2 → ℝ := fun j₀ j₁ ↦ if j₀ = j₁ then 1 / 2 else 0
    let yS : Fin 2 → Fin 2 → ℝ := fun j₀ ↦ Pi.single j₀ (1 : ℝ)
    IsOptimalGMMOTPlan lam₀ lam₁ (gmmOTCostMatrix hφ hlam heta μ₀ μ₁) w ∧
      (∃ h : EuclideanSpace ℝ (Fin 2) → Fin 2, IsMAPClassifier lam₁ m₁ S₁ w yS h) ∧
      (∑ j₀, ENNReal.ofReal (lam₀ j₀) • μ₀ j₀).bind
          (stochasticTransportKernel lam₀ m₀ S₀ m₁ S₁ w) =
        ∑ j₁, ENNReal.ofReal (lam₁ j₁) • μ₁ j₁ ∧
      (∀ j₀ x, importanceWeightedMeasure m₀ S₀ m₁ S₁ w 0 j₀ x Set.univ =
        ENNReal.ofReal (1 / 2)) := by
  intro φ hφ lam hlam eta heta lam₀ lam₁ m₀ m₁ S₀ S₁ μ₀ μ₁ w yS
  have hlam₀ : IsPosWeightVec lam₀ :=
    (isPosWeightVec_iff lam₀).2
      ⟨fun i ↦ by fin_cases i <;> norm_num [lam₀], by simp [Fin.sum_univ_two, lam₀]; norm_num⟩
  have hS₀ : ∀ j₀, (S₀ j₀).PosDef := fun _ ↦ Matrix.PosDef.one
  have hS₁ : ∀ j₁, (S₁ j₁).PosDef := fun _ ↦ Matrix.PosDef.one
  have hw_coup : IsDiscreteCoupling lam₀ lam₁ w := by
    have hdiag := isDiscreteCoupling_diag (w := lam₀) fun i ↦ (hlam₀.pos i).le
    have hw_eq : w = fun j₀ j₁ ↦ if j₀ = j₁ then lam₀ j₀ else 0 := by
      funext j₀ j₁; fin_cases j₀ <;> fin_cases j₁ <;> simp [w, lam₀]
    rw [hw_eq]; exact hdiag
  have hcost_eval : ∀ j₀ j₁ : Fin 2,
      gmmOTCostMatrix hφ hlam heta μ₀ μ₁ j₀ j₁ =
        (1 / 2 : ℝ) * ∑ i : Fin 2, (m₀ j₀ i - m₁ j₁ i) ^ 2 := fun j₀ j₁ ↦ by
    rw [gmmOTCostMatrix_apply]
    have hsq := weightedPhiWasserstein_gaussian_sq_eq (ι := Fin 2) one_pos
      (m₀ j₀) (m₁ j₁) (hS₀ j₀) (hS₁ j₁)
    have hG : TauCeti.geometricMean (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ʳ 1 = 1 := by
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
      rw [geometricMean_ringInverse_eq_diagonal_of_isDiag h1 h1 Matrix.isDiag_one Matrix.isDiag_one]
      ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
    change φ (weightedPhiWassersteinDist hφ hlam heta
      (multivariateGaussian (m₀ j₀) (S₀ j₀)) (multivariateGaussian (m₁ j₁) (S₁ j₁))) = _
    dsimp only [φ, lam, eta]
    dsimp only at hsq
    rw [hsq]
    simp only [S₀, S₁, hG, sub_self, zero_mul, Matrix.zero_apply, Real.toNNReal_zero,
      gaussianReal_zero_var, integral_dirac, Fintype.card_fin, Nat.cast_ofNat,
      one_mul, sq_abs, ← Finset.mul_sum]
    norm_num
  have hC00 : gmmOTCostMatrix hφ hlam heta μ₀ μ₁ 0 0 = 1 / 2 := by
    rw [hcost_eval, Fin.sum_univ_two]; simp [m₀, m₁, EuclideanSpace.single]
  have hC11 : gmmOTCostMatrix hφ hlam heta μ₀ μ₁ 1 1 = 1 / 2 := by
    rw [hcost_eval, Fin.sum_univ_two]; simp [m₀, m₁, EuclideanSpace.single]
  have hC01 : gmmOTCostMatrix hφ hlam heta μ₀ μ₁ 0 1 = 5 / 2 := by
    rw [hcost_eval, Fin.sum_univ_two]; simp [m₀, m₁, EuclideanSpace.single]; norm_num
  have hC10 : gmmOTCostMatrix hφ hlam heta μ₀ μ₁ 1 0 = 5 / 2 := by
    rw [hcost_eval, Fin.sum_univ_two]; simp [m₀, m₁, EuclideanSpace.single]; norm_num
  have hopt : IsOptimalGMMOTPlan lam₀ lam₁ (gmmOTCostMatrix hφ hlam heta μ₀ μ₁) w := by
    refine ⟨hw_coup, fun w' hw' ↦ ?_⟩
    change gmmOTObjective (gmmOTCostMatrix hφ hlam heta μ₀ μ₁) w ≤
      gmmOTObjective (gmmOTCostMatrix hφ hlam heta μ₀ μ₁) w'
    simp only [gmmOTObjective_apply, Fin.sum_univ_two, hC00, hC01, hC10, hC11, w]
    have hsum' := hw'.sum_sum_eq_one hlam₀.isWeightVec
    simp only [Fin.sum_univ_two] at hsum'
    have h01_nn : 0 ≤ w' 0 1 := hw'.nonneg 0 1
    have h10_nn : 0 ≤ w' 1 0 := hw'.nonneg 1 0
    norm_num; linarith
  refine ⟨hopt, exists_isMAPClassifier lam₁ m₁ S₁ w yS,
    bind_stochasticTransportKernel_eq hlam₀ m₀ hS₀ m₁ (fun j₁ ↦ (hS₁ j₁).posSemidef) hw_coup,
    fun j₀ x ↦ ?_⟩
  rw [importanceWeightedMeasure_univ_zero m₀ S₀ m₁ S₁ hw_coup j₀ x]
  fin_cases j₀ <;> rfl

end Witnesses

end Papers.arxiv_2606_26482

end
