module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bumsu Park, Chanho Park, Youngmok Park,
   Namyoon Lee, "PrismQuant: Rate-Distortion-Optimal Vector Quantization for Gaussian-Mixture
   Sources", arXiv:2605.15507 (v1), https://arxiv.org/abs/2605.15507v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.GaussianBenchmark
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core Definitions for PrismQuant and Gaussian-Mixture Rate–Distortion Theory

This module defines the shared mathematical objects and operations for the rate–distortion theory
and transform coding of Gaussian-mixture sources (`arXiv:2605.15507v1`), stated directly on the
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Latent component prior `priorPMF` and augmented joint source measure `augmentedSourceMeasure`
  on `κ × EuclideanSpace ℝ ι`, together with component prior entropy $H(C)$, normalized label
  rate $R_{\mathrm{lbl}} = H(C)/n$, conditional differential entropy $h(X \mid C)$, unconditional
  mixture differential entropy $h(X)$, and component-observation mutual information $I(X; C)$ in
  bits.
- The PrismQuant encoder/decoder operations: MAP component scores and MAP optimality predicate
  (`\label{sec:prismquant}`, Step (1)), component-matched KLT transform $s = U_c^\top(x - \mu_c)$
  and reconstruction $\hat{x} = \mu_c + U_c \hat{s}$ (`\label{sec:prismquant}`, Steps (3) and
  (6)), per-eigenmode reverse-waterfilling distortion $d_{c,i}^\star(\mu) = \min\{\lambda_{c,i},
  \mu\}$ and rate $r_{c,i}^\star(\mu) = \frac{1}{2}[\log_2(\lambda_{c,i}/\mu)]_+$ (and extended
  `ℝ≥0∞` rate `eModeRate`), and cross-component active eigenmode sets
  $A_c(\mu) = \{i : \lambda_{c,i} > \mu\}$ and counts $L_c(\mu) = |A_c(\mu)|$.
- Per-component and genie-aided conditional rate–distortion benchmarks `componentRDFunction` /
  `componentERDFunction` and `condRDFunction` / `condERDFunction`, parametric reverse-waterfilling
  functions, the PrismQuant and WUTC distortion-rate programs, and
  the operational two-stage label-aware PrismQuant block code `AugmentedLossyBlockCode` and
  operational rate–distortion function `prismQuantOperationalRD`.

## Main declarations

- `Papers.arxiv_2605_15507.priorPMF`,
  `Papers.arxiv_2605_15507.augmentedSourceMeasure`,
  `Papers.arxiv_2605_15507.priorEntropyBits`,
  `Papers.arxiv_2605_15507.normalizedLabelRate`,
  `Papers.arxiv_2605_15507.componentDiffEntropyBits`,
  `Papers.arxiv_2605_15507.condDiffEntropyBits`,
  `Papers.arxiv_2605_15507.mixtureDiffEntropyBits`,
  `Papers.arxiv_2605_15507.mixtureComponentMutualInfoBits`
- `Papers.arxiv_2605_15507.mapPosteriorScore`,
  `Papers.arxiv_2605_15507.IsMAPComponent`,
  `Papers.arxiv_2605_15507.kltMatrix`,
  `Papers.arxiv_2605_15507.kltEigenvalues`,
  `Papers.arxiv_2605_15507.kltEncode`,
  `Papers.arxiv_2605_15507.kltDecode`
- `Papers.arxiv_2605_15507.modeDistortion`,
  `Papers.arxiv_2605_15507.modeRate`,
  `Papers.arxiv_2605_15507.eModeRate`,
  `Papers.arxiv_2605_15507.activeEigenmodes`,
  `Papers.arxiv_2605_15507.activeEigenmodeCount`,
  `Papers.arxiv_2605_15507.componentWaterfillingRate`,
  `Papers.arxiv_2605_15507.componentWaterfillingDistortion`,
  `Papers.arxiv_2605_15507.globalWaterfillingRate`,
  `Papers.arxiv_2605_15507.globalWaterfillingDistortion`,
  `Papers.arxiv_2605_15507.globalEWaterfillingRate`
- `Papers.arxiv_2605_15507.componentRDFunction`,
  `Papers.arxiv_2605_15507.componentERDFunction`,
  `Papers.arxiv_2605_15507.condRDFunction`,
  `Papers.arxiv_2605_15507.condERDFunction`,
  `Papers.arxiv_2605_15507.jointRDFeasibleDistortions`,
  `Papers.arxiv_2605_15507.prismQuantMinDistortion`,
  `Papers.arxiv_2605_15507.wutcFeasibleDistortions`,
  `Papers.arxiv_2605_15507.wutcMinDistortion`,
  `Papers.arxiv_2605_15507.AugmentedLossyBlockCode`,
  `Papers.arxiv_2605_15507.augmentedBlockMSE`,
  `Papers.arxiv_2605_15507.augmentedBlockLabelError`,
  `Papers.arxiv_2605_15507.IsAchievablePrismQuantRDRate`,
  `Papers.arxiv_2605_15507.prismQuantOperationalRD`

## Source correspondence

- `arXiv:2605.15507v1`, Sections 1, 2, 3, 4, 5 and Appendices A, B, C, F.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_15507

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Component prior, augmented source law, and Gaussian-mixture entropy measures -/

section EntropyDefs

variable {κ ι : Type*}

/-- Canonical `PMF κ` associated with a mixture prior
$p \in \mathrm{StdSimplex}\,\mathbb{R}_{\ge 0}\,\kappa$. -/
def priorPMF [Fintype κ] (p : StdSimplex ℝ≥0 κ) : PMF κ :=
  PMF.ofFintype (fun c ↦ (p.weights c : ℝ≥0∞)) (by exact_mod_cast p.total_of_fintype)

/-- Definitional unfolding of `priorPMF`. -/
theorem priorPMF_def [Fintype κ] (p : StdSimplex ℝ≥0 κ) :
    priorPMF p =
      PMF.ofFintype (fun c ↦ (p.weights c : ℝ≥0∞)) (by exact_mod_cast p.total_of_fintype) := by
  rfl

/-- Evaluation of `priorPMF` at component $c \in \kappa$. -/
@[simp, grind =]
theorem priorPMF_apply [Fintype κ] (p : StdSimplex ℝ≥0 κ) (c : κ) :
    priorPMF p c = (p.weights c : ℝ≥0∞) := PMF.ofFintype_apply _ c

/-- Real-valued probability mass `(priorPMF p c).toReal` equals `(p.weights c : ℝ)`. -/
@[grind =]
theorem toReal_priorPMF_apply [Fintype κ] (p : StdSimplex ℝ≥0 κ) (c : κ) :
    (priorPMF p c).toReal = (p.weights c : ℝ) := by simp [priorPMF_apply]

/-- The measure induced by `priorPMF p` coincides with
`TauCeti.Probability.categoricalMeasure p`. -/
theorem toMeasure_priorPMF_eq_categoricalMeasure [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (p : StdSimplex ℝ≥0 κ) :
    (priorPMF p).toMeasure = categoricalMeasure p := by
  classical
  refine Measure.ext fun s hs ↦ ?_
  rw [PMF.toMeasure_apply_fintype, categoricalMeasure_def, ← Measure.sum_fintype,
    Measure.sum_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c ∈ s <;> simp [hc, priorPMF_apply, Measure.dirac_apply' _ hs]

/-- Joint augmented source measure $P_{C,X} = \sum_{c \in \kappa} \pi_c (\delta_c \otimes
\mathcal{N}(\mu_c, R_c))$ on $\kappa \times \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$. -/
def augmentedSourceMeasure [Fintype κ] [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    Measure (κ × EuclideanSpace ℝ ι) :=
  ∑ c : κ, (p.weights c : ℝ≥0∞) • ((Measure.dirac c).prod (multivariateGaussian (μ c) (R c)))

/-- Definitional unfolding of `augmentedSourceMeasure`. -/
theorem augmentedSourceMeasure_def [Fintype κ] [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    augmentedSourceMeasure p μ R =
      ∑ c : κ,
        (p.weights c : ℝ≥0∞) • ((Measure.dirac c).prod (multivariateGaussian (μ c) (R c))) := by
  rfl

/-- `augmentedSourceMeasure p μ R` is a probability measure on `κ × EuclideanSpace ℝ ι`. -/
instance instIsProbabilityMeasureAugmentedSourceMeasure [Fintype κ] [MeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) : IsProbabilityMeasure (augmentedSourceMeasure p μ R) := by
  refine ⟨?_⟩
  rw [augmentedSourceMeasure_def, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact_mod_cast p.total_of_fintype

/-- First marginal of `augmentedSourceMeasure p μ R` equals `categoricalMeasure p`. -/
@[simp]
theorem fst_augmentedSourceMeasure [Fintype κ] [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    (augmentedSourceMeasure p μ R).fst = categoricalMeasure p := by
  rw [augmentedSourceMeasure_def, Measure.fst,
    Measure.map_finset_sum' measurable_fst.aemeasurable, categoricalMeasure_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ, one_smul]

/-- Second marginal of `augmentedSourceMeasure p μ R` equals
`multivariateGaussianMixtureMeasure p μ R`. -/
@[simp]
theorem snd_augmentedSourceMeasure [Fintype κ] [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    (augmentedSourceMeasure p μ R).snd = multivariateGaussianMixtureMeasure p μ R := by
  rw [augmentedSourceMeasure_def, Measure.snd,
    Measure.map_finset_sum' measurable_snd.aemeasurable, multivariateGaussianMixtureMeasure_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, measure_univ, one_smul]

/-- Measurable-set evaluation of `augmentedSourceMeasure p μ R`. -/
theorem augmentedSourceMeasure_apply [Fintype κ] [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    {s : Set (κ × EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    augmentedSourceMeasure p μ R s =
      ∑ c : κ, (p.weights c : ℝ≥0∞) * multivariateGaussian (μ c) (R c) {x | (c, x) ∈ s} := by
  rw [augmentedSourceMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.prod_apply hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  rfl

/-- Base-2 Shannon entropy $H(C) = -\sum_{c \in \kappa} \pi_c \log_2 \pi_c$ (in bits) of a mixture
component prior $p \in \mathrm{StdSimplex}\,\mathbb{R}_{\ge 0}\,\kappa$. -/
def priorEntropyBits [Fintype κ] (p : StdSimplex ℝ≥0 κ) : ℝ :=
  ∑ c : κ, -(p.weights c : ℝ) * Real.logb 2 (p.weights c : ℝ)

/-- Definitional unfolding of `priorEntropyBits`. -/
theorem priorEntropyBits_def [Fintype κ] (p : StdSimplex ℝ≥0 κ) :
    priorEntropyBits p = ∑ c : κ, -(p.weights c : ℝ) * Real.logb 2 (p.weights c : ℝ) := by rfl

/-- Normalized label rate $R_{\mathrm{lbl}} = H(C) / n$ in bits per source dimension
(`arXiv:2605.15507v1`, Section 4, Step (2)). -/
def normalizedLabelRate [Fintype κ] (n : ℕ) (p : StdSimplex ℝ≥0 κ) : ℝ :=
  priorEntropyBits p / (n : ℝ)

/-- Definitional unfolding of `normalizedLabelRate`. -/
theorem normalizedLabelRate_def [Fintype κ] (n : ℕ) (p : StdSimplex ℝ≥0 κ) :
    normalizedLabelRate n p = priorEntropyBits p / (n : ℝ) := by rfl

/-- Closed-form differential entropy $h(\mathcal{N}(\mu_c, R_c)) = \frac{1}{2}\log_2((2\pi e)^n
\det R_c)$ (in bits) of a single $n$-dimensional Gaussian component with covariance $R_c$. -/
def componentDiffEntropyBits [Fintype ι] [DecidableEq ι] (R_c : Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * R_c.det)

/-- Definitional unfolding of `componentDiffEntropyBits`. -/
theorem componentDiffEntropyBits_def [Fintype ι] [DecidableEq ι] (R_c : Matrix ι ι ℝ) :
    componentDiffEntropyBits R_c =
      2⁻¹ * Real.logb 2 ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * R_c.det) := by rfl

/-- Conditional differential entropy $h(X \mid C) = \frac{1}{2}\sum_{c} \pi_c
\log_2[(2\pi e)^n \det R_c]$ (in bits) of a Gaussian mixture conditioned on the latent component
label $C$. -/
def condDiffEntropyBits [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (R : κ → Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * ∑ c : κ, (p.weights c : ℝ) *
    Real.logb 2 ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * (R c).det)

/-- Definitional unfolding of `condDiffEntropyBits`. -/
theorem condDiffEntropyBits_def [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (R : κ → Matrix ι ι ℝ) :
    condDiffEntropyBits p R =
      2⁻¹ * ∑ c : κ, (p.weights c : ℝ) *
        Real.logb 2 ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * (R c).det) := by rfl

/-- Unconditional differential entropy $h(X) = -\int p_X(x) \log_2 p_X(x)\,dx$ (in bits) of the
Gaussian-mixture density $p_X = \mathrm{multivariateGaussianMixturePDFReal}\,p\,\mu\,R$. -/
def mixtureDiffEntropyBits [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) : ℝ :=
  -∫ x : EuclideanSpace ℝ ι,
    multivariateGaussianMixturePDFReal p μ R x *
      Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x)

/-- Definitional unfolding of `mixtureDiffEntropyBits`. -/
theorem mixtureDiffEntropyBits_def [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    mixtureDiffEntropyBits p μ R =
      -∫ x : EuclideanSpace ℝ ι,
        multivariateGaussianMixturePDFReal p μ R x *
          Real.logb 2 (multivariateGaussianMixturePDFReal p μ R x) := by rfl

/-- Mutual information $I(X; C) = \sum_{c} \pi_c \int \mathcal{N}(x; \mu_c, R_c)
\log_2\frac{\mathcal{N}(x; \mu_c, R_c)}{p_X(x)}\,dx$ (in bits) between the mixture observation $X$
and the latent component label $C$. -/
def mixtureComponentMutualInfoBits [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) : ℝ :=
  ∑ c : κ, (p.weights c : ℝ) *
    ∫ x : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal (μ c) (R c) x *
        Real.logb 2
          (multivariateGaussianPDFReal (μ c) (R c) x /
            multivariateGaussianMixturePDFReal p μ R x)

/-- Definitional unfolding of `mixtureComponentMutualInfoBits`. -/
theorem mixtureComponentMutualInfoBits_def [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    mixtureComponentMutualInfoBits p μ R =
      ∑ c : κ, (p.weights c : ℝ) *
        ∫ x : EuclideanSpace ℝ ι,
          multivariateGaussianPDFReal (μ c) (R c) x *
            Real.logb 2
              (multivariateGaussianPDFReal (μ c) (R c) x /
                multivariateGaussianMixturePDFReal p μ R x) := by rfl

end EntropyDefs

/-! ### 2. MAP component label estimation and KLT transform operations -/

section CodecDefs

variable {κ ι : Type*}

/-- Unnormalized MAP posterior score $\pi_c\,\mathcal{N}(x; \mu_c, R_c)$ of component $c \in \kappa$
at observation $x \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ (`\label{sec:prismquant}`,
Step (1)). -/
def mapPosteriorScore [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) (c : κ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (p.weights c : ℝ) * multivariateGaussianPDFReal (μ c) (R c) x

/-- Definitional unfolding of `mapPosteriorScore`. -/
@[simp, grind =]
theorem mapPosteriorScore_apply [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) (c : κ)
    (x : EuclideanSpace ℝ ι) :
    mapPosteriorScore p μ R c x =
      (p.weights c : ℝ) * multivariateGaussianPDFReal (μ c) (R c) x := by rfl

/-- Component $c \in \kappa$ is a maximum-a-posteriori (MAP) component label for observation $x$ if
it maximizes $\pi_c\,\mathcal{N}(x; \mu_c, R_c)$ over all $d \in \kappa$. -/
def IsMAPComponent [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (c : κ) : Prop :=
  ∀ d : κ, mapPosteriorScore p μ R d x ≤ mapPosteriorScore p μ R c x

/-- Definitional unfolding of `IsMAPComponent`. -/
@[simp, grind =]
theorem isMAPComponent_iff [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (c : κ) :
    IsMAPComponent p μ R x c ↔
      ∀ d : κ, mapPosteriorScore p μ R d x ≤ mapPosteriorScore p μ R c x := Iff.rfl

/-- Orthogonal Karhunen–Loève transform (KLT) eigenvector matrix $U_c$ of a symmetric covariance
matrix $R_c$ from its spectral decomposition $R_c = U_c \Lambda_c U_c^\top$. -/
def kltMatrix [Fintype ι] [DecidableEq ι] {R_c : Matrix ι ι ℝ}
    (hR : R_c.IsHermitian) : Matrix ι ι ℝ :=
  (hR.eigenvectorUnitary : Matrix ι ι ℝ)

/-- Definitional unfolding of `kltMatrix`. -/
theorem kltMatrix_def [Fintype ι] [DecidableEq ι] {R_c : Matrix ι ι ℝ}
    (hR : R_c.IsHermitian) :
    kltMatrix hR = (hR.eigenvectorUnitary : Matrix ι ι ℝ) := by rfl

/-- Eigenvalue spectrum $\lambda_{c,\cdot} : \iota \to \mathbb{R}$ of a symmetric covariance matrix
$R_c$. -/
def kltEigenvalues [Fintype ι] [DecidableEq ι] {R_c : Matrix ι ι ℝ}
    (hR : R_c.IsHermitian) : ι → ℝ :=
  hR.eigenvalues

/-- Definitional unfolding of `kltEigenvalues`. -/
theorem kltEigenvalues_def [Fintype ι] [DecidableEq ι] {R_c : Matrix ι ι ℝ}
    (hR : R_c.IsHermitian) :
    kltEigenvalues hR = hR.eigenvalues := by rfl

/-- Component-matched KLT analysis transform $s = U_c^\top(x - \mu_c)$ (`\label{sec:prismquant}`,
Step (3)). -/
def kltEncode [Fintype ι] [DecidableEq ι] (U_c : Matrix ι ι ℝ)
    (μ_c x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  U_cᵀ.toEuclideanLin (x - μ_c)

/-- Definitional unfolding of `kltEncode`. -/
@[simp, grind =]
theorem kltEncode_apply [Fintype ι] [DecidableEq ι] (U_c : Matrix ι ι ℝ)
    (μ_c x : EuclideanSpace ℝ ι) :
    kltEncode U_c μ_c x = U_cᵀ.toEuclideanLin (x - μ_c) := by rfl

/-- Component-matched KLT synthesis reconstruction $\hat{x} = \mu_c + U_c \hat{s}$
(`\label{sec:prismquant}`, Step (6)). -/
def kltDecode [Fintype ι] [DecidableEq ι] (U_c : Matrix ι ι ℝ)
    (μ_c sHat : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  μ_c + U_c.toEuclideanLin sHat

/-- Definitional unfolding of `kltDecode`. -/
@[simp, grind =]
theorem kltDecode_apply [Fintype ι] [DecidableEq ι] (U_c : Matrix ι ι ℝ)
    (μ_c sHat : EuclideanSpace ℝ ι) :
    kltDecode U_c μ_c sHat = μ_c + U_c.toEuclideanLin sHat := by rfl

end CodecDefs

/-! ### 3. Reverse-waterfilling allocation and cross-component pruning -/

section WaterfillingDefs

variable {κ ι : Type*}

/-- Per-eigenmode reverse-waterfilling distortion allocation
$d_{c,i}^\star(\mu) = \min\{\lambda_{c,i}, \mu\}$ at water level $\mu$.
-/
def modeDistortion (lam μ : ℝ) : ℝ :=
  min lam μ

/-- Definitional unfolding of `modeDistortion`. -/
@[simp, grind =]
theorem modeDistortion_def (lam μ : ℝ) :
    modeDistortion lam μ = min lam μ := by rfl

/-- Per-eigenmode reverse-waterfilling rate allocation
$r_{c,i}^\star(\mu) = \frac{1}{2}[\log_2(\lambda_{c,i}/\mu)]_+ =
\frac{1}{2}\max(0, \log_2(\lambda_{c,i}/\mu))$ in bits at water level $\mu$. -/
def modeRate (lam μ : ℝ) : ℝ :=
  2⁻¹ * max 0 (Real.logb 2 (lam / μ))

/-- Definitional unfolding of `modeRate`. -/
@[simp, grind =]
theorem modeRate_def (lam μ : ℝ) :
    modeRate lam μ = 2⁻¹ * max 0 (Real.logb 2 (lam / μ)) := by rfl

/-- Extended-real per-eigenmode rate `eModeRate lam d ∈ [0, ∞]` guarding `d ≤ 0`: equals
`ENNReal.ofReal (modeRate lam d)` for `0 < d`, `⊤` for `d ≤ 0 < lam`, and `0` otherwise. -/
def eModeRate (lam d : ℝ) : ℝ≥0∞ :=
  if 0 < d then ENNReal.ofReal (modeRate lam d) else if 0 < lam then ⊤ else 0

/-- Definitional unfolding of `eModeRate`. -/
theorem eModeRate_def (lam d : ℝ) :
    eModeRate lam d =
      if 0 < d then ENNReal.ofReal (modeRate lam d) else if 0 < lam then ⊤ else 0 := by rfl

/-- Evaluation of `eModeRate` at strictly positive distortion `0 < d`. -/
@[simp]
theorem eModeRate_of_pos (lam : ℝ) {d : ℝ} (hd : 0 < d) :
    eModeRate lam d = ENNReal.ofReal (modeRate lam d) := by
  rw [eModeRate_def]; split_ifs; rfl

/-- Evaluation of `eModeRate` at nonpositive distortion `d ≤ 0` for positive eigenvalue `0 < lam`.
-/
@[simp]
theorem eModeRate_of_nonpos_of_pos {lam d : ℝ} (hd : d ≤ 0) (hlam : 0 < lam) :
    eModeRate lam d = ⊤ := by
  rw [eModeRate_def]
  split_ifs with h1
  · exact absurd h1 hd.not_gt
  · rfl

/-- Active eigenmode set $A_c(\mu) = \{i \in \iota : \lambda_{c,i} > \mu\}$ in component $c$ at
global water level $\mu$ (`\label{sec:prismquant}`, Cross-component pruning). -/
def activeEigenmodes [Fintype ι] (lam_c : ι → ℝ) (μ : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ μ < lam_c i

/-- Definitional unfolding of `activeEigenmodes`. -/
theorem activeEigenmodes_def [Fintype ι] (lam_c : ι → ℝ) (μ : ℝ) :
    activeEigenmodes lam_c μ = Finset.univ.filter fun i ↦ μ < lam_c i := by rfl

/-- Membership characterization for `activeEigenmodes`: $i \in A_c(\mu) \iff \mu < \lambda_{c,i}$.
-/
@[simp, grind =]
theorem mem_activeEigenmodes_iff [Fintype ι] {lam_c : ι → ℝ} {μ : ℝ} {i : ι} :
    i ∈ activeEigenmodes lam_c μ ↔ μ < lam_c i := by
  simp [activeEigenmodes_def]

/-- Number of active eigenmodes $L_c(\mu) = |\{i \in \iota : \lambda_{c,i} > \mu\}|$ in component
$c$ at water level $\mu$. -/
def activeEigenmodeCount [Fintype ι] (lam_c : ι → ℝ) (μ : ℝ) : ℕ :=
  (activeEigenmodes lam_c μ).card

/-- Definitional unfolding of `activeEigenmodeCount`. -/
theorem activeEigenmodeCount_def [Fintype ι] (lam_c : ι → ℝ) (μ : ℝ) :
    activeEigenmodeCount lam_c μ = (activeEigenmodes lam_c μ).card := by rfl

/-- Normalized per-component reverse-waterfilling rate
$R_c(\mu_c) = \frac{1}{n}\sum_{i \in \iota} \frac{1}{2}[\log_2(\lambda_{c,i}/\mu_c)]_+$ in bits per
source dimension. -/
def componentWaterfillingRate [Fintype ι] (lam_c : ι → ℝ) (μ_c : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, modeRate (lam_c i) μ_c

/-- Definitional unfolding of `componentWaterfillingRate`. -/
theorem componentWaterfillingRate_def [Fintype ι] (lam_c : ι → ℝ) (μ_c : ℝ) :
    componentWaterfillingRate lam_c μ_c =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, modeRate (lam_c i) μ_c := by rfl

/-- Normalized per-component reverse-waterfilling distortion
$D_c(\mu_c) = \frac{1}{n}\sum_{i \in \iota} \min\{\lambda_{c,i}, \mu_c\}$ per source dimension. -/
def componentWaterfillingDistortion [Fintype ι] (lam_c : ι → ℝ) (μ_c : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, modeDistortion (lam_c i) μ_c

/-- Definitional unfolding of `componentWaterfillingDistortion`. -/
theorem componentWaterfillingDistortion_def [Fintype ι] (lam_c : ι → ℝ) (μ_c : ℝ) :
    componentWaterfillingDistortion lam_c μ_c =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, modeDistortion (lam_c i) μ_c := by rfl

/-- Parametric conditional rate–distortion benchmark
$R_{\mathrm{cond}}(\mu) = \frac{1}{n}\sum_{c \in \kappa} \pi_c \sum_{i \in \iota}
\frac{1}{2}[\log_2(\lambda_{c,i}/\mu)]_+$ governed by a single global water level $\mu$. -/
def globalWaterfillingRate [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (μ : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, modeRate (lam c i) μ

/-- Definitional unfolding of `globalWaterfillingRate`. -/
theorem globalWaterfillingRate_def [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (μ : ℝ) :
    globalWaterfillingRate p lam μ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, modeRate (lam c i) μ := by
  rfl

/-- Extended-real parametric conditional rate `globalEWaterfillingRate p lam μ ∈ [0, ∞]`
extending `globalWaterfillingRate` cleanly to `μ = 0`. -/
def globalEWaterfillingRate [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (μ : ℝ) : ℝ≥0∞ :=
  ∑ c : κ, (p.weights c : ℝ≥0∞) * ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam c i) μ

/-- Definitional unfolding of `globalEWaterfillingRate`. -/
theorem globalEWaterfillingRate_def [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (μ : ℝ) :
    globalEWaterfillingRate p lam μ =
      ∑ c : κ, (p.weights c : ℝ≥0∞) *
        ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam c i) μ := by rfl

/-- Identification of `globalEWaterfillingRate` with `ENNReal.ofReal ∘ globalWaterfillingRate` for
`0 < μ` and nonempty `ι`. -/
theorem globalEWaterfillingRate_of_pos [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    globalEWaterfillingRate p lam μ = ENNReal.ofReal (globalWaterfillingRate p lam μ) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [globalEWaterfillingRate_def, globalWaterfillingRate_def]
  simp only [eModeRate_of_pos _ hμ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hn_pos]
  have hterm (c : κ) :
      (p.weights c : ℝ≥0∞) * ∑ i : ι,
          ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹ * ENNReal.ofReal (modeRate (lam c i) μ) =
        ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ *
          ((p.weights c : ℝ) * ∑ i : ι, modeRate (lam c i) μ)) := by
    have hnn (i : ι) : 0 ≤ modeRate (lam c i) μ := by rw [modeRate_def]; positivity
    simp_rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) (hnn i),
      ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg (p.weights c))]
    congr 1; rw [← Finset.mul_sum]; ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ by
    refine mul_nonneg (inv_nonneg.mpr hn_pos.le) (mul_nonneg (NNReal.coe_nonneg _) ?_)
    exact Finset.sum_nonneg fun i _ ↦ by rw [modeRate_def]; positivity]
  congr 1; rw [Finset.mul_sum]

/-- At `μ ≤ 0` with positive eigenvalues and nonempty `ι`, `globalEWaterfillingRate` equals `⊤`. -/
theorem globalEWaterfillingRate_of_nonpos [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i) {μ : ℝ} (hμ : μ ≤ 0) :
    globalEWaterfillingRate p lam μ = ⊤ := by
  obtain ⟨c₀, hc₀⟩ := p.support_weights_nonempty
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hc₀_pos : (p.weights c₀ : ℝ≥0∞) ≠ 0 := by
    simpa [ENNReal.coe_eq_zero] using Finsupp.mem_support_iff.mp hc₀
  have hinv_ne : (Fintype.card ι : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  rw [globalEWaterfillingRate_def]
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞)
      = (p.weights c₀ : ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ⊤) := by
        simp [hc₀_pos, hinv_ne, ENNReal.mul_top]
    _ = (p.weights c₀ : ℝ≥0∞) *
          ((Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam c₀ i₀) μ) := by
        rw [eModeRate_of_nonpos_of_pos hμ (hlam c₀ i₀)]
    _ ≤ (p.weights c₀ : ℝ≥0∞) *
          ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam c₀ i) μ :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun i ↦ (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam c₀ i) μ)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
          zero_le
    _ ≤ ∑ c : κ, (p.weights c : ℝ≥0∞) *
          ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam c i) μ :=
        Finset.single_le_sum
          (f := fun c ↦ (p.weights c : ℝ≥0∞) *
            ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam c i) μ)
          (fun _ _ ↦ zero_le) (Finset.mem_univ c₀)

/-- Parametric conditional distortion
$D(\mu) = \frac{1}{n}\sum_{c \in \kappa} \pi_c \sum_{i \in \iota} \min\{\lambda_{c,i}, \mu\}$
governed by a single global water level $\mu$. -/
def globalWaterfillingDistortion [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (μ : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, modeDistortion (lam c i) μ

/-- Definitional unfolding of `globalWaterfillingDistortion`. -/
theorem globalWaterfillingDistortion_def [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (μ : ℝ) :
    globalWaterfillingDistortion p lam μ =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, modeDistortion (lam c i) μ := by rfl

end WaterfillingDefs

/-! ### 4. Optimization programs and operational PrismQuant rate–distortion -/

section OptimizationDefs

variable {κ ι : Type*}

/-- Normalized per-component rate $\frac{1}{n}\sum_{i \in \iota} \frac{1}{2}[\log_2(\lambda_{c,i} /
d_i)]_+$ for a per-eigenmode distortion profile $d : \iota \to \mathbb{R}$. -/
def componentModeRateSum [Fintype ι] (lam_c d : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, modeRate (lam_c i) (d i)

/-- Definitional unfolding of `componentModeRateSum`. -/
theorem componentModeRateSum_def [Fintype ι] (lam_c d : ι → ℝ) :
    componentModeRateSum lam_c d =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, modeRate (lam_c i) (d i) := by rfl

/-- Normalized per-component distortion $\frac{1}{n}\sum_{i \in \iota} d_i$ for a per-eigenmode
distortion profile $d : \iota \to \mathbb{R}$. -/
def componentModeDistortionSum [Fintype ι] (d : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, d i

/-- Definitional unfolding of `componentModeDistortionSum`. -/
theorem componentModeDistortionSum_def [Fintype ι] (d : ι → ℝ) :
    componentModeDistortionSum d = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, d i := by rfl

/-- Feasible per-eigenmode distortion allocations $d : \iota \to \mathbb{R}$ for component $c$ at
target distortion $D_c$: $d_i > 0$ for all $i \in \iota$ and
$\frac{1}{n}\sum_{i \in \iota} d_i \le D_c$. -/
def componentFeasibleModeDistortions [Fintype ι] (D_c : ℝ) : Set (ι → ℝ) :=
  {d | (∀ i : ι, 0 < d i) ∧ componentModeDistortionSum d ≤ D_c}

/-- Membership characterization for `componentFeasibleModeDistortions`. -/
@[simp, grind =]
theorem mem_componentFeasibleModeDistortions_iff [Fintype ι] {D_c : ℝ} {d : ι → ℝ} :
    d ∈ componentFeasibleModeDistortions D_c ↔
      (∀ i : ι, 0 < d i) ∧ componentModeDistortionSum d ≤ D_c := Iff.rfl

/-- Per-component Gaussian rate–distortion function
$R_c(D_c) = \inf_{\{d_i > 0\} : \frac{1}{n}\sum_i d_i \le D_c}
\frac{1}{n}\sum_{i=1}^n \frac{1}{2}[\log_2(\lambda_{c,i}/d_i)]_+$. -/
def componentRDFunction [Fintype ι] (lam_c : ι → ℝ) (D_c : ℝ) : ℝ :=
  sInf (componentModeRateSum lam_c '' componentFeasibleModeDistortions D_c)

/-- Definitional unfolding of `componentRDFunction`. -/
theorem componentRDFunction_def [Fintype ι] (lam_c : ι → ℝ) (D_c : ℝ) :
    componentRDFunction lam_c D_c =
      sInf (componentModeRateSum lam_c '' componentFeasibleModeDistortions D_c) := by rfl

/-- Extended-real per-component Gaussian rate–distortion function
$R_c(D_c) \in [0, \infty]$ over $d_i \ge 0$, returning `⊤` for $D_c \le 0$ when $\lambda_{c,i} > 0$.
-/
def componentERDFunction [Fintype ι] (lam_c : ι → ℝ) (D_c : ℝ) : ℝ≥0∞ :=
  sInf ((fun d : ι → ℝ ↦ ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i) (d i)) ''
    {d | (∀ i : ι, 0 ≤ d i) ∧ componentModeDistortionSum d ≤ D_c})

/-- Definitional unfolding of `componentERDFunction`. -/
theorem componentERDFunction_def [Fintype ι] (lam_c : ι → ℝ) (D_c : ℝ) :
    componentERDFunction lam_c D_c =
      sInf ((fun d : ι → ℝ ↦ ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i) (d i)) ''
        {d | (∀ i : ι, 0 ≤ d i) ∧ componentModeDistortionSum d ≤ D_c}) := by rfl

/-- Feasible per-component distortion budgets $\{D_c\}_{c \in \kappa}$ at aggregate distortion $D$:
$D_c > 0$ for all $c \in \kappa$ and $\sum_{c \in \kappa} \pi_c D_c \le D$. -/
def condFeasibleComponentBudgets [Fintype κ] (p : StdSimplex ℝ≥0 κ) (D : ℝ) : Set (κ → ℝ) :=
  {D_c | (∀ c : κ, 0 < D_c c) ∧ ∑ c : κ, (p.weights c : ℝ) * D_c c ≤ D}

/-- Membership characterization for `condFeasibleComponentBudgets`. -/
@[simp, grind =]
theorem mem_condFeasibleComponentBudgets_iff [Fintype κ] {p : StdSimplex ℝ≥0 κ} {D : ℝ}
    {D_c : κ → ℝ} :
    D_c ∈ condFeasibleComponentBudgets p D ↔
      (∀ c : κ, 0 < D_c c) ∧ ∑ c : κ, (p.weights c : ℝ) * D_c c ≤ D := Iff.rfl

/-- Genie-aided conditional Gaussian-mixture rate–distortion benchmark
$R_{\mathrm{cond}}(D) = \inf_{\{D_c > 0\} : \sum_c \pi_c D_c \le D} \sum_{c=1}^K \pi_c R_c(D_c)$. -/
def condRDFunction [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (D : ℝ) : ℝ :=
  sInf ((fun D_c : κ → ℝ ↦ ∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c)) ''
    condFeasibleComponentBudgets p D)

/-- Definitional unfolding of `condRDFunction`. -/
theorem condRDFunction_def [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (D : ℝ) :
    condRDFunction p lam D =
      sInf ((fun D_c : κ → ℝ ↦ ∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c)) ''
        condFeasibleComponentBudgets p D) := by rfl

/-- Extended-real genie-aided conditional Gaussian-mixture rate–distortion benchmark
$R_{\mathrm{cond}}(D) = \inf_{\{D_c \ge 0\} : \sum_c \pi_c D_c \le D} \sum_{c=1}^K \pi_c R_c(D_c)
\in [0, \infty]$, matching `⊤` at $D = 0$ and `ENNReal.ofReal (condRDFunction
p lam D)` for $D > 0$. -/
def condERDFunction [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (D : ℝ) : ℝ≥0∞ :=
  sInf ((fun D_c : κ → ℝ ↦
      ∑ c : κ, (p.weights c : ℝ≥0∞) * componentERDFunction (lam c) (D_c c)) ''
    {D_c | (∀ c : κ, 0 ≤ D_c c) ∧ ∑ c : κ, (p.weights c : ℝ) * D_c c ≤ D})

/-- Definitional unfolding of `condERDFunction`. -/
theorem condERDFunction_def [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (D : ℝ) :
    condERDFunction p lam D =
      sInf ((fun D_c : κ → ℝ ↦
          ∑ c : κ, (p.weights c : ℝ≥0∞) * componentERDFunction (lam c) (D_c c)) ''
        {D_c | (∀ c : κ, 0 ≤ D_c c) ∧ ∑ c : κ, (p.weights c : ℝ) * D_c c ≤ D}) := by rfl

/-- Joint normalized rate $\frac{1}{n}\sum_{c \in \kappa} \pi_c \sum_{i \in \iota}
\frac{1}{2}[\log_2(\lambda_{c,i}/d_{c,i})]_+$ of a per-mode distortion table
$d : \kappa \to \iota \to \mathbb{R}$. -/
def jointModeRate [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam d : κ → ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, modeRate (lam c i) (d c i)

/-- Definitional unfolding of `jointModeRate`. -/
theorem jointModeRate_def [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam d : κ → ι → ℝ) :
    jointModeRate p lam d =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, modeRate (lam c i) (d c i) := by rfl

/-- Joint normalized distortion $\frac{1}{n}\sum_{c \in \kappa} \pi_c \sum_{i \in \iota} d_{c,i}$ of
a per-mode distortion table $d : \kappa \to \iota \to \mathbb{R}$.
-/
def jointModeDistortion [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (d : κ → ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, d c i

/-- Definitional unfolding of `jointModeDistortion`. -/
theorem jointModeDistortion_def [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (d : κ → ι → ℝ) :
    jointModeDistortion p d =
      (Fintype.card ι : ℝ)⁻¹ * ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, d c i := by rfl

/-- Feasible per-mode distortion tables $d : \kappa \to \iota \to \mathbb{R}$ for the joint
conditional rate-minimization program at total distortion $D$: $d_{c,i} > 0$ for all $(c, i)$ and
$\frac{1}{n}\sum_c \pi_c \sum_i d_{c,i} \le D$. -/
def jointRDFeasibleDistortions [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (D : ℝ) : Set (κ → ι → ℝ) :=
  {d | (∀ c i, 0 < d c i) ∧ jointModeDistortion p d ≤ D}

/-- Membership characterization for `jointRDFeasibleDistortions`. -/
@[simp, grind =]
theorem mem_jointRDFeasibleDistortions_iff [Fintype κ] [Fintype ι]
    {p : StdSimplex ℝ≥0 κ} {D : ℝ} {d : κ → ι → ℝ} :
    d ∈ jointRDFeasibleDistortions p D ↔
      (∀ c i, 0 < d c i) ∧ jointModeDistortion p d ≤ D := Iff.rfl

/-- Feasible per-mode distortion tables $d : \kappa \to \iota \to \mathbb{R}$ for PrismQuant's
single global rate-budget program at residual rate budget $R$:
$d_{c,i} > 0$ for all $(c, i)$ and $\frac{1}{n}\sum_c \pi_c \sum_i
\frac{1}{2}[\log_2(\lambda_{c,i}/d_{c,i})]_+ \le R$. -/
def prismQuantFeasibleDistortions [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (R : ℝ) : Set (κ → ι → ℝ) :=
  {d | (∀ c i, 0 < d c i) ∧ jointModeRate p lam d ≤ R}

/-- Membership characterization for `prismQuantFeasibleDistortions`. -/
@[simp, grind =]
theorem mem_prismQuantFeasibleDistortions_iff [Fintype κ] [Fintype ι]
    {p : StdSimplex ℝ≥0 κ} {lam : κ → ι → ℝ} {R : ℝ} {d : κ → ι → ℝ} :
    d ∈ prismQuantFeasibleDistortions p lam R ↔
      (∀ c i, 0 < d c i) ∧ jointModeRate p lam d ≤ R := Iff.rfl

/-- PrismQuant minimum distortion $D_{\mathrm{PQ}}(R)$ at residual rate budget $R$
(`\label{eq:joint_rd_program}`, Appendix F.2). -/
def prismQuantMinDistortion [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (R : ℝ) : ℝ :=
  sInf (jointModeDistortion p '' prismQuantFeasibleDistortions p lam R)

/-- Definitional unfolding of `prismQuantMinDistortion`. -/
theorem prismQuantMinDistortion_def [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (R : ℝ) :
    prismQuantMinDistortion p lam R =
      sInf (jointModeDistortion p '' prismQuantFeasibleDistortions p lam R) := by rfl

/-- Feasible per-mode distortion tables $d : \kappa \to \iota \to \mathbb{R}$ for Weighted Universal
Transform Coding (WUTC, Appendix F.2(B)) at per-class rate budget $R$: $d_{c,i} > 0$ for all
$(c, i)$ and every class $c \in \kappa$ independently satisfies
$\frac{1}{n}\sum_{i=1}^n \frac{1}{2}[\log_2(\lambda_{c,i}/d_{c,i})]_+ \le R$. -/
def wutcFeasibleDistortions [Fintype ι] (lam : κ → ι → ℝ) (R : ℝ) : Set (κ → ι → ℝ) :=
  {d | (∀ c i, 0 < d c i) ∧ ∀ c : κ, componentModeRateSum (lam c) (d c) ≤ R}

/-- Membership characterization for `wutcFeasibleDistortions`. -/
@[simp, grind =]
theorem mem_wutcFeasibleDistortions_iff [Fintype ι] {lam : κ → ι → ℝ} {R : ℝ} {d : κ → ι → ℝ} :
    d ∈ wutcFeasibleDistortions lam R ↔
      (∀ c i, 0 < d c i) ∧ ∀ c : κ, componentModeRateSum (lam c) (d c) ≤ R := Iff.rfl

/-- WUTC minimum distortion $D_{\mathrm{WUTC}}(R)$ at per-class residual rate budget $R$
(Appendix F.2(B)–(C)). -/
def wutcMinDistortion [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (R : ℝ) : ℝ :=
  sInf (jointModeDistortion p '' wutcFeasibleDistortions lam R)

/-- Definitional unfolding of `wutcMinDistortion`. -/
theorem wutcMinDistortion_def [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (R : ℝ) :
    wutcMinDistortion p lam R =
      sInf (jointModeDistortion p '' wutcFeasibleDistortions lam R) := by rfl

/-- Operational two-stage label-aware block code on the augmented source $Y = (C, X)$
(`\label{thm:ach}`, Appendix C `\label{app:proof_ach}`): encodes length-$m$ blocks of
component-observation pairs $(C_t, X_t) \in \kappa \times E$ into `Fin M` and decodes both
component labels $\hat{C}_t$ and Euclidean reconstructions $\hat{X}_t$. -/
@[ext]
structure AugmentedLossyBlockCode (κ E : Type*) [MeasurableSpace κ] [MeasurableSpace E]
    (m M : ℕ) where
  /-- Measurable augmented block encoder mapping `(Fin m → κ × E)` to `Fin M`. -/
  encoder : (Fin m → κ × E) → Fin M
  /-- Block label decoder recovering length-$m$ component label estimates. -/
  labelDecoder : Fin M → (Fin m → κ)
  /-- Block vector decoder recovering length-$m$ source reconstructions. -/
  vecDecoder : Fin M → (Fin m → E)
  /-- Measurability of the augmented block encoder. -/
  measurable_encoder : Measurable encoder

/-- Measurability of `C.labelDecoder ∘ C.encoder`. -/
@[fun_prop]
theorem AugmentedLossyBlockCode.measurable_labelComp {E : Type*}
    [MeasurableSpace κ] [MeasurableSpace E] {m M : ℕ} (C : AugmentedLossyBlockCode κ E m M) :
    Measurable (C.labelDecoder ∘ C.encoder) :=
  (Measurable.of_discrete).comp C.measurable_encoder

/-- Measurability of `C.vecDecoder ∘ C.encoder`. -/
@[fun_prop]
theorem AugmentedLossyBlockCode.measurable_vecComp {E : Type*}
    [MeasurableSpace κ] [MeasurableSpace E] {m M : ℕ} (C : AugmentedLossyBlockCode κ E m M) :
    Measurable (C.vecDecoder ∘ C.encoder) :=
  (Measurable.of_discrete).comp C.measurable_encoder

/-- Expected normalized MSE $\frac{1}{mn} \sum_{t=1}^m \mathbb{E}\|X_t - \hat{X}_t\|^2$ of an
`AugmentedLossyBlockCode` under the i.i.d. augmented source `(augmentedSourceMeasure p μ R)^⊗m`.
-/
def augmentedBlockMSE [Fintype κ] [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    {m M : ℕ} (C : AugmentedLossyBlockCode κ (EuclideanSpace ℝ ι) m M) : ℝ :=
  ∫ z : Fin m → κ × EuclideanSpace ℝ ι,
    (∑ t : Fin m, ‖(z t).2 - C.vecDecoder (C.encoder z) t‖ ^ 2) /
      ((m : ℝ) * (Fintype.card ι : ℝ))
    ∂(Measure.pi fun _ : Fin m ↦ augmentedSourceMeasure p μ R)

/-- Definitional unfolding of `augmentedBlockMSE`. -/
theorem augmentedBlockMSE_def [Fintype κ] [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    {m M : ℕ} (C : AugmentedLossyBlockCode κ (EuclideanSpace ℝ ι) m M) :
    augmentedBlockMSE p μ R C =
      ∫ z : Fin m → κ × EuclideanSpace ℝ ι,
        (∑ t : Fin m, ‖(z t).2 - C.vecDecoder (C.encoder z) t‖ ^ 2) /
          ((m : ℝ) * (Fintype.card ι : ℝ))
        ∂(Measure.pi fun _ : Fin m ↦ augmentedSourceMeasure p μ R) := by rfl

/-- Expected per-symbol label mismatch probability $\frac{1}{m}\sum_{t=1}^m \Pr(\hat{C}_t \ne
C_t)$ of an `AugmentedLossyBlockCode` under `(augmentedSourceMeasure p μ R)^⊗m`. -/
def augmentedBlockLabelError [Fintype κ] [MeasurableSpace κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) {m M : ℕ}
    (C : AugmentedLossyBlockCode κ (EuclideanSpace ℝ ι) m M) : ℝ :=
  ∫ z : Fin m → κ × EuclideanSpace ℝ ι,
    (∑ t : Fin m, if C.labelDecoder (C.encoder z) t = (z t).1 then (0 : ℝ) else 1) / (m : ℝ)
    ∂(Measure.pi fun _ : Fin m ↦ augmentedSourceMeasure p μ R)

/-- Definitional unfolding of `augmentedBlockLabelError`. -/
theorem augmentedBlockLabelError_def [Fintype κ] [MeasurableSpace κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) {m M : ℕ}
    (C : AugmentedLossyBlockCode κ (EuclideanSpace ℝ ι) m M) :
    augmentedBlockLabelError p μ R C =
      ∫ z : Fin m → κ × EuclideanSpace ℝ ι,
        (∑ t : Fin m, if C.labelDecoder (C.encoder z) t = (z t).1 then (0 : ℝ) else 1) / (m : ℝ)
        ∂(Measure.pi fun _ : Fin m ↦ augmentedSourceMeasure p μ R) := by rfl

/-- Operational achievability predicate for the two-stage label-aware PrismQuant coding theorem
(`\label{thm:ach}`, Appendix C `\label{app:proof_ach}`): there exist block codes `(M m, C m)`
achieving rate `≤ rate` bits per source dimension, normalized MSE `≤ D`, and vanishing label
mismatch error. -/
def IsAchievablePrismQuantRDRate [Fintype κ] [MeasurableSpace κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) (D rate : ℝ) : Prop :=
  0 ≤ rate ∧ ∃ (M : ℕ → ℕ) (C : ∀ m, AugmentedLossyBlockCode κ (EuclideanSpace ℝ ι) m (M m)),
    (∀ m, 1 ≤ m → 1 ≤ M m) ∧
    (∀ ε > 0, ∀ᶠ m in Filter.atTop,
      Real.logb 2 (M m) / ((m : ℝ) * (Fintype.card ι : ℝ)) ≤ rate + ε) ∧
    (∀ ε > 0, ∀ᶠ m in Filter.atTop, augmentedBlockMSE p μ R (C m) ≤ D + ε) ∧
    (∀ ε > 0, ∀ᶠ m in Filter.atTop, augmentedBlockLabelError p μ R (C m) ≤ ε)

/-- Definitional unfolding of `IsAchievablePrismQuantRDRate`. -/
theorem isAchievablePrismQuantRDRate_def [Fintype κ] [MeasurableSpace κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) (D rate : ℝ) :
    IsAchievablePrismQuantRDRate p μ R D rate =
      (0 ≤ rate ∧
        ∃ (M : ℕ → ℕ) (C : ∀ m, AugmentedLossyBlockCode κ (EuclideanSpace ℝ ι) m (M m)),
          (∀ m, 1 ≤ m → 1 ≤ M m) ∧
          (∀ ε > 0, ∀ᶠ m in Filter.atTop,
            Real.logb 2 (M m) / ((m : ℝ) * (Fintype.card ι : ℝ)) ≤ rate + ε) ∧
          (∀ ε > 0, ∀ᶠ m in Filter.atTop, augmentedBlockMSE p μ R (C m) ≤ D + ε) ∧
          (∀ ε > 0, ∀ᶠ m in Filter.atTop, augmentedBlockLabelError p μ R (C m) ≤ ε)) := by rfl

/-- Equivalence characterization of `IsAchievablePrismQuantRDRate`. -/
@[simp, grind =]
theorem isAchievablePrismQuantRDRate_iff [Fintype κ] [MeasurableSpace κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {p : StdSimplex ℝ≥0 κ} {μ : κ → EuclideanSpace ℝ ι}
    {R : κ → Matrix ι ι ℝ} {D rate : ℝ} :
    IsAchievablePrismQuantRDRate p μ R D rate ↔
      0 ≤ rate ∧
        ∃ (M : ℕ → ℕ) (C : ∀ m, AugmentedLossyBlockCode κ (EuclideanSpace ℝ ι) m (M m)),
          (∀ m, 1 ≤ m → 1 ≤ M m) ∧
          (∀ ε > 0, ∀ᶠ m in Filter.atTop,
            Real.logb 2 (M m) / ((m : ℝ) * (Fintype.card ι : ℝ)) ≤ rate + ε) ∧
          (∀ ε > 0, ∀ᶠ m in Filter.atTop, augmentedBlockMSE p μ R (C m) ≤ D + ε) ∧
          (∀ ε > 0, ∀ᶠ m in Filter.atTop, augmentedBlockLabelError p μ R (C m) ≤ ε) := Iff.rfl

/-- Operational two-stage PrismQuant rate–distortion function $R_{\mathrm{PQ}}(D) \in [0,
\infty]$. -/
def prismQuantOperationalRD [Fintype κ] [MeasurableSpace κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) (D : ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ rate : ℝ, IsAchievablePrismQuantRDRate p μ R D rate ∧ r = ENNReal.ofReal rate}

/-- Definitional unfolding of `prismQuantOperationalRD`. -/
theorem prismQuantOperationalRD_def [Fintype κ] [MeasurableSpace κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) (D : ℝ) :
    prismQuantOperationalRD p μ R D =
      sInf {r : ℝ≥0∞ | ∃ rate : ℝ, IsAchievablePrismQuantRDRate p μ R D rate ∧
        r = ENNReal.ofReal rate} := by rfl

end OptimizationDefs

end Papers.arxiv_2605_15507
