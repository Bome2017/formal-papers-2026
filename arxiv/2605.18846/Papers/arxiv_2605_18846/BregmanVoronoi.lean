/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Hayashi, "Lost and Found in
   Translation: Variational Diagnostics for Neural Codebook Channels", arXiv:2605.18846 (v1),
   https://arxiv.org/abs/2605.18846v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2605_18846.Defs

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Concrete VAE Code Maps, Encoder Mahalanobis Geometry, and Bregman Voronoi Dualities

Formalizes Section 5 (`sec:theory`) and Appendix D (`app:encoder-bregman`) of Yusuke Hayashi,
*Lost and Found in Translation: Variational Diagnostics for Neural Codebook Channels*
(`arXiv:2605.18846v1`), under standard Lean axioms.

## Main declarations

- `diagGaussianKernel`, `toReal_klDiv_diagGaussianKernel`,
  `toReal_variationalGap_diagGaussianKernel`: diagonal-Gaussian encoder Markov kernel and KL.
- `bernoulliNegEntropy`, `prodBernoulliNegLogLik`, `prodCatNegEntropy`, `prodCatNegLogLik`:
  Bernoulli and Categorical Bregman generators, gradients, and log-likelihood identities.
- `gaussianMixEnergy`, `encoderCodeMap`, `encoderCodeMap_isotropic_eq_weight`,
  `encoderCodeMap_isotropic_var_weight`, `gaussianMixEnergy_eq_iff_quadric`,
  `exists_nonconvex_mahalanobis_voronoi_cell`: Theorem `thm:encoder`.
- `bregmanPowerCenter`, `bregmanPowerWeight`, `decoderCodeMap`,
  `bregmanDivergence_eq_power_voronoi`, `isInGenVoronoiCell_bregmanDivergence_iff_affine`:
  Proposition `prop:affine-reformulation`.
- `bernoulliDualPot`, `bernoulliLogit`, `bernoulliSigmoid`,
  `bregmanDivergence_bernoulliNegEntropy_eq_bernoulliDualPot`,
  `isInGenVoronoiCell_bernoulliNegEntropy_iff_dual`,
  `genVoronoiCellSet_bernoulli_eq_image_sigmoid`: Proposition `prop:legendre-dual`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_18846

open MeasureTheory ProbabilityTheory InformationTheory Set WithLp
open scoped ENNReal NNReal InnerProductSpace

/-! ### Section 1: Diagonal-Gaussian Encoder Kernel (`assume:bernoulli-decoder`(a)) -/

section DiagonalGaussianEncoder

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {d : ℕ}

private lemma measurable_pi_gaussianReal (μ : 𝓧 → Fin d → ℝ) (σSq : 𝓧 → Fin d → ℝ≥0)
    (hμ : Measurable μ) (hσSq : Measurable σSq) :
    Measurable fun x ↦ Measure.pi fun i : Fin d ↦ gaussianReal (μ x i) (σSq x i) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := Set.pi univ '' Set.pi univ fun _ : Fin d ↦ {s : Set ℝ | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨B, hB, rfl⟩
  simp_rw [Measure.pi_pi]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact ((Measure.measurable_coe (hB i (mem_univ i))).comp measurable_gaussianReal).comp
    (((measurable_pi_apply i).comp hμ).prodMk ((measurable_pi_apply i).comp hσSq))

/-- Diagonal-Gaussian encoder Markov kernel
$q_\phi(\cdot \mid x) = \bigotimes_{i=1}^d \mathcal{N}(\mu_\phi(x)_i, \sigma_\phi^2(x)_i)$
(`assume:bernoulli-decoder`(a)). -/
noncomputable def diagGaussianKernel (μ : 𝓧 → Fin d → ℝ) (σSq : 𝓧 → Fin d → ℝ≥0)
    (hμ : Measurable μ) (hσSq : Measurable σSq) : Kernel 𝓧 (Fin d → ℝ) where
  toFun x := Measure.pi fun i ↦ gaussianReal (μ x i) (σSq x i)
  measurable' := measurable_pi_gaussianReal μ σSq hμ hσSq
theorem diagGaussianKernel_def (μ : 𝓧 → Fin d → ℝ) (σSq : 𝓧 → Fin d → ℝ≥0)
    (hμ : Measurable μ) (hσSq : Measurable σSq) :
    (diagGaussianKernel μ σSq hμ hσSq : 𝓧 → Measure (Fin d → ℝ)) =
      fun x ↦ Measure.pi fun i ↦ gaussianReal (μ x i) (σSq x i) := by rfl
@[simp] theorem diagGaussianKernel_apply (μ : 𝓧 → Fin d → ℝ) (σSq : 𝓧 → Fin d → ℝ≥0)
    (hμ : Measurable μ) (hσSq : Measurable σSq) (x : 𝓧) :
    diagGaussianKernel μ σSq hμ hσSq x =
      Measure.pi fun i ↦ gaussianReal (μ x i) (σSq x i) := by rfl

/-- The diagonal-Gaussian kernel `diagGaussianKernel` is a Markov kernel. -/
instance isMarkovKernel_diagGaussianKernel (μ : 𝓧 → Fin d → ℝ) (σSq : 𝓧 → Fin d → ℝ≥0)
    (hμ : Measurable μ) (hσSq : Measurable σSq) :
    IsMarkovKernel (diagGaussianKernel μ σSq hμ hσSq) :=
  ⟨fun x ↦ by rw [diagGaussianKernel_apply]; infer_instance⟩

/-- Finiteness of KL divergence between diagonal-Gaussian kernels with nonzero variances. -/
theorem klDiv_diagGaussianKernel_ne_top {μ μ₀ : 𝓧 → Fin d → ℝ} {σSq σSq₀ : 𝓧 → Fin d → ℝ≥0}
    (hμ : Measurable μ) (hσSq : Measurable σSq) (hμ₀ : Measurable μ₀) (hσSq₀ : Measurable σSq₀)
    {x : 𝓧} (hσ : ∀ i, σSq x i ≠ 0) (hσ₀ : ∀ i, σSq₀ x i ≠ 0) :
    klDiv (diagGaussianKernel μ σSq hμ hσSq x)
      (diagGaussianKernel μ₀ σSq₀ hμ₀ hσSq₀ x) ≠ ∞ := by
  rw [diagGaussianKernel_apply, diagGaussianKernel_apply]
  exact klDiv_pi_gaussianReal_ne_top (μ x) (μ₀ x) hσ hσ₀

/-- Closed-form KL divergence between diagonal-Gaussian kernels with nonzero variances. -/
theorem toReal_klDiv_diagGaussianKernel {μ μ₀ : 𝓧 → Fin d → ℝ} {σSq σSq₀ : 𝓧 → Fin d → ℝ≥0}
    (hμ : Measurable μ) (hσSq : Measurable σSq) (hμ₀ : Measurable μ₀) (hσSq₀ : Measurable σSq₀)
    {x : 𝓧} (hσ : ∀ i, σSq x i ≠ 0) (hσ₀ : ∀ i, σSq₀ x i ≠ 0) :
    (klDiv (diagGaussianKernel μ σSq hμ hσSq x)
        (diagGaussianKernel μ₀ σSq₀ hμ₀ hσSq₀ x)).toReal =
      2⁻¹ * ∑ i : Fin d, (Real.log ((σSq₀ x i : ℝ) / σSq x i) +
        ((σSq x i : ℝ) + (μ x i - μ₀ x i) ^ 2) / σSq₀ x i - 1) := by
  rw [diagGaussianKernel_apply, diagGaussianKernel_apply]
  exact toReal_klDiv_pi_gaussianReal (μ x) (μ₀ x) hσ hσ₀

/-- Specialization of `variationalGap` (`Defs.lean`) to diagonal-Gaussian kernels. -/
theorem toReal_variationalGap_diagGaussianKernel {μ μ₀ : 𝓧 → Fin d → ℝ}
    {σSq σSq₀ : 𝓧 → Fin d → ℝ≥0} (hμ : Measurable μ) (hσSq : Measurable σSq)
    (hμ₀ : Measurable μ₀) (hσSq₀ : Measurable σSq₀) {x : 𝓧} (hσ : ∀ i, σSq x i ≠ 0)
    (hσ₀ : ∀ i, σSq₀ x i ≠ 0) :
    (variationalGap (diagGaussianKernel μ σSq hμ hσSq)
        (diagGaussianKernel μ₀ σSq₀ hμ₀ hσSq₀) x).toReal =
      2⁻¹ * ∑ i : Fin d, (Real.log ((σSq₀ x i : ℝ) / σSq x i) +
        ((σSq x i : ℝ) + (μ x i - μ₀ x i) ^ 2) / σSq₀ x i - 1) := by
  rw [variationalGap_def]; exact toReal_klDiv_diagGaussianKernel hμ hσSq hμ₀ hσSq₀ hσ hσ₀

/-- Standard-normal prior specialization ($\mu_0 = 0$, $\sigma_0^2 = 1$) of KL divergence. -/
theorem toReal_klDiv_diagGaussianKernel_stdNormal {μ : 𝓧 → Fin d → ℝ} {σSq : 𝓧 → Fin d → ℝ≥0}
    (hμ : Measurable μ) (hσSq : Measurable σSq) {x : 𝓧} (hσ : ∀ i, σSq x i ≠ 0) :
    (klDiv (diagGaussianKernel μ σSq hμ hσSq x) (diagGaussianKernel (fun _ _ ↦ 0)
        (fun _ _ ↦ 1) measurable_const measurable_const x)).toReal =
      2⁻¹ * ∑ i : Fin d, ((μ x i) ^ 2 + (σSq x i : ℝ) - 1 - Real.log (σSq x i)) := by
  rw [toReal_klDiv_diagGaussianKernel hμ hσSq measurable_const measurable_const hσ
    (fun _ ↦ one_ne_zero)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [NNReal.coe_one, one_div, Real.log_inv, div_one, sub_zero]; ring

end DiagonalGaussianEncoder

/-! ### Section 2: Product-Bernoulli and Product-Categorical Bregman Generators -/

section BernoulliAndCategoricalGenerators

variable {K C : ℕ}

/-- Separable Bernoulli negative-entropy generator
$F(d) = \sum_{k=1}^K \bigl(d_k \log d_k + (1 - d_k) \log(1 - d_k)\bigr)$
(`assume:bernoulli-decoder`(b)). -/
noncomputable def bernoulliNegEntropy (d : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ k : Fin K, (d k * Real.log (d k) + (1 - d k) * Real.log (1 - d k))
theorem bernoulliNegEntropy_def : bernoulliNegEntropy (K := K) = fun d ↦
    ∑ k : Fin K, (d k * Real.log (d k) + (1 - d k) * Real.log (1 - d k)) := by rfl
@[simp] theorem bernoulliNegEntropy_apply (d : EuclideanSpace ℝ (Fin K)) : bernoulliNegEntropy d =
    ∑ k : Fin K, (d k * Real.log (d k) + (1 - d k) * Real.log (1 - d k)) := by rfl

/-- Product-Bernoulli negative log-likelihood
$-\log p(x \mid d) = -\sum_k \bigl(x_k \log d_k + (1 - x_k) \log(1 - d_k)\bigr)$. -/
noncomputable def prodBernoulliNegLogLik (x d : EuclideanSpace ℝ (Fin K)) : ℝ :=
  -∑ k : Fin K, (x k * Real.log (d k) + (1 - x k) * Real.log (1 - d k))
theorem prodBernoulliNegLogLik_def : prodBernoulliNegLogLik (K := K) = fun x d ↦
    -∑ k : Fin K, (x k * Real.log (d k) + (1 - x k) * Real.log (1 - d k)) := by rfl
@[simp] theorem prodBernoulliNegLogLik_apply (x d : EuclideanSpace ℝ (Fin K)) :
    prodBernoulliNegLogLik x d =
      -∑ k : Fin K, (x k * Real.log (d k) + (1 - x k) * Real.log (1 - d k)) := by rfl

/-- Bernoulli dual potential $F^*(\theta) = \sum_k \log(1 + e^{\theta_k})$
(`prop:legendre-dual`). -/
noncomputable def bernoulliDualPot (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ k : Fin K, Real.log (1 + Real.exp (θ k))
theorem bernoulliDualPot_def : bernoulliDualPot (K := K) =
    fun θ ↦ ∑ k : Fin K, Real.log (1 + Real.exp (θ k)) := by rfl
@[simp] theorem bernoulliDualPot_apply (θ : EuclideanSpace ℝ (Fin K)) :
    bernoulliDualPot θ = ∑ k : Fin K, Real.log (1 + Real.exp (θ k)) := by rfl

/-- Coordinatewise logit map $(\nabla F(d))_k = \log(d_k / (1 - d_k))$. -/
noncomputable def bernoulliLogit (d : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  toLp 2 fun k ↦ Real.log (d k / (1 - d k))
theorem bernoulliLogit_def :
    bernoulliLogit (K := K) = fun d ↦ toLp 2 fun k ↦ Real.log (d k / (1 - d k)) := by rfl
@[simp] theorem bernoulliLogit_apply (d : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    bernoulliLogit d k = Real.log (d k / (1 - d k)) := by rfl

/-- Coordinatewise logistic sigmoid map $(\nabla F^*(\theta))_k = (1 + e^{-\theta_k})^{-1}$. -/
noncomputable def bernoulliSigmoid (θ : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  toLp 2 fun k ↦ (1 + Real.exp (-θ k))⁻¹
theorem bernoulliSigmoid_def :
    bernoulliSigmoid (K := K) = fun θ ↦ toLp 2 fun k ↦ (1 + Real.exp (-θ k))⁻¹ := by rfl
@[simp] theorem bernoulliSigmoid_apply (θ : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    bernoulliSigmoid θ k = (1 + Real.exp (-θ k))⁻¹ := by rfl

private lemma toDual_toLp_eq_sum_smul {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (toLp 2 g) =
      ∑ k : ι, g k • PiLp.proj 2 (fun _ : ι ↦ ℝ) k := by
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sum_apply, smul_apply,
    PiLp.proj_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.toLp_apply, mul_comm]

private lemma hasGradientAt_sum_coord {ι : Type*} [Fintype ι] (φ : ι → ℝ → ℝ)
    (φ' : ι → ℝ) (x : EuclideanSpace ℝ ι) (hφ : ∀ k, HasDerivAt (φ k) (φ' k) (x k)) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ∑ k, φ k (y k)) (toLp 2 φ') x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_toLp_eq_sum_smul]
  exact HasFDerivAt.fun_sum fun k _ ↦
    (hφ k).comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x k)

/-- Global continuity of `bernoulliNegEntropy` on `EuclideanSpace ℝ (Fin K)`. -/
theorem continuous_bernoulliNegEntropy :
    Continuous (bernoulliNegEntropy : EuclideanSpace ℝ (Fin K) → ℝ) := by
  rw [bernoulliNegEntropy_def]
  have hterm : ∀ k : Fin K, Continuous fun d : EuclideanSpace ℝ (Fin K) ↦
      d k * Real.log (d k) + (1 - d k) * Real.log (1 - d k) := fun k ↦ by
    have hc : Continuous fun d : EuclideanSpace ℝ (Fin K) ↦ d k :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) k).continuous
    exact (Real.continuous_mul_log.comp hc).add
      (Real.continuous_mul_log.comp (continuous_const.sub hc))
  have hsum : ∀ s : Finset (Fin K), Continuous fun d : EuclideanSpace ℝ (Fin K) ↦
      ∑ k ∈ s, (d k * Real.log (d k) + (1 - d k) * Real.log (1 - d k)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | insert k s hk ih => simp_rw [Finset.sum_insert hk]; exact (hterm k).add ih
  exact hsum Finset.univ

private lemma hasDerivAt_scalarBernoulliNegEntropy {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun u : ℝ ↦ u * Real.log u + (1 - u) * Real.log (1 - u))
      (Real.log (t / (1 - t))) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hA := (hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).log ht0.ne')
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id' t).const_sub (1 : ℝ)
  convert hA.add (hsub.fun_mul (hsub.log h1t.ne')) using 1
  rw [Real.log_div ht0.ne' h1t.ne', one_mul, mul_div_cancel₀ _ ht0.ne',
    mul_div_cancel₀ _ h1t.ne']; ring

/-- Exact Fréchet gradient of `bernoulliNegEntropy` on $(0, 1)^K$:
$\nabla F(d) = \mathrm{logit}(d)$ (`assume:bernoulli-decoder`(b), `prop:legendre-dual`). -/
theorem hasGradientAt_bernoulliNegEntropy {d : EuclideanSpace ℝ (Fin K)}
    (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) :
    HasGradientAt bernoulliNegEntropy (bernoulliLogit d) d := by
  rw [bernoulliNegEntropy_def, bernoulliLogit_def]
  exact hasGradientAt_sum_coord (fun _ u ↦ u * Real.log u + (1 - u) * Real.log (1 - u))
    (fun k ↦ Real.log (d k / (1 - d k))) d
    fun k ↦ hasDerivAt_scalarBernoulliNegEntropy (hd k).1 (hd k).2

/-- The Bernoulli negative entropy `bernoulliNegEntropy` is differentiable on `(0, 1)^K`. -/
theorem differentiableAt_bernoulliNegEntropy {d : EuclideanSpace ℝ (Fin K)}
    (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℝ bernoulliNegEntropy d :=
  (hasGradientAt_bernoulliNegEntropy hd).differentiableAt

/-- Exact gradient formula `gradient bernoulliNegEntropy d = bernoulliLogit d` on $(0, 1)^K$. -/
theorem gradient_bernoulliNegEntropy {d : EuclideanSpace ℝ (Fin K)}
    (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) :
    gradient bernoulliNegEntropy d = bernoulliLogit d :=
  (hasGradientAt_bernoulliNegEntropy hd).gradient

/-- Coordinatewise gradient `(gradient bernoulliNegEntropy d) k = log (d k / (1 - d k))`. -/
theorem gradient_bernoulliNegEntropy_apply {d : EuclideanSpace ℝ (Fin K)}
    (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) (k : Fin K) :
    (gradient bernoulliNegEntropy d) k = Real.log (d k / (1 - d k)) := by
  rw [gradient_bernoulliNegEntropy hd, bernoulliLogit_apply]

/-- Expanded coordinate sum for `bregmanDivergence bernoulliNegEntropy x d` ($d \in (0, 1)^K$). -/
theorem bregmanDivergence_bernoulliNegEntropy_eq {x d : EuclideanSpace ℝ (Fin K)}
    (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) :
    bregmanDivergence bernoulliNegEntropy x d =
      ∑ k : Fin K, ((x k * Real.log (x k) + (1 - x k) * Real.log (1 - x k)) -
        (x k * Real.log (d k) + (1 - x k) * Real.log (1 - d k))) := by
  rw [(hasGradientAt_bernoulliNegEntropy hd).hasFDerivAt.bregmanDivergence_eq x,
    InnerProductSpace.toDual_apply_apply, bernoulliNegEntropy_apply, bernoulliNegEntropy_apply,
    PiLp.inner_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd1 : 1 - d k ≠ 0 := (sub_pos.mpr (hd k).2).ne'
  simp only [bernoulliLogit_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    Real.log_div (hd k).1.ne' hd1]; ring

/-- Product-Bernoulli negative log-likelihood identity (`assume:bernoulli-decoder`(b)):
$-\log p(x \mid d) = D_F(x \Vert d) - F(x)$ for every $d \in (0, 1)^K$. -/
theorem prodBernoulliNegLogLik_eq_bregmanDivergence_sub (x : EuclideanSpace ℝ (Fin K))
    {d : EuclideanSpace ℝ (Fin K)} (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) :
    prodBernoulliNegLogLik x d =
      bregmanDivergence bernoulliNegEntropy x d - bernoulliNegEntropy x := by
  rw [bregmanDivergence_bernoulliNegEntropy_eq hd, bernoulliNegEntropy_apply,
    prodBernoulliNegLogLik_apply, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Binary vectors $x \in \{0, 1\}^K$ have zero Bernoulli negative entropy $F(x) = 0$. -/
theorem bernoulliNegEntropy_eq_zero_of_binary {x : EuclideanSpace ℝ (Fin K)}
    (hx : ∀ k, x k ∈ ({0, 1} : Set ℝ)) : bernoulliNegEntropy x = 0 := by
  rw [bernoulliNegEntropy_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases hx k with hk | hk
  · simp [hk]
  · simp [Set.mem_singleton_iff.mp hk]

/-- On binary vectors $x \in \{0, 1\}^K$, $-\log p(x \mid d) = D_F(x \Vert d)$. -/
theorem prodBernoulliNegLogLik_eq_bregmanDivergence_of_binary {x d : EuclideanSpace ℝ (Fin K)}
    (hx : ∀ k, x k ∈ ({0, 1} : Set ℝ)) (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) :
    prodBernoulliNegLogLik x d = bregmanDivergence bernoulliNegEntropy x d := by
  rw [prodBernoulliNegLogLik_eq_bregmanDivergence_sub x hd,
    bernoulliNegEntropy_eq_zero_of_binary hx, sub_zero]

/-- On $[0, 1]^K \times (0, 1)^K$, `bregmanDivergence bernoulliNegEntropy x d` equals the sum of
coordinatewise binary KL divergences. -/
theorem bregmanDivergence_bernoulliNegEntropy_eq_sum_binaryKL {x d : EuclideanSpace ℝ (Fin K)}
    (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) :
    bregmanDivergence bernoulliNegEntropy x d =
      ∑ k : Fin K, (binaryKL ⟨x k, hx k⟩ ⟨d k, Ioo_subset_Icc_self (hd k)⟩).toReal := by
  rw [bregmanDivergence_bernoulliNegEntropy_eq hd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let qk : unitInterval := ⟨d k, Ioo_subset_Icc_self (hd k)⟩
  have hkl := binaryKL_of_pos_of_lt_one ⟨x k, hx k⟩ (q := qk) (hd k).1 (hd k).2
  have hA : x k * Real.log (x k / d k) = x k * Real.log (x k) - x k * Real.log (d k) := by
    rcases eq_or_lt_of_le (hx k).1 with h0 | hx0
    · simp [← h0]
    · rw [Real.log_div hx0.ne' (hd k).1.ne']; ring
  have hB : (1 - x k) * Real.log ((1 - x k) / (1 - d k)) =
      (1 - x k) * Real.log (1 - x k) - (1 - x k) * Real.log (1 - d k) := by
    rcases eq_or_lt_of_le (hx k).2 with h1 | hx1
    · simp [h1]
    · rw [Real.log_div (sub_pos.mpr hx1).ne' (sub_pos.mpr (hd k).2).ne']; ring
  have hnn : 0 ≤ x k * Real.log (x k / d k) + (1 - x k) * Real.log ((1 - x k) / (1 - d k)) := by
    by_contra hlt; push Not at hlt
    have hp := ofReal_two_mul_sq_sub_le_binaryKL ⟨x k, hx k⟩ qk
    rw [hkl] at hp; change ENNReal.ofReal (2 * (x k - d k) ^ 2) ≤ ENNReal.ofReal _ at hp
    rw [ENNReal.ofReal_of_nonpos hlt.le, le_zero_iff, ENNReal.ofReal_eq_zero] at hp
    have heq : x k = d k := by nlinarith [sq_nonneg (x k - d k)]
    simp [heq] at hlt
  change _ = (binaryKL ⟨x k, hx k⟩ qk).toReal
  rw [hkl, ENNReal.toReal_ofReal hnn, hA, hB]; ring

/-- Product-Categorical negative-entropy generator $F(p) = \sum_{k, c} p_{k, c} \log p_{k, c}$. -/
noncomputable def prodCatNegEntropy (p : EuclideanSpace ℝ (Fin K × Fin C)) : ℝ :=
  ∑ kc : Fin K × Fin C, p kc * Real.log (p kc)
theorem prodCatNegEntropy_def : prodCatNegEntropy (K := K) (C := C) =
    fun p ↦ ∑ kc : Fin K × Fin C, p kc * Real.log (p kc) := by rfl
@[simp] theorem prodCatNegEntropy_apply (p : EuclideanSpace ℝ (Fin K × Fin C)) :
    prodCatNegEntropy p = ∑ kc : Fin K × Fin C, p kc * Real.log (p kc) := by rfl

/-- Product-Categorical negative log-likelihood
$-\log p(x \mid p) = -\sum_{k, c} x_{k, c} \log p_{k, c}$ (`assume:bernoulli-decoder`(b)). -/
noncomputable def prodCatNegLogLik (x p : EuclideanSpace ℝ (Fin K × Fin C)) : ℝ :=
  -∑ k : Fin K, ∑ c : Fin C, x (k, c) * Real.log (p (k, c))
theorem prodCatNegLogLik_def : prodCatNegLogLik (K := K) (C := C) =
    fun x p ↦ -∑ k : Fin K, ∑ c : Fin C, x (k, c) * Real.log (p (k, c)) := by rfl
@[simp] theorem prodCatNegLogLik_apply (x p : EuclideanSpace ℝ (Fin K × Fin C)) :
    prodCatNegLogLik x p = -∑ k : Fin K, ∑ c : Fin C, x (k, c) * Real.log (p (k, c)) := by rfl

/-- Fréchet gradient of `prodCatNegEntropy` on $\{p \mid \forall k,c,\, p_{k,c} > 0\}$. -/
theorem hasGradientAt_prodCatNegEntropy {p : EuclideanSpace ℝ (Fin K × Fin C)}
    (hp : ∀ kc, 0 < p kc) :
    HasGradientAt prodCatNegEntropy (toLp 2 fun kc ↦ Real.log (p kc) + 1) p := by
  rw [prodCatNegEntropy_def]
  refine hasGradientAt_sum_coord (fun _ u ↦ u * Real.log u) (fun kc ↦ Real.log (p kc) + 1) p
    fun kc ↦ ?_
  convert (hasDerivAt_id' (p kc)).fun_mul ((hasDerivAt_id' (p kc)).log (hp kc).ne') using 1
  rw [one_mul, mul_div_cancel₀ _ (hp kc).ne', add_comm]

private lemma bregmanDivergence_prodCatNegEntropy_eq_sum {x p : EuclideanSpace ℝ (Fin K × Fin C)}
    (hx_sum : ∀ k, ∑ c : Fin C, x (k, c) = 1) (hp_sum : ∀ k, ∑ c : Fin C, p (k, c) = 1)
    (hp : ∀ kc, 0 < p kc) :
    bregmanDivergence prodCatNegEntropy x p = ∑ k : Fin K, ∑ c : Fin C,
      (x (k, c) * Real.log (x (k, c)) - x (k, c) * Real.log (p (k, c))) := by
  rw [(hasGradientAt_prodCatNegEntropy hp).hasFDerivAt.bregmanDivergence_eq x,
    InnerProductSpace.toDual_apply_apply, prodCatNegEntropy_apply, prodCatNegEntropy_apply,
    PiLp.inner_apply]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ∀ c : Fin C, x (k, c) * Real.log (x (k, c)) - p (k, c) * Real.log (p (k, c)) -
      (x (k, c) - p (k, c)) * (Real.log (p (k, c)) + 1) =
      (x (k, c) * Real.log (x (k, c)) - x (k, c) * Real.log (p (k, c))) -
        (x (k, c) - p (k, c)) := fun c ↦ by ring
  simp_rw [hk, Finset.sum_sub_distrib, hx_sum k, hp_sum k, sub_self, sub_zero]

/-- Product-Categorical Bregman divergence equals the coordinatewise Categorical KL sum on
positive probability simplices. -/
theorem bregmanDivergence_prodCatNegEntropy_eq {x p : EuclideanSpace ℝ (Fin K × Fin C)}
    (hx_sum : ∀ k, ∑ c : Fin C, x (k, c) = 1) (hp_sum : ∀ k, ∑ c : Fin C, p (k, c) = 1)
    (hx : ∀ kc, 0 < x kc) (hp : ∀ kc, 0 < p kc) :
    bregmanDivergence prodCatNegEntropy x p =
      ∑ k : Fin K, ∑ c : Fin C, x (k, c) * Real.log (x (k, c) / p (k, c)) := by
  rw [bregmanDivergence_prodCatNegEntropy_eq_sum hx_sum hp_sum hp]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    rw [Real.log_div (hx (k, c)).ne' (hp (k, c)).ne']; ring

/-- Product-Categorical negative log-likelihood identity on positive probability simplices:
$-\log p(x \mid p) = D_F(x \Vert p) - F(x)$ (`assume:bernoulli-decoder`(b)). -/
theorem prodCatNegLogLik_eq_bregmanDivergence_sub {x p : EuclideanSpace ℝ (Fin K × Fin C)}
    (hx_sum : ∀ k, ∑ c : Fin C, x (k, c) = 1) (hp_sum : ∀ k, ∑ c : Fin C, p (k, c) = 1)
    (hp : ∀ kc, 0 < p kc) :
    prodCatNegLogLik x p =
      bregmanDivergence prodCatNegEntropy x p - prodCatNegEntropy x := by
  rw [bregmanDivergence_prodCatNegEntropy_eq_sum hx_sum hp_sum hp, prodCatNegEntropy_apply,
    prodCatNegLogLik_apply, Fintype.sum_prod_type, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

end BernoulliAndCategoricalGenerators

/-! ### Section 3: Encoder Code Map Geometry (`thm:encoder`) -/

section EncoderCodeMap

variable {K d : ℕ}

/-- Mahalanobis Gaussian-mixture energy
$\Phi_c(z) = \frac{1}{2} (z - \mu_c)^\top \Sigma_c^{-1} (z - \mu_c) + \frac{1}{2}
\log |\Sigma_c| - \log \pi_c$ (`sec:theory`, `thm:encoder`). -/
noncomputable def gaussianMixEnergy (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) (c : Fin K)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2⁻¹ * mahalanobisSq (μ c) (S c) z + 2⁻¹ * Real.log (S c).det - Real.log (π c)
theorem gaussianMixEnergy_def (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) (c : Fin K) :
    gaussianMixEnergy μ S π c = fun z ↦
      2⁻¹ * mahalanobisSq (μ c) (S c) z + 2⁻¹ * Real.log (S c).det - Real.log (π c) := by rfl
@[simp] theorem gaussianMixEnergy_apply (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) (c : Fin K)
    (z : EuclideanSpace ℝ (Fin d)) : gaussianMixEnergy μ S π c z =
      2⁻¹ * mahalanobisSq (μ c) (S c) z + 2⁻¹ * Real.log (S c).det - Real.log (π c) := by rfl

/-- Encoder hard-code assignment
$c^\star_{\mathrm{enc}}(z) = \mathrm{arg\,min}_c \Phi_c(z)$ (`sec:theory`, `thm:encoder`). -/
noncomputable def encoderCodeMap [NeZero K] (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Fin K :=
  genVoronoiAssign (fun z c ↦ gaussianMixEnergy μ S π c z) (fun c ↦ c) z
theorem encoderCodeMap_def [NeZero K] (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) : encoderCodeMap μ S π =
      genVoronoiAssign (fun z c ↦ gaussianMixEnergy μ S π c z) (fun c ↦ c) := by rfl
@[simp] theorem encoderCodeMap_apply [NeZero K] (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    encoderCodeMap μ S π z =
      genVoronoiAssign (fun z c ↦ gaussianMixEnergy μ S π c z) (fun c ↦ c) z := by rfl

/-- Positive affine rescaling of a dissimilarity functional preserves `IsInGenVoronoiCell`. -/
theorem isInGenVoronoiCell_pos_affine {U G κ : Type*} {loss₁ loss₂ : U → G → ℝ} {g : κ → G}
    {a : ℝ} (ha : 0 < a) {b : U → ℝ}
    (heq : ∀ u c, loss₁ u (g c) = a * loss₂ u (g c) + b u) (k : κ) (u : U) :
    IsInGenVoronoiCell loss₁ g k u ↔ IsInGenVoronoiCell loss₂ g k u := by
  simp only [isInGenVoronoiCell_iff, heq]
  exact forall_congr' fun j ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ by linarith [mul_le_mul_of_nonneg_left h ha.le]⟩

/-- Positive affine rescaling of a dissimilarity functional preserves `genVoronoiAssign`. -/
theorem genVoronoiAssign_pos_affine {U G : Type*} [NeZero K] {loss₁ loss₂ : U → G → ℝ}
    {g : Fin K → G} {a : ℝ} (ha : 0 < a) {b : U → ℝ}
    (heq : ∀ u c, loss₁ u (g c) = a * loss₂ u (g c) + b u) (u : U) :
    genVoronoiAssign loss₁ g u = genVoronoiAssign loss₂ g u := by
  set k := genVoronoiAssign loss₂ g u
  have hk := (genVoronoiAssign_eq_iff loss₂ g k u).mp rfl
  refine (genVoronoiAssign_eq_iff loss₁ g k u).mpr
    ⟨(isInGenVoronoiCell_pos_affine ha heq k u).mpr hk.1, fun j hj ↦ ?_⟩
  rw [heq u k, heq u j]; linarith [mul_lt_mul_of_pos_left (hk.2 j hj) ha]

/-- Measurability of `genVoronoiAssign loss g` whenever each `u ↦ loss u (g c)` is measurable. -/
theorem measurable_genVoronoiAssign {U G : Type*} [MeasurableSpace U] [NeZero K]
    (loss : U → G → ℝ) (g : Fin K → G) (hloss : ∀ c : Fin K, Measurable fun u ↦ loss u (g c)) :
    Measurable (genVoronoiAssign loss g) := by
  intro s _
  rw [show genVoronoiAssign loss g ⁻¹' s = ⋃ k ∈ s, genVoronoiAssign loss g ⁻¹' {k} from by
    ext u; simp]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  have hfiber : genVoronoiAssign loss g ⁻¹' {k} =
      (⋂ j : Fin K, {u | loss u (g k) ≤ loss u (g j)}) ∩
        (⋂ j : Fin K, {u | j < k → loss u (g k) < loss u (g j)}) := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, genVoronoiAssign_eq_iff,
      isInGenVoronoiCell_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hfiber]
  refine (MeasurableSet.iInter fun j ↦ measurableSet_le (hloss k) (hloss j)).inter
    (MeasurableSet.iInter fun j ↦ ?_)
  by_cases hj : j < k
  · simpa [hj] using measurableSet_lt (hloss k) (hloss j)
  · simp [hj]

/-- `encoderCodeMap` is Borel-measurable for arbitrary `(μ, S, π)`, without requiring convexity
(`thm:encoder`, `thm:universal`). -/
theorem measurable_encoderCodeMap [NeZero K] (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) :
    Measurable (encoderCodeMap μ S π) := by
  refine measurable_genVoronoiAssign _ _ fun c ↦ Continuous.measurable ?_
  have hlin : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (S c)⁻¹.toEuclideanLin (z - μ c) :=
    (S c)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)
  exact ((continuous_const.mul ((continuous_id.sub continuous_const).inner hlin)).add
    continuous_const).sub continuous_const

private lemma gaussianMixEnergy_isotropic_eq {μ : Fin K → EuclideanSpace ℝ (Fin d)}
    {S : Fin K → Matrix (Fin d) (Fin d) ℝ} {π : Fin K → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hS : ∀ c, S c = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (c : Fin K)
    (z : EuclideanSpace ℝ (Fin d)) :
    gaussianMixEnergy μ S π c z =
      (2 * σ ^ 2)⁻¹ * ‖z - μ c‖ ^ 2 + ((d : ℝ) * Real.log σ - Real.log (π c)) := by
  have hmah : mahalanobisSq (μ c) (S c) z = (σ ^ 2)⁻¹ * ‖z - μ c‖ ^ 2 := by
    rw [hS c, mahalanobisSq_smul_left (sq_pos_of_pos hσ), mahalanobisSq_one]
  have hdet : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = σ ^ (2 * d) := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul]
  have hlog : Real.log (S c).det = (2 * d : ℝ) * Real.log σ := by
    rw [hS c, hdet, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [gaussianMixEnergy_apply, hmah, hlog]; ring

/-- **Theorem `thm:encoder` (i) — Energy reduction** (`app:encoder-proof`): under isotropic tied
covariances $\Sigma_c = \sigma^2 I$ and uniform weights $\pi_c = 1/K$,
$\Phi_c(z) = \frac{1}{2\sigma^2} \|z - \mu_c\|^2 + (d \log \sigma + \log K)$. -/
theorem gaussianMixEnergy_isotropic_eq_weight
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} {S : Fin K → Matrix (Fin d) (Fin d) ℝ}
    {π : Fin K → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hS : ∀ c, S c = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hπ : ∀ c, π c = (K : ℝ)⁻¹) (c : Fin K) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianMixEnergy μ S π c z =
      (2 * σ ^ 2)⁻¹ * ‖z - μ c‖ ^ 2 + ((d : ℝ) * Real.log σ + Real.log K) := by
  rw [gaussianMixEnergy_isotropic_eq hσ hS c z, hπ c, Real.log_inv]; ring

/-- **Theorem `thm:encoder` (i) — Standard Voronoi diagram**: when $\Sigma_c = \sigma^2 I$
($\sigma > 0$) and $\pi_c = 1/K$, `encoderCodeMap` reduces to standard Euclidean Voronoi. -/
theorem encoderCodeMap_isotropic_eq_weight [NeZero K]
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {S : Fin K → Matrix (Fin d) (Fin d) ℝ}
    {π : Fin K → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hS : ∀ c, S c = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hπ : ∀ c, π c = (K : ℝ)⁻¹) (z : EuclideanSpace ℝ (Fin d)) :
    encoderCodeMap μ S π z = genVoronoiAssign (fun z c ↦ ‖z - μ c‖ ^ 2) (fun c ↦ c) z := by
  rw [encoderCodeMap_apply]
  exact genVoronoiAssign_pos_affine (inv_pos.mpr (mul_pos two_pos (sq_pos_of_pos hσ)))
    (fun z c ↦ gaussianMixEnergy_isotropic_eq_weight hσ hS hπ c z) z

/-- **Theorem `thm:encoder` (ii) — Additively-weighted Voronoi diagram** (`app:encoder-proof`):
when $\Sigma_c = \sigma^2 I$ ($\sigma > 0$) and $\pi_c$ varies, `encoderCodeMap` reduces to the
additively weighted Euclidean Voronoi assignment with weights $r_c^2 = 2\sigma^2 \log \pi_c$. -/
theorem encoderCodeMap_isotropic_var_weight [NeZero K]
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {S : Fin K → Matrix (Fin d) (Fin d) ℝ}
    (π : Fin K → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hS : ∀ c, S c = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (z : EuclideanSpace ℝ (Fin d)) :
    encoderCodeMap μ S π z =
      genVoronoiAssign (fun z c ↦ ‖z - μ c‖ ^ 2 - 2 * σ ^ 2 * Real.log (π c)) (fun c ↦ c) z := by
  have h2σ : 2 * σ ^ 2 ≠ 0 := (mul_pos two_pos (sq_pos_of_pos hσ)).ne'
  rw [encoderCodeMap_apply]
  refine genVoronoiAssign_pos_affine (inv_pos.mpr (mul_pos two_pos (sq_pos_of_pos hσ)))
    (b := fun _ ↦ (d : ℝ) * Real.log σ) (fun z c ↦ ?_) z
  rw [gaussianMixEnergy_isotropic_eq hσ hS c z]; field_simp [h2σ]; ring

private lemma inner_symm_inv_euclideanLin {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, A⁻¹.toEuclideanLin y⟫_ℝ = ⟪y, A⁻¹.toEuclideanLin x⟫_ℝ := by
  have hinv : A⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]
  calc ⟪x, A⁻¹.toEuclideanLin y⟫_ℝ = ⟪A⁻¹.transpose.toEuclideanLin x, y⟫_ℝ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    _ = ⟪y, A⁻¹.toEuclideanLin x⟫_ℝ := by rw [hinv.eq, real_inner_comm]

/-- **Theorem `thm:encoder` (iii) — General anisotropic quadric bisector** (`app:encoder-proof`):
for symmetric covariances $\Sigma_i, \Sigma_j$, $\Phi_i(z) = \Phi_j(z)$ is the quadric equation
$\frac{1}{2}\bigl(\langle z, \Sigma_i^{-1} z\rangle - \langle z, \Sigma_j^{-1} z\rangle\bigr) -
\langle z, \Sigma_i^{-1} \mu_i - \Sigma_j^{-1} \mu_j\rangle + c_{ij} = 0$. -/
theorem gaussianMixEnergy_eq_iff_quadric {μ : Fin K → EuclideanSpace ℝ (Fin d)}
    {S : Fin K → Matrix (Fin d) (Fin d) ℝ} {π : Fin K → ℝ} {i j : Fin K}
    (hSi : (S i).IsSymm) (hSj : (S j).IsSymm) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianMixEnergy μ S π i z = gaussianMixEnergy μ S π j z ↔
      2⁻¹ * (⟪z, (S i)⁻¹.toEuclideanLin z⟫_ℝ - ⟪z, (S j)⁻¹.toEuclideanLin z⟫_ℝ) -
        ⟪z, (S i)⁻¹.toEuclideanLin (μ i) - (S j)⁻¹.toEuclideanLin (μ j)⟫_ℝ +
        (2⁻¹ * (⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫_ℝ -
          ⟪μ j, (S j)⁻¹.toEuclideanLin (μ j)⟫_ℝ) +
          2⁻¹ * (Real.log (S i).det - Real.log (S j).det) -
          (Real.log (π i) - Real.log (π j))) = 0 := by
  have hexp : ∀ c : Fin K, (S c).IsSymm → mahalanobisSq (μ c) (S c) z =
      ⟪z, (S c)⁻¹.toEuclideanLin z⟫_ℝ - 2 * ⟪z, (S c)⁻¹.toEuclideanLin (μ c)⟫_ℝ +
        ⟪μ c, (S c)⁻¹.toEuclideanLin (μ c)⟫_ℝ := fun c hc ↦ by
    rw [mahalanobisSq_def, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_symm_inv_euclideanLin hc (μ c) z]; ring
  rw [gaussianMixEnergy_apply, gaussianMixEnergy_apply, hexp i hSi, hexp j hSj, inner_sub_right,
    ← sub_eq_zero]
  constructor <;> intro h <;> linarith

/-- **Theorem `thm:encoder` (iii) — Non-convexity witness** (`app:encoder-proof`): in 1D with
$K = 2$ and $\Sigma_0 = 1$, $\Sigma_1 = 4$, the Mahalanobis Voronoi cell and `encoderCodeMap`
preimage of class `1` fail to be convex. -/
theorem exists_nonconvex_mahalanobis_voronoi_cell :
    ∃ (μ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (S : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (π : Fin 2 → ℝ), (∀ c, (S c).PosDef) ∧ (∀ c, 0 < π c) ∧ (∑ c : Fin 2, π c = 1) ∧
      S 0 ≠ S 1 ∧
      ¬ Convex ℝ (genVoronoiCellSet (fun z c ↦ gaussianMixEnergy μ S π c z) (fun c ↦ c) 1) ∧
      ¬ Convex ℝ (encoderCodeMap μ S π ⁻¹' {1}) := by
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
  let S : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![1, (4 : ℝ) • 1]
  let π : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  have hE0 : ∀ x : ℝ, gaussianMixEnergy μ S π 0 (!₂[x]) = 2⁻¹ * x ^ 2 + Real.log 2 := fun x ↦ by
    rw [gaussianMixEnergy_apply]
    simp [μ, S, π, mahalanobisSq_one, EuclideanSpace.real_norm_sq_eq, Real.log_inv]
  have hE1 : ∀ x : ℝ, gaussianMixEnergy μ S π 1 (!₂[x]) = 8⁻¹ * x ^ 2 + 2 * Real.log 2 :=
      fun x ↦ by
    have hS1 : S 1 = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
    have hm : mahalanobisSq (μ 1) (S 1) (!₂[x]) = 4⁻¹ * x ^ 2 := by
      rw [hS1, mahalanobisSq_smul_left (by norm_num), mahalanobisSq_one]
      simp [μ, EuclideanSpace.real_norm_sq_eq]
    have hdet : (S 1).det = 4 := by rw [hS1, Matrix.det_smul]; simp
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [gaussianMixEnergy_apply, hm, hdet, hlog4]; simp [π, Real.log_inv]; ring
  have hlog_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmem1 : ∀ x : ℝ, x = -10 ∨ x = 10 → encoderCodeMap μ S π (!₂[x]) = 1 := fun x hx ↦ by
    rw [encoderCodeMap_apply]
    refine genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ ?_
    fin_cases j
    · change gaussianMixEnergy μ S π 1 (!₂[x]) < gaussianMixEnergy μ S π 0 (!₂[x])
      rcases hx with rfl | rfl <;> rw [hE0, hE1] <;> linarith
    · exact absurd rfl hj
  have hmid : (2⁻¹ : ℝ) • (!₂[-10] : EuclideanSpace ℝ (Fin 1)) +
      (2⁻¹ : ℝ) • (!₂[10] : EuclideanSpace ℝ (Fin 1)) = !₂[0] := by ext i; fin_cases i; simp
  refine ⟨μ, S, π, fun c ↦ by fin_cases c <;> [exact Matrix.PosDef.one;
      exact Matrix.PosDef.one.smul (by norm_num)], fun _ ↦ by norm_num [π],
      by norm_num [π, Fin.sum_univ_two], fun heq ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq
      norm_num [S] at h00, ?_, ?_⟩
  · intro hconv
    have hcell : ∀ x : ℝ, x = -10 ∨ x = 10 → (!₂[x] : EuclideanSpace ℝ (Fin 1)) ∈
        genVoronoiCellSet (fun z c ↦ gaussianMixEnergy μ S π c z) (fun c ↦ c) 1 := fun x hx ↦ by
      rw [mem_genVoronoiCellSet_iff, ← hmem1 x hx, encoderCodeMap_apply]
      exact isInGenVoronoiCell_genVoronoiAssign _ _ _
    have h0 := hconv (hcell (-10) (Or.inl rfl)) (hcell 10 (Or.inr rfl))
      (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rw [hmid, mem_genVoronoiCellSet_iff, isInGenVoronoiCell_iff] at h0
    have h0' := h0 0; rw [hE0 0, hE1 0] at h0'
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · intro hconv
    have h0 := hconv (hmem1 (-10) (Or.inl rfl)) (hmem1 10 (Or.inr rfl))
      (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rw [hmid, Set.mem_preimage, Set.mem_singleton_iff, encoderCodeMap_apply] at h0
    have h0_eq : genVoronoiAssign (fun z c ↦ gaussianMixEnergy μ S π c z) (fun c ↦ c)
        (!₂[0]) = 0 := by
      refine genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ ?_
      fin_cases j
      · exact absurd rfl hj
      · change gaussianMixEnergy μ S π 0 (!₂[0]) < gaussianMixEnergy μ S π 1 (!₂[0])
        rw [hE0 0, hE1 0]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    rw [h0_eq] at h0; exact Fin.zero_ne_one h0

end EncoderCodeMap

/-! ### Section 4: Decoder Code Map and Affine Half-Space Reformulation -/

section AffineReformulation

section GeneralHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Power-Voronoi center $\mathbf{c}(y) = \frac{1}{2} \nabla F(y)$
(`prop:affine-reformulation`). -/
noncomputable def bregmanPowerCenter (F : E → ℝ) (y : E) : E := (2⁻¹ : ℝ) • gradient F y
theorem bregmanPowerCenter_def (F : E → ℝ) :
    bregmanPowerCenter F = fun y ↦ (2⁻¹ : ℝ) • gradient F y := by rfl
@[simp] theorem bregmanPowerCenter_apply (F : E → ℝ) (y : E) :
    bregmanPowerCenter F y = (2⁻¹ : ℝ) • gradient F y := by rfl

/-- Affine offset $a(y) = \langle y, \nabla F(y)\rangle - F(y)$ (`prop:affine-reformulation`). -/
noncomputable def bregmanAffineConst (F : E → ℝ) (y : E) : ℝ := ⟪y, gradient F y⟫_ℝ - F y
theorem bregmanAffineConst_def (F : E → ℝ) :
    bregmanAffineConst F = fun y ↦ ⟪y, gradient F y⟫_ℝ - F y := by rfl
@[simp] theorem bregmanAffineConst_apply (F : E → ℝ) (y : E) :
    bregmanAffineConst F y = ⟪y, gradient F y⟫_ℝ - F y := by rfl

/-- Power-Voronoi additive weight $w(y) = \frac{1}{4}\|\nabla F(y)\|^2 - a(y)$
(`prop:affine-reformulation`). -/
noncomputable def bregmanPowerWeight (F : E → ℝ) (y : E) : ℝ :=
  4⁻¹ * ‖gradient F y‖ ^ 2 - bregmanAffineConst F y
theorem bregmanPowerWeight_def (F : E → ℝ) :
    bregmanPowerWeight F = fun y ↦ 4⁻¹ * ‖gradient F y‖ ^ 2 - bregmanAffineConst F y := by rfl
@[simp] theorem bregmanPowerWeight_apply (F : E → ℝ) (y : E) :
    bregmanPowerWeight F y = 4⁻¹ * ‖gradient F y‖ ^ 2 - bregmanAffineConst F y := by rfl

/-- **Exact algebraic power-Voronoi identity** (`prop:affine-reformulation`). -/
theorem bregmanDivergence_eq_power_voronoi {F : E → ℝ} {y : E} (hF : DifferentiableAt ℝ F y)
    (x : E) :
    bregmanDivergence F x y =
      F x - ‖x‖ ^ 2 + (‖x - (2⁻¹ : ℝ) • gradient F y‖ ^ 2 -
        (4⁻¹ * ‖gradient F y‖ ^ 2 - (⟪y, gradient F y⟫_ℝ - F y))) := by
  rw [hF.hasGradientAt.hasFDerivAt.bregmanDivergence_eq x, InnerProductSpace.toDual_apply_apply,
    inner_sub_right]
  simp only [norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  rw [real_inner_comm (gradient F y) x, real_inner_comm (gradient F y) y]; ring

/-- Pairwise Bregman comparison equals power-Voronoi comparison (`prop:affine-reformulation`). -/
theorem bregmanDivergence_le_iff_power {F : E → ℝ} {y₁ y₂ : E}
    (h₁ : DifferentiableAt ℝ F y₁) (h₂ : DifferentiableAt ℝ F y₂) (x : E) :
    bregmanDivergence F x y₁ ≤ bregmanDivergence F x y₂ ↔
      ‖x - bregmanPowerCenter F y₁‖ ^ 2 - bregmanPowerWeight F y₁ ≤
        ‖x - bregmanPowerCenter F y₂‖ ^ 2 - bregmanPowerWeight F y₂ := by
  rw [bregmanDivergence_eq_power_voronoi h₁ x, bregmanDivergence_eq_power_voronoi h₂ x]
  simp only [bregmanPowerCenter_apply, bregmanPowerWeight_apply, bregmanAffineConst_apply]
  constructor <;> intro h <;> linarith

/-- Pairwise Bregman comparison equals an affine half-space inequality
(`prop:affine-reformulation`). -/
theorem bregmanDivergence_le_iff_affine {F : E → ℝ} {y₁ y₂ : E}
    (h₁ : DifferentiableAt ℝ F y₁) (h₂ : DifferentiableAt ℝ F y₂) (x : E) :
    bregmanDivergence F x y₁ ≤ bregmanDivergence F x y₂ ↔
      ⟪x, gradient F y₂ - gradient F y₁⟫_ℝ ≤
        bregmanAffineConst F y₂ - bregmanAffineConst F y₁ := by
  rw [h₁.hasGradientAt.hasFDerivAt.bregmanDivergence_eq x,
    h₂.hasGradientAt.hasFDerivAt.bregmanDivergence_eq x]
  simp only [InnerProductSpace.toDual_apply_apply, inner_sub_right, inner_sub_left,
    bregmanAffineConst_apply, real_inner_comm _ x, real_inner_comm _ y₁, real_inner_comm _ y₂]
  constructor <;> intro h <;> linarith

/-- **Proposition `prop:affine-reformulation` (Power-Voronoi cell equivalence)**. -/
theorem isInGenVoronoiCell_bregmanDivergence_iff_power {κ : Type*} {F : E → ℝ} {d : κ → E}
    (hd : ∀ c, DifferentiableAt ℝ F (d c)) (i : κ) (x : E) :
    IsInGenVoronoiCell (fun u v ↦ bregmanDivergence F u v) d i x ↔
      IsInGenVoronoiCell (fun u c ↦ ‖u - bregmanPowerCenter F c‖ ^ 2 - bregmanPowerWeight F c)
        d i x := by
  simp only [isInGenVoronoiCell_iff]
  exact forall_congr' fun j ↦ bregmanDivergence_le_iff_power (hd i) (hd j) x

/-- **Proposition `prop:affine-reformulation` (Affine half-space characterization)**. -/
theorem isInGenVoronoiCell_bregmanDivergence_iff_affine {κ : Type*} {F : E → ℝ} {d : κ → E}
    (hd : ∀ c, DifferentiableAt ℝ F (d c)) (i : κ) (x : E) :
    IsInGenVoronoiCell (fun u v ↦ bregmanDivergence F u v) d i x ↔
      ∀ j : κ, ⟪x, gradient F (d j) - gradient F (d i)⟫_ℝ ≤
        bregmanAffineConst F (d j) - bregmanAffineConst F (d i) :=
  (isInGenVoronoiCell_iff _ _ _ _).trans <|
    forall_congr' fun j ↦ bregmanDivergence_le_iff_affine (hd i) (hd j) x

/-- Set-level intersection of affine half-spaces for Type-1 Bregman Voronoi cells. -/
theorem genVoronoiCellSet_bregmanDivergence_eq_iInter_halfspace {κ : Type*} {F : E → ℝ}
    {d : κ → E} (hd : ∀ c, DifferentiableAt ℝ F (d c)) (i : κ) :
    genVoronoiCellSet (fun u v ↦ bregmanDivergence F u v) d i =
      ⋂ j : κ, {x : E | ⟪x, gradient F (d j) - gradient F (d i)⟫_ℝ ≤
        bregmanAffineConst F (d j) - bregmanAffineConst F (d i)} := by
  ext x
  rw [mem_genVoronoiCellSet_iff, isInGenVoronoiCell_bregmanDivergence_iff_affine hd i x,
    Set.mem_iInter]; rfl

/-- Every Type-1 Bregman Voronoi cell of a differentiable potential on `E` is convex. -/
theorem convex_genVoronoiCellSet_bregmanDivergence {κ : Type*} {F : E → ℝ} {d : κ → E}
    (hd : ∀ c, DifferentiableAt ℝ F (d c)) (i : κ) :
    Convex ℝ (genVoronoiCellSet (fun u v ↦ bregmanDivergence F u v) d i) := by
  rw [genVoronoiCellSet_bregmanDivergence_eq_iInter_halfspace hd i]
  refine convex_iInter fun j x hx y hy a b ha hb hab ↦ ?_
  change ⟪a • x + b • y, gradient F (d j) - gradient F (d i)⟫_ℝ ≤
    bregmanAffineConst F (d j) - bregmanAffineConst F (d i)
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  calc a * ⟪x, gradient F (d j) - gradient F (d i)⟫_ℝ +
      b * ⟪y, gradient F (d j) - gradient F (d i)⟫_ℝ
      ≤ a * (bregmanAffineConst F (d j) - bregmanAffineConst F (d i)) +
        b * (bregmanAffineConst F (d j) - bregmanAffineConst F (d i)) :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * (bregmanAffineConst F (d j) - bregmanAffineConst F (d i)) := by ring
    _ = _ := by rw [hab, one_mul]

/-- Every Type-1 Bregman Voronoi cell of a differentiable potential on `E` is closed. -/
theorem isClosed_genVoronoiCellSet_bregmanDivergence {κ : Type*} {F : E → ℝ} {d : κ → E}
    (hd : ∀ c, DifferentiableAt ℝ F (d c)) (i : κ) :
    IsClosed (genVoronoiCellSet (fun u v ↦ bregmanDivergence F u v) d i) := by
  rw [genVoronoiCellSet_bregmanDivergence_eq_iInter_halfspace hd i]
  exact isClosed_iInter fun j ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- Equivalence of canonical tie-breaking `genVoronoiAssign` for Bregman divergence and
power-Voronoi assignment (`prop:affine-reformulation`). -/
theorem genVoronoiAssign_bregmanDivergence_eq_power {K : ℕ} [NeZero K] {F : E → ℝ}
    {d : Fin K → E} (hd : ∀ c, DifferentiableAt ℝ F (d c)) (x : E) :
    genVoronoiAssign (fun u v ↦ bregmanDivergence F u v) d x =
      genVoronoiAssign (fun u c ↦ ‖u - bregmanPowerCenter F c‖ ^ 2 - bregmanPowerWeight F c)
        d x := by
  refine genVoronoiAssign_pos_affine (a := 1) one_pos (b := fun u ↦ F u - ‖u‖ ^ 2)
    (fun u c ↦ ?_) x
  rw [bregmanDivergence_eq_power_voronoi (hd c) u]
  simp only [bregmanPowerCenter_apply, bregmanPowerWeight_apply, bregmanAffineConst_apply,
    one_mul]; ring

end GeneralHilbert

section DecoderCodeMap

variable {𝓩 : Type*} {K N : ℕ}

/-- Decoder hard-code map
$c^\star_{\mathrm{dec}}(z) = \mathrm{arg\,min}_c D_F(d_\theta(z) \Vert d_c)$
(`sec:decoder-codebook`, `prop:affine-reformulation`). -/
noncomputable def decoderCodeMap [NeZero K] (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (dProt : Fin K → EuclideanSpace ℝ (Fin N)) (dMap : 𝓩 → EuclideanSpace ℝ (Fin N)) (z : 𝓩) :
    Fin K :=
  genVoronoiAssign (fun y c ↦ bregmanDivergence F y (dProt c)) (fun c ↦ c) (dMap z)
theorem decoderCodeMap_def [NeZero K] (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (dProt : Fin K → EuclideanSpace ℝ (Fin N)) (dMap : 𝓩 → EuclideanSpace ℝ (Fin N)) :
    decoderCodeMap F dProt dMap = fun z ↦
      genVoronoiAssign (fun y c ↦ bregmanDivergence F y (dProt c)) (fun c ↦ c) (dMap z) := by rfl
@[simp] theorem decoderCodeMap_apply [NeZero K] (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (dProt : Fin K → EuclideanSpace ℝ (Fin N)) (dMap : 𝓩 → EuclideanSpace ℝ (Fin N)) (z : 𝓩) :
    decoderCodeMap F dProt dMap z =
      genVoronoiAssign (fun y c ↦ bregmanDivergence F y (dProt c)) (fun c ↦ c) (dMap z) := by rfl

/-- Measurability of the Bernoulli decoder code map whenever `dMap` is measurable. -/
theorem measurable_decoderCodeMap_bernoulli [MeasurableSpace 𝓩] [NeZero K]
    (dProt : Fin K → EuclideanSpace ℝ (Fin N)) {dMap : 𝓩 → EuclideanSpace ℝ (Fin N)}
    (hdMap : Measurable dMap) :
    Measurable (decoderCodeMap bernoulliNegEntropy dProt dMap) := by
  refine Measurable.comp (measurable_genVoronoiAssign _ _ fun c ↦ Continuous.measurable ?_) hdMap
  simp_rw [bregmanDivergence_def]
  exact (continuous_bernoulliNegEntropy.sub continuous_const).sub
    ((fderiv ℝ bernoulliNegEntropy (dProt c)).continuous.comp
      (continuous_id.sub continuous_const))

/-- Closed-form Bernoulli affine offset: for $d \in (0, 1)^N$,
$a(d) = \langle d, \nabla F(d)\rangle - F(d) = -\sum_k \log(1 - d_k)$. -/
theorem bregmanAffineConst_bernoulliNegEntropy {d : EuclideanSpace ℝ (Fin N)}
    (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) :
    bregmanAffineConst bernoulliNegEntropy d = -∑ k : Fin N, Real.log (1 - d k) := by
  rw [bregmanAffineConst_apply, gradient_bernoulliNegEntropy hd, PiLp.inner_apply,
    bernoulliNegEntropy_apply, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd1 : 1 - d k ≠ 0 := (sub_pos.mpr (hd k).2).ne'
  simp only [bernoulliLogit_apply, RCLike.inner_apply, conj_trivial,
    Real.log_div (hd k).1.ne' hd1]; ring

/-- Power-Voronoi specialization of the Bernoulli decoder code map
(`prop:affine-reformulation`). -/
theorem decoderCodeMap_bernoulli_eq_power [NeZero K]
    {dProt : Fin K → EuclideanSpace ℝ (Fin N)} (hProt : ∀ c k, dProt c k ∈ Set.Ioo (0 : ℝ) 1)
    (dMap : 𝓩 → EuclideanSpace ℝ (Fin N)) (z : 𝓩) :
    decoderCodeMap bernoulliNegEntropy dProt dMap z =
      genVoronoiAssign
        (fun y c ↦ ‖y - bregmanPowerCenter bernoulliNegEntropy (dProt c)‖ ^ 2 -
          bregmanPowerWeight bernoulliNegEntropy (dProt c))
        (fun c ↦ c) (dMap z) := by
  rw [decoderCodeMap_apply]
  refine genVoronoiAssign_pos_affine (a := 1) one_pos
    (b := fun y ↦ bernoulliNegEntropy y - ‖y‖ ^ 2) (fun y c ↦ ?_) (dMap z)
  rw [bregmanDivergence_eq_power_voronoi (differentiableAt_bernoulliNegEntropy (hProt c)) y]
  simp only [bregmanPowerCenter_apply, bregmanPowerWeight_apply, bregmanAffineConst_apply,
    one_mul]; ring

/-- Explicit affine half-space characterization of Bernoulli Type-1 Bregman Voronoi cells
(`prop:affine-reformulation`). -/
theorem isInGenVoronoiCell_bernoulli_iff_affine
    {dProt : Fin K → EuclideanSpace ℝ (Fin N)} (hProt : ∀ c k, dProt c k ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin K) (x : EuclideanSpace ℝ (Fin N)) :
    IsInGenVoronoiCell (fun u v ↦ bregmanDivergence bernoulliNegEntropy u v) dProt i x ↔
      ∀ j : Fin K, ⟪x, bernoulliLogit (dProt j) - bernoulliLogit (dProt i)⟫_ℝ ≤
        (-∑ k : Fin N, Real.log (1 - dProt j k)) -
          (-∑ k : Fin N, Real.log (1 - dProt i k)) := by
  rw [isInGenVoronoiCell_bregmanDivergence_iff_affine
    (fun c ↦ differentiableAt_bernoulliNegEntropy (hProt c)) i x]
  refine forall_congr' fun j ↦ ?_
  rw [gradient_bernoulliNegEntropy (hProt j), gradient_bernoulliNegEntropy (hProt i),
    bregmanAffineConst_bernoulliNegEntropy (hProt j),
    bregmanAffineConst_bernoulliNegEntropy (hProt i)]

end DecoderCodeMap

end AffineReformulation

/-! ### Section 5: Legendre Dual and Dually-Flat Structure (`prop:legendre-dual`) -/

section LegendreDuality

variable {K : ℕ}

/-- Range inclusion: `bernoulliSigmoid θ` has every coordinate strictly inside $(0, 1)$. -/
theorem bernoulliSigmoid_mem_Ioo (θ : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    bernoulliSigmoid θ k ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [bernoulliSigmoid_apply, Set.mem_Ioo]
  have hexp : 0 < Real.exp (-θ k) := Real.exp_pos (-θ k)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Left inverse: $\nabla F^*(\nabla F(d)) = d$ for $d \in (0, 1)^K$ (`prop:legendre-dual`). -/
theorem bernoulliSigmoid_bernoulliLogit {d : EuclideanSpace ℝ (Fin K)}
    (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliSigmoid (bernoulliLogit d) = d := by
  ext k
  have hk0 : 0 < d k := (hd k).1
  have hk1 : 0 < 1 - d k := sub_pos.mpr (hd k).2
  rw [bernoulliSigmoid_apply, bernoulliLogit_apply, Real.exp_neg,
    Real.exp_log (div_pos hk0 hk1), inv_div]
  have : 1 + (1 - d k) / d k = (d k)⁻¹ := by field_simp [hk0.ne']; ring
  rw [this, inv_inv]

/-- Right inverse: $\nabla F(\nabla F^*(\theta)) = \theta$ for all $\theta \in \mathbb{R}^K$
(`prop:legendre-dual`). -/
theorem bernoulliLogit_bernoulliSigmoid (θ : EuclideanSpace ℝ (Fin K)) :
    bernoulliLogit (bernoulliSigmoid θ) = θ := by
  ext k
  have hden : 0 < 1 + Real.exp (-θ k) := by positivity
  have hsub : 1 - (1 + Real.exp (-θ k))⁻¹ = Real.exp (-θ k) / (1 + Real.exp (-θ k)) := by
    field_simp [hden.ne']; ring
  rw [bernoulliLogit_apply, bernoulliSigmoid_apply, hsub]
  have hrat : (1 + Real.exp (-θ k))⁻¹ / (Real.exp (-θ k) / (1 + Real.exp (-θ k))) =
      Real.exp (θ k) := by
    rw [Real.exp_neg]; field_simp [hden.ne', (Real.exp_pos (θ k)).ne']
  rw [hrat, Real.log_exp]

/-- Exact Fréchet gradient of `bernoulliDualPot`: $\nabla F^*(\theta) = \sigma(\theta)$
(`prop:legendre-dual`). -/
theorem hasGradientAt_bernoulliDualPot (θ : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt bernoulliDualPot (bernoulliSigmoid θ) θ := by
  rw [bernoulliDualPot_def, bernoulliSigmoid_def]
  refine hasGradientAt_sum_coord (fun _ t ↦ Real.log (1 + Real.exp t))
    (fun k ↦ (1 + Real.exp (-θ k))⁻¹) θ fun k ↦ ?_
  have hlog := ((hasDerivAt_const (θ k) (1 : ℝ)).fun_add
    (Real.hasDerivAt_exp (θ k))).log (by positivity : 1 + Real.exp (θ k) ≠ 0)
  have heq : (0 + Real.exp (θ k)) / (1 + Real.exp (θ k)) = (1 + Real.exp (-θ k))⁻¹ := by
    rw [zero_add, Real.exp_neg]; field_simp [(Real.exp_pos (θ k)).ne']; ring
  exact heq ▸ hlog

/-- The Bernoulli dual log-partition potential `bernoulliDualPot` is globally differentiable. -/
theorem differentiable_bernoulliDualPot :
    Differentiable ℝ (bernoulliDualPot : EuclideanSpace ℝ (Fin K) → ℝ) :=
  fun θ ↦ (hasGradientAt_bernoulliDualPot θ).differentiableAt

/-- Exact gradient formula `gradient bernoulliDualPot θ = bernoulliSigmoid θ`. -/
theorem gradient_bernoulliDualPot (θ : EuclideanSpace ℝ (Fin K)) :
    gradient bernoulliDualPot θ = bernoulliSigmoid θ :=
  (hasGradientAt_bernoulliDualPot θ).gradient

/-- Coordinatewise gradient `(gradient bernoulliDualPot θ) k = (1 + Real.exp (-θ k))⁻¹`. -/
theorem gradient_bernoulliDualPot_apply (θ : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    (gradient bernoulliDualPot θ) k = (1 + Real.exp (-θ k))⁻¹ := by
  rw [gradient_bernoulliDualPot, bernoulliSigmoid_apply]

/-- Fenchel duality identity on $(0, 1)^K$:
$F(d) + F^*(\mathrm{logit}(d)) = \langle d, \mathrm{logit}(d)\rangle$ (`prop:legendre-dual`). -/
theorem bernoulliNegEntropy_add_bernoulliDualPot_bernoulliLogit
    {d : EuclideanSpace ℝ (Fin K)} (hd : ∀ k, d k ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliNegEntropy d + bernoulliDualPot (bernoulliLogit d) = ⟪d, bernoulliLogit d⟫_ℝ := by
  rw [bernoulliNegEntropy_apply, bernoulliDualPot_apply, PiLp.inner_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd0 : 0 < d k := (hd k).1
  have hd1 : 0 < 1 - d k := sub_pos.mpr (hd k).2
  have hexp : 1 + Real.exp (Real.log (d k / (1 - d k))) = (1 - d k)⁻¹ := by
    rw [Real.exp_log (div_pos hd0 hd1)]; field_simp [hd1.ne']; ring
  simp only [bernoulliLogit_apply, RCLike.inner_apply, conj_trivial]
  rw [hexp, Real.log_inv, Real.log_div hd0.ne' hd1.ne']; ring

/-- Dual Fenchel identity on $\mathbb{R}^K$:
$F(\sigma(\theta)) + F^*(\theta) = \langle \sigma(\theta), \theta\rangle$. -/
theorem bernoulliNegEntropy_bernoulliSigmoid_add_bernoulliDualPot
    (θ : EuclideanSpace ℝ (Fin K)) :
    bernoulliNegEntropy (bernoulliSigmoid θ) + bernoulliDualPot θ =
      ⟪bernoulliSigmoid θ, θ⟫_ℝ := by
  have h := bernoulliNegEntropy_add_bernoulliDualPot_bernoulliLogit (bernoulliSigmoid_mem_Ioo θ)
  rwa [bernoulliLogit_bernoulliSigmoid] at h

/-- **Proposition `prop:legendre-dual` (Bregman divergence Legendre duality)**: for all
$x, y \in (0, 1)^K$, $D_F(x \Vert y) = D_{F^*}(\nabla F(y) \Vert \nabla F(x))$. -/
theorem bregmanDivergence_bernoulliNegEntropy_eq_bernoulliDualPot
    {x y : EuclideanSpace ℝ (Fin K)}
    (hx : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1) (hy : ∀ k, y k ∈ Set.Ioo (0 : ℝ) 1) :
    bregmanDivergence bernoulliNegEntropy x y =
      bregmanDivergence bernoulliDualPot (bernoulliLogit y) (bernoulliLogit x) := by
  have hfx := bernoulliNegEntropy_add_bernoulliDualPot_bernoulliLogit hx
  have hfy := bernoulliNegEntropy_add_bernoulliDualPot_bernoulliLogit hy
  rw [(hasGradientAt_bernoulliNegEntropy hy).hasFDerivAt.bregmanDivergence_eq x,
    (hasGradientAt_bernoulliDualPot (bernoulliLogit x)).hasFDerivAt.bregmanDivergence_eq
      (bernoulliLogit y),
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    bernoulliSigmoid_bernoulliLogit hx, inner_sub_right, inner_sub_right]
  linarith [real_inner_comm (bernoulliLogit y) x, real_inner_comm (bernoulliLogit y) y]

/-- Dual-space formulation:
$D_{F^*}(\theta \Vert \eta) = D_F(\sigma(\eta) \Vert \sigma(\theta))$. -/
theorem bregmanDivergence_bernoulliDualPot_eq_bernoulliNegEntropy
    (θ η : EuclideanSpace ℝ (Fin K)) :
    bregmanDivergence bernoulliDualPot θ η =
      bregmanDivergence bernoulliNegEntropy (bernoulliSigmoid η) (bernoulliSigmoid θ) := by
  have h := bregmanDivergence_bernoulliNegEntropy_eq_bernoulliDualPot
    (bernoulliSigmoid_mem_Ioo η) (bernoulliSigmoid_mem_Ioo θ)
  rw [bernoulliLogit_bernoulliSigmoid, bernoulliLogit_bernoulliSigmoid] at h
  exact h.symm

/-- **Proposition `prop:legendre-dual` / `prop:dually-flat` (Type-1 $\leftrightarrow$ Type-2
Voronoi duality)**. -/
theorem isInGenVoronoiCell_bernoulliNegEntropy_iff_dual {κ : Type*} {N : ℕ}
    {dProt : κ → EuclideanSpace ℝ (Fin N)}
    (hProt : ∀ c k, dProt c k ∈ Set.Ioo (0 : ℝ) 1) (c : κ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1) :
    IsInGenVoronoiCell (fun u v ↦ bregmanDivergence bernoulliNegEntropy u v) dProt c x ↔
      IsInGenVoronoiCell (fun θ η ↦ bregmanDivergence bernoulliDualPot η θ)
        (bernoulliLogit ∘ dProt) c (bernoulliLogit x) := by
  simp only [isInGenVoronoiCell_iff, Function.comp_apply]
  refine forall_congr' fun j ↦ ?_
  rw [bregmanDivergence_bernoulliNegEntropy_eq_bernoulliDualPot hx (hProt c),
    bregmanDivergence_bernoulliNegEntropy_eq_bernoulliDualPot hx (hProt j)]

/-- Symmetric orientation (Type-2 $D_F$ $\leftrightarrow$ Type-1 $D_{F^*}$ Voronoi duality). -/
theorem isInGenVoronoiCell_bernoulliNegEntropy_type2_iff_dual {κ : Type*} {N : ℕ}
    {dProt : κ → EuclideanSpace ℝ (Fin N)}
    (hProt : ∀ c k, dProt c k ∈ Set.Ioo (0 : ℝ) 1) (c : κ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1) :
    IsInGenVoronoiCell (fun u v ↦ bregmanDivergence bernoulliNegEntropy v u) dProt c x ↔
      IsInGenVoronoiCell (fun θ η ↦ bregmanDivergence bernoulliDualPot θ η)
        (bernoulliLogit ∘ dProt) c (bernoulliLogit x) := by
  simp only [isInGenVoronoiCell_iff, Function.comp_apply]
  refine forall_congr' fun j ↦ ?_
  rw [bregmanDivergence_bernoulliNegEntropy_eq_bernoulliDualPot (hProt c) hx,
    bregmanDivergence_bernoulliNegEntropy_eq_bernoulliDualPot (hProt j) hx]

/-- `genVoronoiAssign` equality between Type-1 primal and Type-2 dual Bregman assignments
(`prop:legendre-dual`). -/
theorem genVoronoiAssign_bernoulliNegEntropy_eq_dual {N : ℕ} [NeZero K]
    {dProt : Fin K → EuclideanSpace ℝ (Fin N)}
    (hProt : ∀ c k, dProt c k ∈ Set.Ioo (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1) :
    genVoronoiAssign (fun u v ↦ bregmanDivergence bernoulliNegEntropy u v) dProt x =
      genVoronoiAssign (fun θ η ↦ bregmanDivergence bernoulliDualPot η θ)
        (bernoulliLogit ∘ dProt) (bernoulliLogit x) := by
  set c := genVoronoiAssign (fun θ η ↦ bregmanDivergence bernoulliDualPot η θ)
    (bernoulliLogit ∘ dProt) (bernoulliLogit x)
  have hc := (genVoronoiAssign_eq_iff (fun θ η ↦ bregmanDivergence bernoulliDualPot η θ)
    (bernoulliLogit ∘ dProt) c (bernoulliLogit x)).mp rfl
  refine (genVoronoiAssign_eq_iff (fun u v ↦ bregmanDivergence bernoulliNegEntropy u v)
    dProt c x).mpr ⟨(isInGenVoronoiCell_bernoulliNegEntropy_iff_dual hProt c hx).mpr hc.1,
      fun j hj ↦ ?_⟩
  rw [bregmanDivergence_bernoulliNegEntropy_eq_bernoulliDualPot hx (hProt c),
    bregmanDivergence_bernoulliNegEntropy_eq_bernoulliDualPot hx (hProt j)]
  exact hc.2 j hj

/-- Set-level Legendre-dual Voronoi tessellation identity
$\mathrm{vor}_F'(S) \cap (0, 1)^N = \nabla^{-1} F(\mathrm{vor}_{F^*}(S'))$
(`prop:legendre-dual`, `prop:dually-flat`). -/
theorem genVoronoiCellSet_bernoulli_eq_image_sigmoid {κ : Type*} {N : ℕ}
    {dProt : κ → EuclideanSpace ℝ (Fin N)}
    (hProt : ∀ c k, dProt c k ∈ Set.Ioo (0 : ℝ) 1) (c : κ) :
    genVoronoiCellSet (fun u v ↦ bregmanDivergence bernoulliNegEntropy u v) dProt c ∩
        {u : EuclideanSpace ℝ (Fin N) | ∀ k, u k ∈ Set.Ioo (0 : ℝ) 1} =
      bernoulliSigmoid ''
        genVoronoiCellSet (fun θ η ↦ bregmanDivergence bernoulliDualPot η θ)
          (bernoulliLogit ∘ dProt) c := by
  ext x
  simp only [Set.mem_inter_iff, mem_genVoronoiCellSet_iff, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hcell, hx⟩
    exact ⟨bernoulliLogit x,
      (isInGenVoronoiCell_bernoulliNegEntropy_iff_dual hProt c hx).mp hcell,
      bernoulliSigmoid_bernoulliLogit hx⟩
  · rintro ⟨θ, hcell, rfl⟩
    have hx := bernoulliSigmoid_mem_Ioo θ
    refine ⟨(isInGenVoronoiCell_bernoulliNegEntropy_iff_dual hProt c hx).mpr ?_, hx⟩
    rwa [bernoulliLogit_bernoulliSigmoid]

/-- Concrete `K = 2, N = 2` non-vacuity witness on $(0, 1)^2$ exhibiting distinct Type-1
Bernoulli Bregman Voronoi cells and Legendre-dual cells. -/
theorem exists_nontrivial_bernoulli_bregman_voronoi_witness :
    ∃ (dProt : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x₀ x₁ : EuclideanSpace ℝ (Fin 2)),
      (∀ c k, dProt c k ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ k, x₀ k ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ k, x₁ k ∈ Set.Ioo (0 : ℝ) 1) ∧
      decoderCodeMap bernoulliNegEntropy dProt id x₀ = 0 ∧
      decoderCodeMap bernoulliNegEntropy dProt id x₁ = 1 ∧
      genVoronoiAssign (fun θ η ↦ bregmanDivergence bernoulliDualPot η θ)
        (bernoulliLogit ∘ dProt) (bernoulliLogit x₁) = 1 := by
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[4⁻¹, 4⁻¹]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[3 / 4, 3 / 4]
  let dProt : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![p0, p1]
  have hp0 : ∀ k, p0 k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    fin_cases k <;> simp only [p0] <;> constructor <;> norm_num
  have hp1 : ∀ k, p1 k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    fin_cases k <;> simp only [p1] <;> constructor <;> norm_num
  have hProt : ∀ c k, dProt c k ∈ Set.Ioo (0 : ℝ) 1 := fun c ↦ by
    fin_cases c <;> [exact hp0; exact hp1]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hval : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, (∀ k, b k ∈ Set.Ioo (0 : ℝ) 1) →
      (a = p0 ∧ b = p1 ∨ a = p1 ∧ b = p0) →
      bregmanDivergence bernoulliNegEntropy a b = Real.log 3 := by
    intro a b hb hab
    rw [bregmanDivergence_bernoulliNegEntropy_eq hb, Fin.sum_univ_two]
    have h14 : (1 - (4⁻¹ : ℝ)) = 3 / 4 := by norm_num
    have h34 : (1 - (3 / 4 : ℝ)) = 4⁻¹ := by norm_num
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - Real.log 4 :=
      Real.log_div (by norm_num) (by norm_num)
    have hlog14 : Real.log (4⁻¹ : ℝ) = -Real.log 4 := Real.log_inv 4
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [p0, p1, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h14, h34, hlog34, hlog14]; ring
  have hdec0 : decoderCodeMap bernoulliNegEntropy dProt id p0 = 0 := by
    rw [decoderCodeMap_apply, id_eq]
    refine genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ ?_
    fin_cases j
    · exact absurd rfl hj
    · change bregmanDivergence bernoulliNegEntropy p0 (dProt 0) <
        bregmanDivergence bernoulliNegEntropy p0 (dProt 1)
      rw [show dProt 0 = p0 from rfl, show dProt 1 = p1 from rfl, bregmanDivergence_self,
        hval hp1 (Or.inl ⟨rfl, rfl⟩)]
      exact hlog3
  have hdec1 : decoderCodeMap bernoulliNegEntropy dProt id p1 = 1 := by
    rw [decoderCodeMap_apply, id_eq]
    refine genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ ?_
    fin_cases j
    · change bregmanDivergence bernoulliNegEntropy p1 (dProt 1) <
        bregmanDivergence bernoulliNegEntropy p1 (dProt 0)
      rw [show dProt 1 = p1 from rfl, show dProt 0 = p0 from rfl, bregmanDivergence_self,
        hval hp0 (Or.inr ⟨rfl, rfl⟩)]
      exact hlog3
    · exact absurd rfl hj
  refine ⟨dProt, p0, p1, hProt, hp0, hp1, hdec0, hdec1, ?_⟩
  rw [← genVoronoiAssign_bernoulliNegEntropy_eq_dual hProt hp1]
  exact hdec1

end LegendreDuality

end Papers.arxiv_2605_18846
