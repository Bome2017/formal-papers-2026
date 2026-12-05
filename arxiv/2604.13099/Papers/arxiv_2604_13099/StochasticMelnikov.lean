module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumita Datta, "Melnikov Analysis of
   Deterministic and Stochastic Manifold Splitting in the Kuramoto--Sivashinsky Equation",
   arXiv:2604.13099, https://arxiv.org/abs/2604.13099. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13099.KuramotoSivashinsky
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Basic
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Stochastic Melnikov Analysis and Discrete Approximation for the Kuramoto--Sivashinsky Equation

This module formalizes the stochastic Melnikov analysis for the Kuramoto--Sivashinsky (KS)
equation driven by additive space-time white noise of intensity $D \ge 0$, in Lean with standard
axioms.

## Main declarations

* **Space-Time White Noise on $\mathbb{R} \times \mathbb{R}/L\mathbb{Z}$**:
  `ksSpaceTimeMeasure`, `IsScaledSpaceTimeWhiteNoise`, `isScaledSpaceTimeWhiteNoise_def`,
  `isScaledSpaceTimeWhiteNoise_iff`, `IsScaledSpaceTimeWhiteNoise.isProbabilityMeasure`,
  `IsScaledSpaceTimeWhiteNoise.memLp_two`, `IsScaledSpaceTimeWhiteNoise.covariance_eq`,
  `IsScaledSpaceTimeWhiteNoise.variance_eq`, `not_isScaledSpaceTimeWhiteNoise_const_one`, and
  the canonical `[Nontrivial]` projective-limit realization
  `exists_isScaledSpaceTimeWhiteNoise_nontrivial`.
* **Stochastic Melnikov Process, Mean, Variance, and Stationary Covariance**:
  `adjointSpaceTimeTest`, `stochasticMelnikov`, `adjointL2Energy`,
  `integrable_norm_sq_of_exp_decay`, `memLp_adjointSpaceTimeTest`,
  `stochasticMelnikov_hasGaussianLaw`, `stochasticMelnikov_isGaussianProcess`,
  `stochasticMelnikov_mean_zero`, `stochasticMelnikov_second_moment_eq`,
  `stochasticMelnikov_variance_eq`, `stochasticMelnikov_covariance_eq`, and
  `stochasticMelnikov_covariance_shift`.
* **Gaussian Law, Probability Density, RMS Scaling, and Probability-1 Splitting**:
  `stochasticMelnikov_hasLaw`, `stochasticMelnikov_map_eq_withDensity`,
  `stochasticMelnikov_pdfReal_eq`, `stochasticMelnikov_rms_eq`, `adjointL2Energy_pos_of_ne_zero`,
  `stochasticMelnikov_ne_zero_ae`, and `stochasticMelnikov_ne_zero_measure_eq_one`.
* **Discrete Stochastic Melnikov Approximation and Riemann-Sum Convergence**:
  `discreteStochasticMelnikov`, `discreteStochasticMelnikov_mean_zero`,
  `discreteStochasticMelnikov_second_moment_eq`, `discreteStochasticMelnikov_variance_eq`,
  `tendsto_riemannSum_of_exp_decay`, and `tendsto_riemannSum_variance`.
* **Joint Non-Vacuity Witness ($L = 22$, $D = 0.02$)**:
  `table5WaveAdjoint`, `continuous_table5WaveAdjoint`, `periodic_table5WaveAdjoint`,
  `table5_stochastic_melnikov_witness`, and `table5_riemannSum_variance_tendsto`.

## Source correspondence

* Section 4 (setup) of `KS-F11.tex`:
  `ksSpaceTimeMeasure`, `IsScaledSpaceTimeWhiteNoise`, and
  `exists_isScaledSpaceTimeWhiteNoise_nontrivial`.
* Section 4.1 (Random Melnikov functional) and Section 4.2 (Mean and variance):
  `adjointSpaceTimeTest`, `stochasticMelnikov`, `adjointL2Energy`, `memLp_adjointSpaceTimeTest`,
  `stochasticMelnikov_mean_zero`, `stochasticMelnikov_variance_eq`, and
  `stochasticMelnikov_covariance_eq`.
* Section 4.3 (Probability of manifold splitting):
  `stochasticMelnikov_hasLaw`, `stochasticMelnikov_map_eq_withDensity`,
  `stochasticMelnikov_pdfReal_eq`, `stochasticMelnikov_rms_eq`, `stochasticMelnikov_ne_zero_ae`,
  and `stochasticMelnikov_ne_zero_measure_eq_one`.
* Section 5.5 (Stochastic case):
  `discreteStochasticMelnikov`, `discreteStochasticMelnikov_mean_zero`,
  `discreteStochasticMelnikov_variance_eq`, `tendsto_riemannSum_of_exp_decay`, and
  `tendsto_riemannSum_variance`.
* Section 6, Table 1 and Table 5 ($L = 22$, $D = 0.02$):
  `table5WaveAdjoint`, `table5_stochastic_melnikov_witness`, and
  `table5_riemannSum_variance_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_13099

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Space-Time White Noise on $\mathbb{R} \times \mathbb{R}/L\mathbb{Z}$ -/

section SpaceTimeWhiteNoise

/-- Space-time product measure $\mathrm{d}t \otimes \mathrm{d}x$ on
$\mathbb{R} \times \mathbb{R}/L\mathbb{Z}$. -/
def ksSpaceTimeMeasure (L : ℝ) [Fact (0 < L)] : Measure (ℝ × AddCircle L) :=
  (volume : Measure ℝ).prod (volume : Measure (AddCircle L))

/-- Definitional unfolding of `ksSpaceTimeMeasure`. -/
theorem ksSpaceTimeMeasure_def (L : ℝ) [Fact (0 < L)] :
    ksSpaceTimeMeasure L = (volume : Measure ℝ).prod (volume : Measure (AddCircle L)) :=
  rfl

/-- The space-time product measure `ksSpaceTimeMeasure L` is $\sigma$-finite. -/
instance instSigmaFiniteKsSpaceTimeMeasure (L : ℝ) [Fact (0 < L)] :
    SigmaFinite (ksSpaceTimeMeasure L) :=
  inferInstanceAs
    (SigmaFinite ((volume : Measure ℝ).prod (volume : Measure (AddCircle L))))

/-- Centered Gaussian space-time white noise on $L^2(\mathbb{R} \times \mathbb{R}/L\mathbb{Z})$
with noise intensity `D ≥ 0` over a probability space `(Ω, μ)`, satisfying
$\mathbb{E}[W(\varphi_1) W(\varphi_2)] = D \int \varphi_1 \varphi_2$. -/
structure IsScaledSpaceTimeWhiteNoise (L : ℝ) [Fact (0 < L)] (D : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : (ℝ × AddCircle L → ℝ) → Ω → ℝ) : Prop where
  /-- Nonnegativity of the noise intensity `D`. -/
  noiseIntensity_nonneg : 0 ≤ D
  /-- Joint Gaussianity of `W`. -/
  isGaussianProcess : IsGaussianProcess W μ
  /-- Vanishing at $0$ almost surely. -/
  map_zero : W 0 =ᵐ[μ] 0
  /-- Almost-sure additivity on $L^2(\mathbb{R} \times \mathbb{R}/L\mathbb{Z})$. -/
  map_add : ∀ φ₁ φ₂, MemLp φ₁ 2 (ksSpaceTimeMeasure L) →
    MemLp φ₂ 2 (ksSpaceTimeMeasure L) → W (φ₁ + φ₂) =ᵐ[μ] W φ₁ + W φ₂
  /-- Almost-sure scalar homogeneity on $L^2(\mathbb{R} \times \mathbb{R}/L\mathbb{Z})$. -/
  map_smul : ∀ (c : ℝ) φ, MemLp φ 2 (ksSpaceTimeMeasure L) → W (c • φ) =ᵐ[μ] c • W φ
  /-- Zero expectation on $L^2(\mathbb{R} \times \mathbb{R}/L\mathbb{Z})$. -/
  integral_eq_zero : ∀ φ, MemLp φ 2 (ksSpaceTimeMeasure L) → ∫ ω, W φ ω ∂μ = 0
  /-- Scaled $L^2(\mathbb{R} \times \mathbb{R}/L\mathbb{Z})$ covariance isometry. -/
  integral_mul_eq : ∀ φ₁ φ₂, MemLp φ₁ 2 (ksSpaceTimeMeasure L) →
    MemLp φ₂ 2 (ksSpaceTimeMeasure L) →
    ∫ ω, W φ₁ ω * W φ₂ ω ∂μ = D * ∫ z, φ₁ z * φ₂ z ∂ksSpaceTimeMeasure L

/-- Equivalence characterization of `IsScaledSpaceTimeWhiteNoise`. -/
theorem isScaledSpaceTimeWhiteNoise_iff (L : ℝ) [Fact (0 < L)] (D : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : (ℝ × AddCircle L → ℝ) → Ω → ℝ) :
    IsScaledSpaceTimeWhiteNoise L D μ W ↔
      0 ≤ D ∧ IsGaussianProcess W μ ∧ W 0 =ᵐ[μ] 0 ∧
        (∀ φ₁ φ₂, MemLp φ₁ 2 (ksSpaceTimeMeasure L) →
          MemLp φ₂ 2 (ksSpaceTimeMeasure L) → W (φ₁ + φ₂) =ᵐ[μ] W φ₁ + W φ₂) ∧
        (∀ (c : ℝ) φ, MemLp φ 2 (ksSpaceTimeMeasure L) → W (c • φ) =ᵐ[μ] c • W φ) ∧
        (∀ φ, MemLp φ 2 (ksSpaceTimeMeasure L) → ∫ ω, W φ ω ∂μ = 0) ∧
        (∀ φ₁ φ₂, MemLp φ₁ 2 (ksSpaceTimeMeasure L) →
          MemLp φ₂ 2 (ksSpaceTimeMeasure L) →
          ∫ ω, W φ₁ ω * W φ₂ ω ∂μ = D * ∫ z, φ₁ z * φ₂ z ∂ksSpaceTimeMeasure L) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Definitional expansion of `IsScaledSpaceTimeWhiteNoise`. -/
theorem isScaledSpaceTimeWhiteNoise_def (L : ℝ) [Fact (0 < L)] (D : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : (ℝ × AddCircle L → ℝ) → Ω → ℝ) :
    IsScaledSpaceTimeWhiteNoise L D μ W =
      (0 ≤ D ∧ IsGaussianProcess W μ ∧ W 0 =ᵐ[μ] 0 ∧
        (∀ φ₁ φ₂, MemLp φ₁ 2 (ksSpaceTimeMeasure L) →
          MemLp φ₂ 2 (ksSpaceTimeMeasure L) → W (φ₁ + φ₂) =ᵐ[μ] W φ₁ + W φ₂) ∧
        (∀ (c : ℝ) φ, MemLp φ 2 (ksSpaceTimeMeasure L) → W (c • φ) =ᵐ[μ] c • W φ) ∧
        (∀ φ, MemLp φ 2 (ksSpaceTimeMeasure L) → ∫ ω, W φ ω ∂μ = 0) ∧
        (∀ φ₁ φ₂, MemLp φ₁ 2 (ksSpaceTimeMeasure L) →
          MemLp φ₂ 2 (ksSpaceTimeMeasure L) →
          ∫ ω, W φ₁ ω * W φ₂ ω ∂μ = D * ∫ z, φ₁ z * φ₂ z ∂ksSpaceTimeMeasure L)) :=
  propext (isScaledSpaceTimeWhiteNoise_iff L D μ W)

/-- The underlying measure `μ` of a scaled space-time white noise is a probability measure. -/
lemma IsScaledSpaceTimeWhiteNoise.isProbabilityMeasure {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) : IsProbabilityMeasure μ :=
  hW.isGaussianProcess.isProbabilityMeasure

/-- Every evaluation `W φ` belongs to $L^2(\mu)$. -/
lemma IsScaledSpaceTimeWhiteNoise.memLp_two {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) (φ : ℝ × AddCircle L → ℝ) :
    MemLp (W φ) 2 μ :=
  (hW.isGaussianProcess.hasGaussianLaw_eval φ).memLp_two

/-- Scaled covariance isometry
$\mathrm{Cov}(W(\varphi_1), W(\varphi_2)) = D \int \varphi_1 \varphi_2$. -/
theorem IsScaledSpaceTimeWhiteNoise.covariance_eq {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) {φ₁ φ₂ : ℝ × AddCircle L → ℝ}
    (h₁ : MemLp φ₁ 2 (ksSpaceTimeMeasure L)) (h₂ : MemLp φ₂ 2 (ksSpaceTimeMeasure L)) :
    cov[W φ₁, W φ₂; μ] = D * ∫ z, φ₁ z * φ₂ z ∂ksSpaceTimeMeasure L := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  rw [covariance_eq_sub (hW.memLp_two φ₁) (hW.memLp_two φ₂), hW.integral_eq_zero φ₁ h₁,
    zero_mul, sub_zero]
  simpa [Pi.mul_apply] using hW.integral_mul_eq φ₁ φ₂ h₁ h₂

/-- Scaled variance identity $\mathrm{Var}(W(\varphi)) = D \int \varphi^2$. -/
theorem IsScaledSpaceTimeWhiteNoise.variance_eq {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) {φ : ℝ × AddCircle L → ℝ}
    (hφ : MemLp φ 2 (ksSpaceTimeMeasure L)) :
    Var[W φ; μ] = D * ∫ z, φ z ^ 2 ∂ksSpaceTimeMeasure L := by
  rw [← covariance_self (hW.memLp_two φ).aemeasurable, hW.covariance_eq hφ hφ]
  simp_rw [sq]

/-- Almost-everywhere noise invariance of `IsScaledSpaceTimeWhiteNoise`. -/
theorem IsScaledSpaceTimeWhiteNoise.congr_noise {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W₁ W₂ : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : ∀ φ, W₁ φ =ᵐ[μ] W₂ φ) (h : IsScaledSpaceTimeWhiteNoise L D μ W₁) :
    IsScaledSpaceTimeWhiteNoise L D μ W₂ where
  noiseIntensity_nonneg := h.noiseIntensity_nonneg
  isGaussianProcess := h.isGaussianProcess.congr hW
  map_zero := (hW 0).symm.trans h.map_zero
  map_add φ₁ φ₂ h₁ h₂ := (hW _).symm.trans ((h.map_add φ₁ φ₂ h₁ h₂).trans ((hW φ₁).add (hW φ₂)))
  map_smul c φ hφ := (hW _).symm.trans ((h.map_smul c φ hφ).trans ((hW φ).const_smul c))
  integral_eq_zero φ hφ := (integral_congr_ae (hW φ).symm).trans (h.integral_eq_zero φ hφ)
  integral_mul_eq φ₁ φ₂ h₁ h₂ :=
    (integral_congr_ae ((hW φ₁).symm.mul (hW φ₂).symm)).trans (h.integral_mul_eq φ₁ φ₂ h₁ h₂)

/-- Non-tautology witness: the constant-`1` functional fails `IsScaledSpaceTimeWhiteNoise`. -/
theorem not_isScaledSpaceTimeWhiteNoise_const_one {Ω : Type*} [MeasurableSpace Ω]
    (L : ℝ) [Fact (0 < L)] (D : ℝ) (μ : Measure Ω) :
    ¬ IsScaledSpaceTimeWhiteNoise L D μ (fun _ _ ↦ (1 : ℝ)) := by
  intro hW
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hint : ∫ _ : Ω, (1 : ℝ) ∂μ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae hW.map_zero
  simp at hint

/-- Sharpness witness: negative noise intensity `D < 0` cannot realize scaled white noise. -/
theorem not_isScaledSpaceTimeWhiteNoise_of_neg {Ω : Type*} [MeasurableSpace Ω]
    (L : ℝ) [Fact (0 < L)] {D : ℝ} (hD : D < 0) (μ : Measure Ω)
    (W : (ℝ × AddCircle L → ℝ) → Ω → ℝ) :
    ¬ IsScaledSpaceTimeWhiteNoise L D μ W :=
  fun hW ↦ not_le_of_gt hD hW.noiseIntensity_nonneg

/-- **Canonical `[Nontrivial]` Realization**: for any domain length `L > 0` and intensity `D ≥ 0`,
scaled space-time white noise on $\mathbb{R} \times \mathbb{R}/L\mathbb{Z}$ exists on the
canonical Gaussian path space `Lp ℝ 2 (ksSpaceTimeMeasure L) → ℝ` via `gaussianProcessLaw`. -/
theorem exists_isScaledSpaceTimeWhiteNoise_nontrivial (L : ℝ) [Fact (0 < L)]
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (W : (ℝ × AddCircle L → ℝ) → Ω → ℝ), IsScaledSpaceTimeWhiteNoise L D μ W := by
  classical
  let H := Lp ℝ 2 (ksSpaceTimeMeasure L)
  let K : H → H → ℝ := fun u v ↦ inner ℝ (Real.sqrt D • u) (Real.sqrt D • v)
  have hK_eq : ∀ u v : H, K u v = D * inner ℝ u v := fun u v ↦ by
    dsimp only [K]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hD]
  have hK : IsCovarianceKernel K := isCovarianceKernel_inner (fun u : H ↦ Real.sqrt D • u)
  let μ : Measure (H → ℝ) := gaussianProcessLaw (0 : H → ℝ) K hK
  let toL2 : (ℝ × AddCircle L → ℝ) → H := fun φ ↦
    if h : MemLp φ 2 (ksSpaceTimeMeasure L) then h.toLp φ else 0
  let W : (ℝ × AddCircle L → ℝ) → (H → ℝ) → ℝ := fun φ ω ↦ ω (toL2 φ)
  have hgp : IsGaussianProcess W μ :=
    (isGaussianProcess_eval_gaussianProcessLaw (0 : H → ℝ) K hK).comp_right toL2
  have hmean : ∀ u : H, ∫ ω, ω u ∂μ = 0 := fun u ↦ integral_eval_gaussianProcessLaw 0 K hK u
  have hlp : ∀ a : H, MemLp (fun ω : H → ℝ ↦ ω a) 2 μ := fun a ↦
    ((isGaussianProcess_eval_gaussianProcessLaw 0 K hK).hasGaussianLaw_eval a).memLp_two
  have hmul : ∀ u v : H, ∫ ω, ω u * ω v ∂μ = D * inner ℝ u v := fun u v ↦ by
    have hcov := covariance_eq_sub (hlp u) (hlp v)
    rw [hmean u, zero_mul, sub_zero, covariance_eval_gaussianProcessLaw 0 K hK u v] at hcov
    simpa [Pi.mul_apply, hK_eq] using hcov.symm
  have hi : ∀ a b : H, Integrable (fun ω : H → ℝ ↦ ω a * ω b) μ := fun a b ↦
    (hlp a).integrable_mul (hlp b)
  have hsum_sq : ∀ {n : ℕ} (c : Fin n → ℝ) (u : Fin n → H),
      ∫ ω, (∑ i : Fin n, c i * ω (u i)) ^ 2 ∂μ =
        D * (∑ i : Fin n, ∑ j : Fin n, c i * c j * inner ℝ (u i) (u j)) := by
    intro n c u
    have hexp : ∀ ω : H → ℝ, (∑ i, c i * ω (u i)) ^ 2 =
        ∑ i, ∑ j, (c i * c j) * (ω (u i) * ω (u j)) := fun ω ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    have hinner_sum : (∑ i : Fin n, ∫ ω, ∑ j : Fin n, (c i * c j) * (ω (u i) * ω (u j)) ∂μ) =
        ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * (D * inner ℝ (u i) (u j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hmul]
    rw [hinner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hzero_sq : ∀ {f : (H → ℝ) → ℝ}, MemLp f 2 μ → (∫ ω, f ω ^ 2 ∂μ = 0) → f =ᵐ[μ] 0 :=
    fun hf h0 ↦ by
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).mp h0
      filter_upwards [hae] with ω hω
      exact sq_eq_zero_iff.mp hω
  have htoL2 : ∀ {φ} (h : MemLp φ 2 (ksSpaceTimeMeasure L)), toL2 φ = h.toLp φ :=
    fun h ↦ by simp only [toL2, h, ↓reduceDIte]
  refine ⟨H → ℝ,
    Function.Surjective.nontrivial (f := fun ω : H → ℝ ↦ ω 0) fun r ↦ ⟨fun _ ↦ r, rfl⟩,
    inferInstance, μ, W, ⟨hD, hgp, ?_, ?_, ?_, fun φ _ ↦ hmean (toL2 φ), fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩⟩
  · have h0 : toL2 0 = 0 := by
      rw [htoL2 MemLp.zero]
      exact Lp.ext (MemLp.coeFn_toLp MemLp.zero |>.trans (Lp.coeFn_zero ℝ 2 _).symm)
    exact hzero_sq (hlp _) (by simp [W, h0, sq, hmul])
  · intro φ₁ φ₂ h₁ h₂
    have hadd : toL2 (φ₁ + φ₂) = toL2 φ₁ + toL2 φ₂ := by
      rw [htoL2 (h₁.add h₂), htoL2 h₁, htoL2 h₂]
      exact MemLp.toLp_add h₁ h₂
    have hzero := hzero_sq ((hlp (toL2 (φ₁ + φ₂))).sub ((hlp (toL2 φ₁)).add (hlp (toL2 φ₂)))) (by
      let u := toL2 φ₁
      let v := toL2 φ₂
      let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else -1
      let p : Fin 3 → H := fun i ↦ if i = 0 then u + v else if i = 1 then u else v
      have hfn : (fun ω : H → ℝ ↦ (ω (toL2 (φ₁ + φ₂)) - (ω (toL2 φ₁) + ω (toL2 φ₂))) ^ 2) =
          fun ω ↦ (∑ i : Fin 3, c i * ω (p i)) ^ 2 := funext fun ω ↦ by
        simp only [hadd, Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false]
        ring
      change ∫ ω, (ω (toL2 (φ₁ + φ₂)) - (ω (toL2 φ₁) + ω (toL2 φ₂))) ^ 2 ∂μ = 0
      rw [hfn, hsum_sq c p]
      simp only [Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false,
        inner_add_left, inner_add_right, real_inner_comm v u]
      ring)
    filter_upwards [hzero] with ω hω
    exact sub_eq_zero.mp hω
  · intro c φ hφ
    have hsm : toL2 (c • φ) = c • toL2 φ := by
      rw [htoL2 (hφ.const_smul c), htoL2 hφ]
      exact MemLp.toLp_const_smul c hφ
    have hzero := hzero_sq ((hlp (toL2 (c • φ))).sub ((hlp (toL2 φ)).const_mul c)) (by
      let u := toL2 φ
      let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -c
      let p : Fin 2 → H := fun i ↦ if i = 0 then c • u else u
      have hfn : (fun ω : H → ℝ ↦ (ω (toL2 (c • φ)) - c * ω (toL2 φ)) ^ 2) =
          fun ω ↦ (∑ i : Fin 2, a i * ω (p i)) ^ 2 := funext fun ω ↦ by
        simp only [hsm, Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false]
        ring
      change ∫ ω, (ω (toL2 (c • φ)) - c * ω (toL2 φ)) ^ 2 ∂μ = 0
      rw [hfn, hsum_sq a p]
      simp only [Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring)
    filter_upwards [hzero] with ω hω
    exact sub_eq_zero.mp hω
  · rw [show (fun ω ↦ W φ₁ ω * W φ₂ ω) = fun ω ↦ ω (toL2 φ₁) * ω (toL2 φ₂) from rfl,
      hmul, htoL2 h₁, htoL2 h₂, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with z hz₁ hz₂
    simp [hz₁, hz₂, mul_comm]

end SpaceTimeWhiteNoise

/-! ### 2. Stochastic Melnikov Process, Mean, Variance, and Stationary Covariance -/

section StochasticMelnikovMoments

/-- Space-time test function `(t, x) ↦ ψ_fn (t - t₀) x` on
$\mathbb{R} \times \mathbb{R}/L\mathbb{Z}$ representing the adjoint test field shifted by `t₀`. -/
def adjointSpaceTimeTest (L : ℝ) (ψ_fn : ℝ → ℝ → ℝ)
    (hper : ∀ t, Function.Periodic (ψ_fn t) L) (t₀ : ℝ) : ℝ × AddCircle L → ℝ :=
  fun p ↦ periodicToCircle L (ψ_fn (p.1 - t₀)) (hper (p.1 - t₀)) p.2

/-- Definitional unfolding of `adjointSpaceTimeTest`. -/
theorem adjointSpaceTimeTest_def (L : ℝ) (ψ_fn : ℝ → ℝ → ℝ)
    (hper : ∀ t, Function.Periodic (ψ_fn t) L) (t₀ : ℝ) :
    adjointSpaceTimeTest L ψ_fn hper t₀ =
      fun p ↦ periodicToCircle L (ψ_fn (p.1 - t₀)) (hper (p.1 - t₀)) p.2 :=
  rfl

/-- Pointwise evaluation of `adjointSpaceTimeTest` on lifted coordinates `(t, x)`. -/
@[simp, grind =]
theorem adjointSpaceTimeTest_apply (L : ℝ) (ψ_fn : ℝ → ℝ → ℝ)
    (hper : ∀ t, Function.Periodic (ψ_fn t) L) (t₀ t x : ℝ) :
    adjointSpaceTimeTest L ψ_fn hper t₀ (t, (x : AddCircle L)) = ψ_fn (t - t₀) x :=
  rfl

/-- The stochastic Melnikov process $M(t_0) = W(\psi(\cdot - t_0, \cdot))$ induced by a
space-time white noise `W` along an `L`-periodic adjoint family `ψ_fn`. -/
def stochasticMelnikov {L : ℝ} {Ω : Type*} (W : (ℝ × AddCircle L → ℝ) → Ω → ℝ)
    (ψ_fn : ℝ → ℝ → ℝ) (hper : ∀ t, Function.Periodic (ψ_fn t) L) (t₀ : ℝ) : Ω → ℝ :=
  W (adjointSpaceTimeTest L ψ_fn hper t₀)

/-- Definitional unfolding of `stochasticMelnikov`. -/
theorem stochasticMelnikov_def {L : ℝ} {Ω : Type*} (W : (ℝ × AddCircle L → ℝ) → Ω → ℝ)
    (ψ_fn : ℝ → ℝ → ℝ) (hper : ∀ t, Function.Periodic (ψ_fn t) L) (t₀ : ℝ) :
    stochasticMelnikov W ψ_fn hper t₀ = W (adjointSpaceTimeTest L ψ_fn hper t₀) :=
  rfl

/-- Evaluation of `stochasticMelnikov` at sample `ω`. -/
@[simp, grind =]
theorem stochasticMelnikov_apply {L : ℝ} {Ω : Type*} (W : (ℝ × AddCircle L → ℝ) → Ω → ℝ)
    (ψ_fn : ℝ → ℝ → ℝ) (hper : ∀ t, Function.Periodic (ψ_fn t) L) (t₀ : ℝ) (ω : Ω) :
    stochasticMelnikov W ψ_fn hper t₀ ω = W (adjointSpaceTimeTest L ψ_fn hper t₀) ω :=
  rfl

/-- Total $L^2(\mathbb{R}; L^2_{\mathrm{per}}([0, L]))$ energy
$\int_{-\infty}^{\infty} \|\psi(t)\|_{L^2}^2\,dt$ of the adjoint curve. -/
def adjointL2Energy (L : ℝ) [Fact (0 < L)] (ψ_fn : ℝ → ℝ → ℝ)
    (hcont : ∀ t, Continuous (ψ_fn t)) (hper : ∀ t, Function.Periodic (ψ_fn t) L) : ℝ :=
  ∫ t : ℝ, ‖toKSHilbert L (ψ_fn t) (hcont t) (hper t)‖ ^ 2

/-- Definitional unfolding of `adjointL2Energy`. -/
theorem adjointL2Energy_def (L : ℝ) [Fact (0 < L)] (ψ_fn : ℝ → ℝ → ℝ)
    (hcont : ∀ t, Continuous (ψ_fn t)) (hper : ∀ t, Function.Periodic (ψ_fn t) L) :
    adjointL2Energy L ψ_fn hcont hper =
      ∫ t : ℝ, ‖toKSHilbert L (ψ_fn t) (hcont t) (hper t)‖ ^ 2 :=
  rfl

/-- `adjointL2Energy` is always nonnegative. -/
theorem adjointL2Energy_nonneg (L : ℝ) [Fact (0 < L)] (ψ_fn : ℝ → ℝ → ℝ)
    (hcont : ∀ t, Continuous (ψ_fn t)) (hper : ∀ t, Function.Periodic (ψ_fn t) L) :
    0 ≤ adjointL2Energy L ψ_fn hcont hper :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma continuous_adjointSpaceTimeTest (L : ℝ) (ψ_fn : ℝ → ℝ → ℝ)
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L) (t₀ : ℝ) :
    Continuous (adjointSpaceTimeTest L ψ_fn hper t₀) := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → AddCircle L)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [hq.isQuotientMap.continuous_iff]
  have hcomp : adjointSpaceTimeTest L ψ_fn hper t₀ ∘
      Prod.map (id : ℝ → ℝ) ((↑) : ℝ → AddCircle L) =
      fun p : ℝ × ℝ ↦ Function.uncurry ψ_fn (p.1 - t₀, p.2) := by
    ext ⟨t, x⟩
    exact adjointSpaceTimeTest_apply L ψ_fn hper t₀ t x
  rw [hcomp]
  exact hjoint.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)

private lemma continuous_norm_sq_toKSHilbert (L : ℝ) [Fact (0 < L)] {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L) :
    Continuous (fun t ↦ ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2) := by
  have heq : (fun t ↦ ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2) =
      fun t ↦ ∫ x in (0 : ℝ)..L, ψ_fn t x * ψ_fn t x := by
    ext t
    rw [← real_inner_self_eq_norm_sq, inner_toKSHilbert_eq_integral]
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (hjoint.mul hjoint) 0 L

private lemma integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ Real.exp (-α * |t|)) := by
  have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * |t|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp [abs_of_pos ht]
  have hneg : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * |t|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hα 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    simp [abs_of_nonpos ht]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- Exponential $L^2$-decay along the homoclinic orbit implies integrability of
$t \mapsto \|\psi(t)\|_{L^2}^2$ over $\mathbb{R}$. -/
theorem integrable_norm_sq_of_exp_decay (L : ℝ) [Fact (0 < L)] {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hdecay : ∀ t, ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ≤
      C * Real.exp (-α * |t|)) :
    Integrable (fun t ↦ ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2) := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2) volume :=
    (continuous_norm_sq_toKSHilbert L hjoint hper).aestronglyMeasurable
  have hdom : Integrable (fun t : ℝ ↦ C ^ 2 * Real.exp (-(2 * α) * |t|)) :=
    (integrable_exp_neg_mul_abs (mul_pos zero_lt_two hα)).const_mul (C ^ 2)
  refine hdom.mono hmeas (.of_forall fun t ↦ ?_)
  have hbound : ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2 ≤
      C ^ 2 * Real.exp (-(2 * α) * |t|) := by
    calc
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2
          ≤ (C * Real.exp (-α * |t|)) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t)
          (hper t)), mul_nonneg hC (Real.exp_pos (-α * |t|)).le]) (hdecay t)
      _ = C ^ 2 * (Real.exp (-α * |t|)) ^ 2 := by ring
      _ = C ^ 2 * Real.exp (-(2 * α) * |t|) := by
        rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg C) (Real.exp_pos _).le)]
  exact hbound

private lemma integral_circle_adjoint_prod (L : ℝ) [Fact (0 < L)] {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L) (t₀ t₁ t : ℝ) :
    (∫ x : AddCircle L,
      adjointSpaceTimeTest L ψ_fn hper t₀ (t, x) *
        adjointSpaceTimeTest L ψ_fn hper t₁ (t, x)) =
      ⟪toKSHilbert L (ψ_fn (t - t₀)) (hjoint.uncurry_left (t - t₀)) (hper (t - t₀)),
        toKSHilbert L (ψ_fn (t - t₁)) (hjoint.uncurry_left (t - t₁)) (hper (t - t₁))⟫_ℝ := by
  rw [← AddCircle.intervalIntegral_preimage L 0, zero_add]
  have hcongr : ∫ x in (0 : ℝ)..L,
      adjointSpaceTimeTest L ψ_fn hper t₀ (t, (x : AddCircle L)) *
        adjointSpaceTimeTest L ψ_fn hper t₁ (t, (x : AddCircle L)) =
      ∫ x in (0 : ℝ)..L, ψ_fn (t - t₀) x * ψ_fn (t - t₁) x :=
    intervalIntegral.integral_congr fun x _ ↦ by simp only [adjointSpaceTimeTest_apply]
  rw [hcongr, ← inner_toKSHilbert_eq_integral]

/-- Every shifted adjoint test field `adjointSpaceTimeTest L ψ_fn hper t₀` belongs to
$L^2(\mathbb{R} \times \mathbb{R}/L\mathbb{Z})$, and its squared $L^2$ norm equals
`adjointL2Energy`. -/
theorem memLp_adjointSpaceTimeTest (L : ℝ) [Fact (0 < L)] {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (t₀ : ℝ) :
    MemLp (adjointSpaceTimeTest L ψ_fn hper t₀) 2 (ksSpaceTimeMeasure L) ∧
      ∫ z, (adjointSpaceTimeTest L ψ_fn hper t₀ z) ^ 2 ∂ksSpaceTimeMeasure L =
        adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper := by
  let φ := adjointSpaceTimeTest L ψ_fn hper t₀
  have hφ_cont : Continuous φ := continuous_adjointSpaceTimeTest L ψ_fn hjoint hper t₀
  have hsq_meas : AEStronglyMeasurable (fun z ↦ φ z ^ 2) (ksSpaceTimeMeasure L) :=
    (hφ_cont.pow 2).aestronglyMeasurable
  have hslice_int : ∀ t : ℝ, Integrable (fun x : AddCircle L ↦ φ (t, x) ^ 2) volume := fun t ↦
    ((hφ_cont.comp (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hslice_val : ∀ t : ℝ,
      ∫ x : AddCircle L, ‖φ (t, x) ^ 2‖ =
        ‖toKSHilbert L (ψ_fn (t - t₀)) (hjoint.uncurry_left (t - t₀)) (hper (t - t₀))‖ ^ 2 :=
    fun t ↦ by
      have hnorm : (fun x : AddCircle L ↦ ‖φ (t, x) ^ 2‖) = fun x ↦ φ (t, x) * φ (t, x) := by
        ext x; rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      rw [hnorm, integral_circle_adjoint_prod L hjoint hper t₀ t₀ t, real_inner_self_eq_norm_sq]
  have houter_int : Integrable (fun t : ℝ ↦ ∫ x : AddCircle L, ‖φ (t, x) ^ 2‖) volume := by
    simp_rw [hslice_val]
    exact hint.comp_sub_right t₀
  have hsq_int : Integrable (fun z ↦ φ z ^ 2) (ksSpaceTimeMeasure L) := by
    rw [ksSpaceTimeMeasure_def, integrable_prod_iff hsq_meas]
    exact ⟨.of_forall hslice_int, houter_int⟩
  have hmem : MemLp φ 2 (ksSpaceTimeMeasure L) :=
    (memLp_two_iff_integrable_sq hφ_cont.aestronglyMeasurable).mpr hsq_int
  have hval : ∫ z, φ z ^ 2 ∂ksSpaceTimeMeasure L =
      adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper := by
    rw [ksSpaceTimeMeasure_def, integral_prod _ hsq_int]
    have hslice_eq : ∀ t : ℝ,
        ∫ x : AddCircle L, φ (t, x) ^ 2 =
          ‖toKSHilbert L (ψ_fn (t - t₀)) (hjoint.uncurry_left (t - t₀)) (hper (t - t₀))‖ ^ 2 :=
      fun t ↦ by
        have hsq' : (fun x : AddCircle L ↦ φ (t, x) ^ 2) = fun x ↦ φ (t, x) * φ (t, x) := by
          ext x; exact sq _
        rw [hsq', integral_circle_adjoint_prod L hjoint hper t₀ t₀ t, real_inner_self_eq_norm_sq]
    simp_rw [hslice_eq]
    rw [integral_sub_right_eq_self
      (fun s ↦ ‖toKSHilbert L (ψ_fn s) (hjoint.uncurry_left s) (hper s)‖ ^ 2) t₀,
      adjointL2Energy_def]
  exact ⟨hmem, hval⟩

/-- At every shift `t₀`, `stochasticMelnikov W ψ_fn hper t₀` has a Gaussian law. -/
theorem stochasticMelnikov_hasGaussianLaw {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W)
    (ψ_fn : ℝ → ℝ → ℝ) (hper : ∀ t, Function.Periodic (ψ_fn t) L) (t₀ : ℝ) :
    HasGaussianLaw (stochasticMelnikov W ψ_fn hper t₀) μ :=
  hW.isGaussianProcess.hasGaussianLaw_eval (adjointSpaceTimeTest L ψ_fn hper t₀)

/-- The process `t₀ ↦ stochasticMelnikov W ψ_fn hper t₀` is a Gaussian stochastic process. -/
theorem stochasticMelnikov_isGaussianProcess {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W)
    (ψ_fn : ℝ → ℝ → ℝ) (hper : ∀ t, Function.Periodic (ψ_fn t) L) :
    IsGaussianProcess (stochasticMelnikov W ψ_fn hper) μ :=
  hW.isGaussianProcess.comp_right (adjointSpaceTimeTest L ψ_fn hper)

/-- The stochastic Melnikov functional is centered: $\mathbb{E}[M(t_0)] = 0$. -/
theorem stochasticMelnikov_mean_zero {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (t₀ : ℝ) :
    ∫ ω, stochasticMelnikov W ψ_fn hper t₀ ω ∂μ = 0 :=
  hW.integral_eq_zero (adjointSpaceTimeTest L ψ_fn hper t₀)
    (memLp_adjointSpaceTimeTest L hjoint hper hint t₀).1

/-- Exact second moment
$\mathbb{E}[M(t_0)^2] = D \int_{-\infty}^\infty \|\psi(t)\|_{L^2}^2\,dt$. -/
theorem stochasticMelnikov_second_moment_eq {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (t₀ : ℝ) :
    ∫ ω, (stochasticMelnikov W ψ_fn hper t₀ ω) ^ 2 ∂μ =
      D * adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper := by
  obtain ⟨hmem, hnorm⟩ := memLp_adjointSpaceTimeTest L hjoint hper hint t₀
  simp_rw [stochasticMelnikov_apply, sq]
  exact (hW.integral_mul_eq _ _ hmem hmem).trans (congrArg (D * ·) (by simpa [sq] using hnorm))

/-- Exact variance $\mathrm{Var}(M(t_0)) = D \int_{-\infty}^\infty \|\psi(t)\|_{L^2}^2\,dt$. -/
theorem stochasticMelnikov_variance_eq {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (t₀ : ℝ) :
    Var[stochasticMelnikov W ψ_fn hper t₀; μ] =
      D * adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper := by
  obtain ⟨hmem, hnorm⟩ := memLp_adjointSpaceTimeTest L hjoint hper hint t₀
  rw [stochasticMelnikov_def, hW.variance_eq hmem, hnorm]

/-- Stationary two-time covariance of the stochastic Melnikov process:
$\mathrm{Cov}(M(t_0), M(t_1)) = D \int_{-\infty}^\infty
  \langle \psi(t), \psi(t + t_0 - t_1) \rangle_{L^2}\,dt$. -/
theorem stochasticMelnikov_covariance_eq {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (t₀ t₁ : ℝ) :
    cov[stochasticMelnikov W ψ_fn hper t₀, stochasticMelnikov W ψ_fn hper t₁; μ] =
      D * ∫ t : ℝ, ⟪toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t),
        toKSHilbert L (ψ_fn (t + (t₀ - t₁)))
          (hjoint.uncurry_left (t + (t₀ - t₁))) (hper (t + (t₀ - t₁)))⟫_ℝ := by
  have h₀ := (memLp_adjointSpaceTimeTest L hjoint hper hint t₀).1
  have h₁ := (memLp_adjointSpaceTimeTest L hjoint hper hint t₁).1
  have hmul_int : Integrable (fun z ↦ adjointSpaceTimeTest L ψ_fn hper t₀ z *
      adjointSpaceTimeTest L ψ_fn hper t₁ z) (ksSpaceTimeMeasure L) :=
    h₀.integrable_mul h₁
  rw [stochasticMelnikov_def, stochasticMelnikov_def, hW.covariance_eq h₀ h₁,
    ksSpaceTimeMeasure_def, integral_prod _ hmul_int]
  congr 1
  have hslice : ∀ t : ℝ,
      (∫ x : AddCircle L,
        adjointSpaceTimeTest L ψ_fn hper t₀ (t, x) *
          adjointSpaceTimeTest L ψ_fn hper t₁ (t, x)) =
        ⟪toKSHilbert L (ψ_fn (t - t₀)) (hjoint.uncurry_left (t - t₀)) (hper (t - t₀)),
          toKSHilbert L (ψ_fn ((t - t₀) + (t₀ - t₁)))
            (hjoint.uncurry_left ((t - t₀) + (t₀ - t₁))) (hper ((t - t₀) + (t₀ - t₁)))⟫_ℝ := by
    intro t
    rw [integral_circle_adjoint_prod L hjoint hper t₀ t₁ t]
    congr 1
    exact toKSHilbert_congr L (by rw [sub_add_sub_cancel]) _ _ _ _
  simp_rw [hslice]
  exact integral_sub_right_eq_self
    (fun s ↦ ⟪toKSHilbert L (ψ_fn s) (hjoint.uncurry_left s) (hper s),
      toKSHilbert L (ψ_fn (s + (t₀ - t₁)))
        (hjoint.uncurry_left (s + (t₀ - t₁))) (hper (s + (t₀ - t₁)))⟫_ℝ) t₀

/-- Time-shift invariance (stationarity) of the stochastic Melnikov covariance. -/
theorem stochasticMelnikov_covariance_shift {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (t₀ t₁ τ : ℝ) :
    cov[stochasticMelnikov W ψ_fn hper (t₀ + τ),
        stochasticMelnikov W ψ_fn hper (t₁ + τ); μ] =
      cov[stochasticMelnikov W ψ_fn hper t₀, stochasticMelnikov W ψ_fn hper t₁; μ] := by
  rw [stochasticMelnikov_covariance_eq hW hjoint hper hint (t₀ + τ) (t₁ + τ),
    stochasticMelnikov_covariance_eq hW hjoint hper hint t₀ t₁]
  simp only [add_sub_add_right_eq_sub]

end StochasticMelnikovMoments

/-! ### 3. Gaussian Law, Density, RMS Scaling, and Probability-1 Splitting -/

section GaussianLawAndSplitting

/-- Exact Gaussian law
$M(t_0) \sim \mathcal{N}(0, D \int_{-\infty}^\infty \|\psi(t)\|_{L^2}^2\,dt)$. -/
theorem stochasticMelnikov_hasLaw {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (t₀ : ℝ) :
    HasLaw (stochasticMelnikov W ψ_fn hper t₀)
      (gaussianReal 0
        (D * adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper).toNNReal) μ where
  aemeasurable := (stochasticMelnikov_hasGaussianLaw hW ψ_fn hper t₀).aemeasurable
  map_eq := by
    rw [(stochasticMelnikov_hasGaussianLaw hW ψ_fn hper t₀).map_eq_gaussianReal,
      stochasticMelnikov_mean_zero hW hjoint hper hint t₀,
      stochasticMelnikov_variance_eq hW hjoint hper hint t₀]

/-- When $D \int_{-\infty}^\infty \|\psi(t)\|_{L^2}^2\,dt > 0$, the pushforward law of $M(t_0)$ has
Gaussian Lebesgue density `gaussianPDF 0 v`. -/
theorem stochasticMelnikov_map_eq_withDensity {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (hpos : 0 < D * adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper)
    (t₀ : ℝ) :
    μ.map (stochasticMelnikov W ψ_fn hper t₀) =
      volume.withDensity
        (gaussianPDF 0
          (D * adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper).toNNReal) := by
  have hv_ne : (D * adjointL2Energy L ψ_fn
      (fun t ↦ hjoint.uncurry_left t) hper).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr hpos).ne'
  rw [(stochasticMelnikov_hasLaw hW hjoint hper hint t₀).map_eq,
    gaussianReal_of_var_ne_zero 0 hv_ne]

/-- Explicit closed-form Gaussian probability density formula
$P(m) = (2\pi v)^{-1/2} \exp(-m^2 / (2v))$ for zero-mean variance $v > 0$. -/
theorem stochasticMelnikov_pdfReal_eq (v : ℝ≥0) (m : ℝ) :
    gaussianPDFReal 0 v m =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-m ^ 2 / (2 * v)) := by
  simp [gaussianPDFReal_def]

/-- Root-mean-square $\sqrt{D}$ scaling law:
$|M(t_0)|_{\mathrm{rms}} = \sqrt{D} \sqrt{\int_{-\infty}^\infty \|\psi(t)\|_{L^2}^2\,dt}$. -/
theorem stochasticMelnikov_rms_eq {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (t₀ : ℝ) :
    Real.sqrt (∫ ω, (stochasticMelnikov W ψ_fn hper t₀ ω) ^ 2 ∂μ) =
      Real.sqrt D *
        Real.sqrt (adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper) := by
  rw [stochasticMelnikov_second_moment_eq hW hjoint hper hint t₀,
    Real.sqrt_mul hW.noiseIntensity_nonneg]

/-- Any nontrivial jointly continuous periodic adjoint curve has strictly positive $L^2$ energy. -/
theorem adjointL2Energy_pos_of_ne_zero (L : ℝ) [Fact (0 < L)] {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (hne : ∃ t : ℝ, toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t) ≠ 0) :
    0 < adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper := by
  obtain ⟨t₀, ht₀⟩ := hne
  let f : ℝ → ℝ := fun t ↦ ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2
  have hf_cont : Continuous f := continuous_norm_sq_toKSHilbert L hjoint hper
  have hf_pos : 0 < f t₀ := sq_pos_of_pos (norm_pos_iff.mpr ht₀)
  have hopen : IsOpen {t : ℝ | 0 < f t} := isOpen_lt continuous_const hf_cont
  have hsupp : Function.support f = {t : ℝ | 0 < f t} := by
    ext t
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ lt_of_le_of_ne (sq_nonneg _) (Ne.symm h), ne_of_gt⟩
  rw [adjointL2Energy_def, integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint, hsupp]
  exact hopen.measure_pos volume ⟨t₀, hf_pos⟩

/-- **Almost-sure manifold splitting**: for any positive noise intensity `D > 0` and any
nontrivial adjoint curve, $M(t_0) \neq 0$ almost surely. -/
theorem stochasticMelnikov_ne_zero_ae {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) (hD : 0 < D) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (hne : ∃ t : ℝ, toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t) ≠ 0)
    (t₀ : ℝ) :
    ∀ᵐ ω ∂μ, stochasticMelnikov W ψ_fn hper t₀ ω ≠ 0 := by
  have hE : 0 < adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper :=
    adjointL2Energy_pos_of_ne_zero L hjoint hper hint hne
  have hv_pos : 0 < (D * adjointL2Energy L ψ_fn
      (fun t ↦ hjoint.uncurry_left t) hper).toNNReal :=
    Real.toNNReal_pos.mpr (mul_pos hD hE)
  have hnull : NullSingletonClass (gaussianReal 0
      (D * adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper).toNNReal) :=
    nullSingletonClass_gaussianReal hv_pos.ne'
  have hlaw := stochasticMelnikov_hasLaw hW hjoint hper hint t₀
  have hzero : μ {ω | stochasticMelnikov W ψ_fn hper t₀ ω = 0} = 0 := by
    rw [hlaw.measure_eq (measurableSet_singleton (0 : ℝ))]
    simp
  rw [ae_iff]
  simpa using hzero

/-- **Probability-1 manifold splitting**: for any `D > 0` and nontrivial adjoint curve,
$\mu(\{\omega \mid M(t_0)(\omega) \neq 0\}) = 1$. -/
theorem stochasticMelnikov_ne_zero_measure_eq_one {L D : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L D μ W) (hD : 0 < D) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (hne : ∃ t : ℝ, toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t) ≠ 0)
    (t₀ : ℝ) :
    μ {ω | stochasticMelnikov W ψ_fn hper t₀ ω ≠ 0} = 1 := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hae := stochasticMelnikov_ne_zero_ae hW hD hjoint hper hint hne t₀
  have hcompl : μ ({ω | stochasticMelnikov W ψ_fn hper t₀ ω ≠ 0}ᶜ) = 0 := by
    change μ {ω | ¬ (stochasticMelnikov W ψ_fn hper t₀ ω ≠ 0)} = 0
    rw [← ae_iff]
    exact hae
  rw [measure_of_measure_compl_eq_zero hcompl, measure_univ]

/-- Sharpness at zero noise (`D = 0`): the stochastic Melnikov functional vanishes almost surely. -/
theorem stochasticMelnikov_ae_eq_zero_of_intensity_zero {L : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × AddCircle L → ℝ) → Ω → ℝ}
    (hW : IsScaledSpaceTimeWhiteNoise L 0 μ W) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    (hint : Integrable (fun t ↦
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2))
    (t₀ : ℝ) :
    stochasticMelnikov W ψ_fn hper t₀ =ᵐ[μ] 0 := by
  have hlaw := stochasticMelnikov_hasLaw hW hjoint hper hint t₀
  rw [zero_mul, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

end GaussianLawAndSplitting

/-! ### 4. Discrete Stochastic Melnikov Approximation and Riemann-Sum Convergence -/

section DiscreteApproximation

/-- Time-discretized stochastic Melnikov approximation
$M_{\Delta t} = \sum_{n \in S} \langle \psi_d(n), \eta_n \rangle \Delta t$. -/
def discreteStochasticMelnikov {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ_d : ℤ → H) (η : ℤ → Ω → H) (Δt : ℝ) (S : Finset ℤ) (ω : Ω) : ℝ :=
  ∑ n ∈ S, ⟪ψ_d n, η n ω⟫_ℝ * Δt

/-- Definitional unfolding of `discreteStochasticMelnikov`. -/
theorem discreteStochasticMelnikov_def {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ψ_d : ℤ → H) (η : ℤ → Ω → H) (Δt : ℝ) (S : Finset ℤ) :
    discreteStochasticMelnikov ψ_d η Δt S = fun ω ↦ ∑ n ∈ S, ⟪ψ_d n, η n ω⟫_ℝ * Δt :=
  rfl

/-- Samplewise evaluation of `discreteStochasticMelnikov`. -/
@[simp, grind =]
theorem discreteStochasticMelnikov_apply {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ψ_d : ℤ → H) (η : ℤ → Ω → H) (Δt : ℝ) (S : Finset ℤ) (ω : Ω) :
    discreteStochasticMelnikov ψ_d η Δt S ω = ∑ n ∈ S, ⟪ψ_d n, η n ω⟫_ℝ * Δt :=
  rfl

/-- Zero expectation of `discreteStochasticMelnikov` for centered discrete noise. -/
theorem discreteStochasticMelnikov_mean_zero {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ψ_d : ℤ → H) (η : ℤ → Ω → H) (Δt : ℝ) (S : Finset ℤ)
    (hmem : ∀ n ∈ S, MemLp (fun ω ↦ ⟪ψ_d n, η n ω⟫_ℝ) 2 μ)
    (hmean : ∀ n ∈ S, ∫ ω, ⟪ψ_d n, η n ω⟫_ℝ ∂μ = 0) :
    ∫ ω, discreteStochasticMelnikov ψ_d η Δt S ω ∂μ = 0 := by
  have hint : ∀ n ∈ S, Integrable (fun ω ↦ ⟪ψ_d n, η n ω⟫_ℝ * Δt) μ := fun n hn ↦
    ((hmem n hn).integrable one_le_two).mul_const Δt
  simp_rw [discreteStochasticMelnikov_apply]
  rw [integral_finsetSum S hint]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [integral_mul_const, hmean n hn, zero_mul]

/-- Exact second moment of `discreteStochasticMelnikov`:
$\mathbb{E}[M_{\Delta t}^2] = D \sum_{n \in S} \|\psi_d(n)\|^2 \Delta t$. -/
theorem discreteStochasticMelnikov_second_moment_eq {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {μ : Measure Ω}
    (ψ_d : ℤ → H) (η : ℤ → Ω → H) {D Δt : ℝ} (hΔt : 0 < Δt) (S : Finset ℤ)
    (hmem : ∀ n ∈ S, MemLp (fun ω ↦ ⟪ψ_d n, η n ω⟫_ℝ) 2 μ)
    (hcov : ∀ m ∈ S, ∀ n ∈ S,
      ∫ ω, ⟪ψ_d m, η m ω⟫_ℝ * ⟪ψ_d n, η n ω⟫_ℝ ∂μ =
        if m = n then (D / Δt) * ‖ψ_d n‖ ^ 2 else 0) :
    ∫ ω, (discreteStochasticMelnikov ψ_d η Δt S ω) ^ 2 ∂μ =
      D * ∑ n ∈ S, ‖ψ_d n‖ ^ 2 * Δt := by
  have hint : ∀ m ∈ S, ∀ n ∈ S,
      Integrable (fun ω ↦ (Δt * Δt) * (⟪ψ_d m, η m ω⟫_ℝ * ⟪ψ_d n, η n ω⟫_ℝ)) μ :=
    fun m hm n hn ↦ ((hmem m hm).integrable_mul (hmem n hn)).const_mul (Δt * Δt)
  have hexp : (fun ω ↦ (discreteStochasticMelnikov ψ_d η Δt S ω) ^ 2) =
      fun ω ↦ ∑ m ∈ S, ∑ n ∈ S, (Δt * Δt) * (⟪ψ_d m, η m ω⟫_ℝ * ⟪ψ_d n, η n ω⟫_ℝ) := by
    ext ω
    rw [discreteStochasticMelnikov_apply, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hexp, integral_finsetSum S fun m hm ↦ integrable_finsetSum S fun n hn ↦ hint m hm n hn]
  have hsum : (∑ m ∈ S, ∫ ω, ∑ n ∈ S, (Δt * Δt) * (⟪ψ_d m, η m ω⟫_ℝ * ⟪ψ_d n, η n ω⟫_ℝ) ∂μ) =
      ∑ m ∈ S, ∑ n ∈ S, (Δt * Δt) *
        (if m = n then (D / Δt) * ‖ψ_d n‖ ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum S fun n hn ↦ hint m hm n hn]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [integral_const_mul, hcov m hm n hn]
  rw [hsum]
  have hdiag : (∑ m ∈ S, ∑ n ∈ S, (Δt * Δt) *
      (if m = n then (D / Δt) * ‖ψ_d n‖ ^ 2 else 0)) =
      ∑ m ∈ S, D * (‖ψ_d m‖ ^ 2 * Δt) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hite : (∑ n ∈ S, (Δt * Δt) * (if m = n then (D / Δt) * ‖ψ_d n‖ ^ 2 else 0)) =
        ∑ n ∈ S, if m = n then (Δt * Δt) * ((D / Δt) * ‖ψ_d n‖ ^ 2) else 0 :=
      Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
    rw [hite, Finset.sum_ite_eq S m]
    split_ifs
    field_simp [hΔt.ne']
  rw [hdiag, ← Finset.mul_sum]

/-- Exact variance of `discreteStochasticMelnikov`:
$\mathrm{Var}(M_{\Delta t}) = D \sum_{n \in S} \|\psi_d(n)\|^2 \Delta t$. -/
theorem discreteStochasticMelnikov_variance_eq {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ψ_d : ℤ → H) (η : ℤ → Ω → H) {D Δt : ℝ} (hΔt : 0 < Δt) (S : Finset ℤ)
    (hmem : ∀ n ∈ S, MemLp (fun ω ↦ ⟪ψ_d n, η n ω⟫_ℝ) 2 μ)
    (hmean : ∀ n ∈ S, ∫ ω, ⟪ψ_d n, η n ω⟫_ℝ ∂μ = 0)
    (hcov : ∀ m ∈ S, ∀ n ∈ S,
      ∫ ω, ⟪ψ_d m, η m ω⟫_ℝ * ⟪ψ_d n, η n ω⟫_ℝ ∂μ =
        if m = n then (D / Δt) * ‖ψ_d n‖ ^ 2 else 0) :
    Var[discreteStochasticMelnikov ψ_d η Δt S; μ] =
      D * ∑ n ∈ S, ‖ψ_d n‖ ^ 2 * Δt := by
  have hmem_sum : MemLp (discreteStochasticMelnikov ψ_d η Δt S) 2 μ := by
    simpa [discreteStochasticMelnikov_def] using
      memLp_finsetSum S fun n hn ↦ (hmem n hn).mul_const Δt
  rw [variance_eq_integral hmem_sum.aemeasurable,
    discreteStochasticMelnikov_mean_zero ψ_d η Δt S hmem hmean]
  simp_rw [sub_zero]
  exact discreteStochasticMelnikov_second_moment_eq ψ_d η hΔt S hmem hcov

private lemma intervalIntegrable_Ico_int {f : ℝ → ℝ} {c : ℤ → ℝ} (a : ℤ) (n : ℕ)
    (hint : ∀ m ∈ Finset.Ico a (a + n), IntervalIntegrable f volume (c m) (c (m + 1))) :
    IntervalIntegrable f volume (c a) (c (a + n)) := by
  induction n with
  | zero => simp [IntervalIntegrable.refl]
  | succ j ih =>
    have hsubj : ∀ m ∈ Finset.Ico a (a + j), IntervalIntegrable f volume (c m) (c (m + 1)) :=
      fun m hm ↦ hint m (Finset.Ico_subset_Ico_right (by omega) hm)
    rw [show (a + ↑(j + 1) : ℤ) = a + ↑j + 1 by omega]
    exact (ih hsubj).trans (hint (a + j) (by simp only [Finset.mem_Ico]; omega))

private lemma sum_integral_adjacent_intervals_int {f : ℝ → ℝ} {c : ℤ → ℝ} {a b : ℤ}
    (hab : a ≤ b) (hint : ∀ n ∈ Finset.Ico a b, IntervalIntegrable f volume (c n) (c (n + 1))) :
    ∑ n ∈ Finset.Ico a b, ∫ t in c n..c (n + 1), f t = ∫ t in c a..c b, f t := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.sub_nonneg.mpr hab)
  have hb : b = a + n := by omega
  subst hb
  clear hab hn
  induction n with
  | zero => simp
  | succ k ih =>
    have hsub : ∀ m ∈ Finset.Ico a (a + k),
        IntervalIntegrable f volume (c m) (c (m + 1)) :=
      fun m hm ↦ hint m (Finset.Ico_subset_Ico_right (by omega) hm)
    have hsplit : Finset.Ico a (a + ↑(k + 1)) = insert (a + k) (Finset.Ico a (a + k)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hleft : IntervalIntegrable f volume (c a) (c (a + k)) :=
      intervalIntegrable_Ico_int a k hsub
    rw [hsplit, Finset.sum_insert (by simp), add_comm, ih hsub]
    have htop : (a + k : ℤ) + 1 = a + ↑(k + 1) := by omega
    rw [← htop]
    exact intervalIntegral.integral_add_adjacent_intervals hleft
      (hint (a + k) (by simp only [Finset.mem_Ico]; omega))

private lemma integrable_of_exp_decay {f : ℝ → ℝ} (hf_cont : Continuous f)
    {C α : ℝ} (hα : 0 < α) (hf_decay : ∀ t : ℝ, |f t| ≤ C * Real.exp (-α * |t|)) :
    Integrable f := by
  have hdom : Integrable (fun t : ℝ ↦ C * Real.exp (-α * |t|)) :=
    (integrable_exp_neg_mul_abs hα).const_mul C
  refine hdom.mono hf_cont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  have hnn : 0 ≤ C * Real.exp (-α * |t|) := by
    have h0 : 0 ≤ |f t| := abs_nonneg _
    exact h0.trans (hf_decay t)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
  exact hf_decay t

private lemma riemannSum_right_tail_bound {f : ℝ → ℝ} {C α d : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hα : 0 < α) (hf_decay : ∀ t : ℝ, |f t| ≤ C * Real.exp (-α * |t|)) {A m : ℕ}
    (hAm : A ≤ m) :
    |∑ n ∈ Finset.Ico (A : ℤ) (m : ℤ), f ((n : ℝ) * d) * d| ≤
      (C / α) * Real.exp (-α * (((A : ℝ) - 1) * d)) := by
  let c : ℤ → ℝ := fun k ↦ ((k - 1 : ℤ) : ℝ) * d
  have hterm : ∀ n ∈ Finset.Ico (A : ℤ) (m : ℤ),
      |f ((n : ℝ) * d) * d| ≤ ∫ t in c n..c (n + 1), C * Real.exp (-α * t) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
    have hnd_pos : 0 ≤ (n : ℝ) * d := mul_nonneg hn0 hd.le
    have hstep_le : c n ≤ c (n + 1) := by
      dsimp only [c]; push_cast; nlinarith [hd]
    have hconst_int : |f ((n : ℝ) * d) * d| ≤
        ∫ _ in c n..c (n + 1), C * Real.exp (-α * ((n : ℝ) * d)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul, abs_of_pos hd]
      have hdiff : c (n + 1) - c n = d := by dsimp only [c]; push_cast; ring
      rw [hdiff, mul_comm d]
      refine mul_le_mul_of_nonneg_right ?_ hd.le
      simpa [abs_of_nonneg hnd_pos] using hf_decay ((n : ℝ) * d)
    refine hconst_int.trans (intervalIntegral.integral_mono_on hstep_le
      intervalIntegrable_const ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _) fun t ht ↦ ?_)
    have htn : t ≤ (n : ℝ) * d := by
      have : c (n + 1) = (n : ℝ) * d := by dsimp only [c]; push_cast; ring
      linarith [ht.2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hα])) hC
  have hsum_le : |∑ n ∈ Finset.Ico (A : ℤ) (m : ℤ), f ((n : ℝ) * d) * d| ≤
      ∑ n ∈ Finset.Ico (A : ℤ) (m : ℤ), ∫ t in c n..c (n + 1), C * Real.exp (-α * t) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have htele : (∑ n ∈ Finset.Ico (A : ℤ) (m : ℤ),
      ∫ t in c n..c (n + 1), C * Real.exp (-α * t)) =
      ∫ t in c (A : ℤ)..c (m : ℤ), C * Real.exp (-α * t) :=
    sum_integral_adjacent_intervals_int (Int.ofNat_le.mpr hAm) fun n _ ↦
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have ha_le_b : c (A : ℤ) ≤ c (m : ℤ) := by
    have hAmR : (A : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hAm
    dsimp only [c]; push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hd.le
  have hint_oi : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-α * t)) (Ioi (c (A : ℤ))) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) _).const_mul C
  have hmono : (∫ t in c (A : ℤ)..c (m : ℤ), C * Real.exp (-α * t)) ≤
      ∫ t in Ioi (c (A : ℤ)), C * Real.exp (-α * t) := by
    rw [intervalIntegral.integral_of_le ha_le_b]
    exact setIntegral_mono_set hint_oi
      (.of_forall fun t ↦ mul_nonneg hC (Real.exp_pos _).le)
      (Ioc_subset_Ioi_self.eventuallySubset)
  have hval : (∫ t in Ioi (c (A : ℤ)), C * Real.exp (-α * t)) =
      (C / α) * Real.exp (-α * (((A : ℝ) - 1) * d)) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hα)]
    dsimp only [c]; push_cast; ring
  exact hsum_le.trans ((htele ▸ hmono).trans_eq hval)

private lemma riemannSum_left_tail_bound {f : ℝ → ℝ} {C α d : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hα : 0 < α) (hf_decay : ∀ t : ℝ, |f t| ≤ C * Real.exp (-α * |t|)) {A m : ℕ}
    (hAm : A ≤ m) :
    |∑ n ∈ Finset.Ico (-(m : ℤ)) (-(A : ℤ)), f ((n : ℝ) * d) * d| ≤
      (C / α) * Real.exp (-α * ((A : ℝ) * d)) := by
  have hsum : (∑ n ∈ Finset.Ico (-(m : ℤ)) (-(A : ℤ)), f ((n : ℝ) * d) * d) =
      ∑ k ∈ Finset.Ico ((A + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ), f (-((k : ℝ) * d)) * d := by
    refine Finset.sum_nbij' (fun n ↦ -n) (fun k ↦ -k) ?_ ?_ (fun _ _ ↦ neg_neg _)
      (fun _ _ ↦ neg_neg _) fun n _ ↦ by simp only [Int.cast_neg, neg_mul, neg_neg]
    · intro n hn; rw [Finset.mem_Ico] at hn ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  have hdecay' : ∀ t : ℝ, |f (-t)| ≤ C * Real.exp (-α * |t|) := fun t ↦ by
    simpa only [abs_neg] using hf_decay (-t)
  rw [hsum]
  simpa using riemannSum_right_tail_bound (f := fun t ↦ f (-t)) hd hC hα hdecay'
    (Nat.succ_le_succ hAm)

private lemma integral_tail_bound {f : ℝ → ℝ} (hf_int : Integrable f) {C α a b : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) (hf_decay : ∀ t : ℝ, |f t| ≤ C * Real.exp (-α * |t|))
    (ha : a ≤ 0) (hb : 0 ≤ b) :
    |(∫ t in a..b, f t) - ∫ t : ℝ, f t| ≤
      (C / α) * Real.exp (α * a) + (C / α) * Real.exp (-α * b) := by
  have hab : a ≤ b := ha.trans hb
  have hmid : (∫ t in a..b, f t) = ∫ t : ℝ, (Ioc a b).indicator f t := by
    rw [intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Ioc]
  have hint_mid : Integrable ((Ioc a b).indicator f) := hf_int.indicator measurableSet_Ioc
  have hdiff : (∫ t in a..b, f t) - ∫ t : ℝ, f t =
      ∫ t : ℝ, ((Ioc a b).indicator f t - f t) := by
    rw [hmid, ← integral_sub hint_mid hf_int]
  have hint_l : Integrable ((Iic a).indicator fun t : ℝ ↦ C * Real.exp (α * t)) :=
    IntegrableOn.integrable_indicator ((integrableOn_exp_mul_Iic hα a).const_mul C)
      measurableSet_Iic
  have hint_r : Integrable ((Ioi b).indicator fun t : ℝ ↦ C * Real.exp (-α * t)) :=
    IntegrableOn.integrable_indicator
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) b).const_mul C) measurableSet_Ioi
  have hpt : ∀ t : ℝ, ‖(Ioc a b).indicator f t - f t‖ ≤
      (Iic a).indicator (fun s : ℝ ↦ C * Real.exp (α * s)) t +
        (Ioi b).indicator (fun s : ℝ ↦ C * Real.exp (-α * s)) t := by
    intro t
    by_cases ht1 : a < t
    · by_cases ht2 : t ≤ b
      · have ht : t ∈ Ioc a b := ⟨ht1, ht2⟩
        simp only [indicator_of_mem ht, sub_self, norm_zero]
        exact add_nonneg
          (indicator_nonneg (fun s _ ↦ mul_nonneg hC (Real.exp_pos _).le) t)
          (indicator_nonneg (fun s _ ↦ mul_nonneg hC (Real.exp_pos _).le) t)
      · have hbt : b < t := not_le.mp ht2
        have ht : t ∉ Ioc a b := fun h ↦ ht2 h.2
        have htl : t ∉ Iic a := not_le.mpr (ha.trans_lt (hb.trans_lt hbt))
        have htr : t ∈ Ioi b := hbt
        simp only [indicator_of_notMem ht, indicator_of_notMem htl, indicator_of_mem htr,
          zero_sub, norm_neg, Real.norm_eq_abs, zero_add]
        simpa [abs_of_pos (hb.trans_lt hbt)] using hf_decay t
    · have hta : t ≤ a := not_lt.mp ht1
      have ht : t ∉ Ioc a b := fun h ↦ ht1 h.1
      have htl : t ∈ Iic a := hta
      have htr : t ∉ Ioi b := not_lt.mpr (hta.trans hab)
      simp only [indicator_of_notMem ht, indicator_of_mem htl, indicator_of_notMem htr,
        zero_sub, norm_neg, Real.norm_eq_abs, add_zero]
      simpa [abs_of_nonpos (hta.trans ha), mul_neg] using hf_decay t
  have hle : |(∫ t in a..b, f t) - ∫ t : ℝ, f t| ≤
      ∫ t : ℝ, ((Iic a).indicator (fun s : ℝ ↦ C * Real.exp (α * s)) t +
        (Ioi b).indicator (fun s : ℝ ↦ C * Real.exp (-α * s)) t) := by
    rw [hdiff, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono (hint_mid.sub hf_int).norm
      (hint_l.add hint_r) hpt)
  have hval : (∫ t : ℝ, ((Iic a).indicator (fun s : ℝ ↦ C * Real.exp (α * s)) t +
      (Ioi b).indicator (fun s : ℝ ↦ C * Real.exp (-α * s)) t)) =
      (C / α) * Real.exp (α * a) + (C / α) * Real.exp (-α * b) := by
    rw [integral_add hint_l hint_r, integral_indicator measurableSet_Iic,
      integral_indicator measurableSet_Ioi, integral_const_mul, integral_const_mul,
      integral_exp_mul_Iic hα a, integral_exp_mul_Ioi (neg_lt_zero.mpr hα) b]
    ring
  exact hle.trans_eq hval

private lemma riemannSum_mid_err_bound {f : ℝ → ℝ} (hf_cont : Continuous f)
    {R d ε ε₁ η : ℝ} (hd_pos : 0 < d) (hd_eta : d < η) (hε₁ : 0 < ε₁)
    (hη_uc : ∀ x ∈ Icc (-(R + 1)) (R + 1), ∀ y ∈ Icc (-(R + 1)) (R + 1),
      dist x y < η → dist (f x) (f y) < ε₁)
    {A : ℕ} (hAd_le : (A : ℝ) * d ≤ R) (hr2 : 2 * (R + 1) * ε₁ = ε / 4) :
    |∑ n ∈ Finset.Ico (-(A : ℤ)) (A : ℤ), f ((n : ℝ) * d) * d -
      ∫ t in ((-(A : ℤ) : ℝ) * d)..((A : ℤ) : ℝ) * d, f t| ≤ ε / 4 := by
  have hnegAAZ : -(A : ℤ) ≤ (A : ℤ) := by omega
  have hI_mid : (∫ t in ((-(A : ℤ) : ℝ) * d)..((A : ℤ) : ℝ) * d, f t) =
      ∑ n ∈ Finset.Ico (-(A : ℤ)) (A : ℤ), ∫ t in (n : ℝ) * d..((n + 1 : ℤ) : ℝ) * d, f t := by
    simpa only [Int.cast_neg] using
      (sum_integral_adjacent_intervals_int (c := fun k ↦ (k : ℝ) * d) hnegAAZ fun n _ ↦
        hf_cont.intervalIntegrable _ _).symm
  rw [hI_mid, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Ico (-(A : ℤ)) (A : ℤ),
      |f ((n : ℝ) * d) * d - ∫ t in (n : ℝ) * d..((n + 1 : ℤ) : ℝ) * d, f t| ≤ ε₁ * d := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hnA_lo : -(A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hnA_hi : (n : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ A)
    have hnd_lo : -(R + 1) ≤ (n : ℝ) * d := by nlinarith only [hnA_lo, hAd_le, hd_pos]
    have hnd1_hi : ((n + 1 : ℤ) : ℝ) * d ≤ R + 1 := by
      push_cast; nlinarith only [hnA_hi, hAd_le, hd_pos]
    have hstep_le : (n : ℝ) * d ≤ ((n + 1 : ℤ) : ℝ) * d := by push_cast; nlinarith only [hd_pos]
    have hnd_mem : (n : ℝ) * d ∈ Icc (-(R + 1)) (R + 1) :=
      ⟨hnd_lo, hstep_le.trans hnd1_hi⟩
    have hg_int : f ((n : ℝ) * d) * d =
        ∫ _ in (n : ℝ) * d..((n + 1 : ℤ) : ℝ) * d, f ((n : ℝ) * d) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : ((n + 1 : ℤ) : ℝ) * d - (n : ℝ) * d = d := by push_cast; ring
      rw [hdiff, mul_comm d]
    rw [hg_int, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hf_cont.intervalIntegrable _ _), ← Real.norm_eq_abs]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ) * d)
      (b := ((n + 1 : ℤ) : ℝ) * d) (f := fun t ↦ f ((n : ℝ) * d) - f t) (C := ε₁) fun t ht ↦ by
      rw [uIoc_of_le hstep_le] at ht
      have ht_mem : t ∈ Icc (-(R + 1)) (R + 1) :=
        ⟨hnd_lo.trans ht.1.le, ht.2.trans hnd1_hi⟩
      have hdist : dist ((n : ℝ) * d) t < η := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub]
        have ht2 : t ≤ ((n + 1 : ℤ) : ℝ) * d := ht.2
        push_cast at ht2
        have hsub : t - (n : ℝ) * d ≤ d := by linarith only [ht2]
        exact hsub.trans_lt hd_eta
      exact (hη_uc ((n : ℝ) * d) hnd_mem t ht_mem hdist).le
    have habs_diff : |((n + 1 : ℤ) : ℝ) * d - (n : ℝ) * d| = d := by
      have hdiff : ((n + 1 : ℤ) : ℝ) * d - (n : ℝ) * d = d := by push_cast; ring
      rw [hdiff, abs_of_pos hd_pos]
    rw [habs_diff] at hle_int
    linarith only [hle_int]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans ?_
  rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
  have hcard : (((A : ℤ) - -(A : ℤ)).toNat : ℝ) = 2 * (A : ℝ) := by
    have : (A : ℤ) - -(A : ℤ) = (2 * A : ℕ) := by omega
    rw [this, Int.toNat_natCast]; push_cast; ring
  rw [hcard]
  have hr1 : 2 * (A : ℝ) * (ε₁ * d) ≤ 2 * (R + 1) * ε₁ := by
    nlinarith only [hAd_le, hε₁, hd_pos]
  exact hr1.trans_eq hr2

private lemma abs_add_three_sub_le (s₁ s₂ s₃ iMid iFull : ℝ) :
    |(s₁ + (s₂ + s₃)) - iFull| ≤ |s₁| + |s₂ - iMid| + |s₃| + |iMid - iFull| := by
  have h : s₁ + (s₂ + s₃) - iFull = s₁ + ((s₂ - iMid) + (s₃ + (iMid - iFull))) := by ring
  rw [h]
  linarith only [abs_add_le s₁ ((s₂ - iMid) + (s₃ + (iMid - iFull))),
    abs_add_le (s₂ - iMid) (s₃ + (iMid - iFull)), abs_add_le s₃ (iMid - iFull)]

/-- **Riemann-Sum Convergence on $\mathbb{R}$**: for any continuous function `f : ℝ → ℝ` with
exponential decay $|f(t)| \le C e^{-\alpha |t|}$ ($\alpha > 0$), symmetric Riemann sums
$\sum_{n=-M_k}^{M_k - 1} f(n \delta_k)\,\delta_k$ converge to $\int_{-\infty}^\infty f(t)\,dt$
whenever $\delta_k \to 0^+$ and $M_k \delta_k \to \infty$. -/
theorem tendsto_riemannSum_of_exp_decay {f : ℝ → ℝ} (hf_cont : Continuous f)
    {C α : ℝ} (hα : 0 < α) (hf_decay : ∀ t : ℝ, |f t| ≤ C * Real.exp (-α * |t|))
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lim : Tendsto δ atTop (𝓝 0))
    {M : ℕ → ℕ} (hM_lim : Tendsto (fun k ↦ (M k : ℝ) * δ k) atTop atTop) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ico (-(M k : ℤ)) (M k), f ((n : ℝ) * δ k) * δ k)
      atTop (𝓝 (∫ t : ℝ, f t)) := by
  have hf_int : Integrable f := integrable_of_exp_decay hf_cont hα hf_decay
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hf_decay' : ∀ t : ℝ, |f t| ≤ C' * Real.exp (-α * |t|) := fun t ↦
    (hf_decay t).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun r : ℝ ↦ 4 * (C' / α) * Real.exp (-α * (r - 1))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun r : ℝ ↦ r - 1) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
    have hmul : Tendsto (fun r : ℝ ↦ -α * (r - 1)) atTop atBot :=
      tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hα) hsub
    simpa using (tendsto_const_nhds (x := 4 * (C' / α))).mul (Real.tendsto_exp_atBot.comp hmul)
  have hR_ev : ∀ᶠ r : ℝ in atTop, 1 ≤ r ∧ 4 * (C' / α) * Real.exp (-α * (r - 1)) < ε / 4 :=
    (eventually_ge_atTop (1 : ℝ)).and
      (htail_lim.eventually (Iio_mem_nhds (by linarith only [hε])))
  obtain ⟨R, hR1, hR_tail⟩ := hR_ev.exists
  have huc : UniformContinuousOn f (Icc (-(R + 1)) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn
  let ε₁ : ℝ := ε / (8 * (R + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ hε₁
  have hk_ev : ∀ᶠ k : ℕ in atTop, δ k < 1 / 2 ∧ δ k < η ∧ R + 1 ≤ (M k : ℝ) * δ k :=
    (((hδ_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hδ_lim.eventually (Iio_mem_nhds hη))).and
      (hM_lim.eventually (Ici_mem_atTop (R + 1)))).mono fun k hk ↦ ⟨hk.1.1, hk.1.2, hk.2⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hk_ev
  refine ⟨N₀, fun k hk ↦ ?_⟩
  obtain ⟨hd_half, hd_eta, hMd_ge⟩ := hN₀ k hk
  set d := δ k
  set m := M k
  have hd_pos : 0 < d := hδ_pos k
  set A : ℕ := Nat.floor (R / d)
  have hAd_le : (A : ℝ) * d ≤ R := (le_div_iff₀ hd_pos).mp (Nat.floor_le (by positivity))
  have hR_lt : R < ((A : ℝ) + 1) * d := (div_lt_iff₀ hd_pos).mp (Nat.lt_floor_add_one (R / d))
  have hR1_lt_Ad : R - 1 < ((A : ℝ) - 1) * d := by nlinarith only [hR_lt, hd_half]
  have hR1_lt_Ad' : R - 1 < (A : ℝ) * d := by nlinarith only [hR1_lt_Ad, hd_pos]
  have hAm : A ≤ m := by
    have : (A : ℝ) * d ≤ (m : ℝ) * d := hAd_le.trans (by linarith only [hMd_ge])
    exact_mod_cast le_of_mul_le_mul_right this hd_pos
  have hAmZ : (A : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hAm
  have hnegAmZ : -(m : ℤ) ≤ -(A : ℤ) := Int.neg_le_neg hAmZ
  have hnegAAZ : -(A : ℤ) ≤ (A : ℤ) := by omega
  let g : ℤ → ℝ := fun n ↦ f ((n : ℝ) * d) * d
  have hsplit1 : (∑ n ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), g n) =
      (∑ n ∈ Finset.Ico (-(m : ℤ)) (-(A : ℤ)), g n) +
        (∑ n ∈ Finset.Ico (-(A : ℤ)) (m : ℤ), g n) := by
    rw [← Finset.Ico_union_Ico_eq_Ico hnegAmZ (hnegAAZ.trans hAmZ),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  have hsplit2 : (∑ n ∈ Finset.Ico (-(A : ℤ)) (m : ℤ), g n) =
      (∑ n ∈ Finset.Ico (-(A : ℤ)) (A : ℤ), g n) +
        (∑ n ∈ Finset.Ico (A : ℤ) (m : ℤ), g n) := by
    rw [← Finset.Ico_union_Ico_eq_Ico hnegAAZ hAmZ,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  have hleft : |∑ n ∈ Finset.Ico (-(m : ℤ)) (-(A : ℤ)), g n| ≤
      (C' / α) * Real.exp (-α * (R - 1)) := by
    refine (riemannSum_left_tail_bound hd_pos hC'.le hα hf_decay' hAm).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hα, hR1_lt_Ad'])) (by positivity)
  have hright : |∑ n ∈ Finset.Ico (A : ℤ) (m : ℤ), g n| ≤
      (C' / α) * Real.exp (-α * (R - 1)) := by
    refine (riemannSum_right_tail_bound hd_pos hC'.le hα hf_decay' hAm).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hα, hR1_lt_Ad])) (by positivity)
  have hr2 : 2 * (R + 1) * ε₁ = ε / 4 := by
    dsimp only [ε₁]
    field_simp [(show (0 : ℝ) < R + 1 by linarith only [hR1]).ne']
    ring
  have hmid_err := riemannSum_mid_err_bound hf_cont hd_pos hd_eta hε₁ hη_uc hAd_le hr2
  have htail_int : |(∫ t in ((-(A : ℤ) : ℝ) * d)..((A : ℤ) : ℝ) * d, f t) - ∫ t : ℝ, f t| ≤
      2 * (C' / α) * Real.exp (-α * (R - 1)) := by
    have ha0 : (-(A : ℤ) : ℝ) * d ≤ 0 := by push_cast; nlinarith only [hd_pos]
    have hb0 : 0 ≤ ((A : ℤ) : ℝ) * d := by push_cast; nlinarith only [hd_pos]
    refine (integral_tail_bound hf_int hC'.le hα hf_decay' ha0 hb0).trans ?_
    have h1 : Real.exp (α * ((-(A : ℤ) : ℝ) * d)) ≤ Real.exp (-α * (R - 1)) := by
      apply Real.exp_le_exp.mpr; push_cast; nlinarith only [hα, hR1_lt_Ad']
    have h2 : Real.exp (-α * (((A : ℤ) : ℝ) * d)) ≤ Real.exp (-α * (R - 1)) := by
      apply Real.exp_le_exp.mpr; push_cast; nlinarith only [hα, hR1_lt_Ad']
    have hCα : 0 ≤ C' / α := by positivity
    linarith only [mul_le_mul_of_nonneg_left h1 hCα, mul_le_mul_of_nonneg_left h2 hCα]
  rw [Real.dist_eq, hsplit1, hsplit2]
  have htri := abs_add_three_sub_le
    (∑ n ∈ Finset.Ico (-(m : ℤ)) (-(A : ℤ)), g n)
    (∑ n ∈ Finset.Ico (-(A : ℤ)) (A : ℤ), g n)
    (∑ n ∈ Finset.Ico (A : ℤ) (m : ℤ), g n)
    (∫ t in ((-(A : ℤ) : ℝ) * d)..((A : ℤ) : ℝ) * d, f t)
    (∫ t : ℝ, f t)
  linarith only [htri, hleft, hright, hmid_err, htail_int, hR_tail, hε]

/-- **Variance Riemann-Sum Convergence**: under exponential $L^2$-decay of the adjoint curve
$\|\psi(t)\|_{L^2} \le C e^{-\alpha |t|}$ ($\alpha > 0$), the discrete Riemann-sum variance
$D \sum_{n=-M_k}^{M_k-1} \|\psi(n \delta_k)\|_{L^2}^2 \delta_k$ converges to
$D \int_{-\infty}^\infty \|\psi(t)\|_{L^2}^2\,dt$ as $\delta_k \to 0^+$ and
$M_k \delta_k \to \infty$. -/
theorem tendsto_riemannSum_variance (L : ℝ) [Fact (0 < L)] (D : ℝ) {ψ_fn : ℝ → ℝ → ℝ}
    (hjoint : Continuous (Function.uncurry ψ_fn))
    (hper : ∀ t, Function.Periodic (ψ_fn t) L)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hdecay : ∀ t, ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ≤
      C * Real.exp (-α * |t|))
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lim : Tendsto δ atTop (𝓝 0))
    {M : ℕ → ℕ} (hM_lim : Tendsto (fun k ↦ (M k : ℝ) * δ k) atTop atTop) :
    Tendsto
      (fun k ↦ D * ∑ n ∈ Finset.Ico (-(M k : ℤ)) (M k),
        ‖toKSHilbert L (ψ_fn ((n : ℝ) * δ k))
          (hjoint.uncurry_left ((n : ℝ) * δ k)) (hper ((n : ℝ) * δ k))‖ ^ 2 * δ k)
      atTop (𝓝 (D * adjointL2Energy L ψ_fn (fun t ↦ hjoint.uncurry_left t) hper)) := by
  let f : ℝ → ℝ := fun t ↦ ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2
  have hf_cont : Continuous f := continuous_norm_sq_toKSHilbert L hjoint hper
  have hf_decay : ∀ t : ℝ, |f t| ≤ C ^ 2 * Real.exp (-(2 * α) * |t|) := fun t ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    calc
      ‖toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t) (hper t)‖ ^ 2
          ≤ (C * Real.exp (-α * |t|)) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (toKSHilbert L (ψ_fn t) (hjoint.uncurry_left t)
          (hper t)), mul_nonneg hC (Real.exp_pos (-α * |t|)).le]) (hdecay t)
      _ = C ^ 2 * Real.exp (-(2 * α) * |t|) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have htend := tendsto_riemannSum_of_exp_decay hf_cont (mul_pos zero_lt_two hα)
    hf_decay hδ_pos hδ_lim hM_lim
  simpa [f, adjointL2Energy_def] using htend.const_mul D

end DiscreteApproximation

/-! ### 5. Joint Non-Vacuity Witness (Domain Length $L = 22$, Noise Intensity $D = 0.02$) -/

section NonVacuityWitness

/-- Explicit exponentially decaying `22`-periodic adjoint profile
$\psi_{\mathrm{fn}}(t, x) = \mathrm{sech}(t) \sin(2\pi x / 22)$ on domain length $L = 22$.
-/
def table5WaveAdjoint (t x : ℝ) : ℝ :=
  (Real.cosh t)⁻¹ * Real.sin (2 * Real.pi / 22 * x)

/-- Definitional unfolding of `table5WaveAdjoint`. -/
theorem table5WaveAdjoint_def (t x : ℝ) :
    table5WaveAdjoint t x = (Real.cosh t)⁻¹ * Real.sin (2 * Real.pi / 22 * x) :=
  rfl

/-- Joint continuity of `table5WaveAdjoint`. -/
theorem continuous_table5WaveAdjoint :
    Continuous (Function.uncurry table5WaveAdjoint) :=
  ((Real.continuous_cosh.comp continuous_fst).inv₀
    fun p ↦ (Real.cosh_pos p.1).ne').mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_snd))

/-- Spatial `22`-periodicity of `table5WaveAdjoint`. -/
theorem periodic_table5WaveAdjoint (t : ℝ) :
    Function.Periodic (table5WaveAdjoint t) 22 := fun x ↦ by
  dsimp only [table5WaveAdjoint]
  have harg : 2 * Real.pi / 22 * (x + 22) = 2 * Real.pi / 22 * x + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

private lemma inv_cosh_le_two_exp_neg_abs (t : ℝ) :
    (Real.cosh t)⁻¹ ≤ 2 * Real.exp (-1 * |t|) := by
  have hhalf : Real.exp |t| / 2 ≤ Real.cosh t := by
    have hcosh : Real.cosh |t| = Real.cosh t := Real.cosh_abs t
    rw [← hcosh, Real.cosh_eq]
    linarith [(Real.exp_pos (-|t|)).le]
  calc
    (Real.cosh t)⁻¹ ≤ (Real.exp |t| / 2)⁻¹ := inv_anti₀ (by positivity) hhalf
    _ = 2 * (Real.exp |t|)⁻¹ := by rw [inv_div]; ring
    _ = 2 * Real.exp (-1 * |t|) := by rw [← Real.exp_neg, neg_one_mul]

private lemma table5WaveAdjoint_exp_decay (hfact : Fact ((0 : ℝ) < 22)) (t : ℝ) :
    ‖toKSHilbert 22 (table5WaveAdjoint t)
      (continuous_table5WaveAdjoint.uncurry_left t) (periodic_table5WaveAdjoint t)‖ ≤
      (2 * Real.sqrt 22) * Real.exp (-1 * |t|) := by
  have hpt : ∀ x ∈ Icc (0 : ℝ) 22, |table5WaveAdjoint t x| ≤ 2 * Real.exp (-1 * |t|) :=
    fun x _ ↦ by
      rw [table5WaveAdjoint_def, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
      calc
        (Real.cosh t)⁻¹ * |Real.sin (2 * Real.pi / 22 * x)|
            ≤ (Real.cosh t)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (inv_pos.mpr (Real.cosh_pos t)).le
        _ ≤ 2 * Real.exp (-1 * |t|) := by rw [mul_one]; exact inv_cosh_le_two_exp_neg_abs t
  exact (norm_toKSHilbert_le_sqrt_mul_of_le 22 _ _ (by positivity) hpt).trans_eq (by ring)

/-- **Joint Non-Vacuity Witness**: for domain length $L = 22$ and noise intensity
$D = 0.02 = 1/50$, there exists a `[Nontrivial]` scaled space-time white noise `(Ω, μ, W)`
coupled with `table5WaveAdjoint` yielding strictly positive variance, probability-`1` manifold
splitting $\mu(\{\omega \mid M(0)(\omega) \neq 0\}) = 1$, and exact $\sqrt{1/50}$ RMS scaling. -/
theorem table5_stochastic_melnikov_witness :
    let _ : Fact ((0 : ℝ) < 22) := ⟨by norm_num⟩
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (W : (ℝ × AddCircle (22 : ℝ) → ℝ) → Ω → ℝ),
      IsScaledSpaceTimeWhiteNoise 22 (1 / 50) μ W ∧
        0 < Var[stochasticMelnikov W table5WaveAdjoint periodic_table5WaveAdjoint 0; μ] ∧
        μ {ω | stochasticMelnikov W table5WaveAdjoint periodic_table5WaveAdjoint 0 ω ≠ 0} = 1 ∧
        Real.sqrt
            (∫ ω, (stochasticMelnikov W table5WaveAdjoint periodic_table5WaveAdjoint 0 ω) ^ 2 ∂μ) =
          Real.sqrt (1 / 50) *
            Real.sqrt (adjointL2Energy 22 table5WaveAdjoint
              (fun t ↦ continuous_table5WaveAdjoint.uncurry_left t)
              periodic_table5WaveAdjoint) := by
  let _ : Fact ((0 : ℝ) < 22) := ⟨by norm_num⟩
  have hD : (0 : ℝ) < 1 / 50 := by norm_num
  obtain ⟨Ω, hNontriv, mΩ, μ, W, hW⟩ :=
    exists_isScaledSpaceTimeWhiteNoise_nontrivial (22 : ℝ) hD.le
  have hint : Integrable (fun t ↦
      ‖toKSHilbert 22 (table5WaveAdjoint t)
        (continuous_table5WaveAdjoint.uncurry_left t) (periodic_table5WaveAdjoint t)‖ ^ 2) :=
    integrable_norm_sq_of_exp_decay 22 continuous_table5WaveAdjoint periodic_table5WaveAdjoint
      (by positivity) zero_lt_one (table5WaveAdjoint_exp_decay ‹_›)
  have hne : ∃ t : ℝ,
      toKSHilbert 22 (table5WaveAdjoint t)
        (continuous_table5WaveAdjoint.uncurry_left t) (periodic_table5WaveAdjoint t) ≠ 0 := by
    refine ⟨0, fun hzero ↦ ?_⟩
    have hsq0 : ‖toKSHilbert 22 (table5WaveAdjoint 0)
        (continuous_table5WaveAdjoint.uncurry_left 0) (periodic_table5WaveAdjoint 0)‖ ^ 2 = 0 := by
      rw [hzero, norm_zero, sq, mul_zero]
    have hsq_pos : 0 < ‖toKSHilbert 22 (table5WaveAdjoint 0)
        (continuous_table5WaveAdjoint.uncurry_left 0) (periodic_table5WaveAdjoint 0)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toKSHilbert_eq_integral]
      refine intervalIntegral.integral_pos (by norm_num)
        (((continuous_table5WaveAdjoint.uncurry_left 0).mul
          (continuous_table5WaveAdjoint.uncurry_left 0)).continuousOn)
        (fun x _ ↦ mul_self_nonneg _) ⟨11 / 2, by norm_num, ?_⟩
      have harg : 2 * Real.pi / 22 * (11 / 2 : ℝ) = Real.pi / 2 := by ring
      simp [table5WaveAdjoint_def, harg]
    linarith
  have hE_pos : 0 < adjointL2Energy 22 table5WaveAdjoint
      (fun t ↦ continuous_table5WaveAdjoint.uncurry_left t) periodic_table5WaveAdjoint :=
    adjointL2Energy_pos_of_ne_zero 22 continuous_table5WaveAdjoint periodic_table5WaveAdjoint
      hint hne
  have hvar_pos :
      0 < Var[stochasticMelnikov W table5WaveAdjoint periodic_table5WaveAdjoint 0; μ] := by
    rw [stochasticMelnikov_variance_eq hW continuous_table5WaveAdjoint periodic_table5WaveAdjoint
      hint 0]
    exact mul_pos hD hE_pos
  have hsplit :
      μ {ω | stochasticMelnikov W table5WaveAdjoint periodic_table5WaveAdjoint 0 ω ≠ 0} = 1 :=
    stochasticMelnikov_ne_zero_measure_eq_one hW hD continuous_table5WaveAdjoint
      periodic_table5WaveAdjoint hint hne 0
  have hrms :=
    stochasticMelnikov_rms_eq hW continuous_table5WaveAdjoint periodic_table5WaveAdjoint hint 0
  exact ⟨Ω, hNontriv, mΩ, μ, W, hW, hvar_pos, hsplit, hrms⟩

/-- Concrete discrete Riemann-sum variance convergence witness on domain length $L = 22$ and
noise intensity $D = 1/50$ with step $\delta_k = (k + 1)^{-1}$ and truncation $M_k = (k + 1)^2$.
-/
theorem table5_riemannSum_variance_tendsto :
    let _ : Fact ((0 : ℝ) < 22) := ⟨by norm_num⟩
    Tendsto
      (fun k : ℕ ↦ (1 / 50 : ℝ) * ∑ n ∈ Finset.Ico (-(((k + 1) ^ 2 : ℕ) : ℤ)) ((k + 1) ^ 2),
        ‖toKSHilbert 22 (table5WaveAdjoint ((n : ℝ) * (1 / ((k : ℝ) + 1))))
          (continuous_table5WaveAdjoint.uncurry_left ((n : ℝ) * (1 / ((k : ℝ) + 1))))
          (periodic_table5WaveAdjoint ((n : ℝ) * (1 / ((k : ℝ) + 1))))‖ ^ 2 *
          (1 / ((k : ℝ) + 1)))
      atTop
      (𝓝 ((1 / 50 : ℝ) * adjointL2Energy 22 table5WaveAdjoint
        (fun t ↦ continuous_table5WaveAdjoint.uncurry_left t) periodic_table5WaveAdjoint)) := by
  let _ : Fact ((0 : ℝ) < 22) := ⟨by norm_num⟩
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hδ_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have hM_lim : Tendsto (fun k : ℕ ↦ (((k + 1) ^ 2 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)))
      atTop atTop := by
    refine htop.congr fun k ↦ ?_
    push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]
  exact tendsto_riemannSum_variance 22 (1 / 50) continuous_table5WaveAdjoint
    periodic_table5WaveAdjoint (by positivity) zero_lt_one (table5WaveAdjoint_exp_decay ‹_›)
    (fun k ↦ by positivity) hδ_lim hM_lim

end NonVacuityWitness

end Papers.arxiv_2604_13099
