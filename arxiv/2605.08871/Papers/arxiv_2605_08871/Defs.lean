module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhirayr Tovmasyan, Artavazd Maranjyan, and Peter
Richtárik, "Rennala MVR: Improved Time Complexity for Parallel Stochastic Optimization via
Momentum-Based Variance Reduction", arXiv:2605.08871 (v1), https://arxiv.org/abs/2605.08871.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_08871/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Problem Setup, Momentum-Based Variance Reduction, and Quadratic Benchmark

Problem assumptions, mean-squared smoothness and minibatch variance-reduction lemmas, Momentum
Variance Reduction (MVR) and Rennala MVR iterate dynamics on their canonical product probability
space, and the tridiagonal quadratic benchmark with isotropic Gaussian gradient noise.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871`:

* `IsFixedComputationModel`, `HasLowerBound`, `initialGap`, `HasDifferentiableSampleLoss`,
  `IsUnbiasedBoundedVar`, `IsMeanSquaredSmooth`: problem setup and stochastic first-order oracle
  assumptions on a real Hilbert space.
* `norm_grad_sub_le_of_isMeanSquaredSmooth`, `hasLipschitzGrad_of_isMeanSquaredSmooth`:
  mean-squared smoothness with constant `Lbar` implies `Lbar`-Lipschitz continuity of the exact
  gradient and `TauCeti.HasLipschitzGrad Lbar f gradF`.
* `expected_similarity_eq`, `expected_similarity_of_isMeanSquaredSmooth`: exact bias-variance
  identity for stochastic gradient differences and the resulting expected similarity bound with
  constant `Lbar`.
* `integral_norm_sum_sq_of_iIndepFun`, `minibatch_expected_similarity_le`,
  `minibatch_variance_le`, `minibatch_expected_similarity_pi_le`, `minibatch_variance_pi_le`:
  mean-squared norm identity for sums of independent zero-mean Hilbert-space random vectors and
  the minibatch expected-similarity and variance bounds on general probability spaces and finite
  product spaces `Measure.pi`.
* `mvrStepX`, `mvrStepG`, `rennalaMvrInitG`, `rennalaMvrStepG`, `rennalaMvrState`, `rennalaMvrX`,
  `rennalaMvrG`, `rennalaMvrSampleMeasure`: single-sample MVR and minibatch Rennala MVR updates
  (`p = 1` recovering minibatch SGD), iterate recursions, canonical sample measure, prefix-batch
  independence, strong measurability, and `L²` integrability of all iterates.
* `tridiagQuadMatrix`, `tridiagQuadVec`, `tridiagQuadObj`, `tridiagQuadGrad`, `tridiagQuadInit`,
  `tridiagStochObj`, `tridiagStochGrad`, `tridiagNoiseMeasure`: tridiagonal quadratic benchmark in
  dimension `d` (and specialized to `d = 100`, `σ_add = 1 / 10`) with certified lower bound
  `-1 / 8`, sample differentiability, unbiased bounded-variance Gaussian gradient noise, and
  mean-squared smoothness with `Lbar = 1`.

## Source correspondence

From `arXiv:2605.08871v1`:

* `\label{ass:fixed_time}`,
  `\label{ass:ms_smoothness}`: `IsFixedComputationModel`, `HasLowerBound`, `initialGap`,
  `HasDifferentiableSampleLoss`, `IsUnbiasedBoundedVar`, `IsMeanSquaredSmooth`.
* `\label{lem:l_smooth}`, `\label{lem:mb-es-var}`:
  `norm_grad_sub_le_of_isMeanSquaredSmooth`, `hasLipschitzGrad_of_isMeanSquaredSmooth`,
  `expected_similarity_eq`, `expected_similarity_of_isMeanSquaredSmooth`,
  `integral_norm_sum_sq_of_iIndepFun`, `minibatch_expected_similarity_le`,
  `minibatch_variance_le`, `minibatch_expected_similarity_pi_le`, `minibatch_variance_pi_le`.
* `\label{eq:mvr_step}`, `\label{algo}`: `mvrStepX`, `mvrStepG`,
  `mvrStepG_one`, `rennalaMvrInitG`, `rennalaMvrStepG`, `rennalaMvrStepG_one`, `rennalaMvrState`,
  `rennalaMvrX`, `rennalaMvrG`, `rennalaMvrSampleMeasure`, `indepFun_rennalaMvrX_batch`,
  `indepFun_rennalaMvrG_batch`, `memLp_two_rennalaMvrX`, `memLp_two_rennalaMvrG`.
* `\label{sec:quadratic_experiments}`: `tridiagQuadMatrix`, `tridiagQuadVec`, `tridiagQuadObj`,
  `tridiagQuadGrad`, `tridiagQuadInit`, `tridiagStochObj`, `tridiagStochGrad`,
  `tridiagNoiseMeasure`, `hasLowerBound_tridiagQuadObj`,
  `hasDifferentiableSampleLoss_tridiagStochObj`, `isUnbiasedBoundedVar_tridiagStochGrad`,
  `isMeanSquaredSmooth_tridiagStochGrad`, `hasLowerBound_tridiagQuadObj_100`,
  `isUnbiasedBoundedVar_tridiagStochGrad_100`, `isMeanSquaredSmooth_tridiagStochGrad_100`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2605_08871

/-! ### Problem setup and standing assumptions -/

section FixedComputationModel

/-- Fixed computation model for `n` heterogeneous parallel workers: each worker `i` has positive
per-gradient computation time `0 < τ i`, ordered nondecreasingly `τ 0 ≤ τ 1 ≤ ⋯ ≤ τ (n - 1)`. -/
def IsFixedComputationModel {n : ℕ} (τ : Fin n → ℝ) : Prop :=
  (∀ i, 0 < τ i) ∧ Monotone τ

/-- Defining formula for `Papers.arxiv_2605_08871.IsFixedComputationModel`. -/
theorem isFixedComputationModel_def {n : ℕ} (τ : Fin n → ℝ) :
    IsFixedComputationModel τ = ((∀ i, 0 < τ i) ∧ Monotone τ) := rfl

@[simp, grind =]
theorem isFixedComputationModel_iff {n : ℕ} {τ : Fin n → ℝ} :
    IsFixedComputationModel τ ↔ (∀ i, 0 < τ i) ∧ Monotone τ := Iff.rfl

namespace IsFixedComputationModel

/-- Positivity of every worker's computation time under `IsFixedComputationModel`. -/
theorem pos {n : ℕ} {τ : Fin n → ℝ} (h : IsFixedComputationModel τ) (i : Fin n) : 0 < τ i := h.1 i

/-- Nonnegativity of every worker's computation time under `IsFixedComputationModel`. -/
theorem nonneg {n : ℕ} {τ : Fin n → ℝ} (h : IsFixedComputationModel τ) (i : Fin n) : 0 ≤ τ i :=
  (h.pos i).le

/-- Monotonicity of worker computation times under `IsFixedComputationModel`. -/
theorem monotone {n : ℕ} {τ : Fin n → ℝ} (h : IsFixedComputationModel τ) : Monotone τ := h.2

end IsFixedComputationModel

end FixedComputationModel

section LowerBound

variable {E : Type*}

/-- Global lower-boundedness of an objective `f : E → ℝ` by `fStar : ℝ`: `∀ x, fStar ≤ f x`. -/
def HasLowerBound (f : E → ℝ) (fStar : ℝ) : Prop := ∀ x : E, fStar ≤ f x

/-- Defining formula for `Papers.arxiv_2605_08871.HasLowerBound`. -/
theorem hasLowerBound_def (f : E → ℝ) (fStar : ℝ) :
    HasLowerBound f fStar = ∀ x : E, fStar ≤ f x := rfl

@[simp, grind =]
theorem hasLowerBound_iff {f : E → ℝ} {fStar : ℝ} :
    HasLowerBound f fStar ↔ ∀ x : E, fStar ≤ f x := Iff.rfl

/-- Initial suboptimality gap `Δ = f x₀ - fStar` relative to a lower bound `fStar`. -/
def initialGap (f : E → ℝ) (x₀ : E) (fStar : ℝ) : ℝ := f x₀ - fStar

/-- Defining formula for `Papers.arxiv_2605_08871.initialGap`. -/
theorem initialGap_def (f : E → ℝ) (x₀ : E) (fStar : ℝ) :
    initialGap f x₀ fStar = f x₀ - fStar := rfl

@[simp, grind =]
theorem initialGap_apply (f : E → ℝ) (x₀ : E) (fStar : ℝ) :
    initialGap f x₀ fStar = f x₀ - fStar := rfl

/-- Nonnegativity of `initialGap f x₀ fStar` when `fStar` is a global lower bound of `f`. -/
theorem initialGap_nonneg_of_hasLowerBound {f : E → ℝ} {fStar : ℝ}
    (h : HasLowerBound f fStar) (x₀ : E) : 0 ≤ initialGap f x₀ fStar :=
  sub_nonneg.2 (h x₀)

end LowerBound

section StochasticAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ξ : Type*}

/-- Samplewise differentiability of a stochastic objective `stochObj : E → Ξ → ℝ` with stochastic
gradient `stochGrad : E → Ξ → E`. -/
def HasDifferentiableSampleLoss (stochObj : E → Ξ → ℝ) (stochGrad : E → Ξ → E) : Prop :=
  ∀ ξ x, HasFDerivAt (fun y ↦ stochObj y ξ) (innerSL ℝ (stochGrad x ξ)) x

/-- Defining formula for `Papers.arxiv_2605_08871.HasDifferentiableSampleLoss`. -/
theorem hasDifferentiableSampleLoss_def (stochObj : E → Ξ → ℝ) (stochGrad : E → Ξ → E) :
    HasDifferentiableSampleLoss stochObj stochGrad =
      ∀ ξ x, HasFDerivAt (fun y ↦ stochObj y ξ) (innerSL ℝ (stochGrad x ξ)) x := rfl

@[simp, grind =]
theorem hasDifferentiableSampleLoss_iff {stochObj : E → Ξ → ℝ} {stochGrad : E → Ξ → E} :
    HasDifferentiableSampleLoss stochObj stochGrad ↔
      ∀ ξ x, HasFDerivAt (fun y ↦ stochObj y ξ) (innerSL ℝ (stochGrad x ξ)) x := Iff.rfl

end StochasticAssumptions

section MeasureAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {Ξ : Type*} [MeasurableSpace Ξ]

/-- Unbiasedness and bounded variance `σ ^ 2` of a jointly strongly measurable stochastic gradient
mapping `stochGrad : E → Ξ → E` for `gradF : E → E` under a probability distribution `μ` on `Ξ`. -/
def IsUnbiasedBoundedVar (μ : Measure Ξ) (gradF : E → E) (stochGrad : E → Ξ → E) (σ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 ≤ σ ∧ StronglyMeasurable (Function.uncurry stochGrad) ∧
    (∀ x, MemLp (stochGrad x) 2 μ) ∧ (∀ x, ∫ ξ, stochGrad x ξ ∂μ = gradF x) ∧
    ∀ x, ∫ ξ, ‖stochGrad x ξ - gradF x‖ ^ 2 ∂μ ≤ σ ^ 2

/-- Defining formula for `Papers.arxiv_2605_08871.IsUnbiasedBoundedVar`. -/
theorem isUnbiasedBoundedVar_def (μ : Measure Ξ) (gradF : E → E) (stochGrad : E → Ξ → E) (σ : ℝ) :
    IsUnbiasedBoundedVar μ gradF stochGrad σ =
      (IsProbabilityMeasure μ ∧ 0 ≤ σ ∧ StronglyMeasurable (Function.uncurry stochGrad) ∧
        (∀ x, MemLp (stochGrad x) 2 μ) ∧ (∀ x, ∫ ξ, stochGrad x ξ ∂μ = gradF x) ∧
        ∀ x, ∫ ξ, ‖stochGrad x ξ - gradF x‖ ^ 2 ∂μ ≤ σ ^ 2) := rfl

@[simp, grind =]
theorem isUnbiasedBoundedVar_iff {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ} :
    IsUnbiasedBoundedVar μ gradF stochGrad σ ↔
      IsProbabilityMeasure μ ∧ 0 ≤ σ ∧ StronglyMeasurable (Function.uncurry stochGrad) ∧
        (∀ x, MemLp (stochGrad x) 2 μ) ∧ (∀ x, ∫ ξ, stochGrad x ξ ∂μ = gradF x) ∧
        ∀ x, ∫ ξ, ‖stochGrad x ξ - gradF x‖ ^ 2 ∂μ ≤ σ ^ 2 := Iff.rfl

namespace IsUnbiasedBoundedVar

/-- The underlying sample law `μ` is a probability measure. -/
theorem isProbabilityMeasure {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (h : IsUnbiasedBoundedVar μ gradF stochGrad σ) : IsProbabilityMeasure μ := h.1

/-- Nonnegativity of the standard-deviation bound `σ`. -/
theorem sigma_nonneg {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (h : IsUnbiasedBoundedVar μ gradF stochGrad σ) : 0 ≤ σ := h.2.1

/-- Joint strong measurability of `(x, ξ) ↦ stochGrad x ξ`. -/
theorem stronglyMeasurable_uncurry {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (h : IsUnbiasedBoundedVar μ gradF stochGrad σ) :
    StronglyMeasurable (Function.uncurry stochGrad) := h.2.2.1

/-- Strong measurability of `ξ ↦ stochGrad x ξ` for each fixed `x`. -/
theorem stronglyMeasurable_apply {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (h : IsUnbiasedBoundedVar μ gradF stochGrad σ) (x : E) : StronglyMeasurable (stochGrad x) :=
  h.stronglyMeasurable_uncurry.of_uncurry_left

/-- Square-integrability `MemLp (stochGrad x) 2 μ` for every `x`. -/
theorem memLp {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (h : IsUnbiasedBoundedVar μ gradF stochGrad σ) (x : E) : MemLp (stochGrad x) 2 μ :=
  h.2.2.2.1 x

/-- Bochner integrability of `ξ ↦ stochGrad x ξ` under `μ` for every `x`. -/
theorem integrable {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (h : IsUnbiasedBoundedVar μ gradF stochGrad σ) (x : E) : Integrable (stochGrad x) μ :=
  have := h.isProbabilityMeasure; (h.memLp x).integrable one_le_two

/-- Unbiasedness `∫ ξ, stochGrad x ξ ∂μ = gradF x` for every `x`. -/
theorem unbiased {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (h : IsUnbiasedBoundedVar μ gradF stochGrad σ) (x : E) :
    ∫ ξ, stochGrad x ξ ∂μ = gradF x := h.2.2.2.2.1 x

/-- Uniform variance bound `∫ ξ, ‖stochGrad x ξ - gradF x‖ ^ 2 ∂μ ≤ σ ^ 2` for every `x`. -/
theorem variance_le {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (h : IsUnbiasedBoundedVar μ gradF stochGrad σ) (x : E) :
    ∫ ξ, ‖stochGrad x ξ - gradF x‖ ^ 2 ∂μ ≤ σ ^ 2 := h.2.2.2.2.2 x

/-- Square-integrability of the centered gradient noise `ξ ↦ stochGrad x ξ - gradF x`. -/
theorem memLp_sub_grad {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (h : IsUnbiasedBoundedVar μ gradF stochGrad σ) (x : E) :
    MemLp (fun ξ ↦ stochGrad x ξ - gradF x) 2 μ :=
  have := h.isProbabilityMeasure; (h.memLp x).sub (memLp_const (gradF x))

/-- Integrability of the squared gradient noise `ξ ↦ ‖stochGrad x ξ - gradF x‖ ^ 2`. -/
theorem integrable_norm_sub_grad_sq {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E}
    {σ : ℝ} (h : IsUnbiasedBoundedVar μ gradF stochGrad σ) (x : E) :
    Integrable (fun ξ ↦ ‖stochGrad x ξ - gradF x‖ ^ 2) μ :=
  (h.memLp_sub_grad x).integrable_norm_pow two_ne_zero

end IsUnbiasedBoundedVar

end MeasureAssumptions

section MeanSquaredSmooth

variable {E : Type*} [NormedAddCommGroup E] {Ξ : Type*} [MeasurableSpace Ξ]

/-- Integrability of `ξ ↦ ‖u ξ - v ξ‖ ^ 2` for two `L²(μ)` random vectors `u` and `v`. -/
theorem integrable_norm_sub_sq_of_memLp_two {μ : Measure Ξ} {u v : Ξ → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun ξ ↦ ‖u ξ - v ξ‖ ^ 2) μ :=
  (hu.sub hv).integrable_norm_pow two_ne_zero

/-- Mean-squared smoothness of a stochastic gradient mapping `stochGrad : E → Ξ → E` under `μ` with
constant `Lbar > 0`. -/
def IsMeanSquaredSmooth (μ : Measure Ξ) (stochGrad : E → Ξ → E) (Lbar : ℝ) : Prop :=
  0 < Lbar ∧ (∀ x y, Integrable (fun ξ ↦ ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2) μ) ∧
    ∀ x y, ∫ ξ, ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2 ∂μ ≤ Lbar ^ 2 * ‖x - y‖ ^ 2

/-- Defining formula for `Papers.arxiv_2605_08871.IsMeanSquaredSmooth`. -/
theorem isMeanSquaredSmooth_def (μ : Measure Ξ) (stochGrad : E → Ξ → E) (Lbar : ℝ) :
    IsMeanSquaredSmooth μ stochGrad Lbar =
      (0 < Lbar ∧ (∀ x y, Integrable (fun ξ ↦ ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2) μ) ∧
        ∀ x y, ∫ ξ, ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2 ∂μ ≤ Lbar ^ 2 * ‖x - y‖ ^ 2) := rfl

@[simp, grind =]
theorem isMeanSquaredSmooth_iff {μ : Measure Ξ} {stochGrad : E → Ξ → E} {Lbar : ℝ} :
    IsMeanSquaredSmooth μ stochGrad Lbar ↔
      0 < Lbar ∧ (∀ x y, Integrable (fun ξ ↦ ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2) μ) ∧
        ∀ x y, ∫ ξ, ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2 ∂μ ≤ Lbar ^ 2 * ‖x - y‖ ^ 2 := Iff.rfl

namespace IsMeanSquaredSmooth

/-- Strict positivity of the mean-squared smoothness constant `Lbar`. -/
theorem pos {μ : Measure Ξ} {stochGrad : E → Ξ → E} {Lbar : ℝ}
    (h : IsMeanSquaredSmooth μ stochGrad Lbar) : 0 < Lbar := h.1

/-- Nonnegativity of the mean-squared smoothness constant `Lbar`. -/
theorem nonneg {μ : Measure Ξ} {stochGrad : E → Ξ → E} {Lbar : ℝ}
    (h : IsMeanSquaredSmooth μ stochGrad Lbar) : 0 ≤ Lbar := h.pos.le

/-- Integrability of `ξ ↦ ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2` for all `x, y`. -/
theorem integrable_norm_sub_sq {μ : Measure Ξ} {stochGrad : E → Ξ → E} {Lbar : ℝ}
    (h : IsMeanSquaredSmooth μ stochGrad Lbar) (x y : E) :
    Integrable (fun ξ ↦ ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2) μ := h.2.1 x y

/-- Second-moment smoothness bound
`∫ ξ, ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2 ∂μ ≤ Lbar ^ 2 * ‖x - y‖ ^ 2`. -/
theorem integral_norm_sub_sq_le {μ : Measure Ξ} {stochGrad : E → Ξ → E} {Lbar : ℝ}
    (h : IsMeanSquaredSmooth μ stochGrad Lbar) (x y : E) :
    ∫ ξ, ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2 ∂μ ≤ Lbar ^ 2 * ‖x - y‖ ^ 2 := h.2.2 x y

end IsMeanSquaredSmooth

end MeanSquaredSmooth

/-! ### Smoothness, expected similarity, and minibatch variance reduction -/

section Smoothness

private lemma norm_integral_sq_le_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {u : Ξ → E} (hu : MemLp u 2 μ) : ‖∫ ξ, u ξ ∂μ‖ ^ 2 ≤ ∫ ξ, ‖u ξ‖ ^ 2 ∂μ := by
  have hvar := ProbabilityTheory.variance_nonneg (fun ξ ↦ ‖u ξ‖) μ
  rw [ProbabilityTheory.variance_eq_sub hu.norm] at hvar
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm u) 2).trans
    (by simpa only [Pi.pow_apply, sub_nonneg] using hvar)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {Ξ : Type*} [MeasurableSpace Ξ]

/-- Mean-squared smoothness with constant `Lbar` implies `Lbar`-Lipschitz continuity of the exact
gradient `gradF`: `‖gradF x - gradF y‖ ≤ Lbar * ‖x - y‖` for all `x, y : E`. -/
theorem norm_grad_sub_le_of_isMeanSquaredSmooth {μ : Measure Ξ} {gradF : E → E}
    {stochGrad : E → Ξ → E} {σ Lbar : ℝ}
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (x y : E) :
    ‖gradF x - gradF y‖ ≤ Lbar * ‖x - y‖ := by
  have := hubv.isProbabilityMeasure
  have hsub : ∫ ξ, (stochGrad x ξ - stochGrad y ξ) ∂μ = gradF x - gradF y := by
    rw [integral_sub (hubv.integrable x) (hubv.integrable y), hubv.unbiased x, hubv.unbiased y]
  refine le_of_sq_le_sq ?_ (mul_nonneg hmss.nonneg (norm_nonneg _))
  rw [← hsub, mul_pow]
  exact (norm_integral_sq_le_integral_norm_sq ((hubv.memLp x).sub (hubv.memLp y))).trans
    (hmss.integral_norm_sub_sq_le x y)

/-- If `f : E → ℝ` has gradient `gradF` everywhere and `stochGrad` satisfies unbiased bounded
variance and mean-squared smoothness with constant `Lbar`, then `f` is `Lbar`-smooth in the sense of
`TauCeti.HasLipschitzGrad Lbar f gradF`. -/
theorem hasLipschitzGrad_of_isMeanSquaredSmooth {μ : Measure Ξ} {f : E → ℝ} {gradF : E → E}
    {stochGrad : E → Ξ → E} {σ Lbar : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) :
    TauCeti.HasLipschitzGrad Lbar f gradF :=
  ⟨hmss.nonneg, hf, norm_grad_sub_le_of_isMeanSquaredSmooth hubv hmss⟩

end Smoothness

section ExpectedSimilarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] {Ξ : Type*} [MeasurableSpace Ξ]

/-- Exact bias-variance decomposition for stochastic gradient differences:
`∫ ξ, ‖stochGrad x ξ - stochGrad y ξ - (gradF x - gradF y)‖ ^ 2 ∂μ =
  (∫ ξ, ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2 ∂μ) - ‖gradF x - gradF y‖ ^ 2`. -/
theorem expected_similarity_eq {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ) (x y : E) :
    ∫ ξ, ‖stochGrad x ξ - stochGrad y ξ - (gradF x - gradF y)‖ ^ 2 ∂μ =
      (∫ ξ, ‖stochGrad x ξ - stochGrad y ξ‖ ^ 2 ∂μ) - ‖gradF x - gradF y‖ ^ 2 := by
  have := hubv.isProbabilityMeasure
  set u : Ξ → E := fun ξ ↦ stochGrad x ξ - stochGrad y ξ
  set m : E := gradF x - gradF y
  have hu : MemLp u 2 μ := (hubv.memLp x).sub (hubv.memLp y)
  have hu_int : Integrable u μ := hu.integrable one_le_two
  have hmean : ∫ ξ, u ξ ∂μ = m := by
    change ∫ ξ, (stochGrad x ξ - stochGrad y ξ) ∂μ = gradF x - gradF y
    rw [integral_sub (hubv.integrable x) (hubv.integrable y), hubv.unbiased x, hubv.unbiased y]
  have hu_sq := hu.integrable_norm_pow two_ne_zero
  have hinner_int : Integrable (fun ξ ↦ ⟪u ξ, m⟫) μ := hu_int.inner_const m
  have heq : ∫ ξ, ‖stochGrad x ξ - stochGrad y ξ - (gradF x - gradF y)‖ ^ 2 ∂μ =
      ∫ ξ, ((‖u ξ‖ ^ 2 - 2 * ⟪u ξ, m⟫) + ‖m‖ ^ 2) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
      have hns := norm_sub_sq_real (u ξ) m; linarith)
  have hinner_val : ∫ ξ, ⟪u ξ, m⟫ ∂μ = ‖m‖ ^ 2 := by
    simp_rw [real_inner_comm m]; rw [integral_inner hu_int m, hmean, real_inner_self_eq_norm_sq]
  rw [heq, integral_add (f := fun ξ ↦ ‖u ξ‖ ^ 2 - 2 * ⟪u ξ, m⟫) (g := fun _ ↦ ‖m‖ ^ 2)
      (hu_sq.sub (hinner_int.const_mul 2)) (integrable_const _),
    integral_sub (f := fun ξ ↦ ‖u ξ‖ ^ 2) (g := fun ξ ↦ 2 * ⟪u ξ, m⟫)
      hu_sq (hinner_int.const_mul 2),
    integral_const_mul, hinner_val, integral_const, probReal_univ, one_smul]
  ring

/-- Expected similarity under mean-squared smoothness: the centered second moment of stochastic
gradient differences is bounded by `Lbar ^ 2 * ‖x - y‖ ^ 2`. -/
theorem expected_similarity_of_isMeanSquaredSmooth {μ : Measure Ξ} {gradF : E → E}
    {stochGrad : E → Ξ → E} {σ Lbar : ℝ}
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (x y : E) :
    ∫ ξ, ‖stochGrad x ξ - stochGrad y ξ - (gradF x - gradF y)‖ ^ 2 ∂μ ≤ Lbar ^ 2 * ‖x - y‖ ^ 2 := by
  rw [expected_similarity_eq hubv x y]
  linarith [hmss.integral_norm_sub_sq_le x y, sq_nonneg ‖gradF x - gradF y‖]

end ExpectedSimilarity

section MinibatchVarianceReduction

private lemma norm_finset_sum_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 = (∑ i ∈ s, ‖v i‖ ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪v i, v j⟫ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, norm_add_sq_real, ih, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha, inner_sum]
    have hsplit : ∑ i ∈ s, ∑ j ∈ (insert a s).erase i, ⟪v i, v j⟫ =
        (∑ i ∈ s, ⟪v i, v a⟫) + ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪v i, v j⟫ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.erase_insert_of_ne (fun h : a = i ↦ ha (h ▸ hi)),
        Finset.sum_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    rw [hsplit, show ∑ i ∈ s, ⟪v i, v a⟫ = ∑ i ∈ s, ⟪v a, v i⟫ from
      Finset.sum_congr rfl fun i _ ↦ real_inner_comm (v a) (v i)]; ring

private lemma const_eq_inv_smul_sum {F : Type*} [AddCommMonoid F] [Module ℝ F] {B : ℕ}
    (hB : 0 < (B : ℝ)) (v : F) : v = (B : ℝ)⁻¹ • ∑ _j : Fin B, v := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hB.ne', one_smul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Mean-squared norm identity for a finite family of independent zero-mean `L²` random vectors in a
real Hilbert space: `∫ ω, ‖∑ j, Z j ω‖ ^ 2 ∂P = ∑ j, ∫ ω, ‖Z j ω‖ ^ 2 ∂P`. -/
theorem integral_norm_sum_sq_of_iIndepFun {B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Fin B → Ω → E}
    (hindep : iIndepFun Z P) (hmem : ∀ j, MemLp (Z j) 2 P) (hzero : ∀ j, ∫ ω, Z j ω ∂P = 0) :
    ∫ ω, ‖∑ j, Z j ω‖ ^ 2 ∂P = ∑ j, ∫ ω, ‖Z j ω‖ ^ 2 ∂P := by
  have hsq_int : ∀ j, Integrable (fun ω ↦ ‖Z j ω‖ ^ 2) P := fun j ↦
    (hmem j).integrable_norm_pow two_ne_zero
  have hinner_int : ∀ i j, Integrable (fun ω ↦ ⟪Z i ω, Z j ω⟫) P := fun i j ↦
    (((hmem i).norm.integrable_mul (hmem j).norm).mono'
      ((hmem i).aestronglyMeasurable.inner (hmem j).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm (Z i ω) (Z j ω)))
  have hoff_zero : ∀ i (j : Fin B), j ≠ i → ∫ ω, ⟪Z i ω, Z j ω⟫ ∂P = 0 := fun i j hij ↦ by
    have hbilin := (hindep.indepFun hij.symm).integral_bilin ((hmem i).integrable one_le_two)
      ((hmem j).integrable one_le_two) (innerSL ℝ (E := E))
    rw [hzero i, hzero j] at hbilin
    exact hbilin.trans (inner_zero_left 0)
  simp_rw [fun ω ↦ norm_finset_sum_sq Finset.univ (fun j ↦ Z j ω)]
  rw [integral_add (integrable_finsetSum _ fun j _ ↦ hsq_int j)
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hinner_int i j),
    integral_finsetSum _ (fun j _ ↦ hsq_int j),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hinner_int i j)]
  have hoff_sum : (∑ i : Fin B, ∫ ω, ∑ j ∈ Finset.univ.erase i, ⟪Z i ω, Z j ω⟫ ∂P) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hinner_int i j]
    exact Finset.sum_eq_zero fun j hj ↦ hoff_zero i j (Finset.ne_of_mem_erase hj)
  rw [hoff_sum, add_zero]

section MinibatchIID

variable {Ξ : Type*} [MeasurableSpace Ξ]

private lemma integral_norm_minibatch_zero_mean_sq_le {B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure Ξ} [IsProbabilityMeasure μ] {g : Ξ → E} {C : ℝ}
    {ξ : Fin B → Ω → Ξ} (hB : 1 ≤ B) (hindep : iIndepFun ξ P) (hlaw : ∀ j, HasLaw (ξ j) μ P)
    (hg_meas : StronglyMeasurable g) (hg_mem : MemLp g 2 μ) (hg_zero : ∫ z, g z ∂μ = 0)
    (hC : ∫ z, ‖g z‖ ^ 2 ∂μ ≤ C) :
    ∫ ω, ‖(B : ℝ)⁻¹ • ∑ j, g (ξ j ω)‖ ^ 2 ∂P ≤ C / B := by
  have hP : IsProbabilityMeasure P := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  let Z : Fin B → Ω → E := fun j ω ↦ g (ξ j ω)
  have hZ_indep : iIndepFun Z P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas.measurable)
  have hZ_mem : ∀ j, MemLp (Z j) 2 P := fun j ↦ (hlaw j).memLp_fun_comp hg_mem
  have hZ_zero : ∀ j, ∫ ω, Z j ω ∂P = 0 := fun j ↦ by
    rw [show Z j = g ∘ ξ j from rfl, (hlaw j).integral_comp hg_meas.aestronglyMeasurable, hg_zero]
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have hpt : ∀ ω, ‖(B : ℝ)⁻¹ • ∑ j, g (ξ j ω)‖ ^ 2 = ((B : ℝ)⁻¹) ^ 2 * ‖∑ j, Z j ω‖ ^ 2 :=
    fun ω ↦ by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hBpos.le), mul_pow]
  simp_rw [hpt, integral_const_mul, integral_norm_sum_sq_of_iIndepFun hZ_indep hZ_mem hZ_zero]
  have hj_le : ∀ j : Fin B, ∫ ω, ‖Z j ω‖ ^ 2 ∂P ≤ C := fun j ↦ by
    have heq : ∫ ω, ‖Z j ω‖ ^ 2 ∂P = ∫ z, ‖g z‖ ^ 2 ∂μ :=
      (hlaw j).integral_comp (f := fun z ↦ ‖g z‖ ^ 2) (hg_meas.norm.pow 2).aestronglyMeasurable
    exact heq.trans_le hC
  calc ((B : ℝ)⁻¹) ^ 2 * ∑ j : Fin B, ∫ ω, ‖Z j ω‖ ^ 2 ∂P
      ≤ ((B : ℝ)⁻¹) ^ 2 * ∑ _j : Fin B, C := by gcongr with j; exact hj_le j
    _ = ((B : ℝ)⁻¹) ^ 2 * ((B : ℝ) * C) := by simp [Finset.sum_const]
    _ = C / B := by field_simp [hBpos.ne']

/-- Minibatch expected similarity bound for `B ≥ 1` i.i.d. samples `ξ : Fin B → Ω → Ξ` drawn from
`μ`: the mean-squared norm of the centered minibatch gradient difference between `y` and `x` is at
most `(Lbar ^ 2 / B) * ‖y - x‖ ^ 2`. -/
theorem minibatch_expected_similarity_le {B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ Lbar : ℝ}
    {ξ : Fin B → Ω → Ξ} (hB : 1 ≤ B) (hindep : iIndepFun ξ P) (hlaw : ∀ j, HasLaw (ξ j) μ P)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (x y : E) :
    ∫ ω, ‖(B : ℝ)⁻¹ • (∑ j, stochGrad y (ξ j ω)) - gradF y + gradF x -
        (B : ℝ)⁻¹ • (∑ j, stochGrad x (ξ j ω))‖ ^ 2 ∂P ≤ (Lbar ^ 2 / B) * ‖y - x‖ ^ 2 := by
  have := hubv.isProbabilityMeasure
  let g : Ξ → E := fun z ↦ stochGrad y z - stochGrad x z - (gradF y - gradF x)
  have hg_zero : ∫ z, g z ∂μ = 0 := by
    have h1 : ∫ z, g z ∂μ =
        (∫ z, (stochGrad y z - stochGrad x z) ∂μ) - ∫ _z, (gradF y - gradF x) ∂μ :=
      integral_sub ((hubv.integrable y).sub (hubv.integrable x)) (integrable_const _)
    rw [h1, integral_sub (hubv.integrable y) (hubv.integrable x),
      hubv.unbiased y, hubv.unbiased x, integral_const, probReal_univ, one_smul, sub_self]
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have halg : ∀ ω, (B : ℝ)⁻¹ • (∑ j, stochGrad y (ξ j ω)) - gradF y + gradF x -
      (B : ℝ)⁻¹ • (∑ j, stochGrad x (ξ j ω)) = (B : ℝ)⁻¹ • ∑ j, g (ξ j ω) := fun ω ↦ by
    conv_lhs => rw [const_eq_inv_smul_sum hBpos (gradF y), const_eq_inv_smul_sum hBpos (gradF x)]
    simp only [g, ← smul_sub, ← smul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact congrArg ((B : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun _ _ ↦ by abel)
  simp_rw [halg]
  have hle := integral_norm_minibatch_zero_mean_sq_le hB hindep hlaw
    (((hubv.stronglyMeasurable_apply y).sub (hubv.stronglyMeasurable_apply x)).sub
      stronglyMeasurable_const)
    (((hubv.memLp y).sub (hubv.memLp x)).sub (memLp_const _)) hg_zero
    (expected_similarity_of_isMeanSquaredSmooth hubv hmss y x)
  rwa [mul_div_right_comm] at hle

/-- Minibatch variance bound for `B ≥ 1` i.i.d. samples `ξ : Fin B → Ω → Ξ` drawn from `μ`:
`∫ ω, ‖(B : ℝ)⁻¹ • (∑ j, stochGrad x (ξ j ω)) - gradF x‖ ^ 2 ∂P ≤ σ ^ 2 / B`. -/
theorem minibatch_variance_le {B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    {ξ : Fin B → Ω → Ξ} (hB : 1 ≤ B) (hindep : iIndepFun ξ P) (hlaw : ∀ j, HasLaw (ξ j) μ P)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ) (x : E) :
    ∫ ω, ‖(B : ℝ)⁻¹ • (∑ j, stochGrad x (ξ j ω)) - gradF x‖ ^ 2 ∂P ≤ σ ^ 2 / B := by
  have := hubv.isProbabilityMeasure
  let g : Ξ → E := fun z ↦ stochGrad x z - gradF x
  have hg_zero : ∫ z, g z ∂μ = 0 := by
    rw [integral_sub (hubv.integrable x) (integrable_const (gradF x)),
      hubv.unbiased x, integral_const, probReal_univ, one_smul, sub_self]
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have halg : ∀ ω, (B : ℝ)⁻¹ • (∑ j, stochGrad x (ξ j ω)) - gradF x =
      (B : ℝ)⁻¹ • ∑ j, g (ξ j ω) := fun ω ↦ by
    conv_lhs => rw [const_eq_inv_smul_sum hBpos (gradF x)]
    simp only [g, ← smul_sub, ← Finset.sum_sub_distrib]
  simp_rw [halg]
  exact integral_norm_minibatch_zero_mean_sq_le hB hindep hlaw
    ((hubv.stronglyMeasurable_apply x).sub stronglyMeasurable_const)
    (hubv.memLp_sub_grad x) hg_zero (hubv.variance_le x)

/-- Minibatch expected similarity bound directly on `Measure.pi (fun _ : Fin B ↦ μ)`. -/
theorem minibatch_expected_similarity_pi_le {B : ℕ} {μ : Measure Ξ} {gradF : E → E}
    {stochGrad : E → Ξ → E} {σ Lbar : ℝ} (hB : 1 ≤ B)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (x y : E) :
    ∫ batch, ‖(B : ℝ)⁻¹ • (∑ j, stochGrad y (batch j)) - gradF y + gradF x -
        (B : ℝ)⁻¹ • (∑ j, stochGrad x (batch j))‖ ^ 2 ∂Measure.pi (fun _ : Fin B ↦ μ) ≤
      (Lbar ^ 2 / B) * ‖y - x‖ ^ 2 :=
  have := hubv.isProbabilityMeasure
  minibatch_expected_similarity_le (ξ := fun j (batch : Fin B → Ξ) ↦ batch j) hB
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin B ↦ μ) j).hasLaw) hubv hmss x y

/-- Minibatch variance bound directly on `Measure.pi (fun _ : Fin B ↦ μ)`. -/
theorem minibatch_variance_pi_le {B : ℕ} {μ : Measure Ξ} {gradF : E → E}
    {stochGrad : E → Ξ → E} {σ : ℝ} (hB : 1 ≤ B)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ) (x : E) :
    ∫ batch, ‖(B : ℝ)⁻¹ • (∑ j, stochGrad x (batch j)) - gradF x‖ ^ 2
        ∂Measure.pi (fun _ : Fin B ↦ μ) ≤ σ ^ 2 / B :=
  have := hubv.isProbabilityMeasure
  minibatch_variance_le (ξ := fun j (batch : Fin B → Ξ) ↦ batch j) hB
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin B ↦ μ) j).hasLaw) hubv x

end MinibatchIID

end MinibatchVarianceReduction

/-! ### Momentum Variance Reduction (MVR), Rennala MVR, and canonical sample space -/

section Algorithms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ξ : Type*}

/-- Single-step model update `x⁺ = x - γ • g` of MVR and Rennala MVR. -/
def mvrStepX (γ : ℝ) (x g : E) : E := x - γ • g

/-- Defining formula for `Papers.arxiv_2605_08871.mvrStepX`. -/
theorem mvrStepX_def (γ : ℝ) (x g : E) : mvrStepX γ x g = x - γ • g := rfl

@[simp, grind =]
theorem mvrStepX_apply (γ : ℝ) (x g : E) : mvrStepX γ x g = x - γ • g := rfl

/-- Single-sample MVR gradient estimator update
`g⁺ = stochGrad xNext ξ + (1 - p) • (g - stochGrad x ξ)`. -/
def mvrStepG (stochGrad : E → Ξ → E) (p : ℝ) (x xNext g : E) (ξ : Ξ) : E :=
  stochGrad xNext ξ + (1 - p) • (g - stochGrad x ξ)

/-- Defining formula for `Papers.arxiv_2605_08871.mvrStepG`. -/
theorem mvrStepG_def (stochGrad : E → Ξ → E) (p : ℝ) (x xNext g : E) (ξ : Ξ) :
    mvrStepG stochGrad p x xNext g ξ = stochGrad xNext ξ + (1 - p) • (g - stochGrad x ξ) := rfl

@[simp, grind =]
theorem mvrStepG_apply (stochGrad : E → Ξ → E) (p : ℝ) (x xNext g : E) (ξ : Ξ) :
    mvrStepG stochGrad p x xNext g ξ = stochGrad xNext ξ + (1 - p) • (g - stochGrad x ξ) := rfl

/-- Setting `p = 1` in `mvrStepG` recovers the single-sample SGD gradient `stochGrad xNext ξ`. -/
@[grind =]
theorem mvrStepG_one (stochGrad : E → Ξ → E) (x xNext g : E) (ξ : Ξ) :
    mvrStepG stochGrad 1 x xNext g ξ = stochGrad xNext ξ := by simp [mvrStepG]

/-- Initial minibatch gradient estimator `g⁰ = B₀⁻¹ • ∑ j, stochGrad x₀ (initBatch j)` of
Rennala MVR with initialization batch size `B₀`. -/
def rennalaMvrInitG {B₀ : ℕ} (stochGrad : E → Ξ → E) (x₀ : E) (initBatch : Fin B₀ → Ξ) : E :=
  (B₀ : ℝ)⁻¹ • ∑ j, stochGrad x₀ (initBatch j)

/-- Defining formula for `Papers.arxiv_2605_08871.rennalaMvrInitG`. -/
theorem rennalaMvrInitG_def {B₀ : ℕ} (stochGrad : E → Ξ → E) (x₀ : E) (initBatch : Fin B₀ → Ξ) :
    rennalaMvrInitG stochGrad x₀ initBatch = (B₀ : ℝ)⁻¹ • ∑ j, stochGrad x₀ (initBatch j) := rfl

@[simp, grind =]
theorem rennalaMvrInitG_apply {B₀ : ℕ} (stochGrad : E → Ξ → E) (x₀ : E) (initBatch : Fin B₀ → Ξ) :
    rennalaMvrInitG stochGrad x₀ initBatch = (B₀ : ℝ)⁻¹ • ∑ j, stochGrad x₀ (initBatch j) := rfl

/-- Minibatch MVR gradient estimator update of Rennala MVR:
`g^{k+1} = B⁻¹ • ∑ j, stochGrad xNext (batch j) +
  (1 - p) • (g - B⁻¹ • ∑ j, stochGrad x (batch j))`. -/
def rennalaMvrStepG {B : ℕ} (stochGrad : E → Ξ → E) (p : ℝ) (x xNext g : E)
    (batch : Fin B → Ξ) : E :=
  (B : ℝ)⁻¹ • (∑ j, stochGrad xNext (batch j)) +
    (1 - p) • (g - (B : ℝ)⁻¹ • ∑ j, stochGrad x (batch j))

/-- Defining formula for `Papers.arxiv_2605_08871.rennalaMvrStepG`. -/
theorem rennalaMvrStepG_def {B : ℕ} (stochGrad : E → Ξ → E) (p : ℝ) (x xNext g : E)
    (batch : Fin B → Ξ) :
    rennalaMvrStepG stochGrad p x xNext g batch =
      (B : ℝ)⁻¹ • (∑ j, stochGrad xNext (batch j)) +
        (1 - p) • (g - (B : ℝ)⁻¹ • ∑ j, stochGrad x (batch j)) := rfl

@[simp, grind =]
theorem rennalaMvrStepG_apply {B : ℕ} (stochGrad : E → Ξ → E) (p : ℝ) (x xNext g : E)
    (batch : Fin B → Ξ) :
    rennalaMvrStepG stochGrad p x xNext g batch =
      (B : ℝ)⁻¹ • (∑ j, stochGrad xNext (batch j)) +
        (1 - p) • (g - (B : ℝ)⁻¹ • ∑ j, stochGrad x (batch j)) := rfl

/-- Setting `p = 1` in `rennalaMvrStepG` cancels the previous-iterate gradient sum `g⁻` and recovers
the plain minibatch SGD estimator `B⁻¹ • ∑ j, stochGrad xNext (batch j)` (Rennala SGD). -/
@[grind =]
theorem rennalaMvrStepG_one {B : ℕ} (stochGrad : E → Ξ → E) (x xNext g : E)
    (batch : Fin B → Ξ) :
    rennalaMvrStepG stochGrad 1 x xNext g batch = (B : ℝ)⁻¹ • ∑ j, stochGrad xNext (batch j) := by
  simp [rennalaMvrStepG]

/-- Coupled `(x^k, g^k)` state trajectory of Rennala MVR driven by an initialization minibatch
`initBatch : Fin B₀ → Ξ` and per-iteration minibatches `batches : ℕ → Fin B → Ξ`. -/
def rennalaMvrState {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) : ℕ → E × E
  | 0 => (x₀, rennalaMvrInitG stochGrad x₀ initBatch)
  | k + 1 =>
    let st := rennalaMvrState stochGrad γ p x₀ initBatch batches k
    let xNext := mvrStepX γ st.1 st.2
    (xNext, rennalaMvrStepG stochGrad p st.1 xNext st.2 (batches k))

/-- Defining recursion for `Papers.arxiv_2605_08871.rennalaMvrState`. -/
theorem rennalaMvrState_def {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) (k : ℕ) :
    rennalaMvrState stochGrad γ p x₀ initBatch batches k =
      match k with
      | 0 => (x₀, rennalaMvrInitG stochGrad x₀ initBatch)
      | k + 1 =>
        let st := rennalaMvrState stochGrad γ p x₀ initBatch batches k
        let xNext := mvrStepX γ st.1 st.2
        (xNext, rennalaMvrStepG stochGrad p st.1 xNext st.2 (batches k)) := by
  cases k <;> rfl

@[simp]
theorem rennalaMvrState_zero {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) :
    rennalaMvrState stochGrad γ p x₀ initBatch batches 0 =
      (x₀, rennalaMvrInitG stochGrad x₀ initBatch) := rfl

@[simp]
theorem rennalaMvrState_succ {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) (k : ℕ) :
    rennalaMvrState stochGrad γ p x₀ initBatch batches (k + 1) =
      let st := rennalaMvrState stochGrad γ p x₀ initBatch batches k
      let xNext := mvrStepX γ st.1 st.2
      (xNext, rennalaMvrStepG stochGrad p st.1 xNext st.2 (batches k)) := rfl

/-- Model iterate sequence `x^k` of Rennala MVR. -/
def rennalaMvrX {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) (k : ℕ) : E :=
  (rennalaMvrState stochGrad γ p x₀ initBatch batches k).1

/-- Defining formula for `Papers.arxiv_2605_08871.rennalaMvrX`. -/
theorem rennalaMvrX_def {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) (k : ℕ) :
    rennalaMvrX stochGrad γ p x₀ initBatch batches k =
      (rennalaMvrState stochGrad γ p x₀ initBatch batches k).1 := rfl

/-- Gradient estimator sequence `g^k` of Rennala MVR. -/
def rennalaMvrG {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) (k : ℕ) : E :=
  (rennalaMvrState stochGrad γ p x₀ initBatch batches k).2

/-- Defining formula for `Papers.arxiv_2605_08871.rennalaMvrG`. -/
theorem rennalaMvrG_def {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) (k : ℕ) :
    rennalaMvrG stochGrad γ p x₀ initBatch batches k =
      (rennalaMvrState stochGrad γ p x₀ initBatch batches k).2 := rfl

@[simp, grind =]
theorem rennalaMvrX_zero {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) :
    rennalaMvrX stochGrad γ p x₀ initBatch batches 0 = x₀ := rfl

@[simp, grind =]
theorem rennalaMvrG_zero {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) :
    rennalaMvrG stochGrad γ p x₀ initBatch batches 0 = rennalaMvrInitG stochGrad x₀ initBatch :=
  rfl

@[simp, grind =]
theorem rennalaMvrX_succ {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) (k : ℕ) :
    rennalaMvrX stochGrad γ p x₀ initBatch batches (k + 1) =
      mvrStepX γ (rennalaMvrX stochGrad γ p x₀ initBatch batches k)
        (rennalaMvrG stochGrad γ p x₀ initBatch batches k) := rfl

@[simp, grind =]
theorem rennalaMvrG_succ {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) (k : ℕ) :
    rennalaMvrG stochGrad γ p x₀ initBatch batches (k + 1) =
      rennalaMvrStepG stochGrad p (rennalaMvrX stochGrad γ p x₀ initBatch batches k)
        (rennalaMvrX stochGrad γ p x₀ initBatch batches (k + 1))
        (rennalaMvrG stochGrad γ p x₀ initBatch batches k) (batches k) := rfl

private def rennalaMvrPrefixState {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E) :
    (k : ℕ) → (Fin B₀ → Ξ) × (Fin k → Fin B → Ξ) → E × E
  | 0, pref => (x₀, rennalaMvrInitG stochGrad x₀ pref.1)
  | k + 1, pref =>
    let st := rennalaMvrPrefixState stochGrad γ p x₀ k (pref.1, fun i ↦ pref.2 i.castSucc)
    let xNext := mvrStepX γ st.1 st.2
    (xNext, rennalaMvrStepG stochGrad p st.1 xNext st.2 (pref.2 (Fin.last k)))

private lemma rennalaMvrState_eq_prefixState {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ)
    (x₀ : E) (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) (k : ℕ) :
    rennalaMvrState stochGrad γ p x₀ initBatch batches k =
      rennalaMvrPrefixState stochGrad γ p x₀ k (initBatch, fun i : Fin k ↦ batches i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rennalaMvrState_succ, rennalaMvrPrefixState, Fin.val_castSucc, Fin.val_last, ih]

end Algorithms

section SampleSpaceMeasure

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Canonical product probability measure on `(Fin B₀ → Ξ) × (ℕ → Fin B → Ξ)` governing the
independent initialization minibatch of size `B₀` and countable sequence of iteration minibatches
of size `B` in Rennala MVR. -/
def rennalaMvrSampleMeasure (μ : Measure Ξ) (B₀ B : ℕ) :
    Measure ((Fin B₀ → Ξ) × (ℕ → Fin B → Ξ)) :=
  (Measure.pi fun _ : Fin B₀ ↦ μ).prod
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin B ↦ μ)

/-- Defining formula for `Papers.arxiv_2605_08871.rennalaMvrSampleMeasure`. -/
theorem rennalaMvrSampleMeasure_def (μ : Measure Ξ) (B₀ B : ℕ) :
    rennalaMvrSampleMeasure μ B₀ B =
      (Measure.pi fun _ : Fin B₀ ↦ μ).prod
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin B ↦ μ) := rfl

/-- `rennalaMvrSampleMeasure μ B₀ B` is a probability measure whenever `μ` is a probability
measure. -/
instance instIsProbabilityMeasureRennalaMvrSampleMeasure (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (B₀ B : ℕ) : IsProbabilityMeasure (rennalaMvrSampleMeasure μ B₀ B) := by
  rw [rennalaMvrSampleMeasure_def]; infer_instance

/-- Under `rennalaMvrSampleMeasure μ B₀ B`, `ω.1` has law `Measure.pi (fun _ : Fin B₀ ↦ μ)`. -/
theorem hasLaw_initBatch_rennalaMvrSampleMeasure (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (B₀ B : ℕ) :
    HasLaw (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.1)
      (Measure.pi fun _ : Fin B₀ ↦ μ) (rennalaMvrSampleMeasure μ B₀ B) := by
  rw [rennalaMvrSampleMeasure_def]; exact measurePreserving_fst.hasLaw

/-- Under `rennalaMvrSampleMeasure μ B₀ B`, `ω.2 k` has law `Measure.pi (fun _ : Fin B ↦ μ)`. -/
theorem hasLaw_batch_rennalaMvrSampleMeasure (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (B₀ B k : ℕ) :
    HasLaw (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k)
      (Measure.pi fun _ : Fin B ↦ μ) (rennalaMvrSampleMeasure μ B₀ B) := by
  rw [rennalaMvrSampleMeasure_def]
  exact ((measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ Measure.pi fun _ : Fin B ↦ μ) k).comp measurePreserving_snd).hasLaw

/-- Under `rennalaMvrSampleMeasure μ B₀ B`, `ω.2 k j` has law `μ`. -/
theorem hasLaw_batch_eval_rennalaMvrSampleMeasure (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (B₀ B k : ℕ) (j : Fin B) :
    HasLaw (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k j) μ
      (rennalaMvrSampleMeasure μ B₀ B) :=
  (measurePreserving_eval (fun _ : Fin B ↦ μ) j).hasLaw.fun_comp
    (hasLaw_batch_rennalaMvrSampleMeasure μ B₀ B k)

/-- Under `rennalaMvrSampleMeasure μ B₀ B`, the prefix `(ω.1, fun i : Fin k ↦ ω.2 i)` is
independent of the `k`-th iteration minibatch `ω.2 k`. -/
theorem indepFun_prefix_batch_rennalaMvrSampleMeasure (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (B₀ B k : ℕ) :
    IndepFun (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ (ω.1, fun i : Fin k ↦ ω.2 i))
      (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k) (rennalaMvrSampleMeasure μ B₀ B) := by
  let μ₀ := Measure.pi fun _ : Fin B₀ ↦ μ
  let Pinf := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin B ↦ μ
  have hm_pref : Measurable (fun b : ℕ → Fin B → Ξ ↦ fun i : Fin k ↦ b i) :=
    Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply (i : ℕ)
  have hm_k : Measurable (fun b : ℕ → Fin B → Ξ ↦ b k) := measurable_pi_apply k
  have hind_seq := ProbabilityTheory.iIndepFun.indepFun_prefix
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : Fin B ↦ μ))
    (fun i ↦ measurable_pi_apply i) k
  have hm_left : Measurable (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦
      (ω.1, fun i : Fin k ↦ ω.2 i)) :=
    measurable_fst.prodMk (hm_pref.comp measurable_snd)
  have hm_right : Measurable (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k) :=
    hm_k.comp measurable_snd
  rw [rennalaMvrSampleMeasure_def,
    indepFun_iff_map_prod_eq_prod_map_map hm_left.aemeasurable hm_right.aemeasurable]
  have hmap_pair : (μ₀.prod Pinf).map
      (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ((ω.1, fun i : Fin k ↦ ω.2 i), ω.2 k)) =
      (μ₀.prod (Pinf.map (fun b : ℕ → Fin B → Ξ ↦ (fun i : Fin k ↦ b i, b k)))).map
        MeasurableEquiv.prodAssoc.symm := by
    have hprod_map : (μ₀.prod Pinf).map
        (Prod.map id (fun b : ℕ → Fin B → Ξ ↦ (fun i : Fin k ↦ b i, b k))) =
        μ₀.prod (Pinf.map (fun b : ℕ → Fin B → Ξ ↦ (fun i : Fin k ↦ b i, b k))) := by
      simpa only [Measure.map_id] using
        (Measure.map_prod_map μ₀ Pinf measurable_id (hm_pref.prodMk hm_k)).symm
    rw [← hprod_map, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap (hm_pref.prodMk hm_k))]; rfl
  have hmap_left : (μ₀.prod Pinf).map
      (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ (ω.1, fun i : Fin k ↦ ω.2 i)) =
      μ₀.prod (Pinf.map (fun b : ℕ → Fin B → Ξ ↦ fun i : Fin k ↦ b i)) := by
    rw [show (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ (ω.1, fun i : Fin k ↦ ω.2 i)) =
      Prod.map id (fun b : ℕ → Fin B → Ξ ↦ fun i : Fin k ↦ b i) from rfl]
    simpa only [Measure.map_id] using (Measure.map_prod_map μ₀ Pinf measurable_id hm_pref).symm
  have hmap_right : (μ₀.prod Pinf).map (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k) =
      Pinf.map (fun b : ℕ → Fin B → Ξ ↦ b k) := by
    rw [show (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k) = (· k) ∘ Prod.snd from rfl,
      ← Measure.map_map hm_k measurable_snd, measurePreserving_snd.map_eq]
  rw [hmap_pair, hind_seq.map_prod_eq_prod_map_map hm_pref.aemeasurable hm_k.aemeasurable,
    hmap_left, hmap_right]
  exact (MeasureTheory.measurePreserving_prodAssoc μ₀
    (Pinf.map (fun b : ℕ → Fin B → Ξ ↦ fun i : Fin k ↦ b i))
    (Pinf.map (fun b : ℕ → Fin B → Ξ ↦ b k))).symm.map_eq

end SampleSpaceMeasure

section SampleSpaceIterates

private lemma stronglyMeasurable_finset_sum_apply {Ω ι F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → Ω → F}
    (hf : ∀ i ∈ s, StronglyMeasurable (f i)) : StronglyMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) := by
  have heq : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i :=
    funext fun ω ↦ (Finset.sum_apply ω s f).symm
  exact heq ▸ Finset.stronglyMeasurable_sum s hf

private lemma memLp_finset_sum_apply {Ω ι F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] (s : Finset ι) {p : ℝ≥0∞} {f : ι → Ω → F}
    (hf : ∀ i ∈ s, MemLp (f i) p P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P :=
  memLp_finsetSum s hf

section PrefixIndependence

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {Ξ : Type*} [MeasurableSpace Ξ]

/-- Under `rennalaMvrSampleMeasure μ B₀ B`, any `E`-valued strongly measurable functional of the
finite prefix `(ω.1, fun i : Fin k ↦ ω.2 i)` is independent of `ω.2 k`. -/
theorem indepFun_comp_prefix_batch_rennalaMvrSampleMeasure {B₀ B : ℕ} {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {k : ℕ} {φ : (Fin B₀ → Ξ) × (Fin k → Fin B → Ξ) → E}
    (hφ : StronglyMeasurable φ) :
    IndepFun (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ φ (ω.1, fun i : Fin k ↦ ω.2 i))
      (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k) (rennalaMvrSampleMeasure μ B₀ B) :=
  (indepFun_prefix_batch_rennalaMvrSampleMeasure μ B₀ B k).comp hφ.measurable measurable_id

end PrefixIndependence

section NormedIterates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ξ : Type*} [MeasurableSpace Ξ]

private lemma stronglyMeasurable_rennalaMvrPrefixState {B₀ B : ℕ} {stochGrad : E → Ξ → E}
    (hmeas : StronglyMeasurable (Function.uncurry stochGrad)) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    StronglyMeasurable (rennalaMvrPrefixState (B₀ := B₀) (B := B) stochGrad γ p x₀ k) := by
  induction k with
  | zero =>
    refine stronglyMeasurable_const.prodMk ?_
    have hsum : StronglyMeasurable
        (fun pref : (Fin B₀ → Ξ) × (Fin 0 → Fin B → Ξ) ↦ ∑ j : Fin B₀, stochGrad x₀ (pref.1 j)) :=
      stronglyMeasurable_finset_sum_apply Finset.univ fun j _ ↦
        hmeas.of_uncurry_left.comp_measurable ((measurable_pi_apply j).comp measurable_fst)
    exact hsum.const_smul (B₀ : ℝ)⁻¹
  | succ k ih =>
    have hprev : Measurable (fun pref : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) ↦
        (pref.1, fun i : Fin k ↦ pref.2 i.castSucc)) :=
      measurable_fst.prodMk (Measurable.of_eval fun i : Fin k ↦
        (measurable_pi_apply i.castSucc).comp
          (measurable_snd : Measurable (Prod.snd : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) → _)))
    have hst := ih.comp_measurable hprev
    have hx : StronglyMeasurable (fun pref : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) ↦
        (rennalaMvrPrefixState stochGrad γ p x₀ k (pref.1, fun i ↦ pref.2 i.castSucc)).1) :=
      hst.fst
    have hg : StronglyMeasurable (fun pref : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) ↦
        (rennalaMvrPrefixState stochGrad γ p x₀ k (pref.1, fun i ↦ pref.2 i.castSucc)).2) :=
      hst.snd
    have hxNext := hx.sub (hg.const_smul γ)
    have hlast : ∀ j : Fin B, Measurable
        (fun pref : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) ↦ pref.2 (Fin.last k) j) :=
      fun j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
    have hbatch (u : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) → E) (hu : StronglyMeasurable u) :
        StronglyMeasurable (fun pref ↦ (B : ℝ)⁻¹ • ∑ j : Fin B,
          stochGrad (u pref) (pref.2 (Fin.last k) j)) :=
      (stronglyMeasurable_finset_sum_apply Finset.univ fun j _ ↦
        (hmeas.comp_measurable (hu.measurable.prodMk (hlast j)) :
          StronglyMeasurable fun pref ↦ stochGrad (u pref) (pref.2 (Fin.last k) j))).const_smul
        (B : ℝ)⁻¹
    exact hxNext.prodMk ((hbatch _ hxNext).add ((hg.sub (hbatch _ hx)).const_smul (1 - p)))

/-- Strong measurability of `ω ↦ rennalaMvrState stochGrad γ p x₀ ω.1 ω.2 k`. -/
theorem stronglyMeasurable_rennalaMvrState {B₀ B : ℕ} {stochGrad : E → Ξ → E}
    (hmeas : StronglyMeasurable (Function.uncurry stochGrad)) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    StronglyMeasurable (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦
      rennalaMvrState stochGrad γ p x₀ ω.1 ω.2 k) := by
  rw [show (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ rennalaMvrState stochGrad γ p x₀ ω.1 ω.2 k) =
      (rennalaMvrPrefixState stochGrad γ p x₀ k) ∘
        (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ (ω.1, fun i : Fin k ↦ ω.2 i)) from
    funext fun ω ↦ rennalaMvrState_eq_prefixState stochGrad γ p x₀ ω.1 ω.2 k]
  exact (stronglyMeasurable_rennalaMvrPrefixState hmeas γ p x₀ k).comp_measurable
    (measurable_fst.prodMk (Measurable.of_eval fun i : Fin k ↦
      (measurable_pi_apply (i : ℕ)).comp measurable_snd))

/-- Strong measurability of `ω ↦ rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k`. -/
theorem stronglyMeasurable_rennalaMvrX {B₀ B : ℕ} {stochGrad : E → Ξ → E}
    (hmeas : StronglyMeasurable (Function.uncurry stochGrad)) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    StronglyMeasurable
      (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k) :=
  (stronglyMeasurable_rennalaMvrState hmeas γ p x₀ k).fst

/-- Strong measurability of `ω ↦ rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k`. -/
theorem stronglyMeasurable_rennalaMvrG {B₀ B : ℕ} {stochGrad : E → Ξ → E}
    (hmeas : StronglyMeasurable (Function.uncurry stochGrad)) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    StronglyMeasurable
      (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k) :=
  (stronglyMeasurable_rennalaMvrState hmeas γ p x₀ k).snd

/-- Measurability of `ω ↦ rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k`. -/
theorem measurable_rennalaMvrX {B₀ B : ℕ} {stochGrad : E → Ξ → E}
    (hmeas : StronglyMeasurable (Function.uncurry stochGrad)) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    Measurable (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k) :=
  (stronglyMeasurable_rennalaMvrX hmeas γ p x₀ k).measurable

/-- Measurability of `ω ↦ rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k`. -/
theorem measurable_rennalaMvrG {B₀ B : ℕ} {stochGrad : E → Ξ → E}
    (hmeas : StronglyMeasurable (Function.uncurry stochGrad)) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    Measurable (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k) :=
  (stronglyMeasurable_rennalaMvrG hmeas γ p x₀ k).measurable

/-- Under `rennalaMvrSampleMeasure μ B₀ B`, the iterate `x^k` is independent of `ω.2 k`. -/
theorem indepFun_rennalaMvrX_batch {B₀ B : ℕ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {stochGrad : E → Ξ → E} (hmeas : StronglyMeasurable (Function.uncurry stochGrad))
    (γ p : ℝ) (x₀ : E) (k : ℕ) :
    IndepFun (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)
      (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k) (rennalaMvrSampleMeasure μ B₀ B) := by
  rw [show (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k) =
      fun ω ↦ (rennalaMvrPrefixState stochGrad γ p x₀ k (ω.1, fun i : Fin k ↦ ω.2 i)).1 from
    funext fun ω ↦ congrArg Prod.fst (rennalaMvrState_eq_prefixState stochGrad γ p x₀ ω.1 ω.2 k)]
  exact indepFun_comp_prefix_batch_rennalaMvrSampleMeasure
    (stronglyMeasurable_rennalaMvrPrefixState (B₀ := B₀) (B := B) hmeas γ p x₀ k).fst

/-- Under `rennalaMvrSampleMeasure μ B₀ B`, the estimator `g^k` is independent of `ω.2 k`. -/
theorem indepFun_rennalaMvrG_batch {B₀ B : ℕ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {stochGrad : E → Ξ → E} (hmeas : StronglyMeasurable (Function.uncurry stochGrad))
    (γ p : ℝ) (x₀ : E) (k : ℕ) :
    IndepFun (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k)
      (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k) (rennalaMvrSampleMeasure μ B₀ B) := by
  rw [show (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k) =
      fun ω ↦ (rennalaMvrPrefixState stochGrad γ p x₀ k (ω.1, fun i : Fin k ↦ ω.2 i)).2 from
    funext fun ω ↦ congrArg Prod.snd (rennalaMvrState_eq_prefixState stochGrad γ p x₀ ω.1 ω.2 k)]
  exact indepFun_comp_prefix_batch_rennalaMvrSampleMeasure
    (stronglyMeasurable_rennalaMvrPrefixState (B₀ := B₀) (B := B) hmeas γ p x₀ k).snd

/-- Under `rennalaMvrSampleMeasure μ B₀ B`, `x^{k+1}` is independent of `ω.2 k`. -/
theorem indepFun_rennalaMvrX_succ_batch {B₀ B : ℕ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {stochGrad : E → Ξ → E} (hmeas : StronglyMeasurable (Function.uncurry stochGrad))
    (γ p : ℝ) (x₀ : E) (k : ℕ) :
    IndepFun (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦
        rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1))
      (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k) (rennalaMvrSampleMeasure μ B₀ B) := by
  rw [show (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦
      rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1)) = fun ω ↦ mvrStepX γ
        (rennalaMvrPrefixState stochGrad γ p x₀ k (ω.1, fun i : Fin k ↦ ω.2 i)).1
        (rennalaMvrPrefixState stochGrad γ p x₀ k (ω.1, fun i : Fin k ↦ ω.2 i)).2 from
    funext fun ω ↦ by simp [rennalaMvrX_def, rennalaMvrG_def, rennalaMvrState_eq_prefixState]]
  have hst := stronglyMeasurable_rennalaMvrPrefixState (B₀ := B₀) (B := B) hmeas γ p x₀ k
  exact indepFun_comp_prefix_batch_rennalaMvrSampleMeasure (hst.fst.sub (hst.snd.const_smul γ))

end NormedIterates

section HilbertIterates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Ξ : Type*} [MeasurableSpace Ξ]

private lemma memLp_two_stochGrad_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure Ξ} {gradF : E → E} {stochGrad : E → Ξ → E}
    {σ Lbar : ℝ} (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) {X : Ω → E} {Y : Ω → Ξ}
    (hX_meas : StronglyMeasurable X) (hX : MemLp X 2 P)
    (hY_meas : Measurable Y) (hY : HasLaw Y μ P) (hind : IndepFun X Y P) :
    MemLp (fun ω ↦ stochGrad (X ω) (Y ω)) 2 P := by
  have := hubv.isProbabilityMeasure
  let D : E × Ξ → E := fun q ↦ stochGrad q.1 q.2 - stochGrad 0 q.2
  have hD_meas := hubv.stronglyMeasurable_uncurry.sub
    ((hubv.stronglyMeasurable_apply 0).comp_measurable measurable_snd)
  have hprod_law : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod μ := by
    rw [hind.map_prod_eq_prod_map_map hX_meas.measurable.aemeasurable hY_meas.aemeasurable,
      hY.map_eq]
  have hX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (P.map X) :=
    (integrable_map_measure (continuous_norm.pow 2).measurable.aestronglyMeasurable
      hX_meas.measurable.aemeasurable).2 (hX.integrable_norm_pow two_ne_zero)
  have hD_prod : Integrable (fun q : E × Ξ ↦ ‖D q‖ ^ 2) ((P.map X).prod μ) := by
    refine (integrable_prod_iff (f := fun q : E × Ξ ↦ ‖D q‖ ^ 2)
      (hD_meas.norm.pow 2).aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · simpa only [D, sub_zero] using hmss.integrable_norm_sub_sq x 0
    · refine (hX_sq.const_mul (Lbar ^ 2)).mono'
        (hD_meas.norm.pow 2).norm.integral_prod_right'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ Real.norm_of_nonneg (sq_nonneg _))]
      simpa only [D, sub_zero] using hmss.integral_norm_sub_sq_le x 0
  have hD_mem := (memLp_two_iff_integrable_sq_norm
    (hD_meas.comp_measurable (hX_meas.measurable.prodMk hY_meas)).aestronglyMeasurable).2
    ((integrable_map_measure (hD_meas.norm.pow 2).aestronglyMeasurable
      (hX_meas.measurable.prodMk hY_meas).aemeasurable).1 (hprod_law.symm ▸ hD_prod))
  rw [show (fun ω ↦ stochGrad (X ω) (Y ω)) = fun ω ↦ D (X ω, Y ω) + stochGrad 0 (Y ω) from
    funext fun _ ↦ (sub_add_cancel _ _).symm]
  exact hD_mem.add (hY.memLp_fun_comp (hubv.memLp 0))

/-- Square-integrability `MemLp · 2` of both `x^k` and `g^k` on `rennalaMvrSampleMeasure μ B₀ B`
under `IsUnbiasedBoundedVar` and `IsMeanSquaredSmooth`. -/
theorem memLp_two_rennalaMvrX_and_rennalaMvrG {B₀ B : ℕ} {μ : Measure Ξ} {gradF : E → E}
    {stochGrad : E → Ξ → E} {σ Lbar : ℝ}
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    MemLp (fun ω ↦ rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k) 2
        (rennalaMvrSampleMeasure μ B₀ B) ∧
      MemLp (fun ω ↦ rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k) 2
        (rennalaMvrSampleMeasure μ B₀ B) := by
  have := hubv.isProbabilityMeasure
  let P := rennalaMvrSampleMeasure μ B₀ B
  induction k with
  | zero =>
    refine ⟨memLp_const x₀, ?_⟩
    exact (memLp_finset_sum_apply (Finset.univ : Finset (Fin B₀)) fun j _ ↦
      ((measurePreserving_eval (fun _ : Fin B₀ ↦ μ) j).hasLaw.fun_comp
        (hasLaw_initBatch_rennalaMvrSampleMeasure μ B₀ B)).memLp_fun_comp
        (hubv.memLp x₀)).const_smul (B₀ : ℝ)⁻¹
  | succ k ih =>
    rcases ih with ⟨hx, hg⟩
    have hxNext : MemLp (fun ω ↦ rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1)) 2 P :=
      hx.sub (hg.const_smul γ)
    have hbatch (u : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) → E) (hu_meas : StronglyMeasurable u)
        (hu : MemLp u 2 P)
        (hind : IndepFun u (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k) P) :
        MemLp (fun ω ↦ (B : ℝ)⁻¹ • ∑ j : Fin B, stochGrad (u ω) (ω.2 k j)) 2 P :=
      (memLp_finset_sum_apply Finset.univ fun j _ ↦
        memLp_two_stochGrad_of_indepFun hubv hmss hu_meas hu
          ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd))
          (hasLaw_batch_eval_rennalaMvrSampleMeasure μ B₀ B k j)
          (hind.comp measurable_id (measurable_pi_apply j))).const_smul (B : ℝ)⁻¹
    refine ⟨hxNext, (hbatch _
      (stronglyMeasurable_rennalaMvrX hubv.stronglyMeasurable_uncurry γ p x₀ (k + 1)) hxNext
      (indepFun_rennalaMvrX_succ_batch hubv.stronglyMeasurable_uncurry γ p x₀ k)).add
      ((hg.sub (hbatch _
        (stronglyMeasurable_rennalaMvrX hubv.stronglyMeasurable_uncurry γ p x₀ k) hx
        (indepFun_rennalaMvrX_batch hubv.stronglyMeasurable_uncurry γ p x₀ k))).const_smul
        (1 - p))⟩

/-- Square-integrability `MemLp · 2` of `rennalaMvrX` on `rennalaMvrSampleMeasure μ B₀ B`. -/
theorem memLp_two_rennalaMvrX {B₀ B : ℕ} {μ : Measure Ξ} {gradF : E → E}
    {stochGrad : E → Ξ → E} {σ Lbar : ℝ}
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    MemLp (fun ω ↦ rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k) 2
      (rennalaMvrSampleMeasure μ B₀ B) :=
  (memLp_two_rennalaMvrX_and_rennalaMvrG hubv hmss γ p x₀ k).1

/-- Square-integrability `MemLp · 2` of `rennalaMvrG` on `rennalaMvrSampleMeasure μ B₀ B`. -/
theorem memLp_two_rennalaMvrG {B₀ B : ℕ} {μ : Measure Ξ} {gradF : E → E}
    {stochGrad : E → Ξ → E} {σ Lbar : ℝ}
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    MemLp (fun ω ↦ rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k) 2
      (rennalaMvrSampleMeasure μ B₀ B) :=
  (memLp_two_rennalaMvrX_and_rennalaMvrG hubv hmss γ p x₀ k).2

end HilbertIterates

end SampleSpaceIterates

/-! ### Tridiagonal quadratic benchmark with isotropic Gaussian gradient noise -/

section QuadraticBenchmark

/-- Symmetric tridiagonal `d × d` matrix `A` of the quadratic benchmark, with diagonal entries
`2 / 4 = 1 / 2`, superdiagonal and subdiagonal entries `-1 / 4`, and `0` elsewhere. -/
def tridiagQuadMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ)
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (-1 / 4 : ℝ) else 0

/-- Defining formula for `Papers.arxiv_2605_08871.tridiagQuadMatrix`. -/
theorem tridiagQuadMatrix_def (d : ℕ) :
    tridiagQuadMatrix d = Matrix.of fun i j : Fin d ↦
      if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ)
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (-1 / 4 : ℝ) else 0 := rfl

@[simp, grind =]
theorem tridiagQuadMatrix_apply (d : ℕ) (i j : Fin d) :
    tridiagQuadMatrix d i j =
      if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ)
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (-1 / 4 : ℝ) else 0 := rfl

/-- The tridiagonal benchmark matrix `tridiagQuadMatrix d` is symmetric. -/
theorem isSymm_tridiagQuadMatrix (d : ℕ) : (tridiagQuadMatrix d).IsSymm :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.transpose_apply, tridiagQuadMatrix_apply]
    by_cases h1 : (i : ℕ) = (j : ℕ) <;> simp [h1, Ne.symm, or_comm]

/-- Linear term vector `b ∈ ℝ^d` of the quadratic benchmark, equal to `-1 / 4` in the first
coordinate and `0` elsewhere. -/
def tridiagQuadVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if (i : ℕ) = 0 then (-1 / 4 : ℝ) else 0

/-- Defining formula for `Papers.arxiv_2605_08871.tridiagQuadVec`. -/
theorem tridiagQuadVec_def (d : ℕ) :
    tridiagQuadVec d = WithLp.toLp 2 fun i : Fin d ↦ if (i : ℕ) = 0 then (-1 / 4 : ℝ) else 0 := rfl

@[simp, grind =]
theorem tridiagQuadVec_apply (d : ℕ) (i : Fin d) :
    tridiagQuadVec d i = if (i : ℕ) = 0 then (-1 / 4 : ℝ) else 0 := rfl

/-- Deterministic tridiagonal quadratic objective `f(x) = (1 / 2) * ⟪x, A x⟫ - ⟪b, x⟫`. -/
def tridiagQuadObj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (tridiagQuadMatrix d).toEuclideanLin x⟫ - ⟪tridiagQuadVec d, x⟫

/-- Defining formula for `Papers.arxiv_2605_08871.tridiagQuadObj`. -/
theorem tridiagQuadObj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    tridiagQuadObj d x =
      (1 / 2 : ℝ) * ⟪x, (tridiagQuadMatrix d).toEuclideanLin x⟫ - ⟪tridiagQuadVec d, x⟫ := rfl

@[simp, grind =]
theorem tridiagQuadObj_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    tridiagQuadObj d x =
      (1 / 2 : ℝ) * ⟪x, (tridiagQuadMatrix d).toEuclideanLin x⟫ - ⟪tridiagQuadVec d, x⟫ := rfl

/-- Exact gradient `∇f(x) = A x - b` of `tridiagQuadObj d`. -/
def tridiagQuadGrad (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (tridiagQuadMatrix d).toEuclideanLin x - tridiagQuadVec d

/-- Defining formula for `Papers.arxiv_2605_08871.tridiagQuadGrad`. -/
theorem tridiagQuadGrad_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    tridiagQuadGrad d x = (tridiagQuadMatrix d).toEuclideanLin x - tridiagQuadVec d := rfl

@[simp, grind =]
theorem tridiagQuadGrad_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    tridiagQuadGrad d x = (tridiagQuadMatrix d).toEuclideanLin x - tridiagQuadVec d := rfl

/-- Starting point `x⁰ = (√d, 0, …, 0)` of the quadratic benchmark. -/
def tridiagQuadInit (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if (i : ℕ) = 0 then Real.sqrt d else 0

/-- Defining formula for `Papers.arxiv_2605_08871.tridiagQuadInit`. -/
theorem tridiagQuadInit_def (d : ℕ) :
    tridiagQuadInit d = WithLp.toLp 2 fun i : Fin d ↦ if (i : ℕ) = 0 then Real.sqrt d else 0 := rfl

@[simp, grind =]
theorem tridiagQuadInit_apply (d : ℕ) (i : Fin d) :
    tridiagQuadInit d i = if (i : ℕ) = 0 then Real.sqrt d else 0 := rfl

/-- Stochastic sample objective `f(x; ζ) = f(x) + ⟪ζ, x⟫` with `x`-gradient `∇f(x) + ζ`. -/
def tridiagStochObj (d : ℕ) (x ζ : EuclideanSpace ℝ (Fin d)) : ℝ := tridiagQuadObj d x + ⟪ζ, x⟫

/-- Defining formula for `Papers.arxiv_2605_08871.tridiagStochObj`. -/
theorem tridiagStochObj_def (d : ℕ) (x ζ : EuclideanSpace ℝ (Fin d)) :
    tridiagStochObj d x ζ = tridiagQuadObj d x + ⟪ζ, x⟫ := rfl

@[simp, grind =]
theorem tridiagStochObj_apply (d : ℕ) (x ζ : EuclideanSpace ℝ (Fin d)) :
    tridiagStochObj d x ζ = tridiagQuadObj d x + ⟪ζ, x⟫ := rfl

/-- Additive-noise stochastic gradient oracle `∇f(x; ζ) = ∇f(x) + ζ`. -/
def tridiagStochGrad (d : ℕ) (x ζ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  tridiagQuadGrad d x + ζ

/-- Defining formula for `Papers.arxiv_2605_08871.tridiagStochGrad`. -/
theorem tridiagStochGrad_def (d : ℕ) (x ζ : EuclideanSpace ℝ (Fin d)) :
    tridiagStochGrad d x ζ = tridiagQuadGrad d x + ζ := rfl

@[simp, grind =]
theorem tridiagStochGrad_apply (d : ℕ) (x ζ : EuclideanSpace ℝ (Fin d)) :
    tridiagStochGrad d x ζ = tridiagQuadGrad d x + ζ := rfl

/-- Isotropic Gaussian gradient-noise law `𝓝(0, σ_add² I_d)` on `EuclideanSpace ℝ (Fin d)`. -/
def tridiagNoiseMeasure (d : ℕ) (σAdd : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 ((σAdd ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Defining formula for `Papers.arxiv_2605_08871.tridiagNoiseMeasure`. -/
theorem tridiagNoiseMeasure_def (d : ℕ) (σAdd : ℝ) :
    tridiagNoiseMeasure d σAdd =
      multivariateGaussian 0 ((σAdd ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- `tridiagNoiseMeasure d σAdd` is a probability measure. -/
instance instIsProbabilityMeasureTridiagNoiseMeasure (d : ℕ) (σAdd : ℝ) :
    IsProbabilityMeasure (tridiagNoiseMeasure d σAdd) := by
  rw [tridiagNoiseMeasure_def]; infer_instance

private def zeroExtendFin {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  if hk : k < d then z ⟨k, hk⟩ else 0

private lemma zeroExtendFin_coe {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    zeroExtendFin z i = z i := by simp only [zeroExtendFin, i.isLt, ↓reduceDIte, Fin.eta]

private lemma zeroExtendFin_of_ge {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : d ≤ k) :
    zeroExtendFin z k = 0 := by simp only [zeroExtendFin, not_lt_of_ge hk, ↓reduceDIte]

private lemma tridiagQuadMatrix_toEuclideanLin_apply (m : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin (m + 1)) :
    ((tridiagQuadMatrix (m + 1)).toEuclideanLin z) i = (1 / 2 : ℝ) * z i -
      (1 / 4 : ℝ) * (if (i : ℕ) = 0 then 0 else zeroExtendFin z ((i : ℕ) - 1)) -
      (1 / 4 : ℝ) * zeroExtendFin z ((i : ℕ) + 1) := by
  change (∑ j : Fin (m + 1), tridiagQuadMatrix (m + 1) i j * z j) = _
  let w (k : ℕ) : ℝ :=
    (if (i : ℕ) = k then (1 / 2 : ℝ)
      else if (i : ℕ) + 1 = k ∨ k + 1 = (i : ℕ) then (-1 / 4 : ℝ) else 0) * zeroExtendFin z k
  have h1 : (∑ j : Fin (m + 1), tridiagQuadMatrix (m + 1) i j * z j) =
      ∑ k ∈ Finset.range (m + 1), w k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [w, tridiagQuadMatrix_apply, zeroExtendFin_coe]
  have h2 : ∑ k ∈ Finset.range (m + 1), w k = ∑ k ∈ Finset.range (m + 2), w k := by
    rw [Finset.sum_range_succ _ (m + 1)]
    simp [w, zeroExtendFin_of_ge z (le_refl (m + 1))]
  rw [h1, h2]
  by_cases hi0 : (i : ℕ) = 0
  · have hsub : {(0 : ℕ), 1} ⊆ Finset.range (m + 2) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_range]; rcases hk with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h0 : ¬ (0 = k) := Ne.symm hk.1
      have h1' : ¬ (0 + 1 = k ∨ k + 1 = 0) := by omega
      simp only [w, hi0, h0, h1', ↓reduceIte, zero_mul])]
    rw [Finset.sum_pair zero_ne_one]; simp [w, hi0, ← zeroExtendFin_coe z i]; ring
  · have hsub : {(i : ℕ) - 1, (i : ℕ), (i : ℕ) + 1} ⊆ Finset.range (m + 2) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      have := i.isLt; simp only [Finset.mem_range]
      rcases hk with rfl | rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h0 : ¬ ((i : ℕ) = k) := by omega
      have h1' : ¬ ((i : ℕ) + 1 = k ∨ k + 1 = (i : ℕ)) := by omega
      simp only [w, h0, h1', ↓reduceIte, zero_mul])]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
    have hw_pre : w ((i : ℕ) - 1) = (-1 / 4 : ℝ) * zeroExtendFin z ((i : ℕ) - 1) := by
      simp only [w, show ¬ ((i : ℕ) = (i : ℕ) - 1) by omega,
        show (i : ℕ) + 1 = (i : ℕ) - 1 ∨ (i : ℕ) - 1 + 1 = (i : ℕ) by omega, ↓reduceIte]
    have hw_mid : w (i : ℕ) = (1 / 2 : ℝ) * z i := by simp [w, zeroExtendFin_coe]
    have hw_suc : w ((i : ℕ) + 1) = (-1 / 4 : ℝ) * zeroExtendFin z ((i : ℕ) + 1) := by
      simp only [w, show ¬ ((i : ℕ) = (i : ℕ) + 1) by omega, true_or, ↓reduceIte]
    rw [hw_pre, hw_mid, hw_suc, ite_eq_right_iff.2 fun h ↦ False.elim (hi0 h)]; ring

private lemma inner_tridiagQuadMatrix_succ (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪x, (tridiagQuadMatrix (m + 1)).toEuclideanLin x⟫ = (1 / 4 : ℝ) *
      ((x 0) ^ 2 + (∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2) + (x (Fin.last m)) ^ 2) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin (m + 1),
      inner ℝ (((tridiagQuadMatrix (m + 1)).toEuclideanLin x) i) (x i) = (1 / 2 : ℝ) * (x i) ^ 2 -
        (1 / 4 : ℝ) * (if (i : ℕ) = 0 then 0 else x i * zeroExtendFin x ((i : ℕ) - 1)) -
        (1 / 4 : ℝ) * (x i * zeroExtendFin x ((i : ℕ) + 1)) := fun i ↦ by
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      tridiagQuadMatrix_toEuclideanLin_apply]; split_ifs <;> ring
  simp_rw [real_inner_comm _ (x _), hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdown : (∑ i : Fin (m + 1),
      if (i : ℕ) = 0 then (0 : ℝ) else x i * zeroExtendFin x ((i : ℕ) - 1)) =
      ∑ k : Fin m, x k.succ * x k.castSucc := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_right_iff.2 fun h : (k.succ : ℕ) = 0 ↦ False.elim (Nat.succ_ne_zero k h),
      show (k.succ : ℕ) - 1 = (k.castSucc : ℕ) by simp [Fin.val_succ, Fin.val_castSucc],
      zeroExtendFin_coe]
  have hup : (∑ i : Fin (m + 1), x i * zeroExtendFin x ((i : ℕ) + 1)) =
      ∑ k : Fin m, x k.castSucc * x k.succ := by
    rw [Fin.sum_univ_castSucc, zeroExtendFin_of_ge x (by simp [Fin.val_last]), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k.castSucc : ℕ) + 1 = (k.succ : ℕ) by simp [Fin.val_succ, Fin.val_castSucc],
      zeroExtendFin_coe]
  have hsq_cast := Fin.sum_univ_castSucc fun i : Fin (m + 1) ↦ (x i) ^ 2
  have hsq_succ := Fin.sum_univ_succ fun i : Fin (m + 1) ↦ (x i) ^ 2
  have hdiff_sq : (∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2) =
      (∑ k : Fin m, (x k.castSucc) ^ 2) - 2 * (∑ k : Fin m, x k.castSucc * x k.succ) +
        ∑ k : Fin m, (x k.succ) ^ 2 := by
    simp_rw [fun k : Fin m ↦ show (x k.castSucc - x k.succ) ^ 2 =
        (x k.castSucc) ^ 2 - 2 * (x k.castSucc * x k.succ) + (x k.succ) ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcomm : (∑ k : Fin m, x k.succ * x k.castSucc) = ∑ k : Fin m, x k.castSucc * x k.succ :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

private lemma norm_tridiagQuadMatrix_toEuclideanLin_le (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖(tridiagQuadMatrix d).toEuclideanLin z‖ ≤ ‖z‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim z 0]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hd)
    refine le_of_sq_le_sq ?_ (norm_nonneg z)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hpt : ∀ i : Fin (m + 1), (((tridiagQuadMatrix (m + 1)).toEuclideanLin z) i) ^ 2 ≤
        (1 / 2 : ℝ) * (z i) ^ 2 +
          (1 / 4 : ℝ) * (if (i : ℕ) = 0 then 0 else (zeroExtendFin z ((i : ℕ) - 1)) ^ 2) +
          (1 / 4 : ℝ) * (zeroExtendFin z ((i : ℕ) + 1)) ^ 2 := fun i ↦ by
      rw [tridiagQuadMatrix_toEuclideanLin_apply]
      set b := if (i : ℕ) = 0 then (0 : ℝ) else zeroExtendFin z ((i : ℕ) - 1)
      have hb2 : b ^ 2 = if (i : ℕ) = 0 then 0 else (zeroExtendFin z ((i : ℕ) - 1)) ^ 2 := by
        simp only [b]; split_ifs <;> ring
      rw [← hb2]
      nlinarith [sq_nonneg (z i + b), sq_nonneg (z i + zeroExtendFin z ((i : ℕ) + 1)),
        sq_nonneg (b - zeroExtendFin z ((i : ℕ) + 1))]
    have hsum_le : ∑ i : Fin (m + 1), (((tridiagQuadMatrix (m + 1)).toEuclideanLin z) i) ^ 2 ≤
        (1 / 2 : ℝ) * (∑ i : Fin (m + 1), (z i) ^ 2) +
          (1 / 4 : ℝ) * (∑ i : Fin (m + 1),
            if (i : ℕ) = 0 then 0 else (zeroExtendFin z ((i : ℕ) - 1)) ^ 2) +
          (1 / 4 : ℝ) * (∑ i : Fin (m + 1), (zeroExtendFin z ((i : ℕ) + 1)) ^ 2) := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    have hdown : (∑ i : Fin (m + 1),
          if (i : ℕ) = 0 then (0 : ℝ) else (zeroExtendFin z ((i : ℕ) - 1)) ^ 2) ≤
        ∑ i : Fin (m + 1), (z i) ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := m)]
      simp only [Fin.val_zero, ↓reduceIte, zero_add]
      have hinit : (∑ k : Fin m,
          (if (k.succ : ℕ) = 0 then (0 : ℝ) else (zeroExtendFin z ((k.succ : ℕ) - 1)) ^ 2)) =
          ∑ k : Fin m, (z k.castSucc) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [ite_eq_right_iff.2 fun h : (k.succ : ℕ) = 0 ↦ False.elim (Nat.succ_ne_zero k h),
            show (k.succ : ℕ) - 1 = (k.castSucc : ℕ) by simp [Fin.val_succ, Fin.val_castSucc],
            zeroExtendFin_coe]
      linarith [sq_nonneg (z (Fin.last m))]
    have hup : (∑ i : Fin (m + 1), (zeroExtendFin z ((i : ℕ) + 1)) ^ 2) ≤
        ∑ i : Fin (m + 1), (z i) ^ 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := m)]
      have hlast0 : (zeroExtendFin z ((Fin.last m : ℕ) + 1)) ^ 2 = 0 := by
        rw [zeroExtendFin_of_ge z (by simp [Fin.val_last])]; ring
      have htail : (∑ k : Fin m, (zeroExtendFin z ((k.castSucc : ℕ) + 1)) ^ 2) =
          ∑ k : Fin m, (z k.succ) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show (k.castSucc : ℕ) + 1 = (k.succ : ℕ) by simp [Fin.val_succ, Fin.val_castSucc],
            zeroExtendFin_coe]
      linarith [sq_nonneg (z 0)]
    linarith

/-- Fréchet derivative of `tridiagQuadObj d` at `x` is `innerSL ℝ (tridiagQuadGrad d x)`. -/
theorem hasFDerivAt_tridiagQuadObj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (tridiagQuadObj d) (innerSL ℝ (tridiagQuadGrad d x)) x := by
  let A := tridiagQuadMatrix d
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiagQuadMatrix d))
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, A.toEuclideanLin y⟫)
      (innerSL ℝ ((2 : ℝ) • A.toEuclideanLin x)) x := by
    refine ((hasFDerivAt_id x).inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      real_inner_smul_left]
    change ⟪x, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin x⟫ = 2 * ⟪A.toEuclideanLin x, v⟫
    rw [← hsym x v, real_inner_comm v (A.toEuclideanLin x)]; ring
  refine ((hquad.const_mul (1 / 2 : ℝ)).sub (innerSL ℝ (tridiagQuadVec d)).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    tridiagQuadGrad_apply, inner_sub_left, real_inner_smul_left, smul_eq_mul]; ring

/-- Global lower bound `HasLowerBound (tridiagQuadObj d) (-1 / 8)` for every dimension `d : ℕ`. -/
theorem hasLowerBound_tridiagQuadObj (d : ℕ) :
    HasLowerBound (tridiagQuadObj d) (-1 / 8 : ℝ) := by
  intro x
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [tridiagQuadObj, Subsingleton.elim x 0]; norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hd)
    rw [tridiagQuadObj_apply, inner_tridiagQuadMatrix_succ m x,
      show ⟪tridiagQuadVec (m + 1), x⟫ = (-1 / 4 : ℝ) * x 0 by
        rw [PiLp.inner_apply, Fin.sum_univ_succ]; simp [tridiagQuadVec_apply]; ring]
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m)))
        (fun k _ ↦ sq_nonneg (x k.castSucc - x k.succ)),
      sq_nonneg (x 0 + 1), sq_nonneg (x (Fin.last m))]

/-- Samplewise differentiability `HasDifferentiableSampleLoss` of `tridiagStochObj d` with
stochastic gradient `tridiagStochGrad d`. -/
theorem hasDifferentiableSampleLoss_tridiagStochObj (d : ℕ) :
    HasDifferentiableSampleLoss (tridiagStochObj d) (tridiagStochGrad d) := fun ζ x ↦
  ((hasFDerivAt_tridiagQuadObj d x).add (innerSL ℝ ζ).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [tridiagStochGrad_apply])

/-- Unbiasedness and bounded variance `(√d * σAdd) ^ 2` of `tridiagStochGrad d` under
`tridiagNoiseMeasure d σAdd` for any `0 ≤ σAdd`. -/
theorem isUnbiasedBoundedVar_tridiagStochGrad (d : ℕ) {σAdd : ℝ} (hσ : 0 ≤ σAdd) :
    IsUnbiasedBoundedVar (tridiagNoiseMeasure d σAdd) (tridiagQuadGrad d)
      (tridiagStochGrad d) (Real.sqrt d * σAdd) := by
  set μ := tridiagNoiseMeasure d σAdd with hμ_def
  have hcont : Continuous (Function.uncurry (tridiagStochGrad d)) :=
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) (tridiagQuadMatrix d)).continuous.sub continuous_const).comp
      continuous_fst).add continuous_snd
  have hmem_id : MemLp (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ζ) 2 μ := by
    rw [hμ_def, tridiagNoiseMeasure_def]; exact IsGaussian.memLp_two_id
  have hmean_zero : ∫ ζ, ζ ∂μ = 0 := by
    rw [hμ_def, tridiagNoiseMeasure_def]; exact integral_id_multivariateGaussian
  have hvar_eq : ∫ ζ, ‖ζ‖ ^ 2 ∂μ = (d : ℝ) * σAdd ^ 2 := by
    have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      μ hmem_id 0
    have hcm : TauCeti.covMatrix μ = (σAdd ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [hμ_def, tridiagNoiseMeasure_def]
      exact TauCeti.Probability.covMatrix_multivariateGaussian 0
        (Matrix.PosSemidef.one.smul (sq_nonneg σAdd))
    simp only [sub_zero, hmean_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, hcm, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul] at hcov
    linarith
  refine ⟨inferInstance, mul_nonneg (Real.sqrt_nonneg d) hσ, hcont.measurable.stronglyMeasurable,
    fun x ↦ (memLp_const (tridiagQuadGrad d x)).add hmem_id, fun x ↦ ?_, fun x ↦ ?_⟩
  · change ∫ ζ, (tridiagQuadGrad d x + ζ) ∂μ = tridiagQuadGrad d x
    rw [integral_add (integrable_const _) (hmem_id.integrable one_le_two),
      integral_const, probReal_univ, one_smul, hmean_zero, add_zero]
  · simp only [tridiagStochGrad_apply, add_sub_cancel_left]
    rw [hvar_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Mean-squared smoothness with constant `Lbar = 1` of `tridiagStochGrad d` under
`tridiagNoiseMeasure d σAdd`. -/
theorem isMeanSquaredSmooth_tridiagStochGrad (d : ℕ) (σAdd : ℝ) :
    IsMeanSquaredSmooth (tridiagNoiseMeasure d σAdd) (tridiagStochGrad d) 1 := by
  have hdiff (x y ζ : EuclideanSpace ℝ (Fin d)) :
      tridiagStochGrad d x ζ - tridiagStochGrad d y ζ =
        (tridiagQuadMatrix d).toEuclideanLin (x - y) := by
    simp only [tridiagStochGrad_apply, tridiagQuadGrad_apply, map_sub]; abel
  refine ⟨zero_lt_one, fun x y ↦ by simp_rw [hdiff x y]; exact integrable_const _, fun x y ↦ ?_⟩
  simp_rw [hdiff x y, integral_const, probReal_univ, smul_eq_mul, one_mul, one_pow, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_tridiagQuadMatrix_toEuclideanLin_le d (x - y)) 2

/-- Smoothness `TauCeti.HasLipschitzGrad 1 (tridiagQuadObj d) (tridiagQuadGrad d)` of the
tridiagonal quadratic benchmark objective. -/
theorem hasLipschitzGrad_tridiagQuadObj (d : ℕ) :
    TauCeti.HasLipschitzGrad 1 (tridiagQuadObj d) (tridiagQuadGrad d) :=
  hasLipschitzGrad_of_isMeanSquaredSmooth (hasFDerivAt_tridiagQuadObj d)
    (isUnbiasedBoundedVar_tridiagStochGrad d zero_le_one)
    (isMeanSquaredSmooth_tridiagStochGrad d 1)

/-- Certified global lower bound `fStar = -1 / 8` for the `d = 100` quadratic benchmark. -/
theorem hasLowerBound_tridiagQuadObj_100 : HasLowerBound (tridiagQuadObj 100) (-1 / 8 : ℝ) :=
  hasLowerBound_tridiagQuadObj 100

/-- Certified unbiased bounded-variance property with `σ = 1` (`√100 * 0.1 = 1`) for the
`d = 100`, `σ_add = 1 / 10` quadratic benchmark. -/
theorem isUnbiasedBoundedVar_tridiagStochGrad_100 :
    IsUnbiasedBoundedVar (tridiagNoiseMeasure 100 (1 / 10 : ℝ)) (tridiagQuadGrad 100)
      (tridiagStochGrad 100) 1 := by
  have h := isUnbiasedBoundedVar_tridiagStochGrad 100 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  have hsqrt : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [show Real.sqrt (100 : ℕ) * (1 / 10 : ℝ) = 1 by norm_num [hsqrt]] at h

/-- Certified mean-squared smoothness with `Lbar = 1` for the `d = 100`, `σ_add = 1 / 10`
quadratic benchmark. -/
theorem isMeanSquaredSmooth_tridiagStochGrad_100 :
    IsMeanSquaredSmooth (tridiagNoiseMeasure 100 (1 / 10 : ℝ)) (tridiagStochGrad 100) 1 :=
  isMeanSquaredSmooth_tridiagStochGrad 100 (1 / 10 : ℝ)

end QuadraticBenchmark

end Papers.arxiv_2605_08871
