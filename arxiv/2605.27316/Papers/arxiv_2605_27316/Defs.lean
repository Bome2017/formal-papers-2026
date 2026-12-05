module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.Notation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.InformationTheory.FisherInformation.Location

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Core Definitions for Probabilistic Smoothing with Ratio-Monotone Transforms (ProMoT)

This module defines the foundational objects, kernel and transformation hypotheses, product
smoothing kernels, transformed smoothed objectives, score-function gradients, and Monte Carlo /
leave-one-out estimators for `arXiv:2605.27316v1`.

## Main declarations

- `Papers.«arxiv-2605.27316».lInfCube`: the coordinatewise cube `cube(x*; δ)` in `ℝ^d`.
- `Papers.«arxiv-2605.27316».IsGlobalMaxOn`, `IsUniqueGlobalMaxOn`: global and unique global
  maximizer predicates on `S`.
- `Papers.«arxiv-2605.27316».IsFisherRegularKernel`, `IsSymmUnimodalKernel`,
  `IsStrictPosDecreasingKernel`: smoothing-kernel regularity, symmetry/unimodality, and strict
  positivity/monotonicity hypotheses.
- `Papers.«arxiv-2605.27316».IsMonotoneTransform`, `IsNonnegTransform`,
  `IsRatioMonotoneOn`, `IsAmplifyingOn`: transformation hypotheses.
- `Papers.«arxiv-2605.27316».prodKernel`, `isoProdKernel`, `prodKernelMeasure`: shifted and
  anisotropically or isotropically rescaled product densities on `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2605.27316».smoothedObj`, `isoSmoothedObj`, `smoothedGrad`: transformed
  smoothed objective `G_{θ,Σ}(μ)` and its score-form gradient field.
- `Papers.«arxiv-2605.27316».mcScoreEstimator`, `looBaseline`, `looScoreEstimator`,
  `R2Alignment`: Monte Carlo and leave-one-out variance-reduced score estimators.

## Source correspondence

- `arXiv:2605.27316v1`, Section 3 (`\label{eq:orig-prob}`, `\label{eq:GNsigma}`,
  `\label{eq:score-grad}`, `\label{eq:score-est}`, `\label{eq:update-rule}`,
  `\label{eq:loo-baseline}`, `\label{eq:loo-est}`), Section 4 (`\label{asm:p-score}`,
  `\label{asm:p-sym-uni}`, `\label{asm:g-essential}`, `\label{asm:g-ratio}`,
  `\label{lem:loo-second-moment}`), and Appendix A (`\label{sec:transform-check}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

section DomainAndCube

/-- The coordinatewise `ℓ∞`-cube `{x ∈ ℝ^d | ∀ i, |x_i - x₀_i| ≤ δ}` around `x₀`. -/
def lInfCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i - x₀ i| ≤ δ}

/-- Definitional unfolding of `lInfCube`. -/
lemma lInfCube_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    lInfCube x₀ δ = {x | ∀ i : Fin d, |x i - x₀ i| ≤ δ} := by rfl

@[simp]
lemma mem_lInfCube_iff {d : ℕ} {x₀ x : EuclideanSpace ℝ (Fin d)} {δ : ℝ} :
    x ∈ lInfCube x₀ δ ↔ ∀ i : Fin d, |x i - x₀ i| ≤ δ := by rfl

lemma mem_lInfCube_self {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ) :
    x₀ ∈ lInfCube x₀ δ := fun i ↦ by simpa using hδ

lemma nonempty_lInfCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (lInfCube x₀ δ).Nonempty := ⟨x₀, mem_lInfCube_self x₀ hδ⟩

lemma isClosed_lInfCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IsClosed (lInfCube x₀ δ) := by
  have h : lInfCube x₀ δ = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i - x₀ i| ≤ δ} := by
    ext x; simp
  rw [h]
  refine isClosed_iInter fun i ↦ ?_
  exact isClosed_le (continuous_abs.comp ((PiLp.continuous_apply 2 _ i).sub continuous_const))
    continuous_const

lemma measurableSet_lInfCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    MeasurableSet (lInfCube x₀ δ) :=
  (isClosed_lInfCube x₀ δ).measurableSet

lemma lInfCube_subset_closedBall {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ) :
    lInfCube x₀ δ ⊆ Metric.closedBall x₀ (Real.sqrt d * δ) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, PiLp.norm_eq_of_L2]
  have hsq : ∑ i : Fin d, ‖(x - x₀) i‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
    calc ∑ i : Fin d, ‖(x - x₀) i‖ ^ 2
        = ∑ i : Fin d, |x i - x₀ i| ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin d, δ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact sq_le_sq' (by linarith [abs_nonneg (x i - x₀ i), hx i]) (hx i)
      _ = (d : ℝ) * δ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖(x - x₀) i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * δ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hδ]

lemma isCompact_lInfCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IsCompact (lInfCube x₀ δ) := by
  by_cases hδ : 0 ≤ δ
  · exact (isCompact_closedBall x₀ (Real.sqrt d * δ)).of_isClosed_subset
      (isClosed_lInfCube x₀ δ) (lInfCube_subset_closedBall x₀ hδ)
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Set.Subsingleton.isCompact (fun a _ b _ ↦ Subsingleton.elim a b)
    · have hemp : lInfCube x₀ δ = ∅ := by
        ext x; simp only [mem_lInfCube_iff, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨⟨0, hd⟩, by linarith [abs_nonneg (x ⟨0, hd⟩ - x₀ ⟨0, hd⟩)]⟩
      rw [hemp]; exact isCompact_empty

/-- Predicate asserting that `xStar` is a global maximizer of `f` on `S` (`xStar ∈ argmax_S f`).
-/
def IsGlobalMaxOn {E : Type*} (S : Set E) (f : E → ℝ) (xStar : E) : Prop :=
  xStar ∈ S ∧ ∀ x ∈ S, f x ≤ f xStar

lemma isGlobalMaxOn_def {E : Type*} (S : Set E) (f : E → ℝ) (xStar : E) :
    IsGlobalMaxOn S f xStar = (xStar ∈ S ∧ ∀ x ∈ S, f x ≤ f xStar) := by rfl

@[simp]
lemma isGlobalMaxOn_iff {E : Type*} {S : Set E} {f : E → ℝ} {xStar : E} :
    IsGlobalMaxOn S f xStar ↔ xStar ∈ S ∧ ∀ x ∈ S, f x ≤ f xStar := by rfl

lemma IsGlobalMaxOn.mem {E : Type*} {S : Set E} {f : E → ℝ} {xStar : E}
    (h : IsGlobalMaxOn S f xStar) : xStar ∈ S := h.1

lemma IsGlobalMaxOn.le {E : Type*} {S : Set E} {f : E → ℝ} {xStar x : E}
    (h : IsGlobalMaxOn S f xStar) (hx : x ∈ S) : f x ≤ f xStar := h.2 x hx

/-- Predicate asserting that `xStar` is the unique global maximizer of `f` on `S`. -/
def IsUniqueGlobalMaxOn {E : Type*} (S : Set E) (f : E → ℝ) (xStar : E) : Prop :=
  xStar ∈ S ∧ ∀ x ∈ S, x ≠ xStar → f x < f xStar

lemma isUniqueGlobalMaxOn_def {E : Type*} (S : Set E) (f : E → ℝ) (xStar : E) :
    IsUniqueGlobalMaxOn S f xStar = (xStar ∈ S ∧ ∀ x ∈ S, x ≠ xStar → f x < f xStar) := by rfl

@[simp]
lemma isUniqueGlobalMaxOn_iff {E : Type*} {S : Set E} {f : E → ℝ} {xStar : E} :
    IsUniqueGlobalMaxOn S f xStar ↔ xStar ∈ S ∧ ∀ x ∈ S, x ≠ xStar → f x < f xStar := by
  rfl

lemma IsUniqueGlobalMaxOn.mem {E : Type*} {S : Set E} {f : E → ℝ} {xStar : E}
    (h : IsUniqueGlobalMaxOn S f xStar) : xStar ∈ S := h.1

lemma IsUniqueGlobalMaxOn.lt_of_ne {E : Type*} {S : Set E} {f : E → ℝ} {xStar x : E}
    (h : IsUniqueGlobalMaxOn S f xStar) (hx : x ∈ S) (hne : x ≠ xStar) :
    f x < f xStar := h.2 x hx hne

lemma IsUniqueGlobalMaxOn.le {E : Type*} {S : Set E} {f : E → ℝ} {xStar x : E}
    (h : IsUniqueGlobalMaxOn S f xStar) (hx : x ∈ S) : f x ≤ f xStar := by
  by_cases hne : x = xStar
  · rw [hne]
  · exact (h.lt_of_ne hx hne).le

lemma IsUniqueGlobalMaxOn.isGlobalMaxOn {E : Type*} {S : Set E} {f : E → ℝ} {xStar : E}
    (h : IsUniqueGlobalMaxOn S f xStar) : IsGlobalMaxOn S f xStar :=
  ⟨h.mem, fun _ hx ↦ h.le hx⟩

end DomainAndCube

section KernelAndTransformAssumptions

/-- Assumption 4.1 (`asm:p-score`): `p ∈ C^2(ℝ)` is a probability density with finite Fisher
information `I = ∫ (p'(z))^2 / p(z) dz` and finite second-derivative variation
`K = ∫ |p''(z)| dz`. -/
def IsFisherRegularKernel (p : ℝ → ℝ) (I K : ℝ) : Prop :=
  ContDiff ℝ 2 p ∧ (∀ z : ℝ, 0 ≤ p z) ∧ Integrable p volume ∧ ∫ z : ℝ, p z = 1 ∧
    0 ≤ I ∧ Integrable (fun z : ℝ ↦ (deriv p z) ^ 2 / p z) volume ∧
    (∫ z : ℝ, (deriv p z) ^ 2 / p z = I) ∧
    0 ≤ K ∧ Integrable (fun z : ℝ ↦ |iteratedDeriv 2 p z|) volume ∧
    (∫ z : ℝ, |iteratedDeriv 2 p z| = K)

lemma isFisherRegularKernel_def (p : ℝ → ℝ) (I K : ℝ) :
    IsFisherRegularKernel p I K =
      (ContDiff ℝ 2 p ∧ (∀ z : ℝ, 0 ≤ p z) ∧ Integrable p volume ∧ ∫ z : ℝ, p z = 1 ∧
        0 ≤ I ∧ Integrable (fun z : ℝ ↦ (deriv p z) ^ 2 / p z) volume ∧
        (∫ z : ℝ, (deriv p z) ^ 2 / p z = I) ∧
        0 ≤ K ∧ Integrable (fun z : ℝ ↦ |iteratedDeriv 2 p z|) volume ∧
        (∫ z : ℝ, |iteratedDeriv 2 p z| = K)) := by rfl

@[simp]
lemma isFisherRegularKernel_iff {p : ℝ → ℝ} {I K : ℝ} :
    IsFisherRegularKernel p I K ↔
      ContDiff ℝ 2 p ∧ (∀ z : ℝ, 0 ≤ p z) ∧ Integrable p volume ∧ ∫ z : ℝ, p z = 1 ∧
        0 ≤ I ∧ Integrable (fun z : ℝ ↦ (deriv p z) ^ 2 / p z) volume ∧
        (∫ z : ℝ, (deriv p z) ^ 2 / p z = I) ∧
        0 ≤ K ∧ Integrable (fun z : ℝ ↦ |iteratedDeriv 2 p z|) volume ∧
        (∫ z : ℝ, |iteratedDeriv 2 p z| = K) := by rfl

/-- Assumption 4.2 (`asm:p-sym-uni`): `p` is symmetric (`p(-z) = p(z)`), nonincreasing on
`(0, ∞)` (`p'(z) ≤ 0`), and vanishes at `+∞`. -/
def IsSymmUnimodalKernel (p : ℝ → ℝ) : Prop :=
  (∀ z : ℝ, p (-z) = p z) ∧ (∀ z : ℝ, 0 < z → deriv p z ≤ 0) ∧
    Tendsto p atTop (𝓝 0)

lemma isSymmUnimodalKernel_def (p : ℝ → ℝ) :
    IsSymmUnimodalKernel p =
      ((∀ z : ℝ, p (-z) = p z) ∧ (∀ z : ℝ, 0 < z → deriv p z ≤ 0) ∧
        Tendsto p atTop (𝓝 0)) := by rfl

@[simp]
lemma isSymmUnimodalKernel_iff {p : ℝ → ℝ} :
    IsSymmUnimodalKernel p ↔
      (∀ z : ℝ, p (-z) = p z) ∧ (∀ z : ℝ, 0 < z → deriv p z ≤ 0) ∧
        Tendsto p atTop (𝓝 0) := by rfl

/-- Strict positivity and strict unimodality (`p(z) > 0` everywhere and strictly decreasing on
`[0, ∞)`), used in Appendix B.1 (`lem:cdf-gap`, `lem:pdf-gap`) and Appendix B.2
(`app:invariance`). -/
def IsStrictPosDecreasingKernel (p : ℝ → ℝ) : Prop :=
  (∀ z : ℝ, 0 < p z) ∧ StrictAntiOn p (Ici 0)

lemma isStrictPosDecreasingKernel_def (p : ℝ → ℝ) :
    IsStrictPosDecreasingKernel p = ((∀ z : ℝ, 0 < p z) ∧ StrictAntiOn p (Ici 0)) := by rfl

@[simp]
lemma isStrictPosDecreasingKernel_iff {p : ℝ → ℝ} :
    IsStrictPosDecreasingKernel p ↔ (∀ z : ℝ, 0 < p z) ∧ StrictAntiOn p (Ici 0) := by rfl

/-- Cumulative distribution function `F(x) = ∫_{-∞}^x p(t) dt` of a 1D density `p`. -/
noncomputable def kernelCDF (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Iic x, p t

lemma kernelCDF_def (p : ℝ → ℝ) (x : ℝ) : kernelCDF p x = ∫ t in Iic x, p t := by rfl

/-- One-dimensional score function `s(z) = p'(z) / p(z)`. -/
noncomputable def kernelScore (p : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv p z / p z

lemma kernelScore_def (p : ℝ → ℝ) (z : ℝ) : kernelScore p z = deriv p z / p z := by rfl

/-- Assumption 4.4 (`asm:g-essential`): for every `θ > 0`, `y ↦ g θ y` is strictly increasing. -/
def IsMonotoneTransform (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → StrictMono (g θ)

lemma isMonotoneTransform_def (g : ℝ → ℝ → ℝ) :
    IsMonotoneTransform g = (∀ θ : ℝ, 0 < θ → StrictMono (g θ)) := by rfl

@[simp]
lemma isMonotoneTransform_iff {g : ℝ → ℝ → ℝ} :
    IsMonotoneTransform g ↔ ∀ θ : ℝ, 0 < θ → StrictMono (g θ) := by rfl

/-- Nonnegativity of `g(θ, y)` for `θ > 0` (explicitly paired with Assumption 4.4 in Appendix A,
`\label{sec:transform-check}`). -/
def IsNonnegTransform (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∀ y : ℝ, 0 ≤ g θ y

lemma isNonnegTransform_def (g : ℝ → ℝ → ℝ) :
    IsNonnegTransform g = (∀ θ : ℝ, 0 < θ → ∀ y : ℝ, 0 ≤ g θ y) := by rfl

@[simp]
lemma isNonnegTransform_iff {g : ℝ → ℝ → ℝ} :
    IsNonnegTransform g ↔ ∀ θ : ℝ, 0 < θ → ∀ y : ℝ, 0 ≤ g θ y := by rfl

/-- Ratio-monotonicity of `g` on a domain `D ⊆ ℝ`: for any `a, b ∈ D` with `b < a`, the ratio
`θ ↦ g(θ, a) / g(θ, b)` is strictly increasing on `(0, ∞)`. -/
def IsRatioMonotoneOn (g : ℝ → ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, b < a → StrictMonoOn (fun θ : ℝ ↦ g θ a / g θ b) (Ioi 0)

lemma isRatioMonotoneOn_def (g : ℝ → ℝ → ℝ) (D : Set ℝ) :
    IsRatioMonotoneOn g D =
      (∀ a ∈ D, ∀ b ∈ D, b < a → StrictMonoOn (fun θ : ℝ ↦ g θ a / g θ b) (Ioi 0)) := by rfl

@[simp]
lemma isRatioMonotoneOn_iff {g : ℝ → ℝ → ℝ} {D : Set ℝ} :
    IsRatioMonotoneOn g D ↔
      ∀ a ∈ D, ∀ b ∈ D, b < a → StrictMonoOn (fun θ : ℝ ↦ g θ a / g θ b) (Ioi 0) := by rfl

/-- Assumption 4.5 (`asm:g-ratio`): ratio-monotonicity on `(0, ∞)`. -/
def IsRatioMonotoneTransform (g : ℝ → ℝ → ℝ) : Prop :=
  IsRatioMonotoneOn g (Ioi 0)

lemma isRatioMonotoneTransform_def (g : ℝ → ℝ → ℝ) :
    IsRatioMonotoneTransform g = IsRatioMonotoneOn g (Ioi 0) := by rfl

@[simp]
lemma isRatioMonotoneTransform_iff {g : ℝ → ℝ → ℝ} :
    IsRatioMonotoneTransform g ↔ IsRatioMonotoneOn g (Ioi 0) := by rfl

/-- Unbounded ratio amplification on `D ⊆ ℝ`: for any `a, b ∈ D` with `b < a`,
`g(θ, a) / g(θ, b) → +∞` as `θ → +∞`. -/
def IsAmplifyingOn (g : ℝ → ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, b < a → Tendsto (fun θ : ℝ ↦ g θ a / g θ b) atTop atTop

lemma isAmplifyingOn_def (g : ℝ → ℝ → ℝ) (D : Set ℝ) :
    IsAmplifyingOn g D =
      (∀ a ∈ D, ∀ b ∈ D, b < a → Tendsto (fun θ : ℝ ↦ g θ a / g θ b) atTop atTop) := by rfl

@[simp]
lemma isAmplifyingOn_iff {g : ℝ → ℝ → ℝ} {D : Set ℝ} :
    IsAmplifyingOn g D ↔
      ∀ a ∈ D, ∀ b ∈ D, b < a → Tendsto (fun θ : ℝ ↦ g θ a / g θ b) atTop atTop := by rfl

end KernelAndTransformAssumptions

section ProductKernelAndObjective

/-- Anisotropically scaled and shifted product density
`p_{μ,Σ}(x) = ∏_{i=0}^{d-1} σ_i⁻¹ * p((x_i - μ_i) / σ_i)`. -/
noncomputable def prodKernel (d : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, (σ i)⁻¹ * p ((x i - μ i) / σ i)

lemma prodKernel_def (d : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    prodKernel d p μ σ x = ∏ i : Fin d, (σ i)⁻¹ * p ((x i - μ i) / σ i) := by rfl

/-- Isotropically scaled and shifted product density `p_{μ,σ}(x)`. -/
noncomputable def isoProdKernel (d : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  prodKernel d p μ (fun _ ↦ σ) x

lemma isoProdKernel_def (d : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isoProdKernel d p μ σ x = prodKernel d p μ (fun _ ↦ σ) x := by rfl

lemma isoProdKernel_eq_pow_mul {d : ℕ} {p : ℝ → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    {σ : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    isoProdKernel d p μ σ x = σ⁻¹ ^ d * ∏ i : Fin d, p ((x i - μ i) / σ) := by
  simp [isoProdKernel_def, prodKernel_def, Finset.prod_mul_distrib]

/-- The product smoothing probability measure on `EuclideanSpace ℝ (Fin d)` with density
`prodKernel d p μ σ` with respect to Lebesgue measure. -/
noncomputable def prodKernelMeasure (d : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Fin d → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (prodKernel d p μ σ x))

lemma prodKernelMeasure_def (d : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Fin d → ℝ) :
    prodKernelMeasure d p μ σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodKernel d p μ σ x)) := by rfl

/-- Transformed smoothed objective `G_{θ,Σ}(μ) = ∫_{x ∈ S} g(θ, f(x)) p_{μ,Σ}(x) dx`. -/
noncomputable def smoothedObj (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in S, g θ (f x) * prodKernel d p μ σ x

lemma smoothedObj_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    smoothedObj d S f p g θ σ μ = ∫ x in S, g θ (f x) * prodKernel d p μ σ x := by rfl

/-- Isotropic transformed smoothed objective `G_{θ,σ}(μ)`. -/
noncomputable def isoSmoothedObj (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ σ : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  smoothedObj d S f p g θ (fun _ ↦ σ) μ

lemma isoSmoothedObj_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ σ : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    isoSmoothedObj d S f p g θ σ μ = smoothedObj d S f p g θ (fun _ ↦ σ) μ := by rfl

/-- Score vector `S_{μ,Σ}(x) = ∇_μ log p_{μ,Σ}(x)` with `i`-th coordinate
`-σ_i⁻¹ * s((x_i - μ_i) / σ_i)`. -/
noncomputable def scoreVec (d : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ -((σ i)⁻¹ * kernelScore p ((x i - μ i) / σ i)))

lemma scoreVec_def (d : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scoreVec d p μ σ x =
      WithLp.toLp 2 (fun i : Fin d ↦ -((σ i)⁻¹ * kernelScore p ((x i - μ i) / σ i))) := by rfl

@[simp]
lemma scoreVec_apply (d : ℕ) (p : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    scoreVec d p μ σ x i = -((σ i)⁻¹ * kernelScore p ((x i - μ i) / σ i)) := by rfl

lemma norm_sq_scoreVec {d : ℕ} {p : ℝ → ℝ} {μ x : EuclideanSpace ℝ (Fin d)}
    {σ : Fin d → ℝ} :
    ‖scoreVec d p μ σ x‖ ^ 2 =
      ∑ i : Fin d, (σ i)⁻¹ ^ 2 * (kernelScore p ((x i - μ i) / σ i)) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [scoreVec_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Score-function gradient `∇_μ G_{θ,Σ}(μ) = ∫_{x ∈ S} g(θ, f(x)) p_{μ,Σ}(x) S_{μ,Σ}(x) dx`. -/
noncomputable def smoothedGrad (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ x in S, (g θ (f x) * prodKernel d p μ σ x) • scoreVec d p μ σ x

lemma smoothedGrad_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    smoothedGrad d S f p g θ σ μ =
      ∫ x in S, (g θ (f x) * prodKernel d p μ σ x) • scoreVec d p μ σ x := by rfl

/-- Isotropic score-function gradient `∇_μ G_{θ,σ}(μ)`. -/
noncomputable def isoSmoothedGrad (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ σ : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  smoothedGrad d S f p g θ (fun _ ↦ σ) μ

lemma isoSmoothedGrad_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ σ : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    isoSmoothedGrad d S f p g θ σ μ = smoothedGrad d S f p g θ (fun _ ↦ σ) μ := by rfl

/-- Aggregate inverse-variance scale `S₂(Σ) = d * max_i σ_i⁻²` (zero when `d = 0`). -/
noncomputable def scaleSumSq (d : ℕ) (σ : Fin d → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin d)).Nonempty then
    (d : ℝ) * Finset.univ.sup' h (fun i ↦ (σ i)⁻¹ ^ 2)
  else 0

lemma scaleSumSq_def (d : ℕ) (σ : Fin d → ℝ) :
    scaleSumSq d σ =
      if h : (Finset.univ : Finset (Fin d)).Nonempty then
        (d : ℝ) * Finset.univ.sup' h (fun i ↦ (σ i)⁻¹ ^ 2)
      else 0 := by rfl

lemma scaleSumSq_nonneg (d : ℕ) (σ : Fin d → ℝ) : 0 ≤ scaleSumSq d σ := by
  rw [scaleSumSq_def]
  split_ifs with h
  · obtain ⟨i₀, _⟩ := h
    exact mul_nonneg (Nat.cast_nonneg d)
      (le_trans (sq_nonneg _) (Finset.le_sup' (fun i ↦ (σ i)⁻¹ ^ 2) (Finset.mem_univ i₀)))
  · exact le_rfl

lemma inv_sq_le_scaleSumSq_div {d : ℕ} (σ : Fin d → ℝ) (i : Fin d) :
    (σ i)⁻¹ ^ 2 ≤ scaleSumSq d σ / (d : ℝ) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Fin.pos i)
  rw [scaleSumSq_def]
  split_ifs
  rw [mul_div_cancel_left₀ _ hd.ne']
  exact Finset.le_sup' (fun j ↦ (σ j)⁻¹ ^ 2) (Finset.mem_univ i)

lemma sum_inv_sq_le_scaleSumSq {d : ℕ} (σ : Fin d → ℝ) :
    ∑ i : Fin d, (σ i)⁻¹ ^ 2 ≤ scaleSumSq d σ := by
  rw [scaleSumSq_def]
  split_ifs with h
  · calc ∑ i : Fin d, (σ i)⁻¹ ^ 2
        ≤ ∑ _i : Fin d, Finset.univ.sup' h (fun j ↦ (σ j)⁻¹ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.le_sup' (fun j ↦ (σ j)⁻¹ ^ 2) (Finset.mem_univ i)
      _ = (d : ℝ) * Finset.univ.sup' h (fun j ↦ (σ j)⁻¹ ^ 2) := by simp
  · have hemp : IsEmpty (Fin d) := ⟨fun i ↦ h ⟨i, Finset.mem_univ i⟩⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]

lemma scaleSumSq_const {d : ℕ} (σ : ℝ) :
    scaleSumSq d (fun _ ↦ σ) = (d : ℝ) * σ⁻¹ ^ 2 := by
  rw [scaleSumSq_def]
  split_ifs with h
  · congr 1
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin d ↦ σ⁻¹ ^ 2) h.choose_spec)
  · have hd : d = 0 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rfl
      · exact absurd ⟨⟨0, hd⟩, Finset.mem_univ _⟩ h
    subst hd
    simp

end ProductKernelAndObjective

section EstimatorsAndAlignment

/-- Truncated transformed objective `h(x) = g(θ, f(x)) * 1_{x ∈ S}`. -/
noncomputable def truncObj {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  S.indicator (fun y ↦ g θ (f y)) x

lemma truncObj_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    truncObj S f g θ x = S.indicator (fun y ↦ g θ (f y)) x := by rfl

lemma truncObj_of_mem {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    truncObj S f g θ x = g θ (f x) := Set.indicator_of_mem hx _

lemma truncObj_of_notMem {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ S) :
    truncObj S f g θ x = 0 := Set.indicator_of_notMem hx _

lemma truncObj_nonneg {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    (hg : ∀ x ∈ S, 0 ≤ g θ (f x)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ truncObj S f g θ x := by
  by_cases hx : x ∈ S
  · rw [truncObj_of_mem hx]; exact hg x hx
  · rw [truncObj_of_notMem hx]

lemma truncObj_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ → ℝ} {θ M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ x ∈ S, g θ (f x) ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    truncObj S f g θ x ≤ M := by
  by_cases hx : x ∈ S
  · rw [truncObj_of_mem hx]; exact hg x hx
  · rw [truncObj_of_notMem hx]; exact hM

/-- Monte Carlo score-function gradient estimator `(1 / B) ∑_k h(X^(k)) S_{μ,Σ}(X^(k))`. -/
noncomputable def mcScoreEstimator (d B : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (X : Fin B → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (B : ℝ)⁻¹ • ∑ k : Fin B, truncObj S f g θ (X k) • scoreVec d p μ σ (X k)

lemma mcScoreEstimator_def (d B : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (X : Fin B → EuclideanSpace ℝ (Fin d)) :
    mcScoreEstimator d B S f p g θ σ μ X =
      (B : ℝ)⁻¹ • ∑ k : Fin B, truncObj S f g θ (X k) • scoreVec d p μ σ (X k) := by rfl

/-- Sample-averaged leave-one-out baseline
`b_k = ((B - 1)⁻¹ ∑_{j ≠ k} h(X^(j)) ‖S(X^(j))‖²) / ((B - 1)⁻¹ ∑_{j ≠ k} ‖S(X^(j))‖² + λ)`. -/
noncomputable def looBaseline (d B : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (X : Fin B → EuclideanSpace ℝ (Fin d)) (k : Fin B) : ℝ :=
  (((B - 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.univ.erase k, truncObj S f g θ (X j) * ‖scoreVec d p μ σ (X j)‖ ^ 2) /
    (((B - 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.univ.erase k, ‖scoreVec d p μ σ (X j)‖ ^ 2 + lam)

lemma looBaseline_def (d B : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (X : Fin B → EuclideanSpace ℝ (Fin d)) (k : Fin B) :
    looBaseline d B S f p g θ σ μ lam X k =
      (((B - 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.univ.erase k, truncObj S f g θ (X j) * ‖scoreVec d p μ σ (X j)‖ ^ 2) /
        (((B - 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.univ.erase k, ‖scoreVec d p μ σ (X j)‖ ^ 2 + lam) := by rfl

/-- Unnormalized leave-one-out baseline `(U - h(X^(k)) ‖S_k‖²) / (V - ‖S_k‖² + λ)` from
equation `\label{eq:loo-baseline}`. -/
noncomputable def looBaselineUnnorm (d B : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (X : Fin B → EuclideanSpace ℝ (Fin d)) (k : Fin B) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, truncObj S f g θ (X j) * ‖scoreVec d p μ σ (X j)‖ ^ 2) /
    (∑ j ∈ Finset.univ.erase k, ‖scoreVec d p μ σ (X j)‖ ^ 2 + lam)

lemma looBaseline_eq_unnorm {d B : ℕ} (hB : 2 ≤ B)
    (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ) (σ : Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (X : Fin B → EuclideanSpace ℝ (Fin d))
    (k : Fin B) :
    looBaseline d B S f p g θ σ μ lam X k =
      looBaselineUnnorm d B S f p g θ σ μ (((B - 1 : ℕ) : ℝ) * lam) X k := by
  have hs : ((B - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [looBaseline_def, looBaselineUnnorm]
  field_simp [hs]

/-- Leave-one-out variance-reduced score estimator
`B⁻¹ ∑_k (h(X^(k)) - b_k) S_{μ,Σ}(X^(k))`. -/
noncomputable def looScoreEstimator (d B : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (X : Fin B → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (B : ℝ)⁻¹ • ∑ k : Fin B,
    (truncObj S f g θ (X k) - looBaseline d B S f p g θ σ μ lam X k) •
      scoreVec d p μ σ (X k)

lemma looScoreEstimator_def (d B : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (X : Fin B → EuclideanSpace ℝ (Fin d)) :
    looScoreEstimator d B S f p g θ σ μ lam X =
      (B : ℝ)⁻¹ • ∑ k : Fin B,
        (truncObj S f g θ (X k) - looBaseline d B S f p g θ σ μ lam X k) •
          scoreVec d p μ σ (X k) := by rfl

/-- Conditional alignment coefficient
`R²_{θ,μ,Σ} = (E[h(X) ‖S(X)‖²])² / (E[h(X)² ‖S(X)‖²] * E[‖S(X)‖²])`
under `prodKernelMeasure d p μ σ`. -/
noncomputable def R2Alignment (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ x, truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ)) ^ 2 /
    ((∫ x, (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2
        ∂(prodKernelMeasure d p μ σ)) *
      (∫ x, ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ)))

lemma R2Alignment_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    R2Alignment d S f p g θ σ μ =
      (∫ x, truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ)) ^ 2 /
        ((∫ x, (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2
            ∂(prodKernelMeasure d p μ σ)) *
          (∫ x, ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ))) := by rfl

end EstimatorsAndAlignment

end Papers.arxiv_2605_27316
