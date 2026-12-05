module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang,
Imane Rahali, and Omar Saadi, "Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise",
arXiv:2605.17394 (v1), https://arxiv.org/abs/2605.17394. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ZerothOrder.SphericalSmoothing
public import PaperLib.Probability.Martingale.HilbertFreedman
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Problem Setup, RSC-ZO Algorithms, and Shared Analytical Tools

This module formalizes the stochastic zeroth-order optimization problem setup, standing regularity
and heavy-tailed gradient-noise assumptions, scalar and vector clipping operators, directional and
estimator scales, two-point batched estimator, unified Base and Momentum Robust Scalar-Clipped
Zeroth-Order (RSC-ZO) recursions, and shared analytical and concentration lemmas from El Bakkali,
Chayti, Zhang, Rahali, and Saadi (`arXiv:2605.17394v1`).

## Main declarations

* **Population objective and gaps**: `Papers.«arxiv-2605.17394».popObj`, `fStar`, `initGap`,
  `smoothedGap`.
* **Sample smoothness and Leibniz differentiation**: `Papers.«arxiv-2605.17394».IsSampleSmooth`,
  `IsSampleSmooth.measurable_uncurry`, `IsSampleSmooth.measurable_gradient`,
  `IsSampleSmooth.integrable_eval`, `IsSampleSmooth.integrable_norm_gradient`,
  `IsSampleSmooth.integrable_gradient`, `IsSampleSmooth.hasGradientAt_popObj`,
  `IsSampleSmooth.gradient_popObj`, `IsSampleSmooth.isGradSmooth_popObj`.
* **Weak-$L_p$ gradient noise**: `Papers.«arxiv-2605.17394».HasWeakLpGradNoise`,
  `hasWeakLpGradNoise_of_bdd_rpow_moment`.
* **Clipping, scales, and RSC-ZO recursions**: `Papers.«arxiv-2605.17394».scalarClip`,
  `vectorClip`, `dirScale`, `estScale`, `twoPointSample`, `rscZoEstimator`, `baseRscZoIter`,
  `baseRscZoGrad`, `momentumRscZoState`, `momentumRscZoIter`, `momentumRscZoBuf`,
  `momentumRscZoGrad`, `momentumRscZoIter_zero_beta`.
* **Shared optimization and vector Bernstein lemmas**: `norm_gradient_sq_le_two_mul_sub_fStar`,
  `norm_gradient_sq_lt_of_smoothedGap_lt`, `abs_sphericalSmooth_popObj_sub_le`,
  `norm_gradient_sphericalSmooth_popObj_sub_le`, `fStar_le_sphericalSmooth`,
  `sphericalSmooth_oneStep_descent`, `hilbert_vector_bernstein_lt`,
  `euclidean_vector_bernstein_proxy`.

## Source correspondence

`main.tex` (`arXiv:2605.17394v1`):
* `\label{sec:introduction}`, `\label{sec:setup}`, `\label{ass:Well-defined}`: `popObj`, `fStar`,
  `initGap`, `smoothedGap`, `fStar_le`, `le_fStar`, `initGap_nonneg`, `initGap_le_smoothedGap`,
  `smoothedGap_nonneg`, `half_mul_sq_le_smoothedGap`.
* `\label{ass:sample-smooth}`, `\label{rem:f-smooth}`: `IsSampleSmooth`,
  `IsSampleSmooth.measurable_uncurry`, `IsSampleSmooth.measurable_gradient`,
  `IsSampleSmooth.nonneg`, `IsSampleSmooth.integrable_eval`,
  `IsSampleSmooth.integrable_norm_gradient`, `IsSampleSmooth.integrable_gradient`,
  `IsSampleSmooth.hasGradientAt_popObj`, `IsSampleSmooth.gradient_popObj`,
  `IsSampleSmooth.isGradSmooth_popObj`.
* `\label{ass:hp-shared-prob}` (and preceding bounded-$p$-th-moment remark): `HasWeakLpGradNoise`,
  `hasWeakLpGradNoise_of_bdd_rpow_moment`.
* `\label{sec:robust-directional-clipping}`, `\label{alg:rsc-zo-unified}`,
  `\label{sec:momentum-main}`, `\label{subsec:controlled-exp-main}`, `\label{app:momentum}`,
  `\label{sec:experiments}`: `scalarClip`, `vectorClip`, `dirScale`, `estScale`, `twoPointSample`,
  `rscZoEstimator`, `baseRscZoIter`, `baseRscZoGrad`, `momentumRscZoState`, `momentumRscZoIter`,
  `momentumRscZoBuf`, `momentumRscZoGrad`, `momentumRscZoIter_zero_beta`.
* `\label{prop:descent-main}`, `\label{prop:hp-shared-onestep}`: `sphericalSmooth_oneStep_descent`.
* `\label{rem:trivial}`, `\label{rem:hp-shared-trivial}`, `\label{lem:hp-shared-grad-subopt}`:
  `norm_gradient_sq_le_two_mul_sub_fStar`, `norm_gradient_sq_lt_of_smoothedGap_lt`.
* `\label{Berst-thm}`, `\label{lem:hp-shared-vector-bernstein}`: `hilbert_vector_bernstein_lt`,
  `euclidean_vector_bernstein_proxy`.
* `\label{lem:hp-shared-smoothing-bias}`: `abs_sphericalSmooth_popObj_sub_le`,
  `norm_gradient_sphericalSmooth_popObj_sub_le`, `fStar_le_sphericalSmooth`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology PaperLib
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_17394

/-! ### 1. Population Objective, Suboptimality Gaps, and Standing Assumptions -/

/-- Population objective `f(x) = ∫ ξ, F x ξ ∂ℙ` on `EuclideanSpace ℝ (Fin d)`. -/
def popObj {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ ξ, F x ξ ∂ℙ
/-- Definitional integral formula for `popObj`. -/
theorem popObj_def {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    popObj ℙ F x = ∫ ξ, F x ξ ∂ℙ := by rfl
@[simp]
theorem popObj_const {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    [IsProbabilityMeasure ℙ] (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    popObj ℙ (fun _ _ ↦ c) x = c := by simp [popObj_def]

section ObjectiveGaps
variable {d : ℕ}

/-- Global infimum `f_* = sInf (Set.range f)` of an objective on `EuclideanSpace ℝ (Fin d)`. -/
def fStar (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := sInf (Set.range f)
/-- Definitional formula for `fStar`. -/
theorem fStar_def (f : EuclideanSpace ℝ (Fin d) → ℝ) : fStar f = sInf (Set.range f) := by rfl
/-- When `f` is bounded below, `fStar f ≤ f x` for every `x`. -/
theorem fStar_le {f : EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : BddBelow (Set.range f))
    (x : EuclideanSpace ℝ (Fin d)) : fStar f ≤ f x := by
  rw [fStar_def]; exact csInf_le hbdd (Set.mem_range_self x)
/-- Any uniform lower bound `∀ x, c ≤ f x` bounds `fStar f` from below. -/
theorem le_fStar {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} (hc : ∀ x, c ≤ f x) : c ≤ fStar f := by
  rw [fStar_def]; exact le_csInf (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hc x)

/-- Initial objective suboptimality gap `Δ₀ = f x₀ - fStar f`. -/
def initGap (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x₀ - fStar f
/-- Definitional formula for `initGap`. -/
theorem initGap_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    initGap f x₀ = f x₀ - fStar f := by rfl
/-- Nonnegativity of `initGap f x₀` when `f` is bounded below. -/
theorem initGap_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : BddBelow (Set.range f))
    (x₀ : EuclideanSpace ℝ (Fin d)) : 0 ≤ initGap f x₀ := by
  rw [initGap_def]; exact sub_nonneg.mpr (fStar_le hbdd x₀)

/-- Smoothed initial suboptimality gap `Δ̄₀ = initGap f x₀ + L * μ ^ 2 / 2`. -/
def smoothedGap (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (L μ : ℝ) : ℝ :=
  initGap f x₀ + L * μ ^ 2 / 2
/-- Definitional formula for `smoothedGap`. -/
theorem smoothedGap_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (L μ : ℝ) : smoothedGap f x₀ L μ = initGap f x₀ + L * μ ^ 2 / 2 := by rfl
/-- When `0 ≤ L`, the initial gap is at most the smoothed gap. -/
theorem initGap_le_smoothedGap {L : ℝ} (hL : 0 ≤ L) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : initGap f x₀ ≤ smoothedGap f x₀ L μ := by
  rw [smoothedGap_def]; linarith [div_nonneg (mul_nonneg hL (sq_nonneg μ)) zero_le_two]
/-- Nonnegativity of `smoothedGap` when `f` is bounded below and `0 ≤ L`. -/
theorem smoothedGap_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hbdd : BddBelow (Set.range f)) (hL : 0 ≤ L) (x₀ : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    0 ≤ smoothedGap f x₀ L μ :=
  (initGap_nonneg hbdd x₀).trans (initGap_le_smoothedGap hL f x₀ μ)
/-- The smoothing-bias term `L * μ ^ 2 / 2` is at most `smoothedGap` when `f` is bounded below. -/
theorem half_mul_sq_le_smoothedGap {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddBelow (Set.range f)) (x₀ : EuclideanSpace ℝ (Fin d)) (L μ : ℝ) :
    L * μ ^ 2 / 2 ≤ smoothedGap f x₀ L μ := by
  rw [smoothedGap_def]; linarith [initGap_nonneg hbdd x₀]
end ObjectiveGaps

/-! ### 2. Sample Smoothness, Carathéodory Measurability, and Leibniz Differentiation -/

section SampleSmoothBasic
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Standing regularity and sample-wise `L`-gradient smoothness of `F : ℝ^d → Ξ → ℝ` under `ℙ`:
every sample map `x ↦ F x ξ` is differentiable, every evaluation `ξ ↦ F x ξ` is measurable, `F` and
`‖∇_x F‖` are integrable at some reference point `x_ref`, and `x ↦ F x ξ` is `L`-smooth a.e. -/
def IsSampleSmooth (ℙ : Measure Ξ) (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) : Prop :=
  (∀ ξ, Differentiable ℝ (fun x ↦ F x ξ)) ∧ (∀ x, Measurable (F x)) ∧
  (∃ x_ref : EuclideanSpace ℝ (Fin d), Integrable (F x_ref) ℙ ∧
    Integrable (fun ξ ↦ ‖gradient (fun x ↦ F x ξ) x_ref‖) ℙ) ∧
  (∀ᵐ ξ ∂ℙ, Optimization.IsGradSmooth L (fun x ↦ F x ξ))
/-- Definitional proposition of `IsSampleSmooth`. -/
theorem isSampleSmooth_def (ℙ : Measure Ξ) (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) :
    IsSampleSmooth ℙ L F =
      ((∀ ξ, Differentiable ℝ (fun x ↦ F x ξ)) ∧ (∀ x, Measurable (F x)) ∧
        (∃ x_ref : EuclideanSpace ℝ (Fin d), Integrable (F x_ref) ℙ ∧
          Integrable (fun ξ ↦ ‖gradient (fun x ↦ F x ξ) x_ref‖) ℙ) ∧
        (∀ᵐ ξ ∂ℙ, Optimization.IsGradSmooth L (fun x ↦ F x ξ))) := by rfl
@[simp, grind =]
theorem isSampleSmooth_iff {ℙ : Measure Ξ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} :
    IsSampleSmooth ℙ L F ↔
      (∀ ξ, Differentiable ℝ (fun x ↦ F x ξ)) ∧ (∀ x, Measurable (F x)) ∧
        (∃ x_ref : EuclideanSpace ℝ (Fin d), Integrable (F x_ref) ℙ ∧
          Integrable (fun ξ ↦ ‖gradient (fun x ↦ F x ξ) x_ref‖) ℙ) ∧
        (∀ᵐ ξ ∂ℙ, Optimization.IsGradSmooth L (fun x ↦ F x ξ)) := by rfl

variable {ℙ : Measure Ξ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}

/-- Sample-wise differentiability of `x ↦ F x ξ` for all `ξ`. -/
theorem IsSampleSmooth.differentiable (hF : IsSampleSmooth ℙ L F) (ξ : Ξ) :
    Differentiable ℝ (fun x ↦ F x ξ) := hF.1 ξ
/-- Pointwise measurability of `ξ ↦ F x ξ` for every `x`. -/
theorem IsSampleSmooth.measurable (hF : IsSampleSmooth ℙ L F) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (F x) := hF.2.1 x
/-- Existence of a reference point where `F` and the sample gradient norm are integrable. -/
theorem IsSampleSmooth.exists_integrable_ref (hF : IsSampleSmooth ℙ L F) :
    ∃ x_ref : EuclideanSpace ℝ (Fin d), Integrable (F x_ref) ℙ ∧
      Integrable (fun ξ ↦ ‖gradient (fun x ↦ F x ξ) x_ref‖) ℙ := hF.2.2.1
/-- `ℙ`-almost-everywhere `L`-gradient smoothness of the sample functions `x ↦ F x ξ`. -/
theorem IsSampleSmooth.ae_isGradSmooth (hF : IsSampleSmooth ℙ L F) :
    ∀ᵐ ξ ∂ℙ, Optimization.IsGradSmooth L (fun x ↦ F x ξ) := hF.2.2.2

/-- **Carathéodory joint measurability**: `Function.uncurry F` is product-measurable. -/
theorem IsSampleSmooth.measurable_uncurry (hF : IsSampleSmooth ℙ L F) :
    Measurable (Function.uncurry F) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ξ ↦ (hF.differentiable ξ).continuous) hF.measurable

/-- Measurability of `ξ ↦ gradient (fun y ↦ F y ξ) x` via directional finite-difference limits. -/
theorem IsSampleSmooth.measurable_gradient (hF : IsSampleSmooth ℙ L F)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable (fun ξ ↦ gradient (fun y ↦ F y ξ) x) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hh_tendsto : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h
      (by simpa only [h, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall fun n ↦ Set.mem_compl_singleton_iff.mpr
        (inv_ne_zero (by positivity : ((n : ℝ) + 1) ≠ 0)))
  have hcoord : ∀ i : Fin d, Measurable (fun ξ ↦ ⟪b i, gradient (fun y ↦ F y ξ) x⟫_ℝ) := fun i ↦ by
    refine measurable_of_tendsto_metrizable
      (f := fun n ξ ↦ (h n)⁻¹ * (F (x + h n • b i) ξ - F x ξ))
      (fun n ↦ measurable_const.mul ((hF.measurable _).sub (hF.measurable x))) ?_
    rw [tendsto_pi_nhds]; intro ξ
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • b i) (b i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add x
    have hderiv : HasDerivAt (fun t : ℝ ↦ F (x + t • b i) ξ)
        ⟪gradient (fun y ↦ F y ξ) x, b i⟫_ℝ 0 := by
      simpa [Function.comp_def, zero_smul, add_zero] using
        (hF.differentiable ξ (x + (0 : ℝ) • b i)).hasGradientAt.hasFDerivAt.comp_hasDerivAt 0 hpath
    simpa only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul, real_inner_comm]
      using (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp hh_tendsto
  rw [show (fun ξ ↦ gradient (fun y ↦ F y ξ) x) =
      fun ξ ↦ ∑ i : Fin d, ⟪b i, gradient (fun y ↦ F y ξ) x⟫_ℝ • b i from
    funext fun ξ ↦ (b.sum_repr' (gradient (fun y ↦ F y ξ) x)).symm]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hcoord i).smul_const (b i)
end SampleSmoothBasic

section SampleSmoothProb
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
  {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}

/-- Nonnegativity of `L` in `IsSampleSmooth ℙ L F` under a probability measure `ℙ`. -/
theorem IsSampleSmooth.nonneg (hF : IsSampleSmooth ℙ L F) : 0 ≤ L := by
  have : NeBot (ae ℙ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero ℙ)
  obtain ⟨ξ, hξ⟩ := hF.ae_isGradSmooth.exists; exact hξ.nonneg

/-- Under `IsSampleSmooth ℙ L F` on a probability space, `F x` is `ℙ`-integrable at every `x`. -/
theorem IsSampleSmooth.integrable_eval (hF : IsSampleSmooth ℙ L F)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (F x) ℙ := by
  obtain ⟨x_ref, hint_F, hint_grad⟩ := hF.exists_integrable_ref
  refine ((hint_F.norm.add (hint_grad.mul_const ‖x - x_ref‖)).add
    (integrable_const (L / 2 * ‖x - x_ref‖ ^ 2))).mono' (hF.measurable x).aestronglyMeasurable ?_
  filter_upwards [hF.ae_isGradSmooth] with ξ hξ
  have hquad := abs_le.mp (hξ.abs_sub_sub_inner_gradient_le x_ref x)
  have hcs := abs_le.mp (abs_real_inner_le_norm (gradient (fun y ↦ F y ξ) x_ref) (x - x_ref))
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hquad.1, hcs.1, neg_le_abs (F x_ref ξ)],
    by linarith [hquad.2, hcs.2, le_abs_self (F x_ref ξ)]⟩

/-- Under `IsSampleSmooth ℙ L F` on a probability space, `‖∇_x F(x; ·)‖` is `ℙ`-integrable. -/
theorem IsSampleSmooth.integrable_norm_gradient (hF : IsSampleSmooth ℙ L F)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun ξ ↦ ‖gradient (fun y ↦ F y ξ) x‖) ℙ := by
  obtain ⟨x_ref, _, hint_grad⟩ := hF.exists_integrable_ref
  refine (hint_grad.add (integrable_const (L * ‖x - x_ref‖))).mono'
    (hF.measurable_gradient x).norm.aestronglyMeasurable ?_
  filter_upwards [hF.ae_isGradSmooth] with ξ hξ
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_le_insert' _ _).trans (add_le_add le_rfl (hξ.norm_gradient_sub_le x x_ref))

/-- Under `IsSampleSmooth ℙ L F` on a probability space, `∇_x F(x; ·)` is Bochner-integrable. -/
theorem IsSampleSmooth.integrable_gradient (hF : IsSampleSmooth ℙ L F)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun ξ ↦ gradient (fun y ↦ F y ξ) x) ℙ :=
  (integrable_norm_iff (hF.measurable_gradient x).aestronglyMeasurable).mp
    (hF.integrable_norm_gradient x)

/-- Leibniz differentiation under expectation: `popObj ℙ F` has gradient `∫ ξ, ∇_x F(x; ξ) ∂ℙ`. -/
theorem IsSampleSmooth.hasGradientAt_popObj (hF : IsSampleSmooth ℙ L F)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (popObj ℙ F) (∫ ξ, gradient (fun y ↦ F y ξ) x ∂ℙ) x := by
  let E := EuclideanSpace ℝ (Fin d)
  let F' : E → Ξ → E →L[ℝ] ℝ := fun y ξ ↦ toDual ℝ E (gradient (fun z ↦ F z ξ) y)
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) ℙ :=
    Eventually.of_forall fun y ↦ (hF.measurable y).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x) ℙ :=
    (toDual ℝ E).continuous.comp_aestronglyMeasurable
      (hF.measurable_gradient x).aestronglyMeasurable
  have h_bound : ∀ᵐ ξ ∂ℙ, ∀ y ∈ ball x 1, ‖F' y ξ‖ ≤ ‖gradient (fun z ↦ F z ξ) x‖ + L := by
    filter_upwards [hF.ae_isGradSmooth] with ξ hξ y hy
    rw [mem_ball, dist_eq_norm] at hy; dsimp only [F']; rw [LinearIsometryEquiv.norm_map]
    calc ‖gradient (fun z ↦ F z ξ) y‖
        ≤ ‖gradient (fun z ↦ F z ξ) x‖ + L * ‖y - x‖ :=
          (norm_le_insert' _ _).trans (add_le_add le_rfl (hξ.norm_gradient_sub_le y x))
      _ ≤ ‖gradient (fun z ↦ F z ξ) x‖ + L * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hy.le hξ.nonneg)
      _ = ‖gradient (fun z ↦ F z ξ) x‖ + L := by ring
  have h_diff : ∀ᵐ ξ ∂ℙ, ∀ y ∈ ball x 1, HasFDerivAt (fun z ↦ F z ξ) (F' y ξ) y :=
    Eventually.of_forall fun ξ y _ ↦ (hF.differentiable ξ y).hasGradientAt.hasFDerivAt
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x zero_lt_one)
    hF_meas (hF.integrable_eval x) hF'_meas h_bound
    ((hF.integrable_norm_gradient x).add (integrable_const L)) h_diff
  rw [show (fun y ↦ ∫ ξ, F y ξ ∂ℙ) = popObj ℙ F from funext (fun y ↦ (popObj_def ℙ F y).symm),
    hasFDerivAt_iff_hasGradientAt] at hfderiv
  let L_dual : E →L[ℝ] (E →L[ℝ] ℝ) :=
    (toDual ℝ E).toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomm : ∫ ξ, F' x ξ ∂ℙ = toDual ℝ E (∫ ξ, gradient (fun z ↦ F z ξ) x ∂ℙ) := by
    simpa [L_dual, F'] using L_dual.integral_comp_comm (hF.integrable_gradient x)
  rwa [hcomm, LinearIsometryEquiv.symm_apply_apply] at hfderiv

/-- Expectation exchange formula for `gradient (popObj ℙ F) x` under `IsSampleSmooth`. -/
theorem IsSampleSmooth.gradient_popObj (hF : IsSampleSmooth ℙ L F)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (popObj ℙ F) x = ∫ ξ, gradient (fun y ↦ F y ξ) x ∂ℙ :=
  (hF.hasGradientAt_popObj x).gradient

/-- Sample-wise `L`-smoothness transfers to global `L`-smoothness of `popObj ℙ F`. -/
theorem IsSampleSmooth.isGradSmooth_popObj (hF : IsSampleSmooth ℙ L F) :
    Optimization.IsGradSmooth L (popObj ℙ F) := by
  refine Optimization.isGradSmooth_iff.mpr
    ⟨hF.nonneg, fun x ↦ (hF.hasGradientAt_popObj x).differentiableAt, fun x y ↦ ?_⟩
  have hx := hF.integrable_gradient x; have hy := hF.integrable_gradient y
  rw [hF.gradient_popObj x, hF.gradient_popObj y, ← integral_sub hx hy]
  calc ‖∫ ξ, (gradient (fun z ↦ F z ξ) x - gradient (fun z ↦ F z ξ) y) ∂ℙ‖
      ≤ ∫ ξ, ‖gradient (fun z ↦ F z ξ) x - gradient (fun z ↦ F z ξ) y‖ ∂ℙ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ξ, L * ‖x - y‖ ∂ℙ := by
        refine integral_mono_ae (hx.sub hy).norm (integrable_const _) ?_
        filter_upwards [hF.ae_isGradSmooth] with ξ hξ; exact hξ.norm_gradient_sub_le x y
    _ = L * ‖x - y‖ := by simp
end SampleSmoothProb

/-! ### 3. Weak-`L_p` Sample Gradient Noise -/

section WeakLpNoise
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Weak-$L_p$ tail control on `∇_x F(x; ξ) - ∇ f(x)` with `p ∈ (1, 2]` and `σ > 0`. -/
def HasWeakLpGradNoise (ℙ : Measure Ξ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (p σ : ℝ) : Prop :=
  1 < p ∧ p ≤ 2 ∧ 0 < σ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 < t →
    ℙ.real {ξ | t < ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖} ≤ (σ / t) ^ p
/-- Definitional proposition of `HasWeakLpGradNoise`. -/
theorem hasWeakLpGradNoise_def (ℙ : Measure Ξ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (p σ : ℝ) :
    HasWeakLpGradNoise ℙ F p σ =
      (1 < p ∧ p ≤ 2 ∧ 0 < σ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 < t →
        ℙ.real {ξ | t < ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖} ≤
          (σ / t) ^ p) := by rfl
@[simp, grind =]
theorem hasWeakLpGradNoise_iff {ℙ : Measure Ξ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {p σ : ℝ} :
    HasWeakLpGradNoise ℙ F p σ ↔
      1 < p ∧ p ≤ 2 ∧ 0 < σ ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 < t →
        ℙ.real {ξ | t < ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖} ≤
          (σ / t) ^ p := by rfl

variable {ℙ : Measure Ξ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {p σ : ℝ}

/-- Strict lower bound `1 < p` on the tail exponent in `HasWeakLpGradNoise`. -/
theorem HasWeakLpGradNoise.one_lt_p (hN : HasWeakLpGradNoise ℙ F p σ) : 1 < p := hN.1
/-- Upper bound `p ≤ 2` on the tail exponent in `HasWeakLpGradNoise`. -/
theorem HasWeakLpGradNoise.p_le_two (hN : HasWeakLpGradNoise ℙ F p σ) : p ≤ 2 := hN.2.1
/-- Strict positivity `0 < σ` of the noise scale in `HasWeakLpGradNoise`. -/
theorem HasWeakLpGradNoise.sigma_pos (hN : HasWeakLpGradNoise ℙ F p σ) : 0 < σ := hN.2.2.1
/-- Power-law tail bound `ℙ(‖∇ F(x; ξ) - ∇ f(x)‖ > t) ≤ (σ / t) ^ p` for `0 < t`. -/
theorem HasWeakLpGradNoise.tail_le (hN : HasWeakLpGradNoise ℙ F p σ)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    ℙ.real {ξ | t < ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖} ≤ (σ / t) ^ p :=
  hN.2.2.2 x ht

/-- Uniformly bounded `p`-th moment `∫ ‖∇ F(x; ξ) - ∇ f(x)‖ ^ p ∂ℙ ≤ σ ^ p` implies
`HasWeakLpGradNoise ℙ F p σ` via Markov's inequality. -/
theorem hasWeakLpGradNoise_of_bdd_rpow_moment {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {p σ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 < σ)
    (hint : ∀ x,
      Integrable (fun ξ ↦ ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖ ^ p) ℙ)
    (hbdd : ∀ x,
      ∫ ξ, ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖ ^ p ∂ℙ ≤ σ ^ p) :
    HasWeakLpGradNoise ℙ F p σ := by
  refine ⟨hp1, hp2, hσ, fun x {t} ht ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hmarkov := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (hint x) (t ^ p)).trans (hbdd x)
  have hmono : ℙ.real {ξ | t < ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖} ≤
      ℙ.real {ξ | t ^ p ≤ ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖ ^ p} :=
    measureReal_mono fun _ (hξ : t < _) ↦ Real.rpow_le_rpow ht.le hξ.le hp0.le
  rw [Real.div_rpow hσ.le ht.le, le_div_iff₀' (Real.rpow_pos_of_pos ht p)]
  exact (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg ht.le p)).trans hmarkov
end WeakLpNoise

/-! ### 4. Scalar Clipping, Vector Clipping, and Directional/Estimator Scales -/

/-- Symmetric scalar clipping operator `ψ_τ(z) = z * min 1 (τ / |z|)` (equal to `0` at `z = 0`). -/
def scalarClip (τ z : ℝ) : ℝ := if z = 0 then 0 else z * min 1 (τ / |z|)
/-- Definitional formula for `scalarClip`. -/
theorem scalarClip_def (τ z : ℝ) :
    scalarClip τ z = if z = 0 then 0 else z * min 1 (τ / |z|) := by rfl
@[simp, grind =]
theorem scalarClip_zero (τ : ℝ) : scalarClip τ 0 = 0 := by simp [scalarClip_def]
@[simp, grind =]
theorem scalarClip_neg (τ z : ℝ) : scalarClip τ (-z) = -scalarClip τ z := by
  simp only [scalarClip_def, neg_eq_zero, abs_neg]; split_ifs <;> ring

/-- For `0 ≤ τ`, `scalarClip τ z` coincides with clamping `z` to `[-τ, τ]`. -/
theorem scalarClip_eq_clamp {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) :
    scalarClip τ z = max (-τ) (min τ z) := by
  rw [scalarClip_def]; split_ifs with hz0
  · simp [hz0, hτ]
  · rcases lt_or_gt_of_ne hz0 with hz | hz
    · rw [abs_of_neg hz, min_eq_right (hz.le.trans hτ)]
      rcases le_total (-z) τ with h | h
      · rw [min_eq_left ((one_le_div (neg_pos.mpr hz)).mpr h), mul_one, max_eq_right (by linarith)]
      · rw [min_eq_right ((div_le_one (neg_pos.mpr hz)).mpr h), max_eq_left (by linarith)]
        field_simp [hz0]
    · rw [abs_of_pos hz]
      rcases le_total z τ with h | h
      · rw [min_eq_left ((one_le_div hz).mpr h), mul_one, min_eq_right h,
          max_eq_right (by linarith)]
      · rw [min_eq_right ((div_le_one hz).mpr h), mul_div_cancel₀ τ hz0, min_eq_left h,
          max_eq_right (by linarith)]

/-- When `|z| ≤ τ`, `scalarClip τ z = z`. -/
theorem scalarClip_of_abs_le {τ z : ℝ} (hz : |z| ≤ τ) : scalarClip τ z = z := by
  rw [scalarClip_def]; split_ifs with hz0
  · exact hz0.symm
  · rw [min_eq_left ((one_le_div (abs_pos.mpr hz0)).mpr hz), mul_one]
/-- For `0 ≤ τ`, `|scalarClip τ z| = min |z| τ`. -/
theorem abs_scalarClip_eq_min {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) : |scalarClip τ z| = min |z| τ := by
  rw [scalarClip_def]; split_ifs with hz0
  · simp [hz0, hτ]
  · have hpos : 0 < |z| := abs_pos.mpr hz0
    rcases le_total |z| τ with h | h
    · rw [min_eq_left ((one_le_div hpos).mpr h), mul_one, min_eq_left h]
    · rw [min_eq_right ((div_le_one hpos).mpr h), abs_mul,
        abs_of_nonneg (div_nonneg hτ hpos.le), mul_div_cancel₀ τ hpos.ne', min_eq_right h]
/-- Uniform magnitude bound `|scalarClip τ z| ≤ τ` for `0 ≤ τ`. -/
theorem abs_scalarClip_le {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) : |scalarClip τ z| ≤ τ :=
  (abs_scalarClip_eq_min hτ z).trans_le (min_le_right |z| τ)
/-- Exact residual formula `|z - scalarClip τ z| = max (|z| - τ) 0` for `0 ≤ τ`. -/
theorem abs_sub_scalarClip {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) :
    |z - scalarClip τ z| = max (|z| - τ) 0 := by
  rw [scalarClip_def]; split_ifs with hz0
  · simp [hz0, hτ]
  · have hpos : 0 < |z| := abs_pos.mpr hz0
    rcases le_total |z| τ with h | h
    · rw [min_eq_left ((one_le_div hpos).mpr h), mul_one, sub_self, abs_zero,
        max_eq_right (sub_nonpos.mpr h)]
    · have h1 : 0 ≤ 1 - τ / |z| := sub_nonneg.mpr ((div_le_one hpos).mpr h)
      rw [min_eq_right ((div_le_one hpos).mpr h),
        show z - z * (τ / |z|) = z * (1 - τ / |z|) by ring, abs_mul, abs_of_nonneg h1, mul_sub,
        mul_one, mul_div_cancel₀ τ hpos.ne', max_eq_left (sub_nonneg.mpr h)]
/-- Exact squared magnitude formula `scalarClip τ z ^ 2 = min (z ^ 2) (τ ^ 2)` for `0 ≤ τ`. -/
theorem scalarClip_sq {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) : scalarClip τ z ^ 2 = min (z ^ 2) (τ ^ 2) := by
  rw [← sq_abs (scalarClip τ z), abs_scalarClip_eq_min hτ z, ← sq_abs z]
  rcases le_total |z| τ with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ (abs_nonneg z) h 2)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hτ h 2)]
/-- Continuity of `scalarClip τ` when `0 ≤ τ`. -/
theorem continuous_scalarClip {τ : ℝ} (hτ : 0 ≤ τ) : Continuous (scalarClip τ) := by
  rw [show scalarClip τ = fun z ↦ max (-τ) (min τ z) from funext (scalarClip_eq_clamp hτ)]; fun_prop
/-- Borel measurability of `scalarClip τ` for every `τ : ℝ`. -/
theorem measurable_scalarClip (τ : ℝ) : Measurable (scalarClip τ) :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (measurable_id.mul (measurable_const.min (measurable_const.div continuous_abs.measurable)))

section VectorClip
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm-ball vector clipping `clip_r(v) = min 1 (r / ‖v‖) • v` (equal to `0` at `v = 0`). -/
def vectorClip (r : ℝ) (v : E) : E :=
  @ite E (v = 0) (Classical.propDecidable (v = 0)) 0 (min 1 (r / ‖v‖) • v)
/-- Definitional formula for `vectorClip`. -/
theorem vectorClip_def (r : ℝ) (v : E) :
    vectorClip r v =
      @ite E (v = 0) (Classical.propDecidable (v = 0)) 0 (min 1 (r / ‖v‖) • v) := by rfl
@[simp, grind =]
theorem vectorClip_zero (r : ℝ) : vectorClip r (0 : E) = 0 := by simp [vectorClip_def]

/-- Vectors inside the closed ball `‖v‖ ≤ r` are fixed by `vectorClip r`. -/
theorem vectorClip_of_norm_le {r : ℝ} {v : E} (hv : ‖v‖ ≤ r) : vectorClip r v = v := by
  rw [vectorClip_def]; split_ifs with hv0
  · exact hv0.symm
  · rw [min_eq_left ((one_le_div (norm_pos_iff.mpr hv0)).mpr hv), one_smul]
/-- Vectors strictly outside the ball (`r < ‖v‖`) are radially rescaled to `(r / ‖v‖) • v`. -/
theorem vectorClip_of_lt_norm {r : ℝ} {v : E} (hv : r < ‖v‖) : vectorClip r v = (r / ‖v‖) • v := by
  rw [vectorClip_def]; split_ifs with hv0
  · simp [hv0]
  · rw [min_eq_right ((div_lt_one (norm_pos_iff.mpr hv0)).mpr hv).le]
/-- Uniform norm bound `‖vectorClip r v‖ ≤ r` for `0 ≤ r`. -/
theorem norm_vectorClip_le {r : ℝ} (hr : 0 ≤ r) (v : E) : ‖vectorClip r v‖ ≤ r := by
  rw [vectorClip_def]; split_ifs with hv0
  · simpa using hr
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hr hpos.le))]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans_eq
      (div_mul_cancel₀ r hpos.ne')
end VectorClip

/-- Directional finite-difference scale `S_μ = (√(L * Δ̄₀) + σ) / √d + L * μ`. -/
def dirScale (d : ℕ) (L Δbar₀ σ μ : ℝ) : ℝ := (Real.sqrt (L * Δbar₀) + σ) / Real.sqrt d + L * μ
/-- Definitional formula for `dirScale`. -/
theorem dirScale_def (d : ℕ) (L Δbar₀ σ μ : ℝ) :
    dirScale d L Δbar₀ σ μ = (Real.sqrt (L * Δbar₀) + σ) / Real.sqrt d + L * μ := by rfl
/-- Strict positivity of `dirScale d L Δbar₀ σ μ` when `d ≠ 0`, `0 < σ`, `0 ≤ L`, and `0 ≤ μ`. -/
theorem dirScale_pos (d : ℕ) [NeZero d] {L σ μ : ℝ} (Δbar₀ : ℝ)
    (hσ : 0 < σ) (hL : 0 ≤ L) (hμ : 0 ≤ μ) : 0 < dirScale d L Δbar₀ σ μ := by
  rw [dirScale_def]
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  exact add_pos_of_pos_of_nonneg
    (div_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hσ) hd) (mul_nonneg hL hμ)

/-- Aggregated zeroth-order estimator scale `d * dirScale d L Δbar₀ σ μ`. -/
def estScale (d : ℕ) (L Δbar₀ σ μ : ℝ) : ℝ := (d : ℝ) * dirScale d L Δbar₀ σ μ
/-- Definitional formula for `estScale`. -/
theorem estScale_def (d : ℕ) (L Δbar₀ σ μ : ℝ) :
    estScale d L Δbar₀ σ μ = (d : ℝ) * dirScale d L Δbar₀ σ μ := by rfl
/-- Expanded form `estScale d L Δbar₀ σ μ = √d * (√(L * Δ̄₀) + σ) + d * L * μ`. -/
theorem estScale_eq (d : ℕ) (L Δbar₀ σ μ : ℝ) :
    estScale d L Δbar₀ σ μ = Real.sqrt d * (Real.sqrt (L * Δbar₀) + σ) + (d : ℝ) * L * μ := by
  rw [estScale_def, dirScale_def]; rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hsqrt_ne : Real.sqrt d ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))).ne'
    have hsq : (d : ℝ) = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt (Nat.cast_nonneg d)).symm
    rw [mul_add, ← mul_assoc]; congr 1; nth_rw 1 [hsq]; field_simp [hsqrt_ne]

/-! ### 5. Shared-Randomness Two-Point Estimator and Unified RSC-ZO Recursions -/

section TwoPointEstimator
variable {d : ℕ} {Ξ : Type*}

/-- Shared-randomness two-point directional finite difference `(F(x+μu;ξ) - F(x-μu;ξ)) / (2μ)`. -/
def twoPointSample (μ : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (ξ : Ξ) :
    ℝ := Optimization.twoPointDiff μ (fun y ↦ F y ξ) x (u : EuclideanSpace ℝ (Fin d))
/-- Definitional formula for `twoPointSample` in terms of `Optimization.twoPointDiff`. -/
theorem twoPointSample_def (μ : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (ξ : Ξ) :
    twoPointSample μ F x u ξ =
      Optimization.twoPointDiff μ (fun y ↦ F y ξ) x (u : EuclideanSpace ℝ (Fin d)) := by rfl
/-- Explicit finite-difference quotient formula for `twoPointSample`. -/
theorem twoPointSample_eq (μ : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (ξ : Ξ) :
    twoPointSample μ F x u ξ =
      (F (x + μ • (u : EuclideanSpace ℝ (Fin d))) ξ -
        F (x - μ • (u : EuclideanSpace ℝ (Fin d))) ξ) / (2 * μ) := by
  rw [twoPointSample_def, Optimization.twoPointDiff_def]

/-- Mini-batched scalar-clipped two-point estimator `(d/M) • ∑ ℓ, ψ_τ(Y_ℓ(x)) • u_ℓ`. -/
def rscZoEstimator {M : ℕ} (μ τ : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (batch : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) :
    EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / (M : ℝ)) • ∑ ℓ : Fin M,
    scalarClip τ (twoPointSample μ F x (batch ℓ).1 (batch ℓ).2) •
      ((batch ℓ).1 : EuclideanSpace ℝ (Fin d))
/-- Definitional formula for `rscZoEstimator`. -/
theorem rscZoEstimator_def {M : ℕ} (μ τ : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (batch : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) :
    rscZoEstimator μ τ F x batch = ((d : ℝ) / (M : ℝ)) • ∑ ℓ : Fin M,
      scalarClip τ (twoPointSample μ F x (batch ℓ).1 (batch ℓ).2) •
        ((batch ℓ).1 : EuclideanSpace ℝ (Fin d)) := by rfl

/-- Pointwise norm bound `‖rscZoEstimator μ τ F x batch‖ ≤ d * τ` when `0 ≤ τ`. -/
theorem norm_rscZoEstimator_le {M : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (μ : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (batch : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) :
    ‖rscZoEstimator μ τ F x batch‖ ≤ (d : ℝ) * τ := by
  rw [rscZoEstimator_def]
  rcases eq_or_ne M 0 with rfl | hM
  · simp only [CharP.cast_eq_zero, div_zero, zero_smul, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg d) hτ
  · have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg d) hM_pos.le)]
    calc ((d : ℝ) / (M : ℝ)) * ‖∑ ℓ : Fin M,
          scalarClip τ (twoPointSample μ F x (batch ℓ).1 (batch ℓ).2) •
            ((batch ℓ).1 : EuclideanSpace ℝ (Fin d))‖
        ≤ ((d : ℝ) / (M : ℝ)) * ∑ _ℓ : Fin M, τ := by
          refine mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_))
            (div_nonneg (Nat.cast_nonneg d) hM_pos.le)
          rw [norm_smul, norm_eq_of_mem_sphere (batch ℓ).1, mul_one, Real.norm_eq_abs]
          exact abs_scalarClip_le hτ _
      _ = (d : ℝ) * τ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hM_pos.ne']
end TwoPointEstimator

/-- Joint product measurability of `twoPointSample μ F` on `ℝ^d × S^{d-1} × Ξ`. -/
theorem IsSampleSmooth.measurable_twoPointSample {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (μ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ ↦
      twoPointSample μ F p.1 p.2.1 p.2.2) := by
  simp_rw [twoPointSample_eq]
  have hu : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ ↦
      (p.2.1 : EuclideanSpace ℝ (Fin d))) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  exact ((hF.measurable_uncurry.comp
    ((measurable_fst.add (hu.const_smul μ)).prodMk (measurable_snd.comp measurable_snd))).sub
    (hF.measurable_uncurry.comp
      ((measurable_fst.sub (hu.const_smul μ)).prodMk
        (measurable_snd.comp measurable_snd)))).div_const (2 * μ)

/-- Conditional expectation of `twoPointSample` over `ξ ~ ℙ` equals `twoPointDiff` of `popObj ℙ F`.
-/
theorem IsSampleSmooth.integral_twoPointSample_eq_twoPointDiff_popObj {d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ ξ, twoPointSample μ F x u ξ ∂ℙ =
      Optimization.twoPointDiff μ (popObj ℙ F) x (u : EuclideanSpace ℝ (Fin d)) := by
  simp_rw [twoPointSample_eq, Optimization.twoPointDiff_def, popObj_def]
  rw [integral_div, integral_sub (hF.integrable_eval _) (hF.integrable_eval _)]

/-- Joint strong measurability of `rscZoEstimator μ τ F` on `ℝ^d × (Fin M → S^{d-1} × Ξ)`. -/
theorem IsSampleSmooth.stronglyMeasurable_rscZoEstimator {d M : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] {ℙ : Measure Ξ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (μ τ : ℝ) :
    StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) ↦
      rscZoEstimator μ τ F p.1 p.2) := by
  refine Measurable.stronglyMeasurable ?_; simp_rw [rscZoEstimator_def]
  refine (Finset.measurable_sum Finset.univ fun ℓ _ ↦ ?_).const_smul ((d : ℝ) / (M : ℝ))
  have hproj : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
      (Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) ↦ (p.1, p.2 ℓ)) :=
    measurable_fst.prodMk ((measurable_pi_apply ℓ).comp measurable_snd)
  exact (((measurable_scalarClip τ).comp (hF.measurable_twoPointSample μ)).comp hproj).smul
    (measurable_subtype_coe.comp (measurable_fst.comp
      ((measurable_pi_apply ℓ).comp measurable_snd)))

section BaseRscZo
variable {d M : ℕ} {Ξ : Type*} (α μ τ : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
  (x₀ : EuclideanSpace ℝ (Fin d))
  (batches : ℕ → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)

/-- Base RSC-ZO (`β = 0`) iterate sequence `x_{t+1} = x_t - α • G_μ(x_t; M, τ)`. -/
def baseRscZoIter : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 =>
    let xt := baseRscZoIter t
    xt - α • rscZoEstimator μ τ F xt (batches t)

/-- Base RSC-ZO batched gradient estimate `g_t = G_μ(x_t; M, τ)` along `baseRscZoIter`. -/
def baseRscZoGrad (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  rscZoEstimator μ τ F (baseRscZoIter α μ τ F x₀ batches t) (batches t)
/-- Definitional formula for `baseRscZoGrad`. -/
theorem baseRscZoGrad_def (t : ℕ) :
    baseRscZoGrad α μ τ F x₀ batches t =
      rscZoEstimator μ τ F (baseRscZoIter α μ τ F x₀ batches t) (batches t) := by rfl
@[simp, grind =]
theorem baseRscZoIter_zero : baseRscZoIter α μ τ F x₀ batches 0 = x₀ := by rfl
@[simp, grind =]
theorem baseRscZoIter_succ (t : ℕ) :
    baseRscZoIter α μ τ F x₀ batches (t + 1) =
      baseRscZoIter α μ τ F x₀ batches t - α • baseRscZoGrad α μ τ F x₀ batches t := by rfl
end BaseRscZo

section MomentumRscZo
variable {d M₀ M : ℕ} {Ξ : Type*} (α β μ τ₀ τ : ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
  (x₀ : EuclideanSpace ℝ (Fin d))
  (b₀ : Fin M₀ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)
  (b : ℕ → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ)

/-- Coupled iterate-and-buffer state `(x_t, m_t)` of Momentum RSC-ZO with warm-start batch `b₀`
(size `M₀`, threshold `τ₀`) and running batches `b (t + 1)` (size `M`, threshold `τ`). -/
def momentumRscZoState : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (x₀, rscZoEstimator μ τ₀ F x₀ b₀)
  | t + 1 =>
    let state := momentumRscZoState t
    let xnext := state.1 - α • state.2
    (xnext, β • state.2 + (1 - β) • rscZoEstimator μ τ F xnext (b (t + 1)))
/-- Initial state `(x₀, G_μ(x₀; M₀, τ₀))` of `momentumRscZoState`. -/
theorem momentumRscZoState_zero :
    momentumRscZoState α β μ τ₀ τ F x₀ b₀ b 0 = (x₀, rscZoEstimator μ τ₀ F x₀ b₀) := by rfl
/-- Step recursion of `momentumRscZoState`. -/
theorem momentumRscZoState_succ (t : ℕ) :
    momentumRscZoState α β μ τ₀ τ F x₀ b₀ b (t + 1) =
      let state := momentumRscZoState α β μ τ₀ τ F x₀ b₀ b t
      let xnext := state.1 - α • state.2
      (xnext, β • state.2 + (1 - β) • rscZoEstimator μ τ F xnext (b (t + 1))) := by rfl

/-- Iterate sequence `x_t` of Momentum RSC-ZO. -/
def momentumRscZoIter (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (momentumRscZoState α β μ τ₀ τ F x₀ b₀ b t).1
/-- Definitional projection formula for `momentumRscZoIter`. -/
theorem momentumRscZoIter_def (t : ℕ) :
    momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b t =
      (momentumRscZoState α β μ τ₀ τ F x₀ b₀ b t).1 := by rfl

/-- Momentum buffer sequence `m_t` of Momentum RSC-ZO. -/
def momentumRscZoBuf (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (momentumRscZoState α β μ τ₀ τ F x₀ b₀ b t).2
/-- Definitional projection formula for `momentumRscZoBuf`. -/
theorem momentumRscZoBuf_def (t : ℕ) :
    momentumRscZoBuf α β μ τ₀ τ F x₀ b₀ b t =
      (momentumRscZoState α β μ τ₀ τ F x₀ b₀ b t).2 := by rfl

/-- Fresh batched gradient estimate `g_t` of Momentum RSC-ZO (`G_μ(x₀; M₀, τ₀)` at `t = 0` and
`G_μ(x_{t+1}; M, τ)` on batch `b (t + 1)` at step `t + 1`). -/
def momentumRscZoGrad : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => rscZoEstimator μ τ₀ F x₀ b₀
  | t + 1 => rscZoEstimator μ τ F (momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b (t + 1)) (b (t + 1))
@[simp, grind =]
theorem momentumRscZoIter_zero : momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b 0 = x₀ := by rfl
@[simp, grind =]
theorem momentumRscZoIter_succ (t : ℕ) :
    momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b (t + 1) =
      momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b t -
        α • momentumRscZoBuf α β μ τ₀ τ F x₀ b₀ b t := by rfl
@[simp, grind =]
theorem momentumRscZoGrad_zero :
    momentumRscZoGrad α β μ τ₀ τ F x₀ b₀ b 0 = rscZoEstimator μ τ₀ F x₀ b₀ := by rfl
@[simp, grind =]
theorem momentumRscZoGrad_succ (t : ℕ) :
    momentumRscZoGrad α β μ τ₀ τ F x₀ b₀ b (t + 1) =
      rscZoEstimator μ τ F (momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b (t + 1)) (b (t + 1)) := by rfl
@[simp, grind =]
theorem momentumRscZoBuf_zero :
    momentumRscZoBuf α β μ τ₀ τ F x₀ b₀ b 0 = rscZoEstimator μ τ₀ F x₀ b₀ := by rfl
@[simp, grind =]
theorem momentumRscZoBuf_succ (t : ℕ) :
    momentumRscZoBuf α β μ τ₀ τ F x₀ b₀ b (t + 1) =
      β • momentumRscZoBuf α β μ τ₀ τ F x₀ b₀ b t +
        (1 - β) • momentumRscZoGrad α β μ τ₀ τ F x₀ b₀ b (t + 1) := by rfl
end MomentumRscZo

/-- When `β = 0`, `M₀ = M`, `τ₀ = τ`, and `b₀ = b 0`, `momentumRscZoIter` reduces identically to
`baseRscZoIter` at every iteration `t : ℕ`. -/
theorem momentumRscZoIter_zero_beta {d M : ℕ} {Ξ : Type*} (α μ τ : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (b : ℕ → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ) (t : ℕ) :
    momentumRscZoIter α 0 μ τ τ F x₀ (b 0) b t = baseRscZoIter α μ τ F x₀ b t := by
  suffices ∀ n : ℕ, momentumRscZoIter α 0 μ τ τ F x₀ (b 0) b n = baseRscZoIter α μ τ F x₀ b n ∧
      momentumRscZoBuf α 0 μ τ τ F x₀ (b 0) b n = baseRscZoGrad α μ τ F x₀ b n from (this t).1
  intro n; induction n with
  | zero => simp [baseRscZoGrad_def]
  | succ n ih =>
    have hx : momentumRscZoIter α 0 μ τ τ F x₀ (b 0) b (n + 1) =
        baseRscZoIter α μ τ F x₀ b (n + 1) := by
      rw [momentumRscZoIter_succ, ih.1, ih.2, baseRscZoIter_succ]
    exact ⟨hx, by rw [momentumRscZoBuf_succ, zero_smul, sub_zero, one_smul, zero_add,
      momentumRscZoGrad_succ, hx, baseRscZoGrad_def]⟩

/-! ### 6. Shared Optimization and Vector Bernstein Lemmas -/

section SharedOptLemmas
variable {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Self-bounding gradient norm inequality `‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - fStar f)`. -/
theorem norm_gradient_sq_le_two_mul_sub_fStar (hf : Optimization.IsGradSmooth L f)
    (hbdd : BddBelow (Set.range f)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - fStar f) :=
  hf.norm_gradient_sq_le_two_mul_sub (fStar_le hbdd) x
/-- In the trivial-accuracy regime `32 * L * smoothedGap f x₀ L μ < ε ^ 2`, `‖∇ f(x₀)‖ ^ 2 < ε ^ 2`.
-/
theorem norm_gradient_sq_lt_of_smoothedGap_lt {μ ε : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : Optimization.IsGradSmooth L f) (hbdd : BddBelow (Set.range f))
    (hε : 32 * L * smoothedGap f x₀ L μ < ε ^ 2) : ‖gradient f x₀‖ ^ 2 < ε ^ 2 := by
  have hsub := norm_gradient_sq_le_two_mul_sub_fStar hf hbdd x₀
  rw [← initGap_def] at hsub
  nlinarith [hf.nonneg, initGap_le_smoothedGap hf.nonneg f x₀ μ,
    smoothedGap_nonneg hbdd hf.nonneg x₀ μ]
/-- Global lower bound preservation `fStar f ≤ sphericalSmooth μ f x`. -/
theorem fStar_le_sphericalSmooth (hf : Optimization.IsGradSmooth L f)
    (hbdd : BddBelow (Set.range f)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fStar f ≤ Optimization.sphericalSmooth μ f x :=
  Optimization.le_sphericalSmooth_of_forall_le hf.differentiable.continuous (fStar_le hbdd) μ x
end SharedOptLemmas

section SharedPopSmoothBias
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
  {L μ : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}

/-- Value bias bound `|sphericalSmooth μ (popObj ℙ F) x - popObj ℙ F x| ≤ L * μ ^ 2 / 2`. -/
theorem abs_sphericalSmooth_popObj_sub_le (hF : IsSampleSmooth ℙ L F) (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |Optimization.sphericalSmooth μ (popObj ℙ F) x - popObj ℙ F x| ≤ L * μ ^ 2 / 2 :=
  hF.isGradSmooth_popObj.abs_sphericalSmooth_sub_le hμ x
/-- Gradient bias bound `‖∇ (sphericalSmooth μ (popObj ℙ F)) x - ∇ (popObj ℙ F) x‖ ≤ L * μ`. -/
theorem norm_gradient_sphericalSmooth_popObj_sub_le (hF : IsSampleSmooth ℙ L F) (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) x - gradient (popObj ℙ F) x‖ ≤
      L * μ := hF.isGradSmooth_popObj.norm_gradient_sphericalSmooth_sub_le hμ x
end SharedPopSmoothBias

/-- **One-step inexact descent inequality for spherical smoothing**: if `f` is `L`-smooth with
`0 < L` and `0 ≤ α ≤ 1 / (4 * L)`, then taking a step along `g` decreases `sphericalSmooth μ f` by
at least `(α / 2) * ‖∇ f_μ(x)‖ ^ 2` up to `(5 * α / 4) * ‖g - ∇ f_μ(x)‖ ^ 2`. -/
theorem sphericalSmooth_oneStep_descent {d : ℕ} {L μ α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Optimization.IsGradSmooth L f)
    (hL : 0 < L) (hα0 : 0 ≤ α) (hα : α ≤ 1 / (4 * L)) (x g : EuclideanSpace ℝ (Fin d)) :
    Optimization.sphericalSmooth μ f (x - α • g) ≤
      Optimization.sphericalSmooth μ f x -
        α / 2 * ‖gradient (Optimization.sphericalSmooth μ f) x‖ ^ 2 +
        5 * α / 4 * ‖g - gradient (Optimization.sphericalSmooth μ f) x‖ ^ 2 := by
  let fμ := Optimization.sphericalSmooth μ f; let u := gradient fμ x; let e := g - u
  have hstep := (hf.sphericalSmooth μ).le_add_inner_gradient_add_half_norm_sq x (x - α • g)
  have hdiff : (x - α • g) - x = -(α • (u + e)) := by
    rw [sub_sub_cancel_left, (add_sub_cancel u g).symm]
  have hinner : ⟪u, -(α • (u + e))⟫_ℝ = -α * (‖u‖ ^ 2 + ⟪u, e⟫_ℝ) := by
    rw [inner_neg_right, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]; ring
  have hnorm : ‖-(α • (u + e))‖ ^ 2 = α ^ 2 * (‖u‖ ^ 2 + 2 * ⟪u, e⟫_ℝ + ‖e‖ ^ 2) := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hα0, mul_pow, norm_add_sq_real]
  change fμ (x - α • g) ≤ fμ x + ⟪u, (x - α • g) - x⟫_ℝ + L / 2 * ‖(x - α • g) - x‖ ^ 2 at hstep
  rw [hdiff, hinner, hnorm] at hstep
  have hLα : L * α ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hα hL.le
    rwa [show L * (1 / (4 * L)) = 1 / 4 by field_simp [hL.ne']] at this
  have hcs := abs_le.mp (abs_real_inner_le_norm u e)
  have hyoung1 : -(‖u‖ ^ 2 + ⟪u, e⟫_ℝ) ≤ -3 / 4 * ‖u‖ ^ 2 + ‖e‖ ^ 2 := by
    nlinarith [hcs.1, sq_nonneg (1 / 2 * ‖u‖ - ‖e‖)]
  have hyoung2 : ‖u‖ ^ 2 + 2 * ⟪u, e⟫_ℝ + ‖e‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖e‖ ^ 2 := by
    nlinarith [hcs.2, sq_nonneg (‖u‖ - ‖e‖)]
  have hquad_le : (L * α / 2) * (‖u‖ ^ 2 + 2 * ⟪u, e⟫_ℝ + ‖e‖ ^ 2) ≤
      1 / 4 * ‖u‖ ^ 2 + 1 / 4 * ‖e‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hyoung2 (div_nonneg (mul_nonneg hL.le hα0) zero_le_two)).trans <|
      (by ring_nf : _ = (L * α) * ‖u‖ ^ 2 + (L * α) * ‖e‖ ^ 2).trans_le <|
        add_le_add (mul_le_mul_of_nonneg_right hLα (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hLα (sq_nonneg _))
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add hyoung1 hquad_le) hα0
  change fμ (x - α • g) ≤ fμ x - α / 2 * ‖u‖ ^ 2 + 5 * α / 4 * ‖e‖ ^ 2
  linarith

/-- **Non-uniform-variance Hilbert-space vector Bernstein inequality**: for `m` independent
mean-zero random vectors in a separable real Hilbert space `H` almost surely bounded in norm by `c`,
the sum exceeds `√(∑ 𝔼‖X_i‖²) * (1 + √(2 log(1 / δ))) + (4 * c / 3) * log(1 / δ)` with probability
strictly less than `δ` for every `δ ∈ (0, 1)`. -/
theorem hilbert_vector_bernstein_lt {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {m : ℕ} {X : Fin m → Ω → H}
    (h_indep : ProbabilityTheory.iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {c δ : ℝ}
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0) (hc : 0 ≤ c) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | Real.sqrt (∑ i : Fin m, ∫ ω', ‖X i ω'‖ ^ 2 ∂P) *
        (1 + Real.sqrt (2 * Real.log (1 / δ))) +
        4 * c / 3 * Real.log (1 / δ) < ‖∑ i : Fin m, X i ω‖} < δ :=
  h_indep.measureReal_norm_sum_gt_sqrt_sum_mul_add_lt h_meas (s := Finset.univ)
    (fun i _ ↦ h_mean i) hc (fun i _ ↦ h_bound i) hδ

/-- **Euclidean vector Bernstein inequality with variance proxy**: for `M` independent mean-zero
random vectors in `EuclideanSpace ℝ (Fin d)` almost surely bounded by `R` with total variance at
most `V`, the norm of their sum is at most `√V * (1 + √(2 log(1 / δ))) + (4 * R / 3) * log(1 / δ)`
with probability at least `1 - δ`. -/
theorem euclidean_vector_bernstein_proxy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d M : ℕ} {X : Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : ProbabilityTheory.iIndepFun X P) (h_meas : ∀ ℓ, AEMeasurable (X ℓ) P) {R V δ : ℝ}
    (h_mean : ∀ ℓ, ∫ ω, X ℓ ω ∂P = 0) (hR : 0 ≤ R) (h_bound : ∀ ℓ, ∀ᵐ ω ∂P, ‖X ℓ ω‖ ≤ R)
    (hV : ∑ ℓ : Fin M, ∫ ω', ‖X ℓ ω'‖ ^ 2 ∂P ≤ V) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P.real {ω | ‖∑ ℓ : Fin M, X ℓ ω‖ ≤
      Real.sqrt V * (1 + Real.sqrt (2 * Real.log (1 / δ))) + 4 * R / 3 * Real.log (1 / δ)} :=
  h_indep.measureReal_norm_fin_sum_le_sqrt_mul_add_ge_sub h_meas h_mean hR h_bound hV hδ

end Papers.arxiv_2605_17394
