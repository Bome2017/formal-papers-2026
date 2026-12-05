module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_22191.Defs
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Single-Point Feedback Barrier and Smoothness Counterexample (`arXiv:2605.22191v1`)

Formalization of Appendix `app:smooth` (`prop:linear-remainder-no-smooth`), Section
`sec:single_point` (`thm:single_point_barrier`), and Appendix `app:single_point` (`def:tv`,
`def:kl`, `lem:pinsker`, `fact:kl-gaussian`, and the full proof of `thm:single_point_barrier`).

## Main declarations

* `Papers.arxiv_2605_22191.linearRemainderSlope`,
  `Papers.arxiv_2605_22191.linearRemainderCounterexample`,
  `Papers.arxiv_2605_22191.prop_linear_remainder_no_smooth`,
  `Papers.arxiv_2605_22191.prop_linear_remainder_no_smooth_euclidean`:
  Lipschitz convex counterexample with constant non-vanishing normalized secant remainder.
* `Papers.arxiv_2605_22191.tv_eq_iSup_abs_measureReal_sub`,
  `Papers.arxiv_2605_22191.tv_withDensity_eq_half_integral_abs`,
  `Papers.arxiv_2605_22191.kl_eq_integral_log_rnDeriv`,
  `Papers.arxiv_2605_22191.pinsker_probTvDist`,
  `Papers.arxiv_2605_22191.pinsker_ofReal_sq_le_klDiv`,
  `Papers.arxiv_2605_22191.kl_multivariateGaussian_same_cov`,
  `Papers.arxiv_2605_22191.kl_gaussianReal_same_var`:
  total variation, KL divergence, Pinsker's inequality, and Gaussian KL formulas.
* `Papers.arxiv_2605_22191.SinglePointAlgorithm`,
  `Papers.arxiv_2605_22191.constZeroSinglePointAlgorithm`,
  `Papers.arxiv_2605_22191.nonZeroSinglePointAlgorithm`,
  `Papers.arxiv_2605_22191.thm_single_point_barrier_universal`,
  `Papers.arxiv_2605_22191.thm_single_point_barrier`,
  `Papers.arxiv_2605_22191.single_point_barrier_nonvacuity`,
  `Papers.arxiv_2605_22191.singlePointBarrier_predErrorSum_zero`:
  information-theoretic `3 / 16 * σ * √T` regret lower bound under single-point feedback for
  arbitrary causal randomized algorithms with optimistic predictions.

## Source correspondence

* `app_propsmooth.tex`: `\label{prop:linear-remainder-no-smooth}`.
* `app_single_point.tex`: `\label{def:tv}`, `\label{fact:kl-gaussian}`.
* `single_point.tex`,
  `app_single_point.tex`: `\label{thm:single_point_barrier}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Smoothness Necessity Counterexample (`prop:linear-remainder-no-smooth`) -/

section SmoothnessCounterexample

/-- Piecewise-linear nondecreasing slope function `g` with `|g(x)| ≤ L`, equal to `-L` on
`(-∞, -δ]`, `L / 3 + (4 * L / 3) * (x / δ)` on `[-δ, 0]`, and `L / 3` on `[0, ∞)`. -/
def linearRemainderSlope (L δ x : ℝ) : ℝ :=
  if x ≤ -δ then -L
  else if x ≤ 0 then L / 3 + (4 * L / 3) * (x / δ)
  else L / 3

/-- Antiderivative `f(x) = ∫ s in (-δ)..x, linearRemainderSlope L δ s` witnessing
`\label{prop:linear-remainder-no-smooth}`. -/
def linearRemainderCounterexample (L δ x : ℝ) : ℝ :=
  ∫ s in (-δ)..x, linearRemainderSlope L δ s

private lemma linearRemainderSlope_of_le_neg {L δ x : ℝ} (hx : x ≤ -δ) :
    linearRemainderSlope L δ x = -L := by
  unfold linearRemainderSlope
  split_ifs
  rfl

private lemma linearRemainderSlope_of_mem_Icc {L δ x : ℝ} (hδ : 0 < δ)
    (hx1 : -δ ≤ x) (hx2 : x ≤ 0) :
    linearRemainderSlope L δ x = L / 3 + (4 * L / 3) * (x / δ) := by
  unfold linearRemainderSlope
  split_ifs with h1
  · have h_eq : x = -δ := le_antisymm h1 hx1
    rw [h_eq]
    field_simp [hδ.ne']
    ring
  · rfl

private lemma linearRemainderSlope_of_nonneg {L δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    linearRemainderSlope L δ x = L / 3 := by
  unfold linearRemainderSlope
  split_ifs with h1 h2
  · linarith
  · have h_eq : x = 0 := le_antisymm h2 hx
    rw [h_eq]
    ring
  · rfl

private lemma continuous_linearRemainderSlope {L δ : ℝ} (hδ : 0 < δ) :
    Continuous (linearRemainderSlope L δ) := by
  have h1 : ContinuousOn (linearRemainderSlope L δ) (Iic (-δ)) :=
    continuousOn_const.congr fun _ hx ↦ linearRemainderSlope_of_le_neg hx
  have h2 : ContinuousOn (linearRemainderSlope L δ) (Icc (-δ) 0) := by
    have hc : Continuous (fun x : ℝ ↦ L / 3 + (4 * L / 3) * (x / δ)) := by fun_prop
    exact hc.continuousOn.congr fun _ hx ↦ linearRemainderSlope_of_mem_Icc hδ hx.1 hx.2
  have h3 : ContinuousOn (linearRemainderSlope L δ) (Ici 0) :=
    continuousOn_const.congr fun _ hx ↦ linearRemainderSlope_of_nonneg hδ hx
  have h12 : ContinuousOn (linearRemainderSlope L δ) (Iic (-δ) ∪ Icc (-δ) 0) :=
    h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have h_eq12 : Iic (-δ) ∪ Icc (-δ) 0 = Iic 0 := by
    ext x
    simp only [mem_union, mem_Iic, mem_Icc]
    constructor
    · rintro (h | ⟨_, h⟩); exacts [by linarith, h]
    · intro h
      by_cases hx : x ≤ -δ <;> [exact Or.inl hx; exact Or.inr ⟨(not_le.mp hx).le, h⟩]
  rw [h_eq12] at h12
  have h123 : ContinuousOn (linearRemainderSlope L δ) (Iic 0 ∪ Ici 0) :=
    h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at h123
  exact continuousOn_univ.mp h123

private lemma monotone_linearRemainderSlope {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    Monotone (linearRemainderSlope L δ) := by
  intro x y hxy
  by_cases hx1 : x ≤ -δ
  · rw [linearRemainderSlope_of_le_neg hx1]
    by_cases hy1 : y ≤ -δ
    · rw [linearRemainderSlope_of_le_neg hy1]
    · have hy1' : -δ ≤ y := (not_le.mp hy1).le
      by_cases hy2 : y ≤ 0
      · rw [linearRemainderSlope_of_mem_Icc hδ hy1' hy2]
        have hle : (-1 : ℝ) ≤ y / δ := (le_div_iff₀ hδ).mpr (by linarith)
        nlinarith
      · rw [linearRemainderSlope_of_nonneg hδ (not_le.mp hy2).le]
        linarith
  · have hx1' : -δ ≤ x := (not_le.mp hx1).le
    have hy1' : -δ ≤ y := hx1'.trans hxy
    by_cases hx2 : x ≤ 0
    · rw [linearRemainderSlope_of_mem_Icc hδ hx1' hx2]
      by_cases hy2 : y ≤ 0
      · rw [linearRemainderSlope_of_mem_Icc hδ hy1' hy2]
        have : x / δ ≤ y / δ := div_le_div_of_nonneg_right hxy hδ.le
        nlinarith
      · rw [linearRemainderSlope_of_nonneg hδ (not_le.mp hy2).le]
        have : x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx2 hδ.le
        nlinarith
    · have hx2' : 0 ≤ x := (not_le.mp hx2).le
      rw [linearRemainderSlope_of_nonneg hδ hx2',
        linearRemainderSlope_of_nonneg hδ (hx2'.trans hxy)]

private lemma abs_linearRemainderSlope_le {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (x : ℝ) :
    |linearRemainderSlope L δ x| ≤ L := by
  by_cases hx1 : x ≤ -δ
  · rw [linearRemainderSlope_of_le_neg hx1, abs_neg, abs_of_nonneg hL]
  · have hx1' : -δ ≤ x := (not_le.mp hx1).le
    by_cases hx2 : x ≤ 0
    · rw [linearRemainderSlope_of_mem_Icc hδ hx1' hx2]
      have h1 : (-1 : ℝ) ≤ x / δ := (le_div_iff₀ hδ).mpr (by linarith)
      have h2 : x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx2 hδ.le
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [linearRemainderSlope_of_nonneg hδ (not_le.mp hx2).le,
        abs_of_nonneg (by positivity)]
      linarith

/-- Everywhere differentiability of `linearRemainderCounterexample`. -/
lemma hasDerivAt_linearRemainderCounterexample {L δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (linearRemainderCounterexample L δ) (linearRemainderSlope L δ x) x := by
  have hc := continuous_linearRemainderSlope (L := L) hδ
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (-δ) x (μ := volume))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Convexity of `linearRemainderCounterexample` on `Set.univ`. -/
lemma convexOn_linearRemainderCounterexample {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (linearRemainderCounterexample L δ) := by
  have hderiv : ∀ x, HasDerivAt (linearRemainderCounterexample L δ)
      (linearRemainderSlope L δ x) x :=
    hasDerivAt_linearRemainderCounterexample hδ
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt).continuousOn
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) ?_
  intro x _ y _ hxy
  rw [(hderiv x).deriv, (hderiv y).deriv]
  exact monotone_linearRemainderSlope hL hδ hxy

/-- Global `L`-Lipschitz continuity of `linearRemainderCounterexample`. -/
lemma lipschitzWith_linearRemainderCounterexample {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    LipschitzWith L.toNNReal (linearRemainderCounterexample L δ) := by
  have hderiv : ∀ x, HasDerivAt (linearRemainderCounterexample L δ)
      (linearRemainderSlope L δ x) x :=
    hasDerivAt_linearRemainderCounterexample hδ
  rw [← lipschitzOnWith_univ]
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le convex_univ
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal L hL]
  exact abs_linearRemainderSlope_le hL hδ x

@[simp]
lemma linearRemainderCounterexample_neg_delta (L δ : ℝ) :
    linearRemainderCounterexample L δ (-δ) = 0 := by
  simp [linearRemainderCounterexample]

lemma linearRemainderCounterexample_pos_delta {L δ : ℝ} (hδ : 0 < δ) :
    linearRemainderCounterexample L δ δ = 0 := by
  have hc (a b : ℝ) := (continuous_linearRemainderSlope (L := L) hδ).intervalIntegrable a b
    (μ := volume)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hc (-δ) 0) (hc 0 δ)
  have hleft : ∫ s in (-δ)..0, linearRemainderSlope L δ s =
      ∫ s in (-δ)..0, (L / 3 + (4 * L / 3) * (s / δ)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact linearRemainderSlope_of_mem_Icc hδ hs.1 hs.2
  have hright : ∫ s in (0 : ℝ)..δ, linearRemainderSlope L δ s = ∫ _ in (0 : ℝ)..δ, L / 3 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hδ.le] at hs
    exact linearRemainderSlope_of_nonneg hδ hs.1
  have hleft_eval : ∫ s in (-δ)..0, (L / 3 + (4 * L / 3) * (s / δ)) = -(L * δ / 3) := by
    have hfun : ∀ s : ℝ, L / 3 + (4 * L / 3) * (s / δ) = L / 3 + (4 * L / (3 * δ)) * s :=
      fun s ↦ by ring
    simp_rw [hfun]
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ L / 3) volume (-δ) 0 :=
      continuous_const.intervalIntegrable (-δ) 0
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ (4 * L / (3 * δ)) * s) volume (-δ) 0 :=
      (continuous_const.mul continuous_id).intervalIntegrable (-δ) 0
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    field_simp [hδ.ne']
    ring
  have hright_eval : ∫ _ in (0 : ℝ)..δ, L / 3 = L * δ / 3 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [linearRemainderCounterexample, ← hsplit, hleft, hright, hleft_eval, hright_eval]
  ring

/-- **Proposition (`prop:linear-remainder-no-smooth`)**: for any `L > 0` and `δ ∈ (0, 1)`, there
exists a convex `L`-Lipschitz function `f : ℝ → ℝ` on `[-1, 1]` whose symmetric query points
`±δ` lie in `(-1, 1) ⊆ [-1, 1]` and whose symmetric difference remainder at `y = 0`, `v = 1`
satisfies `|f δ - f (-δ) - 2 * δ * f'(0)| = (2 / 3) * L * δ` and
`|(f δ - f (-δ)) / (2 * δ) - f'(0)| = L / 3`. -/
theorem prop_linear_remainder_no_smooth {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ f : ℝ → ℝ, δ ∈ Set.Ioo (-1 : ℝ) 1 ∧ (-δ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      ConvexOn ℝ (Set.Icc (-1) 1) f ∧
      LipschitzOnWith L.toNNReal f (Set.Icc (-1) 1) ∧
      HasDerivAt f (L / 3) 0 ∧
      |f δ - f (-δ) - 2 * δ * (L / 3)| = (2 / 3 : ℝ) * L * δ ∧
      |(f δ - f (-δ)) / (2 * δ) - L / 3| = L / 3 := by
  refine ⟨linearRemainderCounterexample L δ, ⟨by linarith, hδ1⟩, ⟨by linarith, by linarith⟩,
    (convexOn_linearRemainderCounterexample hL.le hδ0).subset (Set.subset_univ _)
      (convex_Icc (-1) 1),
    (lipschitzWith_linearRemainderCounterexample hL.le hδ0).lipschitzOnWith,
    ?_, ?_, ?_⟩
  · have hd := hasDerivAt_linearRemainderCounterexample (L := L) hδ0 0
    rwa [linearRemainderSlope_of_nonneg hδ0 le_rfl] at hd
  · rw [linearRemainderCounterexample_pos_delta hδ0, linearRemainderCounterexample_neg_delta]
    simp only [sub_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    ring
  · rw [linearRemainderCounterexample_pos_delta hδ0, linearRemainderCounterexample_neg_delta]
    simp only [sub_zero, zero_div, zero_sub, abs_neg]
    exact abs_of_nonneg (by positivity)

/-- Euclidean `Fin 1` embedding of `prop:linear-remainder-no-smooth` on `closedBall 0 1`, with
`y = 0`, direction `v = EuclideanSpace.single 0 1`, query points `y ± δ • v ∈ closedBall 0 1`,
and gradient `(L / 3) • v` at `0`. -/
theorem prop_linear_remainder_no_smooth_euclidean {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (g0 : EuclideanSpace ℝ (Fin 1)),
      let y : EuclideanSpace ℝ (Fin 1) := 0
      let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      y + δ • v ∈ Metric.closedBall 0 1 ∧
      y - δ • v ∈ Metric.closedBall 0 1 ∧
      ConvexOn ℝ (Metric.closedBall 0 1) f ∧
      LipschitzOnWith L.toNNReal f (Metric.closedBall 0 1) ∧
      HasFDerivAt f (innerSL ℝ g0) y ∧
      |f (y + δ • v) - f (y - δ • v) - 2 * δ * ⟪g0, v⟫_ℝ| = (2 / 3 : ℝ) * L * δ ∧
      |(f (y + δ • v) - f (y - δ • v)) / (2 * δ) - ⟪g0, v⟫_ℝ| = L / 3 := by
  let e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ linearRemainderCounterexample L δ (e x)
  let g0 : EuclideanSpace ℝ (Fin 1) := (L / 3) • v
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have he_v : e v = 1 := by simp [e, v]
  have hinner_v : ⟪g0, v⟫_ℝ = L / 3 := by
    simp [g0, inner_smul_left, hv_norm]
  have hconv : ConvexOn ℝ (Metric.closedBall 0 1) f := by
    have hcu := convexOn_linearRemainderCounterexample hL.le hδ0
    refine ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa [f, map_add, map_smul, smul_eq_mul] using
      hcu.2 (Set.mem_univ (e x)) (Set.mem_univ (e y)) ha hb hab
  have hlip : LipschitzOnWith L.toNNReal f (Metric.closedBall 0 1) := by
    have hlip_e : LipschitzWith 1 e := LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hle : ‖e x - e y‖ ≤ ‖x - y‖ := by
        simpa [e, ← map_sub] using PiLp.norm_apply_le (x - y) 0
      simpa [Real.dist_eq, dist_eq_norm, one_mul] using hle
    have hcomp : LipschitzWith L.toNNReal f := by
      have h0 := (lipschitzWith_linearRemainderCounterexample hL.le hδ0).comp hlip_e
      rw [mul_one] at h0
      exact h0
    exact hcomp.lipschitzOnWith
  have hfderiv : HasFDerivAt f (innerSL ℝ g0) 0 := by
    have hd0 : HasDerivAt (linearRemainderCounterexample L δ) (L / 3) (e 0) := by
      rw [map_zero]
      have hd := hasDerivAt_linearRemainderCounterexample (L := L) hδ0 0
      rwa [linearRemainderSlope_of_nonneg hδ0 le_rfl] at hd
    have hcomp := hd0.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1)) e.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext w
    have hvw : ⟪v, w⟫_ℝ = w 0 := by
      simp [v, EuclideanSpace.inner_single_left]
    have h1 : innerSL ℝ g0 w = (L / 3) * w 0 := by
      rw [innerSL_apply_apply]
      simp [g0, inner_smul_left, hvw]
    have h2 : ((L / 3) • e) w = (L / 3) * w 0 := rfl
    exact h2.trans h1.symm
  have hp_val : f ((0 : EuclideanSpace ℝ (Fin 1)) + δ • v) = 0 := by
    change linearRemainderCounterexample L δ (e (0 + δ • v)) = 0
    rw [zero_add, map_smul, smul_eq_mul, he_v, mul_one]
    exact linearRemainderCounterexample_pos_delta hδ0
  have hm_val : f ((0 : EuclideanSpace ℝ (Fin 1)) - δ • v) = 0 := by
    change linearRemainderCounterexample L δ (e (0 - δ • v)) = 0
    rw [zero_sub, map_neg, map_smul, smul_eq_mul, he_v, mul_one]
    exact linearRemainderCounterexample_neg_delta L δ
  refine ⟨f, g0, ?_, ?_, hconv, hlip, hfderiv, ?_, ?_⟩
  · rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hδ0.le, hv_norm, mul_one]
    exact hδ1.le
  · rw [zero_sub, Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ0.le, hv_norm, mul_one]
    exact hδ1.le
  · change |f (0 + δ • v) - f (0 - δ • v) - 2 * δ * ⟪g0, v⟫_ℝ| = (2 / 3 : ℝ) * L * δ
    rw [hp_val, hm_val, hinner_v]
    simp only [sub_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    ring
  · change |(f (0 + δ • v) - f (0 - δ • v)) / (2 * δ) - ⟪g0, v⟫_ℝ| = L / 3
    rw [hp_val, hm_val, hinner_v]
    simp only [sub_self, zero_div, zero_sub, abs_neg]
    exact abs_of_nonneg (by positivity)

end SmoothnessCounterexample

/-! ### Total Variation, KL Divergence, Pinsker, and Gaussian KL (`app:single_point`) -/

section InformationTheoryPrelims

/-- **Definition (`def:tv`, event-supremum form)**: for probability measures `P` and `Q` on
`Ω`, `probTvDist P Q = ⨆ (A : Set Ω) (_ : MeasurableSet A), |P.real A - Q.real A|`. -/
theorem tv_eq_iSup_abs_measureReal_sub {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q = ⨆ (A : Set Ω) (_ : MeasurableSet A), |P.real A - Q.real A| :=
  ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub P Q

/-- **Definition (`def:tv`, density form)**: if `P` and `Q` have nonnegative integrable
densities `p` and `q` with respect to a base measure `μ`, then
`probTvDist P Q = (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂μ`. -/
theorem tv_withDensity_eq_half_integral_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p q : Ω → ℝ} (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) :
    let P := μ.withDensity (fun x ↦ ENNReal.ofReal (p x))
    let Q := μ.withDensity (fun x ↦ ENNReal.ofReal (q x))
    probTvDist P Q = (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂μ := by
  intro P Q
  have hp_lint : ∫⁻ x, ENNReal.ofReal (p x) ∂μ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn)]
    exact ENNReal.ofReal_ne_top
  have hq_lint : ∫⁻ x, ENNReal.ofReal (q x) ∂μ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn)]
    exact ENNReal.ofReal_ne_top
  have hP_fin : IsFiniteMeasure P := isFiniteMeasure_withDensity hp_lint
  have hQ_fin : IsFiniteMeasure Q := isFiniteMeasure_withDensity hq_lint
  set s : Set Ω := {x | p x ≤ q x}
  have hs : MeasurableSet s := measurableSet_le hp_meas hq_meas
  have h_hahn : IsHahnDecomposition P Q s := by
    refine ⟨hs, Measure.le_iff.mpr fun t ht ↦ ?_, Measure.le_iff.mpr fun t ht ↦ ?_⟩
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        withDensity_apply _ (ht.inter hs), withDensity_apply _ (ht.inter hs)]
      exact setLIntegral_mono (hq_meas.ennreal_ofReal) fun x hx ↦
        ENNReal.ofReal_le_ofReal hx.2
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        withDensity_apply _ (ht.inter hs.compl), withDensity_apply _ (ht.inter hs.compl)]
      exact setLIntegral_mono (hp_meas.ennreal_ofReal) fun x hx ↦
        ENNReal.ofReal_le_ofReal (le_of_not_ge hx.2)
  have hP_real (A : Set Ω) (hA : MeasurableSet A) : P.real A = ∫ x in A, p x ∂μ := by
    rw [withDensity_real_apply_eq_integral hp_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) hA.nullMeasurableSet]
    refine setIntegral_congr_fun hA fun x _ ↦ ENNReal.toReal_ofReal (hp_nn x)
  have hQ_real (A : Set Ω) (hA : MeasurableSet A) : Q.real A = ∫ x in A, q x ∂μ := by
    rw [withDensity_real_apply_eq_integral hq_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) hA.nullMeasurableSet]
    refine setIntegral_congr_fun hA fun x _ ↦ ENNReal.toReal_ofReal (hq_nn x)
  have htv : tvDist P Q = ∫ x, |p x - q x| ∂μ := by
    rw [h_hahn.tvDist_eq, hQ_real s hs, hP_real s hs, hP_real sᶜ hs.compl, hQ_real sᶜ hs.compl,
      ← integral_sub hq_int.integrableOn hp_int.integrableOn,
      ← integral_sub hp_int.integrableOn hq_int.integrableOn]
    have hs_eq : ∫ x in s, (q x - p x) ∂μ = ∫ x in s, |p x - q x| ∂μ := by
      refine setIntegral_congr_fun hs fun x hx ↦ ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx)]
    have hsc_eq : ∫ x in sᶜ, (p x - q x) ∂μ = ∫ x in sᶜ, |p x - q x| ∂μ := by
      refine setIntegral_congr_fun hs.compl fun x hx ↦ ?_
      have hx' : q x ≤ p x := le_of_not_ge (show ¬ p x ≤ q x from hx)
      exact (abs_of_nonneg (sub_nonneg.mpr hx')).symm
    rw [hs_eq, hsc_eq]
    exact integral_add_compl hs (hp_int.sub hq_int).abs
  rw [probTvDist_def, htv]

/-- **Definition (`def:kl`)**: for probability measures `P ≪ Q` with integrable log-likelihood
ratio, `(klDiv P Q).toReal = ∫ x, Real.log (P.rnDeriv Q x).toReal ∂P`. -/
theorem kl_eq_integral_log_rnDeriv {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h_ac : P ≪ Q)
    (h_int : Integrable (llr P Q) P) :
    (klDiv P Q).toReal = ∫ x, Real.log (P.rnDeriv Q x).toReal ∂P := by
  simpa [llr_def, probReal_univ] using toReal_klDiv h_ac h_int

/-- **Lemma (`lem:pinsker`)**: Pinsker's inequality `probTvDist P Q ≤ √((klDiv P Q).toReal / 2)`
for probability measures with finite KL divergence. -/
theorem pinsker_probTvDist {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hfin : klDiv P Q ≠ ∞) :
    probTvDist P Q ≤ √((klDiv P Q).toReal / 2) :=
  InformationTheory.probTvDist_le_sqrt_half_klDiv hfin

/-- Extended-nonnegative Pinsker bound `ENNReal.ofReal (2 * probTvDist P Q ^ 2) ≤ klDiv P Q`
without a finiteness hypothesis. -/
theorem pinsker_ofReal_sq_le_klDiv {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (2 * probTvDist P Q ^ 2) ≤ klDiv P Q := by
  have h := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := P) (ν := Q)
  have h2 : ENNReal.ofReal (2 * probTvDist P Q ^ 2) * 2 =
      ENNReal.ofReal (4 * probTvDist P Q ^ 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hetv : etvDist P Q ^ 2 = ENNReal.ofReal (4 * probTvDist P Q ^ 2) := by
    rw [← ofReal_tvDist P Q, ← ENNReal.ofReal_pow tvDist_nonneg, probTvDist_def]
    congr 1; ring
  rw [hetv, ← h2] at h
  have h2' : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [mul_comm (2 : ℝ≥0∞) (klDiv P Q)] at h
  exact (ENNReal.mul_le_mul_iff_left h2' h2top).mp h

/-- **Corollary (`fact:kl-gaussian`, multivariate)**: KL divergence between two multivariate
Gaussians with common positive-definite covariance matrix `S`. -/
theorem kl_multivariateGaussian_same_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (klDiv (multivariateGaussian m₁ S) (multivariateGaussian m₂ S)).toReal =
      (1 / 2 : ℝ) * ⟪m₁ - m₂, S⁻¹.toEuclideanLin (m₁ - m₂)⟫_ℝ := by
  rw [toReal_klDiv_multivariateGaussian_same_cov m₁ m₂ hS]
  have hneg : ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫_ℝ =
      ⟪m₁ - m₂, S⁻¹.toEuclideanLin (m₁ - m₂)⟫_ℝ := by
    have hm : m₂ - m₁ = -(m₁ - m₂) := by abel
    rw [hm, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [hneg, one_div]

/-- **Corollary (`fact:kl-gaussian`, univariate)**: KL divergence between two univariate Gaussians
with common variance `σ ^ 2` (`σ > 0`). -/
theorem kl_gaussianReal_same_var (m₁ m₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (klDiv (gaussianReal m₁ ⟨σ ^ 2, sq_nonneg σ⟩)
        (gaussianReal m₂ ⟨σ ^ 2, sq_nonneg σ⟩)).toReal =
      (m₁ - m₂) ^ 2 / (2 * σ ^ 2) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
    mt (congrArg Subtype.val) (sq_pos_of_pos hσ).ne'
  rw [toReal_klDiv_gaussianReal_same_var m₁ m₂ hv]
  rfl

end InformationTheoryPrelims

/-! ### Single-Point Feedback Lower Bound (`thm:single_point_barrier`) -/

section SinglePointBarrier

/-- Existence of a pair `x_+, x_- ∈ dom.X` attaining the Euclidean diameter `dom.D`. -/
lemma exists_diam_pair {d : ℕ} (dom : BcoDomain d) :
    ∃ xp ∈ dom.X, ∃ xm ∈ dom.X, ‖xp - xm‖ = dom.D := by
  have hcont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ dist p.1 p.2)
      (dom.X ×ˢ dom.X) :=
    (continuous_fst.dist continuous_snd).continuousOn
  have hK : IsCompact (dom.X ×ˢ dom.X) := dom.isCompact.prod dom.isCompact
  have hne : (dom.X ×ˢ dom.X).Nonempty := dom.nonempty.prod dom.nonempty
  obtain ⟨⟨xp, xm⟩, hmem, hmax⟩ := hK.exists_isMaxOn hne hcont
  have hmax' : ∀ x ∈ dom.X, ∀ y ∈ dom.X, dist x y ≤ dist xp xm :=
    fun x hx y hy ↦ isMaxOn_iff.mp hmax (x, y) (Set.mk_mem_prod hx hy)
  have hle : dom.D ≤ dist xp xm := by
    rw [dom.D_eq]
    exact Metric.diam_le_of_forall_dist_le dist_nonneg hmax'
  have hge : dist xp xm ≤ dom.D := by
    rw [dom.D_eq]
    exact Metric.dist_le_diam_of_mem dom.isBounded hmem.1 hmem.2
  refine ⟨xp, hmem.1, xm, hmem.2, ?_⟩
  rw [← dist_eq_norm]
  exact le_antisymm hge hle

private lemma abs_inner_diamDir_sub_midpoint_le {d : ℕ} (dom : BcoDomain d)
    {xp xm : EuclideanSpace ℝ (Fin d)} (hxp : xp ∈ dom.X) (hxm : xm ∈ dom.X)
    (hdiam : ‖xp - xm‖ = dom.D) (hD : 0 < dom.D) :
    let v : EuclideanSpace ℝ (Fin d) := (dom.D)⁻¹ • (xp - xm)
    let x₀ : EuclideanSpace ℝ (Fin d) := (2 : ℝ)⁻¹ • (xp + xm)
    ‖v‖ = 1 ∧ ⟪v, xp - x₀⟫_ℝ = dom.D / 2 ∧ ⟪v, xm - x₀⟫_ℝ = -(dom.D / 2) ∧
      ∀ x ∈ dom.X, |⟪v, x - x₀⟫_ℝ| ≤ dom.D / 2 := by
  intro v x₀
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), hdiam, inv_mul_cancel₀ hD.ne']
  have hxp_mid : xp - x₀ = (2 : ℝ)⁻¹ • (xp - xm) := by dsimp [x₀]; module
  have hxm_mid : xm - x₀ = -((2 : ℝ)⁻¹ • (xp - xm)) := by dsimp [x₀]; module
  have hinner_xp : ⟪v, xp - x₀⟫_ℝ = dom.D / 2 := by
    rw [hxp_mid]
    dsimp [v]
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hdiam]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hD.ne']
  have hinner_xm : ⟪v, xm - x₀⟫_ℝ = -(dom.D / 2) := by
    rw [hxm_mid, inner_neg_right, ← hxp_mid, hinner_xp]
  refine ⟨hv_norm, hinner_xp, hinner_xm, fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have hcs : -dom.D ≤ ⟪v, x - xp⟫_ℝ := by
      have h1 := (abs_real_inner_le_norm v (x - xp)).trans
        (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D hx hxp) (norm_nonneg v))
      rw [hv_norm, one_mul] at h1
      exact (abs_le.mp h1).1
    have hid : ⟪v, x - x₀⟫_ℝ = ⟪v, x - xp⟫_ℝ + ⟪v, xp - x₀⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    linarith
  · have hcs : ⟪v, x - xm⟫_ℝ ≤ dom.D := by
      have h1 := (abs_real_inner_le_norm v (x - xm)).trans
        (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D hx hxm) (norm_nonneg v))
      rw [hv_norm, one_mul] at h1
      exact (abs_le.mp h1).2
    have hid : ⟪v, x - x₀⟫_ℝ = ⟪v, x - xm⟫_ℝ + ⟪v, xm - x₀⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    linarith

/-- Measurable equivalence splitting `Fin (k + 1) → ℝ` into prefix `Fin k → ℝ` and last entry. -/
private def snocEquiv (k : ℕ) : (Fin k → ℝ) × ℝ ≃ᵐ (Fin (k + 1) → ℝ) where
  toFun p := Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2
  invFun ξ := (Fin.init ξ, ξ (Fin.last k))
  left_inv p := by
    ext <;> simp
  right_inv ξ := Fin.snoc_init_self ξ
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using measurable_snd
    · change Measurable (fun p : (Fin k → ℝ) × ℝ ↦
        Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 j.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst
  measurable_invFun := by
    refine Measurable.prodMk ?_ (measurable_pi_apply (Fin.last k))
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply j.castSucc

/-- Product of `k` i.i.d. centered univariate Gaussian noise measures with variance `v`. -/
def noiseLaw (k : ℕ) (v : ℝ≥0) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k ↦ gaussianReal 0 v

local instance instIsProbabilityMeasureNoiseLaw (k : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (noiseLaw k v) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma map_snocEquiv_noiseLaw (k : ℕ) (v : ℝ≥0) :
    ((noiseLaw k v).prod (gaussianReal 0 v)).map (snocEquiv k) = noiseLaw (k + 1) v := by
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  rw [MeasurableEquiv.map_apply, show (snocEquiv k) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun j : Fin k ↦ s j.castSucc) ×ˢ (s (Fin.last k)) by
    ext ⟨u, w⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      snocEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
    · simpa [Fin.snoc_castSucc] using h j.castSucc
    · simpa [Fin.snoc_last] using h (Fin.last k)
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc_last] using h2
      · simpa [Fin.snoc_castSucc] using h1 j]
  rw [Measure.prod_prod, noiseLaw, Measure.pi_pi, Fin.prod_univ_castSucc]

private lemma map_snocEquiv_symm_noiseLaw (k : ℕ) (v : ℝ≥0) :
    (noiseLaw (k + 1) v).map (snocEquiv k).symm = (noiseLaw k v).prod (gaussianReal 0 v) := by
  rw [← map_snocEquiv_noiseLaw k v, Measure.map_map (snocEquiv k).symm.measurable
    (snocEquiv k).measurable]
  simp

/-- Recursive closed-loop trajectory driven by causal drift `step` and Gaussian noise `ξ`. -/
private def causalTraj (step : (t : ℕ) → (Fin t → ℝ) → ℝ) :
    (k : ℕ) → (Fin k → ℝ) → (Fin k → ℝ)
  | 0, _ => Fin.elim0
  | k + 1, ξ =>
      Fin.snoc (α := fun _ ↦ ℝ) (causalTraj step k (Fin.init ξ))
        (step k (causalTraj step k (Fin.init ξ)) + ξ (Fin.last k))

private lemma measurable_causalTraj_joint {Θ : Type*} [MeasurableSpace Θ]
    (step : Θ → (t : ℕ) → (Fin t → ℝ) → ℝ)
    (hstep : ∀ t, Measurable (Function.uncurry (fun θ y ↦ step θ t y))) :
    ∀ k : ℕ, Measurable (fun p : Θ × (Fin k → ℝ) ↦ causalTraj (step p.1) k p.2)
  | 0 => measurable_const
  | k + 1 => by
      have ih := measurable_causalTraj_joint step hstep k
      have hinit : Measurable (fun p : Θ × (Fin (k + 1) → ℝ) ↦ Fin.init p.2) := by
        rw [measurable_pi_iff]
        intro j
        exact (measurable_pi_apply j.castSucc).comp measurable_snd
      have hprev : Measurable (fun p : Θ × (Fin (k + 1) → ℝ) ↦
          causalTraj (step p.1) k (Fin.init p.2)) :=
        ih.comp (measurable_fst.prodMk hinit)
      have hlast : Measurable (fun p : Θ × (Fin (k + 1) → ℝ) ↦
          step p.1 k (causalTraj (step p.1) k (Fin.init p.2)) + p.2 (Fin.last k)) :=
        ((hstep k).comp (measurable_fst.prodMk hprev)).add
          ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
      exact (snocEquiv k).measurable.comp (hprev.prodMk hlast)

private lemma measurable_causalTraj {step : (t : ℕ) → (Fin t → ℝ) → ℝ}
    (hstep : ∀ t, Measurable (step t)) (k : ℕ) :
    Measurable (causalTraj step k) := by
  have hj := measurable_causalTraj_joint (Θ := Unit) (fun _ ↦ step)
    (fun t ↦ (hstep t).comp measurable_snd) k
  exact hj.comp (measurable_const (a := ()) |>.prodMk measurable_id)

private lemma causalTraj_apply {step : (t : ℕ) → (Fin t → ℝ) → ℝ} :
    ∀ (k : ℕ) (ξ : Fin k → ℝ) {t : ℕ} (ht : t < k),
      causalTraj step k ξ ⟨t, ht⟩ =
        step t (fun i : Fin t ↦ causalTraj step k ξ ⟨i.val, lt_trans i.isLt ht⟩) + ξ ⟨t, ht⟩
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | k + 1, ξ, t, ht => by
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
      · change Fin.snoc (α := fun _ ↦ ℝ) (causalTraj step t (Fin.init ξ))
            (step t (causalTraj step t (Fin.init ξ)) + ξ (Fin.last t)) (Fin.last t) = _
        rw [Fin.snoc_last]
        congr 1
        refine congrArg (step t) ?_
        ext i
        change causalTraj step t (Fin.init ξ) i =
          Fin.snoc (α := fun _ ↦ ℝ) (causalTraj step t (Fin.init ξ))
            (step t (causalTraj step t (Fin.init ξ)) + ξ (Fin.last t))
            (⟨i.val, lt_trans i.isLt ht⟩ : Fin (t + 1))
        have hi : (⟨i.val, lt_trans i.isLt ht⟩ : Fin (t + 1)) = i.castSucc := rfl
        rw [hi, Fin.snoc_castSucc]
      · have ih := causalTraj_apply (step := step) k (Fin.init ξ) hlt
        change Fin.snoc (α := fun _ ↦ ℝ) (causalTraj step k (Fin.init ξ))
            (step k (causalTraj step k (Fin.init ξ)) + ξ (Fin.last k))
            (⟨t, hlt⟩ : Fin k).castSucc = _
        rw [Fin.snoc_castSucc, ih]
        congr 1
        refine congrArg (step t) ?_
        ext i
        change causalTraj step k (Fin.init ξ) ⟨i.val, lt_trans i.isLt hlt⟩ =
          Fin.snoc (α := fun _ ↦ ℝ) (causalTraj step k (Fin.init ξ))
            (step k (causalTraj step k (Fin.init ξ)) + ξ (Fin.last k))
            (⟨i.val, lt_trans i.isLt hlt⟩ : Fin k).castSucc
        rw [Fin.snoc_castSucc]

/-- One-step Gaussian transition kernel for the causal observation process. -/
private def stepKernel (step : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (hstep : ∀ t, Measurable (step t)) (v : ℝ≥0) (k : ℕ) : Kernel (Fin k → ℝ) ℝ :=
  ⟨fun y ↦ gaussianReal (step k y) v,
    measurable_gaussianReal.comp ((hstep k).prodMk measurable_const)⟩

private instance instIsMarkovKernelStepKernel (step : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (hstep : ∀ t, Measurable (step t)) (v : ℝ≥0) (k : ℕ) :
    IsMarkovKernel (stepKernel step hstep v k) :=
  ⟨fun y ↦ by change IsProbabilityMeasure (gaussianReal (step k y) v); infer_instance⟩

private lemma map_causalTraj_noiseLaw_succ (step : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (hstep : ∀ t, Measurable (step t)) (v : ℝ≥0) (k : ℕ) :
    (noiseLaw (k + 1) v).map (causalTraj step (k + 1)) =
      (((noiseLaw k v).map (causalTraj step k)) ⊗ₘ (stepKernel step hstep v k)).map
        (snocEquiv k) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have htraj_k : Measurable (causalTraj step k) := measurable_causalTraj hstep k
  have htraj_k1 : Measurable (causalTraj step (k + 1)) := measurable_causalTraj hstep (k + 1)
  have hL : ∫⁻ z, f z ∂((noiseLaw (k + 1) v).map (causalTraj step (k + 1))) =
      ∫⁻ p : (Fin k → ℝ) × ℝ,
        f (snocEquiv k (causalTraj step k p.1, step k (causalTraj step k p.1) + p.2))
          ∂((noiseLaw k v).prod (gaussianReal 0 v)) := by
    have hcomp_m : Measurable (fun x ↦ f (causalTraj step (k + 1) x)) := hf.comp htraj_k1
    rw [lintegral_map hf htraj_k1, ← map_snocEquiv_noiseLaw k v,
      lintegral_map hcomp_m (snocEquiv k).measurable]
    refine lintegral_congr fun p ↦ ?_
    have hinit : Fin.init (snocEquiv k p) = p.1 := congrArg Prod.fst ((snocEquiv k).left_inv p)
    have hlast : (snocEquiv k p) (Fin.last k) = p.2 := congrArg Prod.snd ((snocEquiv k).left_inv p)
    change f (Fin.snoc (α := fun _ ↦ ℝ) (causalTraj step k (Fin.init (snocEquiv k p)))
      (step k (causalTraj step k (Fin.init (snocEquiv k p))) + (snocEquiv k p) (Fin.last k))) = _
    rw [hinit, hlast]
    rfl
  have hR : ∫⁻ z, f z ∂((((noiseLaw k v).map (causalTraj step k)) ⊗ₘ
      (stepKernel step hstep v k)).map (snocEquiv k)) =
      ∫⁻ p : (Fin k → ℝ) × ℝ,
        f (snocEquiv k (causalTraj step k p.1, step k (causalTraj step k p.1) + p.2))
          ∂((noiseLaw k v).prod (gaussianReal 0 v)) := by
    have hcomp_meas : Measurable (fun a ↦ f (snocEquiv k a)) := hf.comp (snocEquiv k).measurable
    have hkern_meas : Measurable
        (fun a ↦ ∫⁻ w, f (snocEquiv k (a, w)) ∂(stepKernel step hstep v k a)) :=
      hcomp_meas.lintegral_kernel_prod_right'
    rw [lintegral_map hf (snocEquiv k).measurable,
      Measure.lintegral_compProd hcomp_meas,
      lintegral_map hkern_meas htraj_k]
    have hinner (u : Fin k → ℝ) :
        ∫⁻ w, f (snocEquiv k (causalTraj step k u, w))
            ∂(gaussianReal (step k (causalTraj step k u)) v) =
          ∫⁻ z, f (snocEquiv k (causalTraj step k u, step k (causalTraj step k u) + z))
            ∂(gaussianReal 0 v) := by
      have hadd : gaussianReal (step k (causalTraj step k u)) v =
          (gaussianReal 0 v).map (fun z ↦ step k (causalTraj step k u) + z) := by
        simpa [zero_add] using (gaussianReal_map_const_add (μ := 0) (v := v)
          (step k (causalTraj step k u))).symm
      have hm1 : Measurable (fun w : ℝ ↦ f (snocEquiv k (causalTraj step k u, w))) :=
        hf.comp ((snocEquiv k).measurable.comp (measurable_const.prodMk measurable_id))
      have hm2 : Measurable (fun z : ℝ ↦ step k (causalTraj step k u) + z) :=
        measurable_const.add measurable_id
      rw [hadd, lintegral_map hm1 hm2]
    have hstepK (u : Fin k → ℝ) :
        stepKernel step hstep v k u = gaussianReal (step k u) v := rfl
    simp_rw [hstepK, hinner]
    have hprod_m : Measurable (fun p : (Fin k → ℝ) × ℝ ↦
        f (snocEquiv k (causalTraj step k p.1, step k (causalTraj step k p.1) + p.2))) :=
      hf.comp ((snocEquiv k).measurable.comp
        ((htraj_k.comp measurable_fst).prodMk
          (((hstep k).comp (htraj_k.comp measurable_fst)).add measurable_snd)))
    exact (lintegral_prod _ hprod_m.aemeasurable).symm
  exact hL.trans hR.symm

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have hfin1 : IsFiniteMeasure (μ.map e) :=
    (Measure.isFiniteMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hfin2 : IsFiniteMeasure (ν.map e) :=
    (Measure.isFiniteMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h1 : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  have h2 : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  calc klDiv μ ν = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [h1, h2]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private lemma eq_of_isProbabilityMeasure_of_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν := by
  refine Measure.ext fun s _ ↦ ?_
  rcases Subsingleton.set_cases (p := fun t ↦ μ t = ν t) (by simp) (by simp) s with h
  exact h

private lemma klDiv_map_causalTraj_le {step₁ step₂ : (t : ℕ) → (Fin t → ℝ) → ℝ}
    (hstep₁ : ∀ t, Measurable (step₁ t)) (hstep₂ : ∀ t, Measurable (step₂ t))
    {C : ℝ} (hC : ∀ t y, |step₁ t y - step₂ t y| ≤ C) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ k : ℕ, klDiv ((noiseLaw k v).map (causalTraj step₁ k))
        ((noiseLaw k v).map (causalTraj step₂ k)) ≤
      ENNReal.ofReal ((k : ℝ) * (C ^ 2 / (2 * (v : ℝ))))
  | 0 => by
      have h1 : IsProbabilityMeasure ((noiseLaw 0 v).map (causalTraj step₁ 0)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_causalTraj hstep₁ 0).aemeasurable).mpr inferInstance
      have h2 : IsProbabilityMeasure ((noiseLaw 0 v).map (causalTraj step₂ 0)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_causalTraj hstep₂ 0).aemeasurable).mpr inferInstance
      have heq : (noiseLaw 0 v).map (causalTraj step₁ 0) =
          (noiseLaw 0 v).map (causalTraj step₂ 0) :=
        eq_of_isProbabilityMeasure_of_subsingleton _ _
      rw [heq, klDiv_self]
      simp
  | k + 1 => by
      have ih := klDiv_map_causalTraj_le hstep₁ hstep₂ hC hv k
      have hprob₁ : IsProbabilityMeasure ((noiseLaw k v).map (causalTraj step₁ k)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_causalTraj hstep₁ k).aemeasurable).mpr inferInstance
      have hprob₂ : IsProbabilityMeasure ((noiseLaw k v).map (causalTraj step₂ k)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_causalTraj hstep₂ k).aemeasurable).mpr inferInstance
      have hcomp₁ : IsFiniteMeasure
          (((noiseLaw k v).map (causalTraj step₁ k)) ⊗ₘ (stepKernel step₁ hstep₁ v k)) :=
        inferInstance
      have hcomp₂ : IsFiniteMeasure
          (((noiseLaw k v).map (causalTraj step₂ k)) ⊗ₘ (stepKernel step₂ hstep₂ v k)) :=
        inferInstance
      rw [map_causalTraj_noiseLaw_succ step₁ hstep₁ v k,
        map_causalTraj_noiseLaw_succ step₂ hstep₂ v k,
        klDiv_map_measurableEquiv (snocEquiv k),
        TauCeti.klDiv_compProd_eq_add_lintegral]
      have hstep_kl (y : Fin k → ℝ) :
          klDiv (stepKernel step₁ hstep₁ v k y) (stepKernel step₂ hstep₂ v k y) ≤
            ENNReal.ofReal (C ^ 2 / (2 * (v : ℝ))) := by
        change klDiv (gaussianReal (step₁ k y) v) (gaussianReal (step₂ k y) v) ≤ _
        rw [klDiv_gaussianReal_same_var _ _ hv]
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
        rw [← sq_abs (step₁ k y - step₂ k y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC k y) 2
      have hlint : ∫⁻ y, klDiv (stepKernel step₁ hstep₁ v k y) (stepKernel step₂ hstep₂ v k y)
          ∂((noiseLaw k v).map (causalTraj step₁ k)) ≤
          ENNReal.ofReal (C ^ 2 / (2 * (v : ℝ))) := by
        calc ∫⁻ y, klDiv (stepKernel step₁ hstep₁ v k y) (stepKernel step₂ hstep₂ v k y)
              ∂((noiseLaw k v).map (causalTraj step₁ k))
            ≤ ∫⁻ _, ENNReal.ofReal (C ^ 2 / (2 * (v : ℝ)))
              ∂((noiseLaw k v).map (causalTraj step₁ k)) := lintegral_mono hstep_kl
          _ = ENNReal.ofReal (C ^ 2 / (2 * (v : ℝ))) := by simp
      have hadd := add_le_add ih hlint
      have hk_nn : 0 ≤ (k : ℝ) * (C ^ 2 / (2 * (v : ℝ))) := by positivity
      have h1_nn : 0 ≤ C ^ 2 / (2 * (v : ℝ)) := by positivity
      rw [← ENNReal.ofReal_add hk_nn h1_nn] at hadd
      refine hadd.trans_eq ?_
      congr 1
      push_cast
      ring

/-- A causal single-point bandit convex optimization algorithm of horizon `T` on domain `X`, with
arbitrary internal randomness `(Ω, P_alg)` and optimistic raw predictions clipped to `L`. -/
structure SinglePointAlgorithm (d T : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) (L : ℝ)
    (Ω : Type*) [MeasurableSpace Ω] where
  /-- Decision `x_t ∈ X` played at round `t` given internal randomness and past observations. -/
  play : (t : ℕ) → Ω → (Fin t → ℝ) → EuclideanSpace ℝ (Fin d)
  /-- Optimistic gradient prediction `m̃_t` produced at round `t` given past observations. -/
  pred : (t : ℕ) → Ω → (Fin t → ℝ) → EuclideanSpace ℝ (Fin d)
  play_mem : ∀ t ω h, play t ω h ∈ X
  measurable_play : ∀ t, Measurable (Function.uncurry (play t))
  measurable_pred : ∀ t, Measurable (Function.uncurry (pred t))

/-- Concrete witness of `SinglePointAlgorithm` playing `0 ∈ dom.X` and predicting `0` at every
round, witnessing non-vacuity of the algorithm interface. -/
def constZeroSinglePointAlgorithm {d : ℕ} (dom : BcoDomain d) (T : ℕ) (L : ℝ) :
    SinglePointAlgorithm d T dom.X L Unit where
  play _ _ _ := 0
  pred _ _ _ := 0
  play_mem _ _ _ := dom.zero_mem
  measurable_play _ := measurable_const
  measurable_pred _ := measurable_const

/-- Uniform Rademacher distribution on `Bool` (`true` represents `+1`, `false` represents `-1`). -/
def rademacherBool : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false

local instance instIsProbabilityMeasureRademacherBool : IsProbabilityMeasure rademacherBool := by
  constructor
  rw [rademacherBool, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply]
  change ((2⁻¹ : ℝ≥0) • (1 : ℝ≥0∞)) + ((2⁻¹ : ℝ≥0) • (1 : ℝ≥0∞)) = 1
  rw [← add_smul]
  have h1 : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  rw [h1, one_smul]

/-- Signed value `±1` corresponding to `b : Bool`. -/
def radSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma integral_rademacherBool (g : Bool → ℝ) :
    ∫ b, g b ∂rademacherBool = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have hint : ∀ (ρ : Measure Bool) [IsFiniteMeasure ρ], Integrable g ρ :=
    fun ρ _ ↦ Integrable.of_finite
  rw [rademacherBool, integral_add_measure (hint _) (hint _),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul, one_div]

/-- Linear-Gaussian loss `f_t(x) = -m * ε * ⟪v, x - x₀⟫ + ξ_t` as a `SmoothConvexLoss`. -/
private def linearGaussianLoss {d T : ℕ} (dom : BcoDomain d) {L β : ℝ} (hL : 0 ≤ L)
    (hβ : 0 ≤ β) (v x₀ : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) (ε m : ℝ) (hm : |m| = 1)
    (hε0 : 0 ≤ ε) (hεL : ε ≤ L) (ξ : Fin T → ℝ) (t : ℕ) : SmoothConvexLoss dom.X L β where
  fn x := -m * ε * ⟪v, x - x₀⟫_ℝ + if ht : t < T then ξ ⟨t, ht⟩ else 0
  grad _ := (-m * ε) • v
  convex := by
    refine ⟨dom.convex, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hid : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
      calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by module
    rw [hid, inner_add_right, inner_smul_right, inner_smul_right]
    simp only [smul_eq_mul]
    set c : ℝ := if ht : t < T then ξ ⟨t, ht⟩ else 0
    have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  hasFDeriv x := by
    let c : ℝ := if ht : t < T then ξ ⟨t, ht⟩ else 0
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (-m * ε) * ⟪v, y - x₀⟫_ℝ)
        (innerSL ℝ ((-m * ε) • v)) x := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
        (hasFDerivAt_id x).sub_const x₀
      have h2 := ((innerSL ℝ v).hasFDerivAt.comp x h1).const_mul (-m * ε)
      refine h2.congr_fderiv ?_
      ext w
      simp [innerSL_apply_apply, mul_assoc]
    simpa [neg_mul] using hlin.add_const c
  lipschitzOn := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
    have hdiff : (-m * ε * ⟪v, x - x₀⟫_ℝ + if ht : t < T then ξ ⟨t, ht⟩ else 0) -
        (-m * ε * ⟪v, y - x₀⟫_ℝ + if ht : t < T then ξ ⟨t, ht⟩ else 0) =
        (-m * ε) * ⟪v, x - y⟫_ℝ := by
      calc (-m * ε * ⟪v, x - x₀⟫_ℝ + if ht : t < T then ξ ⟨t, ht⟩ else 0) -
          (-m * ε * ⟪v, y - x₀⟫_ℝ + if ht : t < T then ξ ⟨t, ht⟩ else 0)
          = (-m * ε) * (⟪v, x - x₀⟫_ℝ - ⟪v, y - x₀⟫_ℝ) := by ring
        _ = (-m * ε) * ⟪v, x - y⟫_ℝ := by rw [← inner_sub_right, sub_sub_sub_cancel_right]
    rw [hdiff, abs_mul, abs_mul, abs_neg, hm, one_mul, abs_of_nonneg hε0]
    calc ε * |⟪v, x - y⟫_ℝ| ≤ ε * (‖v‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v (x - y)) hε0
      _ = ε * ‖x - y‖ := by rw [hv, one_mul]
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hεL (norm_nonneg _)
  grad_norm_le _ _ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, hm, one_mul, abs_of_nonneg hε0, hv,
      mul_one]
    exact hεL
  smoothOn _ _ _ _ := by
    rw [sub_self, norm_zero]
    exact mul_nonneg hβ (norm_nonneg _)

private lemma worstStaticRegret_linearGaussianLoss {d T : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (v x₀ xp xm : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (hxp_mem : xp ∈ dom.X) (hxm_mem : xm ∈ dom.X)
    (hxp_in : ⟪v, xp - x₀⟫_ℝ = dom.D / 2) (hxm_in : ⟪v, xm - x₀⟫_ℝ = -(dom.D / 2))
    (hbound : ∀ x ∈ dom.X, |⟪v, x - x₀⟫_ℝ| ≤ dom.D / 2)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hεL : ε ≤ L) (b : Bool) (ξ : Fin T → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    worstStaticRegret dom.X
        (fun t ↦ (linearGaussianLoss dom hL hβ v x₀ hv ε (radSign b)
          (by cases b <;> simp [radSign]) hε0 hεL ξ t).fn) x T =
      (ε * dom.D * (T : ℝ)) / 2 -
        radSign b * ε * (∑ t : Fin T, ⟪v, x t.val - x₀⟫_ℝ) := by
  set m : ℝ := radSign b
  have hm : |m| = 1 := by cases b <;> simp [m, radSign]
  set Z : ℝ := ∑ t : Fin T, ⟪v, x t.val - x₀⟫_ℝ
  have hZ_sum : ∑ t ∈ Finset.range T, ⟪v, x t - x₀⟫_ℝ = Z := by
    simpa [Z] using (Fin.sum_univ_eq_sum_range (fun t ↦ ⟪v, x t - x₀⟫_ℝ) T).symm
  have hstatic (u : EuclideanSpace ℝ (Fin d)) :
      staticRegret (fun t ↦ (linearGaussianLoss dom hL hβ v x₀ hv ε m hm hε0 hεL ξ t).fn) x u T =
        -m * ε * Z + m * ε * (T : ℝ) * ⟪v, u - x₀⟫_ℝ := by
    have hstatic_eq :
        staticRegret (fun t ↦ (linearGaussianLoss dom hL hβ v x₀ hv ε m hm hε0 hεL ξ t).fn)
            x u T =
          ∑ t ∈ Finset.range T,
            ((linearGaussianLoss dom hL hβ v x₀ hv ε m hm hε0 hεL ξ t).fn (x t) -
              (linearGaussianLoss dom hL hβ v x₀ hv ε m hm hε0 hεL ξ t).fn u) :=
      rfl
    rw [hstatic_eq]
    have hterm : ∀ t ∈ Finset.range T,
        ((linearGaussianLoss dom hL hβ v x₀ hv ε m hm hε0 hεL ξ t).fn (x t) -
          (linearGaussianLoss dom hL hβ v x₀ hv ε m hm hε0 hεL ξ t).fn u) =
        (-m * ε * ⟪v, x t - x₀⟫_ℝ + m * ε * ⟪v, u - x₀⟫_ℝ) := fun t _ ↦ by
        simp [linearGaussianLoss]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hZ_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  set Rstar : ℝ := (ε * dom.D * (T : ℝ)) / 2 - m * ε * Z
  have hle (u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ dom.X) :
      staticRegret (fun t ↦ (linearGaussianLoss dom hL hβ v x₀ hv ε m hm hε0 hεL ξ t).fn)
          x u T ≤ Rstar := by
    rw [hstatic u]
    have hmu : m * ⟪v, u - x₀⟫_ℝ ≤ dom.D / 2 := by
      have habs := hbound u hu
      cases b
      · simp only [m, radSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        linarith [(abs_le.mp habs).1]
      · simp only [m, radSign, ↓reduceIte, one_mul]
        exact (abs_le.mp habs).2
    have hmul : m * ε * (T : ℝ) * ⟪v, u - x₀⟫_ℝ ≤ ε * (T : ℝ) * (dom.D / 2) := by
      calc m * ε * (T : ℝ) * ⟪v, u - x₀⟫_ℝ = (ε * (T : ℝ)) * (m * ⟪v, u - x₀⟫_ℝ) := by ring
        _ ≤ (ε * (T : ℝ)) * (dom.D / 2) := mul_le_mul_of_nonneg_left hmu (by positivity)
    dsimp [Rstar]
    linarith
  let ustar : EuclideanSpace ℝ (Fin d) := if b then xp else xm
  have hustar_mem : ustar ∈ dom.X := by cases b <;> simp [ustar, hxp_mem, hxm_mem]
  have hustar_val :
      staticRegret (fun t ↦ (linearGaussianLoss dom hL hβ v x₀ hv ε m hm hε0 hεL ξ t).fn)
          x ustar T = Rstar := by
    rw [hstatic ustar]
    have hmu : m * ⟪v, ustar - x₀⟫_ℝ = dom.D / 2 := by
      cases b <;> simp [m, radSign, ustar, hxp_in, hxm_in]
    calc -m * ε * Z + m * ε * (T : ℝ) * ⟪v, ustar - x₀⟫_ℝ
        = -m * ε * Z + (ε * (T : ℝ)) * (m * ⟪v, ustar - x₀⟫_ℝ) := by ring
      _ = Rstar := by rw [hmu]; dsimp [Rstar]; ring
  refine le_antisymm
    (csSup_le (dom.nonempty.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hle u hu) ?_
  rw [← hustar_val]
  exact le_csSup ⟨Rstar, fun _ ⟨u, hu, h⟩ ↦ h ▸ hle u hu⟩ ⟨ustar, hustar_mem, rfl⟩

/-- **Universal Single-Point Feedback Barrier (`thm:single_point_barrier`)**:
given a convex compact well-rounded `BcoDomain d` (`1 ≤ d`), `T ≥ 1`, `L > 0`, `β ≥ 0`, and
`σ > 0` with `σ ≤ 2 * L * dom.D * √T`, there exists a random linear-Gaussian loss environment on
`Bool × (Fin T → ℝ)` whose every realization `f_t` is convex, `L`-Lipschitz, and `β`-smooth on
`dom.X`, such that for **any** causal randomized single-point algorithm `(Ω, P_alg, alg)`, the
joint expected static regret is at least `(3 / 16) * σ * √T`. -/
theorem thm_single_point_barrier_universal {d T : ℕ} [NeZero d] (hT : 1 ≤ T)
    (dom : BcoDomain d) {L β σ : ℝ} (hL : 0 < L) (hβ : 0 ≤ β) (hσ : 0 < σ)
    (hσ_le : σ ≤ 2 * L * dom.D * √(T : ℝ)) :
    ∃ (loss : Bool → (Fin T → ℝ) → ℕ → SmoothConvexLoss dom.X L β),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P_alg : Measure Ω) [IsProbabilityMeasure P_alg]
        (alg : SinglePointAlgorithm d T dom.X L Ω),
        ∃ (obs : Ω → Bool → (Fin T → ℝ) → Fin T → ℝ)
          (act : Ω → Bool → (Fin T → ℝ) → ℕ → EuclideanSpace ℝ (Fin d)),
          (∀ ω b ξ t (ht : t < T), obs ω b ξ ⟨t, ht⟩ = (loss b ξ t).fn (act ω b ξ t)) ∧
          (∀ ω b ξ t (ht : t < T),
            act ω b ξ t = alg.play t ω (fun i : Fin t ↦ obs ω b ξ ⟨i.val, lt_trans i.isLt ht⟩)) ∧
          (∀ ω b ξ t, act ω b ξ t ∈ dom.X) ∧
          (3 / 16 : ℝ) * σ * √(T : ℝ) ≤
            ∫ p : Ω × Bool × (Fin T → ℝ),
              worstStaticRegret dom.X (fun t ↦ (loss p.2.1 p.2.2 t).fn) (act p.1 p.2.1 p.2.2) T
                ∂(P_alg.prod (rademacherBool.prod (noiseLaw T ⟨σ ^ 2, sq_nonneg σ⟩))) := by
  obtain ⟨xp, hxp_mem, xm, hxm_mem, hdiam⟩ := exists_diam_pair dom
  have hD : 0 < dom.D := dom.D_pos
  obtain ⟨hv_norm, hxp_in, hxm_in, hbound⟩ :=
    abs_inner_diamDir_sub_midpoint_le dom hxp_mem hxm_mem hdiam hD
  set v : EuclideanSpace ℝ (Fin d) := (dom.D)⁻¹ • (xp - xm)
  set x₀ : EuclideanSpace ℝ (Fin d) := (2 : ℝ)⁻¹ • (xp + xm)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrtT : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hTpos
  set ε : ℝ := σ / (2 * dom.D * √(T : ℝ))
  have hε0 : 0 < ε := div_pos hσ (by positivity)
  have hσ_le' : σ ≤ L * (2 * dom.D * √(T : ℝ)) := by linarith
  have hεL : ε ≤ L := (div_le_iff₀ (by positivity)).mpr hσ_le'
  set σSq : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hσSq_ne : σSq ≠ 0 := mt (congrArg Subtype.val) (sq_pos_of_pos hσ).ne'
  let loss : Bool → (Fin T → ℝ) → ℕ → SmoothConvexLoss dom.X L β := fun b ξ t ↦
    linearGaussianLoss dom hL.le hβ v x₀ hv_norm ε (radSign b)
      (by cases b <;> simp [radSign]) hε0.le hεL ξ t
  refine ⟨loss, ?_⟩
  intro Ω _ P_alg _ alg
  let step : (Ω × Bool) → (t : ℕ) → (Fin t → ℝ) → ℝ := fun p t y ↦
    -radSign p.2 * ε * ⟪v, alg.play t p.1 y - x₀⟫_ℝ
  have hstep_joint : ∀ t, Measurable (Function.uncurry (fun p y ↦ step p t y)) := fun t ↦ by
    have hplay : Measurable (fun q : (Ω × Bool) × (Fin t → ℝ) ↦ alg.play t q.1.1 q.2) :=
      (alg.measurable_play t).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hrad : Measurable (fun q : (Ω × Bool) × (Fin t → ℝ) ↦ radSign q.1.2) :=
      (Measurable.of_discrete (f := radSign)).comp (measurable_snd.comp measurable_fst)
    exact ((hrad.neg.mul measurable_const).mul
      ((innerSL ℝ v).continuous.measurable.comp (hplay.sub measurable_const)))
  have hstep_meas (ω : Ω) (b : Bool) : ∀ t, Measurable (step (ω, b) t) := fun t ↦
    (hstep_joint t).comp (measurable_const.prodMk measurable_id)
  let obs : Ω → Bool → (Fin T → ℝ) → Fin T → ℝ := fun ω b ξ ↦
    causalTraj (step (ω, b)) T ξ
  let act : Ω → Bool → (Fin T → ℝ) → ℕ → EuclideanSpace ℝ (Fin d) := fun ω b ξ t ↦
    if ht : t < T then alg.play t ω (fun i : Fin t ↦ obs ω b ξ ⟨i.val, lt_trans i.isLt ht⟩)
    else 0
  refine ⟨obs, act, ?_, ?_, ?_, ?_⟩
  · intro ω b ξ t ht
    change causalTraj (step (ω, b)) T ξ ⟨t, ht⟩ = _
    rw [causalTraj_apply T ξ ht]
    simp [loss, linearGaussianLoss, step, act, obs, ht]
  · intro ω b ξ t ht
    simp [act, ht]
  · intro ω b ξ t
    by_cases ht : t < T
    · simp [act, ht, alg.play_mem]
    · simp [act, ht, dom.zero_mem]
  · let P_env : Measure (Bool × (Fin T → ℝ)) := rademacherBool.prod (noiseLaw T σSq)
    let P_joint : Measure (Ω × Bool × (Fin T → ℝ)) := P_alg.prod P_env
    have hP_env_prob : IsProbabilityMeasure P_env :=
      Measure.prod.instIsProbabilityMeasure _ _
    have hP_joint_prob : IsProbabilityMeasure P_joint :=
      Measure.prod.instIsProbabilityMeasure _ _
    have h_obs_joint : Measurable (fun p : Ω × Bool × (Fin T → ℝ) ↦ obs p.1 p.2.1 p.2.2) := by
      have hm := measurable_causalTraj_joint step hstep_joint T
      exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    let R : Ω × Bool × (Fin T → ℝ) → ℝ := fun p ↦
      worstStaticRegret dom.X (fun t ↦ (loss p.2.1 p.2.2 t).fn) (act p.1 p.2.1 p.2.2) T
    have hR_eq (p : Ω × Bool × (Fin T → ℝ)) :
        R p = (ε * dom.D * (T : ℝ)) / 2 - radSign p.2.1 * ε *
          ∑ t : Fin T, ⟪v, alg.play t.val p.1
            (fun i : Fin t.val ↦ obs p.1 p.2.1 p.2.2 ⟨i.val, lt_trans i.isLt t.isLt⟩) - x₀⟫_ℝ := by
      rw [show R p = _ from worstStaticRegret_linearGaussianLoss dom hL.le hβ v x₀ xp xm hv_norm
        hxp_mem hxm_mem hxp_in hxm_in hbound ε hε0.le hεL p.2.1 p.2.2 (act p.1 p.2.1 p.2.2)]
      congr 2
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [act, t.isLt]
    have hR_meas : Measurable R := by
      let R' : Ω × Bool × (Fin T → ℝ) → ℝ := fun p ↦
        (ε * dom.D * (T : ℝ)) / 2 - radSign p.2.1 * ε *
          ∑ t : Fin T, ⟪v, alg.play t.val p.1
            (fun i : Fin t.val ↦ obs p.1 p.2.1 p.2.2 ⟨i.val, lt_trans i.isLt t.isLt⟩) - x₀⟫_ℝ
      have hrad : Measurable (fun p : Ω × Bool × (Fin T → ℝ) ↦ radSign p.2.1) :=
        (Measurable.of_discrete (f := radSign)).comp (measurable_fst.comp measurable_snd)
      have hsum : Measurable (fun p : Ω × Bool × (Fin T → ℝ) ↦
          ∑ t : Fin T, ⟪v, alg.play t.val p.1
            (fun i : Fin t.val ↦ obs p.1 p.2.1 p.2.2 ⟨i.val, lt_trans i.isLt t.isLt⟩) -
              x₀⟫_ℝ) := by
        refine Finset.measurable_sum _ fun t _ ↦ ?_
        have hhist : Measurable (fun p : Ω × Bool × (Fin T → ℝ) ↦
            fun i : Fin t.val ↦ obs p.1 p.2.1 p.2.2 ⟨i.val, lt_trans i.isLt t.isLt⟩) := by
          rw [measurable_pi_iff]
          intro i
          exact (measurable_pi_apply ⟨i.val, lt_trans i.isLt t.isLt⟩).comp h_obs_joint
        have hplay : Measurable (fun p : Ω × Bool × (Fin T → ℝ) ↦
            alg.play t.val p.1
              (fun i : Fin t.val ↦ obs p.1 p.2.1 p.2.2 ⟨i.val, lt_trans i.isLt t.isLt⟩)) :=
          (alg.measurable_play t.val).comp (measurable_fst.prodMk hhist)
        exact (innerSL ℝ v).continuous.measurable.comp (hplay.sub measurable_const)
      have hR'_meas : Measurable R' :=
        measurable_const.sub ((hrad.mul measurable_const).mul hsum)
      have hRR' : R = R' := funext hR_eq
      rwa [hRR']
    have hR_bdd (p : Ω × Bool × (Fin T → ℝ)) : ‖R p‖ ≤ ε * dom.D * (T : ℝ) := by
      rw [hR_eq p]
      have hsum_abs : |∑ t : Fin T, ⟪v, alg.play t.val p.1
          (fun i : Fin t.val ↦ obs p.1 p.2.1 p.2.2 ⟨i.val, lt_trans i.isLt t.isLt⟩) -
            x₀⟫_ℝ| ≤ (T : ℝ) * (dom.D / 2) := by
        calc |∑ t : Fin T, _| ≤ ∑ t : Fin T, |⟪v, alg.play t.val p.1 _ - x₀⟫_ℝ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin T, dom.D / 2 :=
              Finset.sum_le_sum fun t _ ↦ hbound _ (alg.play_mem t.val _ _)
          _ = (T : ℝ) * (dom.D / 2) := by simp
      have hrad_abs : |radSign p.2.1| = 1 := by cases p.2.1 <;> simp [radSign]
      have hterm_abs : |radSign p.2.1 * ε * ∑ t : Fin T, ⟪v, alg.play t.val p.1
          (fun i : Fin t.val ↦ obs p.1 p.2.1 p.2.2 ⟨i.val, lt_trans i.isLt t.isLt⟩) -
            x₀⟫_ℝ| ≤ (ε * dom.D * (T : ℝ)) / 2 := by
        rw [abs_mul, abs_mul, hrad_abs, one_mul, abs_of_nonneg hε0.le]
        calc ε * |∑ t : Fin T, _| ≤ ε * ((T : ℝ) * (dom.D / 2)) :=
              mul_le_mul_of_nonneg_left hsum_abs hε0.le
          _ = (ε * dom.D * (T : ℝ)) / 2 := by ring
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have hR_int : Integrable R P_joint :=
      Integrable.of_bound hR_meas.aestronglyMeasurable (ε * dom.D * (T : ℝ))
        (ae_of_all _ hR_bdd)
    have h_per_omega (ω : Ω) :
        (3 / 16 : ℝ) * σ * √(T : ℝ) ≤
          ∫ q : Bool × (Fin T → ℝ), R (ω, q.1, q.2) ∂P_env := by
      let zSum : (Fin T → ℝ) → ℝ := fun y ↦
        ∑ t : Fin T, ⟪v, alg.play t.val ω
          (fun i : Fin t.val ↦ y ⟨i.val, lt_trans i.isLt t.isLt⟩) - x₀⟫_ℝ
      have hzSum_meas : Measurable zSum := by
        refine Finset.measurable_sum _ fun t _ ↦ ?_
        have hhist : Measurable (fun y : Fin T → ℝ ↦
            fun i : Fin t.val ↦ y ⟨i.val, lt_trans i.isLt t.isLt⟩) := by
          rw [measurable_pi_iff]
          intro i
          exact measurable_pi_apply (⟨i.val, lt_trans i.isLt t.isLt⟩ : Fin T)
        exact (innerSL ℝ v).continuous.measurable.comp
          (((alg.measurable_play t.val).comp (measurable_const.prodMk hhist)).sub
            measurable_const)
      have hzSum_bdd (y : Fin T → ℝ) : |zSum y| ≤ dom.D * (T : ℝ) / 2 := by
        calc |zSum y| ≤ ∑ t : Fin T, |⟪v, alg.play t.val ω _ - x₀⟫_ℝ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin T, dom.D / 2 :=
              Finset.sum_le_sum fun t _ ↦ hbound _ (alg.play_mem t.val _ _)
          _ = dom.D * (T : ℝ) / 2 := by simp; ring
      let P_plus : Measure (Fin T → ℝ) := (noiseLaw T σSq).map (causalTraj (step (ω, true)) T)
      let P_minus : Measure (Fin T → ℝ) := (noiseLaw T σSq).map (causalTraj (step (ω, false)) T)
      have hP_plus : IsProbabilityMeasure P_plus :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_causalTraj (hstep_meas ω true) T).aemeasurable).mpr inferInstance
      have hP_minus : IsProbabilityMeasure P_minus :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_causalTraj (hstep_meas ω false) T).aemeasurable).mpr inferInstance
      have hstep_diff (t : ℕ) (y : Fin t → ℝ) :
          |step (ω, true) t y - step (ω, false) t y| ≤ ε * dom.D := by
        have hsub : step (ω, true) t y - step (ω, false) t y =
            -(2 * ε) * ⟪v, alg.play t ω y - x₀⟫_ℝ := by
          simp [step, radSign]; ring
        rw [hsub, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        calc (2 * ε) * |⟪v, alg.play t ω y - x₀⟫_ℝ| ≤ (2 * ε) * (dom.D / 2) :=
              mul_le_mul_of_nonneg_left (hbound _ (alg.play_mem t ω y)) (by positivity)
          _ = ε * dom.D := by ring
      have hkl : klDiv P_plus P_minus ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
        have hkl_raw := klDiv_map_causalTraj_le (hstep_meas ω true) (hstep_meas ω false)
          hstep_diff hσSq_ne T
        refine hkl_raw.trans_eq ?_
        congr 1
        have hσSq_val : (σSq : ℝ) = σ ^ 2 := rfl
        have hsqrt_sq : √(T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
        dsimp [ε]
        rw [hσSq_val]
        field_simp [hD.ne', hsqrtT.ne', hσ.ne']
        rw [hsqrt_sq]
        ring
      have hkl_ne_top : klDiv P_plus P_minus ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
      have hkl_toReal : (klDiv P_plus P_minus).toReal ≤ 1 / 8 :=
        (ENNReal.toReal_le_of_le_ofReal (by norm_num) hkl)
      have htv : probTvDist P_plus P_minus ≤ 1 / 4 := by
        have hp := pinsker_probTvDist P_plus P_minus hkl_ne_top
        have hsq : √((klDiv P_plus P_minus).toReal / 2) ≤ 1 / 4 := by
          calc √((klDiv P_plus P_minus).toReal / 2)
              ≤ √((1 / 8 : ℝ) / 2) := Real.sqrt_le_sqrt (by linarith)
            _ = √((1 / 4 : ℝ) ^ 2) := by norm_num
            _ = 1 / 4 := Real.sqrt_sq (by norm_num)
        exact hp.trans hsq
      have htv_diff : |∫ y, zSum y ∂P_plus - ∫ y, zSum y ∂P_minus| ≤ dom.D * (T : ℝ) / 4 := by
        have htv_b := abs_integral_sub_integral_le_two_mul_probTvDist P_plus P_minus hzSum_meas
          (by positivity : (0 : ℝ) ≤ dom.D * (T : ℝ) / 2)
          (ae_of_all _ hzSum_bdd) (ae_of_all _ hzSum_bdd)
        calc |∫ y, zSum y ∂P_plus - ∫ y, zSum y ∂P_minus|
            ≤ 2 * (dom.D * (T : ℝ) / 2) * probTvDist P_plus P_minus := htv_b
          _ ≤ 2 * (dom.D * (T : ℝ) / 2) * (1 / 4) :=
              mul_le_mul_of_nonneg_left htv (by positivity)
          _ = dom.D * (T : ℝ) / 4 := by ring
      have hRq_int : Integrable (fun q : Bool × (Fin T → ℝ) ↦ R (ω, q.1, q.2)) P_env :=
        Integrable.of_bound
          ((hR_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          (ε * dom.D * (T : ℝ)) (ae_of_all _ fun q ↦ hR_bdd (ω, q.1, q.2))
      have h_b_eval (b : Bool) :
          ∫ ξ : Fin T → ℝ, R (ω, b, ξ) ∂(noiseLaw T σSq) =
            (ε * dom.D * (T : ℝ)) / 2 - radSign b * ε *
              ∫ y, zSum y ∂((noiseLaw T σSq).map (causalTraj (step (ω, b)) T)) := by
        have hprob_b : IsProbabilityMeasure
            ((noiseLaw T σSq).map (causalTraj (step (ω, b)) T)) :=
          (Measure.isProbabilityMeasure_map_iff
            (measurable_causalTraj (hstep_meas ω b) T).aemeasurable).mpr inferInstance
        have hint_z : Integrable zSum ((noiseLaw T σSq).map (causalTraj (step (ω, b)) T)) :=
          Integrable.of_bound hzSum_meas.aestronglyMeasurable (dom.D * (T : ℝ) / 2)
            (ae_of_all _ hzSum_bdd)
        have hmap_z : ∫ ξ : Fin T → ℝ, zSum (obs ω b ξ) ∂(noiseLaw T σSq) =
            ∫ y, zSum y ∂((noiseLaw T σSq).map (causalTraj (step (ω, b)) T)) :=
          (integral_map (measurable_causalTraj (hstep_meas ω b) T).aemeasurable
            hzSum_meas.aestronglyMeasurable).symm
        have hint_obs :
            Integrable (fun ξ ↦ radSign b * ε * zSum (obs ω b ξ)) (noiseLaw T σSq) :=
          (hint_z.comp_measurable (measurable_causalTraj (hstep_meas ω b) T)).const_mul
            (radSign b * ε)
        have hz_mul : ∫ ξ : Fin T → ℝ, radSign b * ε * zSum (obs ω b ξ) ∂(noiseLaw T σSq) =
            radSign b * ε * ∫ ξ : Fin T → ℝ, zSum (obs ω b ξ) ∂(noiseLaw T σSq) :=
          integral_const_mul (radSign b * ε) (fun ξ ↦ zSum (obs ω b ξ))
        have hfun : (fun ξ : Fin T → ℝ ↦ R (ω, b, ξ)) =
            fun ξ ↦ (ε * dom.D * (T : ℝ)) / 2 - radSign b * ε * zSum (obs ω b ξ) := by
          ext ξ; exact hR_eq (ω, b, ξ)
        rw [hfun, integral_sub (integrable_const _) hint_obs,
          integral_const, probReal_univ, smul_eq_mul, one_mul, hz_mul, hmap_z]
      rw [integral_prod _ hRq_int]
      simp_rw [h_b_eval, integral_rademacherBool]
      change (3 / 16 : ℝ) * σ * √(T : ℝ) ≤
        (1 / 2 : ℝ) * ((ε * dom.D * (T : ℝ)) / 2 - 1 * ε * ∫ y, zSum y ∂P_plus) +
        (1 / 2 : ℝ) * ((ε * dom.D * (T : ℝ)) / 2 - (-1) * ε * ∫ y, zSum y ∂P_minus)
      have hmain : (3 / 8 : ℝ) * ε * dom.D * (T : ℝ) ≤
          (1 / 2 : ℝ) * ((ε * dom.D * (T : ℝ)) / 2 - 1 * ε * ∫ y, zSum y ∂P_plus) +
          (1 / 2 : ℝ) * ((ε * dom.D * (T : ℝ)) / 2 - (-1) * ε * ∫ y, zSum y ∂P_minus) := by
        have hdiff_le := (abs_le.mp htv_diff).2
        nlinarith [hε0.le]
      have h_id : (3 / 8 : ℝ) * ε * dom.D * (T : ℝ) = (3 / 16 : ℝ) * σ * √(T : ℝ) := by
        dsimp [ε]
        have hsq : √(T : ℝ) * √(T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hTpos.le
        calc (3 / 8 : ℝ) * (σ / (2 * dom.D * √(T : ℝ))) * dom.D * (T : ℝ)
            = (3 / 16 : ℝ) * σ * ((T : ℝ) / √(T : ℝ)) * (dom.D / dom.D) := by ring
          _ = (3 / 16 : ℝ) * σ * ((√(T : ℝ) * √(T : ℝ)) / √(T : ℝ)) * 1 := by
              rw [hsq, div_self hD.ne']
          _ = (3 / 16 : ℝ) * σ * √(T : ℝ) := by
              rw [mul_div_cancel_right₀ _ hsqrtT.ne', mul_one]
      exact h_id ▸ hmain
    rw [integral_prod _ hR_int]
    have hconst : (3 / 16 : ℝ) * σ * √(T : ℝ) =
        ∫ _ : Ω, (3 / 16 : ℝ) * σ * √(T : ℝ) ∂P_alg := by
      simp
    rw [hconst]
    exact integral_mono (integrable_const _) (hR_int.integral_prod_left) h_per_omega

/-- **Theorem (`thm:single_point_barrier`)**: for any convex compact well-rounded domain
`dom : BcoDomain d` (`1 ≤ d`), `T ≥ 1`, `L > 0`, `β ≥ 0`, `σ > 0` with `σ ≤ 2 * L * dom.D * √T`,
and any causal randomized single-point algorithm `(Ω, P_alg, alg)` with optimistic prediction,
there exists a random environment `(loss, obs, act)` of convex, `L`-Lipschitz, `β`-smooth losses
whose expected static regret is at least `(3 / 16) * σ * √T`. -/
theorem thm_single_point_barrier {d T : ℕ} [NeZero d] (hT : 1 ≤ T) (dom : BcoDomain d)
    {L β σ : ℝ} (hL : 0 < L) (hβ : 0 ≤ β) (hσ : 0 < σ)
    (hσ_le : σ ≤ 2 * L * dom.D * √(T : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P_alg : Measure Ω) [IsProbabilityMeasure P_alg]
    (alg : SinglePointAlgorithm d T dom.X L Ω) :
    ∃ (loss : Bool → (Fin T → ℝ) → ℕ → SmoothConvexLoss dom.X L β)
      (obs : Ω → Bool → (Fin T → ℝ) → Fin T → ℝ)
      (act : Ω → Bool → (Fin T → ℝ) → ℕ → EuclideanSpace ℝ (Fin d)),
      (∀ ω b ξ t (ht : t < T), obs ω b ξ ⟨t, ht⟩ = (loss b ξ t).fn (act ω b ξ t)) ∧
      (∀ ω b ξ t (ht : t < T),
        act ω b ξ t = alg.play t ω (fun i : Fin t ↦ obs ω b ξ ⟨i.val, lt_trans i.isLt ht⟩)) ∧
      (∀ ω b ξ t, act ω b ξ t ∈ dom.X) ∧
      (3 / 16 : ℝ) * σ * √(T : ℝ) ≤
        ∫ p : Ω × Bool × (Fin T → ℝ),
          worstStaticRegret dom.X (fun t ↦ (loss p.2.1 p.2.2 t).fn) (act p.1 p.2.1 p.2.2) T
            ∂(P_alg.prod (rademacherBool.prod (noiseLaw T ⟨σ ^ 2, sq_nonneg σ⟩))) := by
  obtain ⟨loss, hloss⟩ := thm_single_point_barrier_universal hT dom hL hβ hσ hσ_le
  obtain ⟨obs, act, hobs, hact, hmem, hreg⟩ := hloss P_alg alg
  exact ⟨loss, obs, act, hobs, hact, hmem, hreg⟩

/-- Cumulative gradient prediction error `S_T` in the single-point barrier hard environment when
predicting `m_t = 0`: `S_T = σ ^ 2 / (4 * dom.D ^ 2)` deterministically (`O(1)` in `T`). -/
theorem singlePointBarrier_predErrorSum_zero {d T : ℕ} [NeZero d] (hT : 1 ≤ T)
    (dom : BcoDomain d) {σ : ℝ} (xp xm : EuclideanSpace ℝ (Fin d)) (hdiam : ‖xp - xm‖ = dom.D)
    (b : Bool) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    let v : EuclideanSpace ℝ (Fin d) := (dom.D)⁻¹ • (xp - xm)
    let ε : ℝ := σ / (2 * dom.D * √(T : ℝ))
    let grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun _ _ ↦ (-radSign b * ε) • v
    predErrorSum grad x (fun _ ↦ 0) T = σ ^ 2 / (4 * dom.D ^ 2) := by
  intro v ε grad
  have hD : 0 < dom.D := dom.D_pos
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrtT : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hTpos
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), hdiam, inv_mul_cancel₀ hD.ne']
  have hrad_sq : radSign b ^ 2 = 1 := by cases b <;> simp [radSign]
  have hpred_eq :
      predErrorSum grad x (fun _ ↦ 0) T = ∑ t ∈ Finset.range T, ‖grad t (x t) - 0‖ ^ 2 :=
    rfl
  rw [hpred_eq]
  have hterm (t : ℕ) : ‖grad t (x t) - (0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      σ ^ 2 / (4 * dom.D ^ 2 * (T : ℝ)) := by
    simp only [sub_zero, grad, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs, mul_pow,
      neg_sq, hrad_sq, one_mul]
    dsimp [ε]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hTpos.le]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hTpos.ne', hD.ne']

/-- Concrete non-degenerate randomized history-dependent witness of `SinglePointAlgorithm` on
`unitBallDomain 2` with `Ω := Bool`, playing a non-zero point depending on both internal
randomness `ω : Bool` and the feedback history `h : Fin t → ℝ`, and producing a non-zero
prediction. -/
def nonZeroSinglePointAlgorithm :
    SinglePointAlgorithm 2 2 (unitBallDomain 2).X 1 Bool where
  play t ω h :=
    let s : ℝ := ∑ i : Fin t, h i
    ((1 / 4 : ℝ) * radSign ω + (1 / 4 : ℝ) * (s / (1 + |s|))) •
      EuclideanSpace.single 0 (1 : ℝ)
  pred _ ω _ := ((1 / 2 : ℝ) * radSign ω) • EuclideanSpace.single 1 (1 : ℝ)
  play_mem t ω h := by
    change _ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      PiLp.norm_single, norm_one, mul_one]
    set s : ℝ := ∑ i : Fin t, h i
    have hrad : |radSign ω| = 1 := by cases ω <;> simp [radSign]
    have hfrac : |s / (1 + |s|)| ≤ 1 := by
      have hden : (0 : ℝ) < 1 + |s| := by positivity
      rw [abs_div, abs_of_pos hden, div_le_one hden]
      linarith [abs_nonneg s]
    calc |(1 / 4 : ℝ) * radSign ω + (1 / 4 : ℝ) * (s / (1 + |s|))|
        ≤ |(1 / 4 : ℝ) * radSign ω| + |(1 / 4 : ℝ) * (s / (1 + |s|))| := abs_add_le _ _
      _ = (1 / 4 : ℝ) * |radSign ω| + (1 / 4 : ℝ) * |s / (1 + |s|)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      _ ≤ 1 / 4 * 1 + 1 / 4 * 1 := by rw [hrad]; linarith
      _ ≤ 1 := by norm_num
  measurable_play t := by
    have hrad : Measurable (fun p : Bool × (Fin t → ℝ) ↦ radSign p.1) :=
      (Measurable.of_discrete (f := radSign)).comp measurable_fst
    have hsum : Measurable (fun p : Bool × (Fin t → ℝ) ↦ ∑ i : Fin t, p.2 i) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd
    have hfrac : Measurable (fun p : Bool × (Fin t → ℝ) ↦
        (∑ i : Fin t, p.2 i) / (1 + |∑ i : Fin t, p.2 i|)) :=
      hsum.div (measurable_const.add (continuous_abs.measurable.comp hsum))
    exact ((measurable_const.mul hrad).add (measurable_const.mul hfrac)).smul measurable_const
  measurable_pred _ :=
    (measurable_const.mul ((Measurable.of_discrete (f := radSign)).comp measurable_fst)).smul
      measurable_const

/-- Intended-domain non-vacuity witness for `thm_single_point_barrier` (and
`thm_single_point_barrier_universal`): on `unitBallDomain 2` (`D = 2`), `T = 2`, `L = 1`, `β = 1`,
`σ = 1`, with randomized exogenous space `Ω = Bool` under `rademacherBool` and the non-zero
history-dependent learner `nonZeroSinglePointAlgorithm`, all hypotheses hold jointly and there
exists a single-point environment whose expected unclamped `worstStaticRegret` is at least
`(3 / 16) * √2`. -/
theorem single_point_barrier_nonvacuity :
    let dom := unitBallDomain 2
    let alg := nonZeroSinglePointAlgorithm
    ∃ (loss : Bool → (Fin 2 → ℝ) → ℕ → SmoothConvexLoss dom.X 1 1)
      (obs : Bool → Bool → (Fin 2 → ℝ) → Fin 2 → ℝ)
      (act : Bool → Bool → (Fin 2 → ℝ) → ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ ω b ξ t (ht : t < 2), obs ω b ξ ⟨t, ht⟩ = (loss b ξ t).fn (act ω b ξ t)) ∧
      (∀ ω b ξ t (ht : t < 2),
        act ω b ξ t = alg.play t ω (fun i : Fin t ↦ obs ω b ξ ⟨i.val, lt_trans i.isLt ht⟩)) ∧
      (∀ ω b ξ t, act ω b ξ t ∈ dom.X) ∧
      (3 / 16 : ℝ) * √2 ≤
        ∫ p : Bool × Bool × (Fin 2 → ℝ),
          worstStaticRegret dom.X (fun t ↦ (loss p.2.1 p.2.2 t).fn) (act p.1 p.2.1 p.2.2) 2
            ∂(rademacherBool.prod (rademacherBool.prod (noiseLaw 2 ⟨1 ^ 2, sq_nonneg 1⟩))) := by
  intro dom alg
  have hσ_le : (1 : ℝ) ≤ 2 * 1 * dom.D * √((2 : ℕ) : ℝ) := by
    have hD : dom.D = 2 := rfl
    have hsqrt : (1 : ℝ) ≤ √(2 : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [hD, Nat.cast_ofNat]
    linarith
  have hmain := thm_single_point_barrier (d := 2) (T := 2) (by decide) dom (L := 1) (β := 1)
    (σ := 1) zero_lt_one zero_le_one zero_lt_one hσ_le rademacherBool alg
  simpa only [mul_one, Nat.cast_ofNat] using hmain

end SinglePointBarrier

end Papers.arxiv_2605_22191

end
