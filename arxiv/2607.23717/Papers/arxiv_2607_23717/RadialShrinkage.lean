module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj Bhagwat, William E. Strawderman,
   Edward I. George, "Proper Bayes minimax multiple shrinkage estimation", arXiv:2607.23717,
   https://arxiv.org/abs/2607.23717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23717.SingleTargetShrinkage

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact

/-!
# Radial Shrinkage, Baranchik Representation, and Superharmonicity Criteria

This module formalizes the spherically symmetric / radial marginal specialization from Section 2
of Pankaj Bhagwat, William E. Strawderman, and Edward I. George,
"Proper Bayes minimax multiple shrinkage estimation" (`arXiv:2607.23717`):

- Radial (possibly re-centered) marginal densities `m(x) = f(‖x - θ₀‖²)` and their associated
  shrinkage functions `r(t) = -2 f'(t) t / f(t)` (with `r(0) = 0`).
- Baranchik's estimator `x - (r(‖x - θ₀‖²) / ‖x - θ₀‖²) • (x - θ₀)`, its coincidence with the
  James–Stein estimator when `r(t) ≡ d - 2` and `θ₀ = 0`, and Brown's posterior mean equivalence.
- Exact radial Laplacian, Stein unbiased risk difference estimate (SURE), and two-center
  cross-gradient identities expressed in terms of `r(t)` and `r'(t)` (both away from `θ₀` and
  at the center `x = θ₀`).
- Baranchik's square-root superharmonicity and superharmonicity minimax criteria and global
  single-target minimaxity for bounded `r`.

## Main declarations

- `Papers.arxiv_2607_23717.radialMarginal`,
  `Papers.arxiv_2607_23717.radialShrinkageFun`,
  `Papers.arxiv_2607_23717.baranchikEstimator`:
  radial marginal density, shrinkage function `r(t)`, and Baranchik shrinkage estimator.
- `Papers.arxiv_2607_23717.baranchikEstimator_const_eq_jamesSteinEstimator`,
  `Papers.arxiv_2607_23717.gradient_radialMarginal`,
  `Papers.arxiv_2607_23717.brownEstimator_radialMarginal_eq`,
  `Papers.arxiv_2607_23717.brownEstimator_radialMarginal_eq_baranchikEstimator`:
  James–Stein special case, radial gradient formula, and Brown–Baranchik equivalence.
- `Papers.arxiv_2607_23717.laplacian_radialMarginal_eq_deriv`,
  `Papers.arxiv_2607_23717.laplacian_radialMarginal_eq_shrinkage`,
  `Papers.arxiv_2607_23717.steinRiskDiffEstimate_radialMarginal_eq_shrinkage`,
  `Papers.arxiv_2607_23717.two_mul_laplacian_div_sub_inner_gradient_radialMarginal`:
  radial Laplacian, SURE, and two-center cross-gradient identities.
- `Papers.arxiv_2607_23717.laplacian_sqrt_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos`,
  `Papers.arxiv_2607_23717.laplacian_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos`,
  `Papers.arxiv_2607_23717.exists_bound_norm_gradient_div_radialMarginal`,
  `Papers.arxiv_2607_23717.isMinimaxEstimator_baranchikEstimator_of_radialMarginal`:
  square-root superharmonicity and superharmonicity criteria and global single-target minimaxity.

## Source correspondence

Corresponds to Section 2 (radial marginals, Baranchik representation, and SURE bounds) of
`arXiv:2607.23717`:
- Eq. : `radialMarginal`, `gradient_radialMarginal`,
  `brownEstimator_radialMarginal_eq`.
- Eqs. , , and :
  `radialShrinkageFun`, `baranchikEstimator`, `baranchikEstimator_const_eq_jamesSteinEstimator`,
  `radialShrinkageFun_nonneg_of_deriv_nonpos`,
  `brownEstimator_radialMarginal_eq_baranchikEstimator`.
- Eq.  and Lemma :
  `steinRiskDiffEstimate_radialMarginal_eq_shrinkage`,
  `laplacian_sqrt_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos`,
  `laplacian_sqrt_radialMarginal_zero_nonpos_and_steinRiskDiffEstimate_nonpos`.
- Lemma  and Section 2 minimaxity conclusion:
  `laplacian_radialMarginal_eq_shrinkage`,
  `laplacian_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos`,
  `laplacian_radialMarginal_zero_nonpos_and_steinRiskDiffEstimate_nonpos`,
  `exists_bound_norm_gradient_div_radialMarginal`,
  `isMinimaxEstimator_brownEstimator_of_radialMarginal`,
  `isMinimaxEstimator_baranchikEstimator_of_radialMarginal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped Topology RealInnerProductSpace Gradient Laplacian

namespace Papers.arxiv_2607_23717

/-! ### 1. Radial Marginals, Shrinkage Function, and Baranchik Representation -/

/-- Radial (possibly re-centered) marginal density `m(x) = f(‖x - θ₀‖²)` associated with a scalar
profile `f : ℝ → ℝ` and shrinkage target `θ₀ : EuclideanSpace ℝ (Fin d)`. -/
def radialMarginal {d : ℕ} (f : ℝ → ℝ) (θ₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (‖x - θ₀‖ ^ 2)

/-- Definitional unfolding of `radialMarginal`. -/
lemma radialMarginal_def {d : ℕ} (f : ℝ → ℝ) (θ₀ x : EuclideanSpace ℝ (Fin d)) :
    radialMarginal f θ₀ x = f (‖x - θ₀‖ ^ 2) := rfl

/-- Evaluation of `radialMarginal f θ₀` at `x`. -/
@[simp, grind =]
lemma radialMarginal_apply {d : ℕ} (f : ℝ → ℝ) (θ₀ x : EuclideanSpace ℝ (Fin d)) :
    radialMarginal f θ₀ x = f (‖x - θ₀‖ ^ 2) := rfl

/-- Origin-centered radial marginal density `x ↦ f(‖x‖²)`. -/
lemma radialMarginal_zero_target {d : ℕ} (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialMarginal f (0 : EuclideanSpace ℝ (Fin d)) x = f (‖x‖ ^ 2) := by
  simp

/-- Value of `radialMarginal f θ₀` at the target center `θ₀`. -/
lemma radialMarginal_self {d : ℕ} (f : ℝ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    radialMarginal f θ₀ θ₀ = f 0 := by
  simp

/-- Smoothness transfer: if `f` is `C^n`, then `radialMarginal f θ₀` is `C^n`. -/
lemma contDiff_radialMarginal {d : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (radialMarginal f θ₀) :=
  hf.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)

/-- Positivity of `radialMarginal f θ₀` at all points when `f` is positive on `[0, ∞)`. -/
lemma radialMarginal_pos {d : ℕ} {f : ℝ → ℝ} (hf : ∀ t ≥ 0, 0 < f t)
    (θ₀ x : EuclideanSpace ℝ (Fin d)) : 0 < radialMarginal f θ₀ x :=
  hf _ (sq_nonneg _)

/-- Shrinkage function `r(t) = -2 f'(t) t / f(t)` associated with a radial profile `f : ℝ → ℝ`. -/
def radialShrinkageFun (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -2 * deriv f t * t / f t

/-- Definitional unfolding of `radialShrinkageFun`. -/
lemma radialShrinkageFun_def (f : ℝ → ℝ) (t : ℝ) :
    radialShrinkageFun f t = -2 * deriv f t * t / f t := rfl

/-- Evaluation of `radialShrinkageFun` at `t`. -/
@[simp, grind =]
lemma radialShrinkageFun_apply (f : ℝ → ℝ) (t : ℝ) :
    radialShrinkageFun f t = -2 * deriv f t * t / f t := rfl

/-- At `t = 0`, `radialShrinkageFun f 0 = 0`. -/
lemma radialShrinkageFun_zero (f : ℝ → ℝ) : radialShrinkageFun f 0 = 0 := by
  simp

/-- Away from `t = 0`, `r(t) / t = -2 f'(t) / f(t)`. -/
lemma radialShrinkageFun_div_eq {f : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0) :
    radialShrinkageFun f t / t = -2 * deriv f t / f t := by
  rw [radialShrinkageFun_def]
  field_simp [ht]

/-- Expression for `f'(t)` in terms of `r(t)` and `f(t)` for `t ≠ 0` and `f(t) ≠ 0`. -/
lemma deriv_eq_neg_half_mul_radialShrinkageFun {f : ℝ → ℝ} {t : ℝ}
    (ht : t ≠ 0) (hf : f t ≠ 0) :
    deriv f t = -(1 / 2) * (radialShrinkageFun f t * f t / t) := by
  rw [radialShrinkageFun_def]
  field_simp [ht, hf]

/-- Nonnegativity of `r(t)` whenever `t ≥ 0`, `f(t) > 0`, and `f'(t) ≤ 0`. -/
lemma radialShrinkageFun_nonneg_of_deriv_nonpos {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf_pos : 0 < f t) (hf' : deriv f t ≤ 0) :
    0 ≤ radialShrinkageFun f t := by
  rw [radialShrinkageFun_def]
  have hneg : 0 ≤ -deriv f t := neg_nonneg.2 hf'
  have hnum : 0 ≤ -2 * deriv f t * t := by nlinarith
  exact div_nonneg hnum hf_pos.le

/-- Global `C¹` regularity of `radialShrinkageFun f` when `f` is `C²` and strictly positive. -/
lemma contDiff_radialShrinkageFun {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t, 0 < f t) :
    ContDiff ℝ 1 (radialShrinkageFun f) := by
  have h1 : ContDiff ℝ 1 (fun t ↦ -2 * deriv f t * t) :=
    ((contDiff_const.mul (hf.deriv' (n := 1))).mul contDiff_id)
  exact h1.div (hf.of_le one_le_two) fun t ↦ (hf_pos t).ne'

/-- Derivative of `radialShrinkageFun f` at `0` when `f` is `C²` at `0` and `f 0 ≠ 0`. -/
theorem hasDerivAt_radialShrinkageFun_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hf0 : f 0 ≠ 0) :
    HasDerivAt (radialShrinkageFun f) (-2 * deriv f 0 / f 0) 0 := by
  have hf_diff : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have hf'_cont : ContinuousAt (deriv f) 0 :=
    (hf.derivWithin (m := 1) (by norm_num)).continuousAt
  have hg_cont : ContinuousAt (fun t ↦ -2 * deriv f t / f t) 0 :=
    (continuousAt_const.mul hf'_cont).div hf_diff.continuousAt hf0
  have h_slope :
      (fun t ↦ t⁻¹ * (radialShrinkageFun f t - radialShrinkageFun f 0)) =ᶠ[𝓝[≠] 0]
        fun t ↦ -2 * deriv f t / f t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [radialShrinkageFun_zero, sub_zero, radialShrinkageFun_def]
    field_simp [ht0]
  rw [hasDerivAt_iff_tendsto_slope]
  have h_eq : slope (radialShrinkageFun f) 0 =
      fun t ↦ t⁻¹ * (radialShrinkageFun f t - radialShrinkageFun f 0) := by
    ext t
    rw [slope_def_field, sub_zero, inv_mul_eq_div]
  rw [h_eq]
  exact hg_cont.continuousWithinAt.tendsto.congr' h_slope.symm

/-- Value of `deriv (radialShrinkageFun f) 0` when `f` is `C²` at `0` and `f 0 ≠ 0`. -/
lemma deriv_radialShrinkageFun_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 ≠ 0) :
    deriv (radialShrinkageFun f) 0 = -2 * deriv f 0 / f 0 :=
  (hasDerivAt_radialShrinkageFun_zero hf hf0).deriv

/-- Local `C¹` regularity of `radialShrinkageFun f` at `t` when `f` is `C²` at `t` and
`f t ≠ 0`. -/
lemma contDiffAt_radialShrinkageFun {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t)
    (hft : f t ≠ 0) : ContDiffAt ℝ 1 (radialShrinkageFun f) t := by
  have h1 : ContDiffAt ℝ 1 (fun u ↦ -2 * deriv f u * u) t :=
    (contDiffAt_const.mul (hf.derivWithin (m := 1) (by norm_num))).mul contDiffAt_id
  exact h1.div (hf.of_le one_le_two) hft

/-- Formula for `deriv (radialShrinkageFun f) t` when `f` is `C²` at `t` and `f t ≠ 0`. -/
lemma deriv_radialShrinkageFun_eq {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t)
    (hft : f t ≠ 0) :
    deriv (radialShrinkageFun f) t =
      -2 * ((deriv (deriv f) t * t + deriv f t) * f t - deriv f t * t * deriv f t) / f t ^ 2 := by
  have hf_d : HasDerivAt f (deriv f t) t := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hf'_d : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hnum : HasDerivAt (fun u ↦ -2 * deriv f u * u)
      (-2 * (deriv (deriv f) t * t + deriv f t)) t := by
    have hmul := (hf'_d.const_mul (-2)).mul (hasDerivAt_id t)
    refine hmul.congr_deriv ?_
    simp [id]; ring
  have hq := hnum.div hf_d hft
  refine hq.deriv.trans ?_
  field_simp [hft]; ring

/-- Baranchik shrinkage estimator `δ(x) = x - (r(‖x - θ₀‖²) / ‖x - θ₀‖²) • (x - θ₀)` shrinking
toward a prespecified target `θ₀`. -/
def baranchikEstimator {d : ℕ} (r : ℝ → ℝ) (θ₀ x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - (r (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) • (x - θ₀)

/-- Definitional unfolding of `baranchikEstimator`. -/
lemma baranchikEstimator_def {d : ℕ} (r : ℝ → ℝ) (θ₀ x : EuclideanSpace ℝ (Fin d)) :
    baranchikEstimator r θ₀ x = x - (r (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) • (x - θ₀) := rfl

/-- Evaluation of `baranchikEstimator` at `x`. -/
@[simp, grind =]
lemma baranchikEstimator_apply {d : ℕ} (r : ℝ → ℝ) (θ₀ x : EuclideanSpace ℝ (Fin d)) :
    baranchikEstimator r θ₀ x = x - (r (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) • (x - θ₀) := rfl

/-- At the target center `x = θ₀`, `baranchikEstimator r θ₀ θ₀ = θ₀`. -/
lemma baranchikEstimator_self {d : ℕ} (r : ℝ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    baranchikEstimator r θ₀ θ₀ = θ₀ := by
  simp

/-- When `r(t) ≡ d - 2` and `θ₀ = 0`, Baranchik's estimator reduces to the James–Stein
estimator. -/
theorem baranchikEstimator_const_eq_jamesSteinEstimator {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    baranchikEstimator (fun _ ↦ (d : ℝ) - 2) (0 : EuclideanSpace ℝ (Fin d)) x =
      PaperLib.ProbabilityTheory.jamesSteinEstimator x := by
  rw [baranchikEstimator_def, PaperLib.ProbabilityTheory.jamesSteinEstimator_eq_sub]
  simp [Fintype.card_fin]

/-- Exact gradient formula for a radial marginal density: if `f` is differentiable at
`‖x - θ₀‖²`, then `∇ (radialMarginal f θ₀) x = (2 * deriv f (‖x - θ₀‖²)) • (x - θ₀)`. -/
theorem gradient_radialMarginal {d : ℕ} {f : ℝ → ℝ} {θ₀ x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (‖x - θ₀‖ ^ 2)) :
    ∇ (radialMarginal f θ₀) x = (2 * deriv f (‖x - θ₀‖ ^ 2)) • (x - θ₀) := by
  have hcomp :
      HasGradientAt (f ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ₀‖ ^ 2)
        (deriv f (‖x - θ₀‖ ^ 2) • ((2 : ℝ) • (x - θ₀))) x :=
    HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ₀‖ ^ 2)
      hf.hasDerivAt (hasGradientAt_norm_sq_sub θ₀ x)
  change ∇ (f ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ₀‖ ^ 2) x = _
  rw [hcomp.gradient, smul_smul, mul_comm]

/-- Brown's posterior mean representation for a radial marginal: when `f` is differentiable at
`‖x - θ₀‖²`,
`brownEstimator (radialMarginal f θ₀) x = x + (2 f'(‖x - θ₀‖²) / f(‖x - θ₀‖²)) • (x - θ₀)`. -/
theorem brownEstimator_radialMarginal_eq {d : ℕ} {f : ℝ → ℝ} {θ₀ x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (‖x - θ₀‖ ^ 2)) :
    brownEstimator (radialMarginal f θ₀) x =
      x + (2 * deriv f (‖x - θ₀‖ ^ 2) / f (‖x - θ₀‖ ^ 2)) • (x - θ₀) := by
  rw [brownEstimator_def, gradient_radialMarginal hf, radialMarginal_apply, smul_smul,
    inv_mul_eq_div]

/-- Equivalence between Brown's representation and Baranchik's shrinkage form: when `f` is
differentiable at `‖x - θ₀‖²`,
`brownEstimator (radialMarginal f θ₀) x = baranchikEstimator (radialShrinkageFun f) θ₀ x`
at every `x`, including `x = θ₀`. -/
theorem brownEstimator_radialMarginal_eq_baranchikEstimator {d : ℕ} {f : ℝ → ℝ}
    {θ₀ x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f (‖x - θ₀‖ ^ 2)) :
    brownEstimator (radialMarginal f θ₀) x =
      baranchikEstimator (radialShrinkageFun f) θ₀ x := by
  rw [brownEstimator_radialMarginal_eq hf, baranchikEstimator_def]
  by_cases hx : x = θ₀
  · subst hx; simp
  · have ht : ‖x - θ₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
    rw [radialShrinkageFun_div_eq ht, neg_mul, neg_div, neg_smul, sub_neg_eq_add]

/-! ### 2. Exact Radial Laplacian, SURE, and Cross-Gradient Identities -/

private lemma contDiff_norm_sq_sub {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ₀‖ ^ 2) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

private lemma laplacian_norm_sq_sub {d : ℕ} (θ₀ x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ₀‖ ^ 2) x = 2 * (d : ℝ) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ₀‖ ^ 2) =
      fun y ↦ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (y + (-θ₀)) := by
    ext y; simp [sub_eq_add_neg]
  rw [hfun, laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (-θ₀)]
  simp [laplacian_norm_sq]

/-- Exact radial Laplacian formula in terms of `f'` and `f''`: for any `f` that is `C²` at
`‖x - θ₀‖²`, `Δ (radialMarginal f θ₀) x = 2 d f'(t) + 4 t f''(t)` where `t = ‖x - θ₀‖²`. -/
theorem laplacian_radialMarginal_eq_deriv {d : ℕ} {f : ℝ → ℝ}
    {θ₀ x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f (‖x - θ₀‖ ^ 2)) :
    Δ (radialMarginal f θ₀) x =
      2 * (d : ℝ) * deriv f (‖x - θ₀‖ ^ 2) +
        4 * ‖x - θ₀‖ ^ 2 * deriv (deriv f) (‖x - θ₀‖ ^ 2) := by
  have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ₀‖ ^ 2) x :=
    (contDiff_norm_sq_sub θ₀).contDiffAt
  have hcomp := ContDiffAt.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ₀‖ ^ 2)
    hf hq
  change Δ (f ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ₀‖ ^ 2) x = _
  rw [hcomp, gradient_norm_sq_sub, laplacian_norm_sq_sub, norm_smul]
  rw [Real.norm_of_nonneg zero_le_two, mul_pow]
  ring

/-- Second derivative `f''(t)` expressed in terms of `r(t)` and `r'(t)` away from `t = 0`. -/
lemma deriv_deriv_eq_radialShrinkageFun {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (ht : t ≠ 0) (hft : f t ≠ 0) :
    deriv (deriv f) t =
      -(1 / 2) * (-radialShrinkageFun f t * f t / t ^ 2 +
        deriv (radialShrinkageFun f) t * f t / t -
        (1 / 2) * (radialShrinkageFun f t ^ 2 * f t / t ^ 2)) := by
  rw [deriv_radialShrinkageFun_eq hf hft, radialShrinkageFun_def]
  field_simp [ht, hft]; ring

/-- Exact radial Laplacian formula in terms of `r = radialShrinkageFun f` away from `θ₀`:
for `x ≠ θ₀`, `ContDiffAt ℝ 2 f t`, and `f t ≠ 0` (`t = ‖x - θ₀‖²`),
`Δ (radialMarginal f θ₀) x = f t * (-((d : ℝ) - 2) * (r t / t) + r t ^ 2 / t - 2 * r'(t))`. -/
theorem laplacian_radialMarginal_eq_shrinkage {d : ℕ} {f : ℝ → ℝ}
    {θ₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ θ₀)
    (hf : ContDiffAt ℝ 2 f (‖x - θ₀‖ ^ 2)) (hft : f (‖x - θ₀‖ ^ 2) ≠ 0) :
    let t := ‖x - θ₀‖ ^ 2
    let r := radialShrinkageFun f
    Δ (radialMarginal f θ₀) x =
      f t * (-((d : ℝ) - 2) * (r t / t) + r t ^ 2 / t - 2 * deriv r t) := by
  intro t r
  have ht : t ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
  rw [laplacian_radialMarginal_eq_deriv hf,
    deriv_eq_neg_half_mul_radialShrinkageFun ht hft,
    deriv_deriv_eq_radialShrinkageFun hf ht hft]
  change 2 * (d : ℝ) * (-(1 / 2) * (r t * f t / t)) +
      4 * t * (-(1 / 2) * (-r t * f t / t ^ 2 + deriv r t * f t / t -
        (1 / 2) * (r t ^ 2 * f t / t ^ 2))) =
      f t * (-((d : ℝ) - 2) * (r t / t) + r t ^ 2 / t - 2 * deriv r t)
  field_simp [ht, hft]; ring

/-- Radial Laplacian at the target center `x = θ₀`:
`Δ (radialMarginal f θ₀) θ₀ = -(d : ℝ) * f 0 * deriv (radialShrinkageFun f) 0`. -/
theorem laplacian_radialMarginal_self {d : ℕ} {f : ℝ → ℝ} (θ₀ : EuclideanSpace ℝ (Fin d))
    (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 ≠ 0) :
    Δ (radialMarginal f θ₀) θ₀ = -(d : ℝ) * f 0 * deriv (radialShrinkageFun f) 0 := by
  have hf_at : ContDiffAt ℝ 2 f (‖θ₀ - θ₀‖ ^ 2) := by simpa using hf
  rw [laplacian_radialMarginal_eq_deriv hf_at]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, add_zero]
  rw [deriv_radialShrinkageFun_zero hf hf0]
  field_simp [hf0]

/-- Squared norm of the radial gradient divided by `m(x)²` away from `θ₀`. -/
lemma norm_gradient_div_radialMarginal_sq {d : ℕ} {f : ℝ → ℝ}
    {θ₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ θ₀)
    (hf : DifferentiableAt ℝ f (‖x - θ₀‖ ^ 2)) (hft : f (‖x - θ₀‖ ^ 2) ≠ 0) :
    ‖∇ (radialMarginal f θ₀) x‖ ^ 2 / (radialMarginal f θ₀ x) ^ 2 =
      radialShrinkageFun f (‖x - θ₀‖ ^ 2) ^ 2 / ‖x - θ₀‖ ^ 2 := by
  have hx_norm : ‖x - θ₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  rw [gradient_radialMarginal hf, radialMarginal_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, deriv_eq_neg_half_mul_radialShrinkageFun (pow_ne_zero 2 hx_norm) hft]
  field_simp [hx_norm, hft]

/-- **Stein's unbiased risk difference estimate for radial marginals**: for `x ≠ θ₀`,
`ContDiffAt ℝ 2 f t`, and `f t ≠ 0` (`t = ‖x - θ₀‖²`),
`steinRiskDiffEstimate (radialMarginal f θ₀) x = r t ^ 2 / t - 2 * (d - 2) * (r t / t) - 4 r'(t)`.
-/
theorem steinRiskDiffEstimate_radialMarginal_eq_shrinkage {d : ℕ} {f : ℝ → ℝ}
    {θ₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ θ₀)
    (hf : ContDiffAt ℝ 2 f (‖x - θ₀‖ ^ 2)) (hft : f (‖x - θ₀‖ ^ 2) ≠ 0) :
    let t := ‖x - θ₀‖ ^ 2
    let r := radialShrinkageFun f
    steinRiskDiffEstimate (radialMarginal f θ₀) x =
      r t ^ 2 / t - 2 * ((d : ℝ) - 2) * (r t / t) - 4 * deriv r t := by
  intro t r
  have ht : t ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
  rw [steinRiskDiffEstimate_def, laplacian_radialMarginal_eq_shrinkage hx hf hft,
    norm_gradient_div_radialMarginal_sq hx (hf.differentiableAt (by norm_num)) hft,
    radialMarginal_apply]
  change 2 * (f t * (-((d : ℝ) - 2) * (r t / t) + r t ^ 2 / t - 2 * deriv r t)) / f t -
      r t ^ 2 / t = r t ^ 2 / t - 2 * ((d : ℝ) - 2) * (r t / t) - 4 * deriv r t
  have hft' : f t ≠ 0 := hft
  field_simp [hft', ht]; ring

/-- Value of Stein's unbiased risk difference estimate at the target center `x = θ₀`:
`steinRiskDiffEstimate (radialMarginal f θ₀) θ₀ = -2 * (d : ℝ) * deriv (radialShrinkageFun f) 0`. -/
theorem steinRiskDiffEstimate_radialMarginal_self {d : ℕ} {f : ℝ → ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 ≠ 0) :
    steinRiskDiffEstimate (radialMarginal f θ₀) θ₀ =
      -2 * (d : ℝ) * deriv (radialShrinkageFun f) 0 := by
  have hf_diff : DifferentiableAt ℝ f (‖θ₀ - θ₀‖ ^ 2) := by
    simpa using hf.differentiableAt (by norm_num)
  rw [steinRiskDiffEstimate_def, laplacian_radialMarginal_self θ₀ hf hf0,
    gradient_radialMarginal hf_diff, radialMarginal_self]
  simp only [sub_self, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero]
  field_simp [hf0]

/-- Two-center cross-gradient / Laplacian identity for radial marginals (used in multiple-shrinkage
risk estimates): for any centers `θ₁, θ₂` and any `x ≠ θ₁`, if `f` is `C²` at `t₁ = ‖x - θ₁‖²`
and differentiable at `t₂ = ‖x - θ₂‖²` with `f t₁ ≠ 0` and `f t₂ ≠ 0`, then
`2 Δ m₁(x) / m₁(x) - ⟪∇ m₁(x), ∇ m₂(x)⟫ / (m₁(x) m₂(x))` equals
`2 (r t₁ / t₁) (-(d - 2) + r t₁) - 4 r'(t₁) - (r t₁ / t₁) (r t₂ / t₂) ⟪x - θ₁, x - θ₂⟫`. -/
theorem two_mul_laplacian_div_sub_inner_gradient_radialMarginal {d : ℕ} {f : ℝ → ℝ}
    {θ₁ θ₂ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ θ₁)
    (hf₁ : ContDiffAt ℝ 2 f (‖x - θ₁‖ ^ 2)) (hf₂ : DifferentiableAt ℝ f (‖x - θ₂‖ ^ 2))
    (hft₁ : f (‖x - θ₁‖ ^ 2) ≠ 0) (hft₂ : f (‖x - θ₂‖ ^ 2) ≠ 0) :
    let t₁ := ‖x - θ₁‖ ^ 2
    let t₂ := ‖x - θ₂‖ ^ 2
    let r := radialShrinkageFun f
    2 * Δ (radialMarginal f θ₁) x / radialMarginal f θ₁ x -
        ⟪∇ (radialMarginal f θ₁) x, ∇ (radialMarginal f θ₂) x⟫ /
          (radialMarginal f θ₁ x * radialMarginal f θ₂ x) =
      2 * (r t₁ / t₁) * (-((d : ℝ) - 2) + r t₁) - 4 * deriv r t₁ -
        (r t₁ / t₁) * (r t₂ / t₂) * ⟪x - θ₁, x - θ₂⟫ := by
  intro t₁ t₂ r
  have ht₁ : t₁ ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
  have hft₁' : f t₁ ≠ 0 := hft₁
  have hft₂' : f t₂ ≠ 0 := hft₂
  rw [laplacian_radialMarginal_eq_shrinkage hx hf₁ hft₁,
    gradient_radialMarginal (hf₁.differentiableAt (by norm_num)),
    gradient_radialMarginal hf₂, radialMarginal_apply, radialMarginal_apply,
    inner_smul_left, inner_smul_right, conj_trivial]
  have h1 : 2 * (f t₁ * (-((d : ℝ) - 2) * (r t₁ / t₁) + r t₁ ^ 2 / t₁ - 2 * deriv r t₁)) / f t₁ =
      2 * (r t₁ / t₁) * (-((d : ℝ) - 2) + r t₁) - 4 * deriv r t₁ := by
    field_simp [hft₁', ht₁]; ring
  have h2 :
      2 * deriv f t₁ * (2 * deriv f t₂ * ⟪x - θ₁, x - θ₂⟫) / (f t₁ * f t₂) =
        (r t₁ / t₁) * (r t₂ / t₂) * ⟪x - θ₁, x - θ₂⟫ := by
    by_cases hx₂ : x = θ₂
    · simp [hx₂]
    · have ht₂ : t₂ ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx₂))
      rw [deriv_eq_neg_half_mul_radialShrinkageFun ht₁ hft₁,
        deriv_eq_neg_half_mul_radialShrinkageFun ht₂ hft₂]
      change 2 * (-(1 / 2) * (r t₁ * f t₁ / t₁)) *
          (2 * (-(1 / 2) * (r t₂ * f t₂ / t₂)) * ⟪x - θ₁, x - θ₂⟫) / (f t₁ * f t₂) =
        r t₁ / t₁ * (r t₂ / t₂) * ⟪x - θ₁, x - θ₂⟫
      field_simp [hft₁', hft₂', ht₁, ht₂]
  change 2 * (f t₁ * (-((d : ℝ) - 2) * (r t₁ / t₁) + r t₁ ^ 2 / t₁ - 2 * deriv r t₁)) / f t₁ -
      2 * deriv f t₁ * (2 * deriv f t₂ * ⟪x - θ₁, x - θ₂⟫) / (f t₁ * f t₂) = _
  rw [h1, h2]

/-! ### 3. Radial Superharmonicity Criteria and Single-Target Minimaxity -/

/-- **Square-root superharmonicity criterion for radial marginals**: for a radial marginal
`m(x) = f(‖x - θ₀‖²)` with `f` of class `C²` and strictly positive at `t = ‖x - θ₀‖²`, if
`r'(t) ≥ 0` and `0 ≤ r(t) ≤ 2 (d - 2)`, then `Δ (√m)(x) ≤ 0` and
`steinRiskDiffEstimate (radialMarginal f θ₀) x ≤ 0` (at every `x`, including `x = θ₀`). -/
theorem laplacian_sqrt_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos {d : ℕ}
    {f : ℝ → ℝ} {θ₀ x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f (‖x - θ₀‖ ^ 2)) (hf_pos : 0 < f (‖x - θ₀‖ ^ 2))
    (hr' : 0 ≤ deriv (radialShrinkageFun f) (‖x - θ₀‖ ^ 2))
    (hr0 : 0 ≤ radialShrinkageFun f (‖x - θ₀‖ ^ 2))
    (hr_le : radialShrinkageFun f (‖x - θ₀‖ ^ 2) ≤ 2 * ((d : ℝ) - 2)) :
    Δ (fun y ↦ √(radialMarginal f θ₀ y)) x ≤ 0 ∧
      steinRiskDiffEstimate (radialMarginal f θ₀) x ≤ 0 := by
  have hsure : steinRiskDiffEstimate (radialMarginal f θ₀) x ≤ 0 := by
    by_cases hx : x = θ₀
    · subst hx
      rw [steinRiskDiffEstimate_radialMarginal_self x (by simpa using hf)
        (by simpa using hf_pos.ne')]
      have hr'0 : 0 ≤ deriv (radialShrinkageFun f) 0 := by simpa using hr'
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    · rw [steinRiskDiffEstimate_radialMarginal_eq_shrinkage hx hf hf_pos.ne']
      have ht_pos : 0 < ‖x - θ₀‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hx)) 2
      have hquad :
          radialShrinkageFun f (‖x - θ₀‖ ^ 2) ^ 2 / ‖x - θ₀‖ ^ 2 -
            2 * ((d : ℝ) - 2) * (radialShrinkageFun f (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) ≤ 0 := by
        have hfac :
            radialShrinkageFun f (‖x - θ₀‖ ^ 2) ^ 2 / ‖x - θ₀‖ ^ 2 -
              2 * ((d : ℝ) - 2) * (radialShrinkageFun f (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) =
            (radialShrinkageFun f (‖x - θ₀‖ ^ 2) - 2 * ((d : ℝ) - 2)) *
              (radialShrinkageFun f (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) := by ring
        rw [hfac]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr_le) (div_nonneg hr0 ht_pos.le)
      linarith
  have hm_cd : ContDiffAt ℝ 2 (radialMarginal f θ₀) x :=
    hf.comp x ((contDiff_norm_sq_sub θ₀).contDiffAt)
  have hsqrt_le : Δ (fun y ↦ √(radialMarginal f θ₀ y)) x ≤ 0 := by
    have hid := steinRiskDiffEstimate_eq_four_mul_laplacian_sqrt hm_cd hf_pos
    have hsqrt_pos : 0 < √(radialMarginal f θ₀ x) := Real.sqrt_pos.2 hf_pos
    have hdiv : 4 * Δ (fun y ↦ √(radialMarginal f θ₀ y)) x / √(radialMarginal f θ₀ x) ≤ 0 :=
      hid ▸ hsure
    have h4 : 4 * Δ (fun y ↦ √(radialMarginal f θ₀ y)) x ≤ 0 := by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv hsqrt_pos.le
      rwa [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    linarith
  exact ⟨hsqrt_le, hsure⟩

/-- Origin-centered specialization (`θ₀ = 0`) of
`laplacian_sqrt_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos`. -/
theorem laplacian_sqrt_radialMarginal_zero_nonpos_and_steinRiskDiffEstimate_nonpos {d : ℕ}
    {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f (‖x‖ ^ 2)) (hf_pos : 0 < f (‖x‖ ^ 2))
    (hr' : 0 ≤ deriv (radialShrinkageFun f) (‖x‖ ^ 2))
    (hr0 : 0 ≤ radialShrinkageFun f (‖x‖ ^ 2))
    (hr_le : radialShrinkageFun f (‖x‖ ^ 2) ≤ 2 * ((d : ℝ) - 2)) :
    Δ (fun y ↦ √(radialMarginal f 0 y)) x ≤ 0 ∧
      steinRiskDiffEstimate (radialMarginal f 0) x ≤ 0 :=
  laplacian_sqrt_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos
    (by simpa using hf) (by simpa using hf_pos) (by simpa using hr') (by simpa using hr0)
    (by simpa using hr_le)

/-- **Superharmonicity criterion for radial marginals**: for a radial marginal `m(x) = f(‖x - θ₀‖²)`
with `f` of class `C²` and strictly positive at `t = ‖x - θ₀‖²`, if `r'(t) ≥ 0` and
`0 ≤ r(t) ≤ d - 2`, then `Δ m(x) ≤ 0` and `steinRiskDiffEstimate (radialMarginal f θ₀) x ≤ 0`
(at every `x`, including `x = θ₀`). -/
theorem laplacian_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos {d : ℕ}
    {f : ℝ → ℝ} {θ₀ x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f (‖x - θ₀‖ ^ 2)) (hf_pos : 0 < f (‖x - θ₀‖ ^ 2))
    (hr' : 0 ≤ deriv (radialShrinkageFun f) (‖x - θ₀‖ ^ 2))
    (hr0 : 0 ≤ radialShrinkageFun f (‖x - θ₀‖ ^ 2))
    (hr_le : radialShrinkageFun f (‖x - θ₀‖ ^ 2) ≤ (d : ℝ) - 2) :
    Δ (radialMarginal f θ₀) x ≤ 0 ∧
      steinRiskDiffEstimate (radialMarginal f θ₀) x ≤ 0 := by
  have hlap : Δ (radialMarginal f θ₀) x ≤ 0 := by
    by_cases hx : x = θ₀
    · subst hx
      rw [laplacian_radialMarginal_self x (by simpa using hf) (by simpa using hf_pos.ne')]
      have hf0 : 0 < f 0 := by simpa using hf_pos
      have hr'0 : 0 ≤ deriv (radialShrinkageFun f) 0 := by simpa using hr'
      have hpos_prod : 0 ≤ (d : ℝ) * f 0 * deriv (radialShrinkageFun f) 0 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hf0.le) hr'0
      linarith
    · rw [laplacian_radialMarginal_eq_shrinkage hx hf hf_pos.ne']
      have ht_pos : 0 < ‖x - θ₀‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hx)) 2
      have h_in :
          -((d : ℝ) - 2) * (radialShrinkageFun f (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) +
            radialShrinkageFun f (‖x - θ₀‖ ^ 2) ^ 2 / ‖x - θ₀‖ ^ 2 -
            2 * deriv (radialShrinkageFun f) (‖x - θ₀‖ ^ 2) ≤ 0 := by
        have h1 :
            -((d : ℝ) - 2) * (radialShrinkageFun f (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) +
              radialShrinkageFun f (‖x - θ₀‖ ^ 2) ^ 2 / ‖x - θ₀‖ ^ 2 =
            (radialShrinkageFun f (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) *
              (radialShrinkageFun f (‖x - θ₀‖ ^ 2) - ((d : ℝ) - 2)) := by ring
        rw [h1]
        have hprod : (radialShrinkageFun f (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) *
            (radialShrinkageFun f (‖x - θ₀‖ ^ 2) - ((d : ℝ) - 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg hr0 ht_pos.le) (sub_nonpos.2 hr_le)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hf_pos.le h_in
  exact ⟨hlap, steinRiskDiffEstimate_nonpos_of_laplacian_nonpos hf_pos hlap⟩

/-- Origin-centered specialization (`θ₀ = 0`) of
`laplacian_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos`. -/
theorem laplacian_radialMarginal_zero_nonpos_and_steinRiskDiffEstimate_nonpos {d : ℕ}
    {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f (‖x‖ ^ 2)) (hf_pos : 0 < f (‖x‖ ^ 2))
    (hr' : 0 ≤ deriv (radialShrinkageFun f) (‖x‖ ^ 2))
    (hr0 : 0 ≤ radialShrinkageFun f (‖x‖ ^ 2))
    (hr_le : radialShrinkageFun f (‖x‖ ^ 2) ≤ (d : ℝ) - 2) :
    Δ (radialMarginal f 0) x ≤ 0 ∧
      steinRiskDiffEstimate (radialMarginal f 0) x ≤ 0 :=
  laplacian_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos
    (by simpa using hf) (by simpa using hf_pos) (by simpa using hr') (by simpa using hr0)
    (by simpa using hr_le)

/-- Boundedness of `radialShrinkageFun f` on `[0, ∞)` for a `C¹` strictly positive profile `f`
implies global boundedness of the radial score norm `‖∇ m(x)‖ / m(x)`. -/
theorem exists_bound_norm_gradient_div_radialMarginal {d : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr_bound : ∃ b : ℝ, ∀ t ≥ 0, |radialShrinkageFun f t| ≤ b)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ‖∇ (radialMarginal f θ₀) x‖ / radialMarginal f θ₀ x ≤ M := by
  obtain ⟨b, hb⟩ := hr_bound
  have hscore_cont : ContinuousOn (fun t ↦ |2 * deriv f t / f t|) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t ↦ 2 * deriv f t) (Icc 0 1) :=
      (continuous_const.mul (hf.continuous_deriv le_rfl)).continuousOn
    exact (h1.div hf.continuous.continuousOn fun t ht ↦ (hf_pos t ht.1).ne').abs
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hscore_cont
  refine ⟨max M₀ (max b 0), le_trans (le_max_right _ _) (le_max_right _ _), fun x ↦ ?_⟩
  rw [gradient_radialMarginal (hf.differentiable one_ne_zero _), radialMarginal_apply,
    norm_smul, Real.norm_eq_abs]
  by_cases hx : ‖x - θ₀‖ ≤ 1
  · have ht_mem : ‖x - θ₀‖ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [norm_nonneg (x - θ₀)]⟩
    have hbd0 : |2 * deriv f (‖x - θ₀‖ ^ 2) / f (‖x - θ₀‖ ^ 2)| ≤ M₀ := by
      simpa [Real.norm_eq_abs, abs_abs] using hM₀ _ ht_mem
    have heq : |2 * deriv f (‖x - θ₀‖ ^ 2)| * ‖x - θ₀‖ / f (‖x - θ₀‖ ^ 2) =
        |2 * deriv f (‖x - θ₀‖ ^ 2) / f (‖x - θ₀‖ ^ 2)| * ‖x - θ₀‖ := by
      rw [abs_div, abs_of_pos (hf_pos _ (sq_nonneg _))]; ring
    rw [heq]
    have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans hbd0
    exact ((mul_le_mul hbd0 hx (norm_nonneg _) hM₀_nn).trans_eq (mul_one M₀)).trans
      (le_max_left _ _)
  · push Not at hx
    have hx_pos : 0 < ‖x - θ₀‖ := lt_trans zero_lt_one hx
    have ht_ne : ‖x - θ₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
    have h_eq : |2 * deriv f (‖x - θ₀‖ ^ 2)| * ‖x - θ₀‖ / f (‖x - θ₀‖ ^ 2) =
        |radialShrinkageFun f (‖x - θ₀‖ ^ 2)| / ‖x - θ₀‖ := by
      rw [deriv_eq_neg_half_mul_radialShrinkageFun ht_ne (hf_pos _ (sq_nonneg _)).ne']
      have hsimp :
          2 * (-(1 / 2) * (radialShrinkageFun f (‖x - θ₀‖ ^ 2) * f (‖x - θ₀‖ ^ 2) /
            ‖x - θ₀‖ ^ 2)) =
          -(radialShrinkageFun f (‖x - θ₀‖ ^ 2) * f (‖x - θ₀‖ ^ 2) / ‖x - θ₀‖ ^ 2) := by ring
      rw [hsimp, abs_neg, abs_div, abs_mul, abs_of_pos (hf_pos _ (sq_nonneg _)),
        abs_of_pos (pow_pos hx_pos 2)]
      field_simp [hx_pos.ne', (hf_pos _ (sq_nonneg _)).ne']
    rw [h_eq]
    have hle_b : |radialShrinkageFun f (‖x - θ₀‖ ^ 2)| ≤ max b 0 :=
      (hb _ (sq_nonneg _)).trans (le_max_left _ _)
    exact ((div_le_self (abs_nonneg _) hx.le).trans hle_b).trans (le_max_right _ _)

/-- Global minimaxity of Brown's estimator for a `C²` strictly positive radial marginal satisfying
`r'(t) ≥ 0` and `0 ≤ r(t) ≤ 2 (d - 2)` on `[0, ∞)`. -/
theorem isMinimaxEstimator_brownEstimator_of_radialMarginal {d : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 ≤ deriv (radialShrinkageFun f) t)
    (hr0 : ∀ t ≥ 0, 0 ≤ radialShrinkageFun f t)
    (hr_le : ∀ t ≥ 0, radialShrinkageFun f t ≤ 2 * ((d : ℝ) - 2))
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    IsMinimaxEstimator (brownEstimator (radialMarginal f θ₀)) := by
  have hm_cd : ContDiff ℝ 2 (radialMarginal f θ₀) := contDiff_radialMarginal hf θ₀
  have hm_pos : ∀ x, 0 < radialMarginal f θ₀ x := fun x ↦ radialMarginal_pos hf_pos θ₀ x
  have hr_bd : ∃ b : ℝ, ∀ t ≥ 0, |radialShrinkageFun f t| ≤ b :=
    ⟨2 * ((d : ℝ) - 2), fun t ht ↦ by rw [abs_of_nonneg (hr0 t ht)]; exact hr_le t ht⟩
  obtain ⟨M, _, hM⟩ :=
    exists_bound_norm_gradient_div_radialMarginal (hf.of_le one_le_two) hf_pos hr_bd θ₀
  refine isMinimaxEstimator_brownEstimator_of_bounded_score hm_cd hm_pos ⟨M, hM⟩ fun x ↦ ?_
  exact (laplacian_sqrt_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos
    hf.contDiffAt (hf_pos _ (sq_nonneg _)) (hr' _ (sq_nonneg _)) (hr0 _ (sq_nonneg _))
    (hr_le _ (sq_nonneg _))).2

/-- **Single-target Baranchik radial minimaxity**: for a `C²` strictly positive radial profile
`f` on `[0, ∞)` whose shrinkage function `r = radialShrinkageFun f` satisfies `r'(t) ≥ 0` and
`0 ≤ r(t) ≤ 2 (d - 2)` for all `t ≥ 0`, the Baranchik estimator
`baranchikEstimator (radialShrinkageFun f) θ₀` is minimax. -/
theorem isMinimaxEstimator_baranchikEstimator_of_radialMarginal {d : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 ≤ deriv (radialShrinkageFun f) t)
    (hr0 : ∀ t ≥ 0, 0 ≤ radialShrinkageFun f t)
    (hr_le : ∀ t ≥ 0, radialShrinkageFun f t ≤ 2 * ((d : ℝ) - 2))
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    IsMinimaxEstimator (baranchikEstimator (radialShrinkageFun f) θ₀) := by
  have heq :
      baranchikEstimator (radialShrinkageFun f) θ₀ = brownEstimator (radialMarginal f θ₀) := by
    funext x
    exact (brownEstimator_radialMarginal_eq_baranchikEstimator
      ((hf.differentiable (by norm_num)) _)).symm
  rw [heq]
  exact isMinimaxEstimator_brownEstimator_of_radialMarginal hf hf_pos hr' hr0 hr_le θ₀

end Papers.arxiv_2607_23717
