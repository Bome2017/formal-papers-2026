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

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2607_23717.RadialShrinkage
public import Papers.arxiv_2607_23717.VarianceMixtureMarginals

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multiple Shrinkage Estimation and Rescaled Radial Marginals

This module formalizes multiple-target Bayes and pseudo-Bayes shrinkage estimation, adaptive
convex combinations of Brown and Baranchik component estimators, superharmonic and square-root
superharmonic multiple-shrinkage minimaxity criteria, marginal rescaling, an explicit minimax
pseudo-Bayes multiple shrinkage family, and general minimaxity and proper Bayes optimality under
rescaled normal variance mixture priors for estimating an isotropic multivariate normal mean
`N_d(θ, I_d)` under squared error loss, under standard Lean axioms.

## Main declarations

- `multipleShrinkageMarginal`, `adaptiveShrinkageWeight`, `multipleShrinkageEstimator`:
  mixture marginal `m_*(x) = ∑ i, w_i f(‖x - θ_i‖²)`, adaptive weights `ρ_i = w_i m_i / m_*`,
  and multiple shrinkage estimator `δ_*(x) = x + ∇ m_*(x) / m_*(x)`.
- `multipleShrinkageEstimator_eq_sum_brownEstimator`,
  `multipleShrinkageEstimator_eq_sum_baranchikEstimator`,
  `exists_bound_norm_gradient_div_multipleShrinkageMarginal`:
  adaptive convex-combination representations and global score boundedness.
- `laplacian_multipleShrinkageMarginal_nonpos`,
  `laplacian_nonpos_and_isMinimaxEstimator_multipleShrinkageEstimator_of_le_sub_two`:
  superharmonicity of `m_*` and minimaxity of `δ_*` when `0 ≤ r(t) ≤ d - 2` and `r'(t) ≥ 0`.
- `maxTargetDistSq`, `outerShrinkageRegion`, `innerShrinkageRegion`,
  `multipleShrinkageMarginal_sq_mul_steinRiskDiffEstimate`,
  `steinRiskDiffEstimate_multipleShrinkageMarginal_nonpos_on_outer`,
  `outerShrinkageRegion_union_innerShrinkageRegion_eq_univ`,
  `isMinimaxEstimator_multipleShrinkageEstimator`:
  maximum squared target distance, outer/inner covering regions `A` and `B`, SURE decomposition,
  outer-region SURE nonpositivity, covering `A ∪ B = ℝ^d`, and square-root superharmonic minimaxity.
- `rescaledRadialProfile`, `shrinkageThreshold`,
  `isMinimaxEstimator_multipleShrinkageEstimator_rescaledRadialProfile`,
  `isMinimaxEstimator_multipleShrinkageEstimator_of_maxTargetDistSq_le`, `pseudoBayesProfile`,
  `isMinimaxEstimator_multipleShrinkageEstimator_pseudoBayesProfile`,
  `isMinimaxEstimator_multipleShrinkageEstimator_pseudoBayesProfile_five`:
  rescaled profile `f_a(t) = a^{-d/2} f(t / a)`, inverse threshold `r⁻¹(d - 2)`, minimaxity under
  rescaling and unrescaled target closeness, and the `(1 + t)^{-b/2}` pseudo-Bayes family.
- `priorMarginalDensity_varianceMixtureMultiplePrior`,
  `brownEstimator_varianceMixtureMultiplePrior_eq`,
  `isMinimaxEstimator_varianceMixtureMultiplePrior`,
  `isBayesEstimator_and_isMinimaxEstimator_varianceMixtureMultiplePrior`:
  exact marginal density and Brown estimator bridge for finite mixtures of rescaled normal variance
  mixture priors, and general minimaxity and proper Bayes optimality under Section 5 hypotheses.

## Source correspondence

Corresponds to Sections 3, 4, and 5 (Theorem 4) of Pankaj Bhagwat, William E. Strawderman, and
Edward I. George, "Proper Bayes minimax multiple shrinkage estimation", `arXiv:2607.23717`:
- Section 3, eqs. ,
  , : `multipleShrinkageMarginal`,
  `adaptiveShrinkageWeight`, `multipleShrinkageEstimator`,
  `multipleShrinkageEstimator_eq_sum_brownEstimator`,
  `multipleShrinkageEstimator_eq_sum_baranchikEstimator`.
- Section 3, Lemma  and Theorem 1: `laplacian_multipleShrinkageMarginal_nonpos`,
  `laplacian_nonpos_and_isMinimaxEstimator_multipleShrinkageEstimator_of_le_sub_two`.
- Section 3, eqs. , , , ,
  , , , ,
  Lemmas , , and Theorem  /
  : `maxTargetDistSq`, `outerShrinkageRegion`, `innerShrinkageRegion`,
  `multipleShrinkageMarginal_sq_mul_steinRiskDiffEstimate`,
  `steinRiskDiffEstimate_multipleShrinkageMarginal_nonpos_on_outer`,
  `outerShrinkageRegion_union_innerShrinkageRegion_eq_univ`,
  `isMinimaxEstimator_multipleShrinkageEstimator`.
- Section 4, Theorem , Corollary 1,
  eq. , and Example 1:
  `rescaledRadialProfile`, `deriv_rescaledRadialProfile`,
  `radialShrinkageFun_rescaledRadialProfile`, `shrinkageThreshold`,
  `isMinimaxEstimator_multipleShrinkageEstimator_rescaledRadialProfile`,
  `isMinimaxEstimator_multipleShrinkageEstimator_of_maxTargetDistSq_le`, `pseudoBayesProfile`,
  `shrinkageThreshold_pseudoBayesProfile`,
  `isMinimaxEstimator_multipleShrinkageEstimator_pseudoBayesProfile`,
  `isMinimaxEstimator_multipleShrinkageEstimator_pseudoBayesProfile_five`.
- Section 5, Theorem 4: `priorMarginalDensity_varianceMixtureMultiplePrior`,
  `brownEstimator_varianceMixtureMultiplePrior_eq`,
  `isMinimaxEstimator_varianceMixtureMultiplePrior`,
  `isBayesEstimator_and_isMinimaxEstimator_varianceMixtureMultiplePrior`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal Topology RealInnerProductSpace Gradient Laplacian

namespace Papers.arxiv_2607_23717

/-! ### 1. Mixture Marginals, Adaptive Weights, and Convex-Combination Representation -/

private lemma exists_pos_of_sum_eq_one {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) : ∃ i, 0 < w i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw_sum]; exact one_ne_zero)
  exact ⟨i, lt_of_le_of_ne (hw i) (Ne.symm hi)⟩

private lemma gradient_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    ∇ (fun y ↦ ∑ i ∈ s, c i * g i y) x = ∑ i ∈ s, c i • ∇ (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradient]
  | @insert a s ha ih =>
    have hda : DifferentiableAt ℝ (c a • g a) x :=
      (hg a (Finset.mem_insert_self a s)).const_smul (c a)
    have hds : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, c i * g i y) x :=
      DifferentiableAt.fun_sum fun i hi ↦ (hg i (Finset.mem_insert_of_mem hi)).const_mul (c i)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, c i * g i y) =
        (c a • g a) + fun y ↦ ∑ i ∈ s, c i * g i y := by ext y; simp [Finset.sum_insert ha]
    rw [hfun, TauCeti.gradient_add hda hds, TauCeti.gradient_const_smul, conj_trivial,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma laplacian_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x) :
    Δ (fun y ↦ ∑ i ∈ s, c i * g i y) x = ∑ i ∈ s, c i * Δ (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hca : ContDiffAt ℝ 2 (c a • g a) x :=
      contDiffAt_const.smul (hg a (Finset.mem_insert_self a s))
    have hcs : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, c i * g i y) x :=
      ContDiffAt.sum fun i hi ↦ contDiffAt_const.mul (hg i (Finset.mem_insert_of_mem hi))
    have hfun : (fun y ↦ ∑ i ∈ insert a s, c i * g i y) =
        (c a • g a) + fun y ↦ ∑ i ∈ s, c i * g i y := by ext y; simp [Finset.sum_insert ha]
    rw [hfun, hca.laplacian_add hcs, laplacian_smul (c a) (hg a (Finset.mem_insert_self a s)),
      smul_eq_mul, ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Mixture marginal density `m_*(x) = ∑ i, w_i f(‖x - θ_i‖²)` associated with prior weights `w`,
shrinkage targets `θ`, and scalar radial profile `f`. -/
def multipleShrinkageMarginal {d k : ℕ} (w : Fin k → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin k, w i * radialMarginal f (θ i) x

/-- Definitional unfolding of `multipleShrinkageMarginal`. -/
lemma multipleShrinkageMarginal_def {d k : ℕ} (w : Fin k → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multipleShrinkageMarginal w θ f x = ∑ i : Fin k, w i * radialMarginal f (θ i) x := rfl

/-- Pointwise evaluation of `multipleShrinkageMarginal`. -/
@[simp, grind =]
lemma multipleShrinkageMarginal_apply {d k : ℕ} (w : Fin k → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multipleShrinkageMarginal w θ f x = ∑ i : Fin k, w i * radialMarginal f (θ i) x := rfl

/-- Strict positivity of `multipleShrinkageMarginal` whenever `w_i ≥ 0` with at least one `w_i > 0`
and component marginals are strictly positive at `x`. -/
lemma multipleShrinkageMarginal_pos_of_exists {d k : ℕ} {w : Fin k → ℝ}
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ i, 0 ≤ w i) (hw_pos : ∃ i, 0 < w i) (hf : ∀ i, 0 < f (‖x - θ i‖ ^ 2)) :
    0 < multipleShrinkageMarginal w θ f x := by
  obtain ⟨i₀, hi₀⟩ := hw_pos
  exact lt_of_lt_of_le (mul_pos hi₀ (hf i₀))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw i) (hf i).le) (Finset.mem_univ i₀))

/-- Strict positivity of `multipleShrinkageMarginal` for `k ≥ 1`, `w_i > 0`, and `f > 0` on
`[0, ∞)`. -/
lemma multipleShrinkageMarginal_pos {d k : ℕ} [NeZero k] {w : Fin k → ℝ}
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ}
    (hw : ∀ i, 0 < w i) (hf : ∀ t ≥ 0, 0 < f t) (x : EuclideanSpace ℝ (Fin d)) :
    0 < multipleShrinkageMarginal w θ f x :=
  multipleShrinkageMarginal_pos_of_exists (fun i ↦ (hw i).le) ⟨0, hw 0⟩ fun _ ↦ hf _ (sq_nonneg _)

/-- Smoothness transfer: if `f` is `C^n`, then `multipleShrinkageMarginal w θ f` is `C^n`. -/
lemma contDiff_multipleShrinkageMarginal {d k : ℕ} {n : WithTop ℕ∞}
    (w : Fin k → ℝ) (θ : Fin k → EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (multipleShrinkageMarginal w θ f) :=
  ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_radialMarginal hf (θ i))

/-- Gradient of `multipleShrinkageMarginal` as the `w_i`-weighted sum of component radial
gradients. -/
theorem gradient_multipleShrinkageMarginal {d k : ℕ} (w : Fin k → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, DifferentiableAt ℝ f (‖x - θ i‖ ^ 2)) :
    ∇ (multipleShrinkageMarginal w θ f) x =
      ∑ i : Fin k, w i • ∇ (radialMarginal f (θ i)) x :=
  gradient_sum_const_mul Finset.univ w (fun i ↦ radialMarginal f (θ i)) fun i _ ↦
    (hf i).comp x (((contDiff_id.sub contDiff_const).norm_sq ℝ).differentiable one_ne_zero x)

/-- Laplacian of `multipleShrinkageMarginal` as the `w_i`-weighted sum of component radial
Laplacians. -/
theorem laplacian_multipleShrinkageMarginal {d k : ℕ} (w : Fin k → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, ContDiffAt ℝ 2 f (‖x - θ i‖ ^ 2)) :
    Δ (multipleShrinkageMarginal w θ f) x =
      ∑ i : Fin k, w i * Δ (radialMarginal f (θ i)) x :=
  laplacian_sum_const_mul Finset.univ w (fun i ↦ radialMarginal f (θ i)) fun i _ ↦
    (hf i).comp x ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt

/-- Adaptive posterior-style weight `ρ_i(x) = w_i m_i(x) / m_*(x)` assigned to target `θ_i`. -/
def adaptiveShrinkageWeight {d k : ℕ} (w : Fin k → ℝ) (θ : Fin k → EuclideanSpace ℝ (Fin d))
    (f : ℝ → ℝ) (i : Fin k) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  w i * radialMarginal f (θ i) x / multipleShrinkageMarginal w θ f x

/-- Definitional unfolding of `adaptiveShrinkageWeight`. -/
lemma adaptiveShrinkageWeight_def {d k : ℕ} (w : Fin k → ℝ) (θ : Fin k → EuclideanSpace ℝ (Fin d))
    (f : ℝ → ℝ) (i : Fin k) (x : EuclideanSpace ℝ (Fin d)) :
    adaptiveShrinkageWeight w θ f i x =
      w i * radialMarginal f (θ i) x / multipleShrinkageMarginal w θ f x := rfl

/-- Evaluation of `adaptiveShrinkageWeight` at `(i, x)`. -/
@[simp, grind =]
lemma adaptiveShrinkageWeight_apply {d k : ℕ} (w : Fin k → ℝ) (θ : Fin k → EuclideanSpace ℝ (Fin d))
    (f : ℝ → ℝ) (i : Fin k) (x : EuclideanSpace ℝ (Fin d)) :
    adaptiveShrinkageWeight w θ f i x =
      w i * radialMarginal f (θ i) x / multipleShrinkageMarginal w θ f x := rfl

/-- Strict positivity of `adaptiveShrinkageWeight w θ f i x`. -/
lemma adaptiveShrinkageWeight_pos {d k : ℕ} {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)}
    {f : ℝ → ℝ} {i : Fin k} {x : EuclideanSpace ℝ (Fin d)} (hwi : 0 < w i)
    (hfi : 0 < radialMarginal f (θ i) x) (hm : 0 < multipleShrinkageMarginal w θ f x) :
    0 < adaptiveShrinkageWeight w θ f i x := div_pos (mul_pos hwi hfi) hm

/-- Nonnegativity of `adaptiveShrinkageWeight w θ f i x`. -/
lemma adaptiveShrinkageWeight_nonneg {d k : ℕ} {w : Fin k → ℝ}
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {i : Fin k} {x : EuclideanSpace ℝ (Fin d)}
    (hwi : 0 ≤ w i) (hfi : 0 ≤ radialMarginal f (θ i) x)
    (hm : 0 ≤ multipleShrinkageMarginal w θ f x) :
    0 ≤ adaptiveShrinkageWeight w θ f i x := div_nonneg (mul_nonneg hwi hfi) hm

/-- The adaptive shrinkage weights `ρ_i(x)` sum to `1` whenever `m_*(x) ≠ 0`. -/
theorem sum_adaptiveShrinkageWeight_eq_one {d k : ℕ} {w : Fin k → ℝ}
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hm : multipleShrinkageMarginal w θ f x ≠ 0) :
    ∑ i : Fin k, adaptiveShrinkageWeight w θ f i x = 1 := by
  simp_rw [adaptiveShrinkageWeight_def, ← Finset.sum_div]; exact div_self hm

/-- Multiple shrinkage estimator `δ_*(x) = x + ∇ m_*(x) / m_*(x)` induced by the mixture marginal
`multipleShrinkageMarginal w θ f`. -/
def multipleShrinkageEstimator {d k : ℕ} (w : Fin k → ℝ) (θ : Fin k → EuclideanSpace ℝ (Fin d))
    (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  brownEstimator (multipleShrinkageMarginal w θ f) x

/-- Definitional unfolding of `multipleShrinkageEstimator`. -/
lemma multipleShrinkageEstimator_def {d k : ℕ} (w : Fin k → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multipleShrinkageEstimator w θ f x = brownEstimator (multipleShrinkageMarginal w θ f) x := rfl

/-- Pointwise evaluation of `multipleShrinkageEstimator`. -/
@[simp, grind =]
lemma multipleShrinkageEstimator_apply {d k : ℕ} (w : Fin k → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multipleShrinkageEstimator w θ f x = brownEstimator (multipleShrinkageMarginal w θ f) x := rfl

/-- Adaptive convex-combination representation of `multipleShrinkageEstimator` in terms of the
component Brown estimators `brownEstimator (radialMarginal f (θ i))`. -/
theorem multipleShrinkageEstimator_eq_sum_brownEstimator {d k : ℕ} {w : Fin k → ℝ}
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, DifferentiableAt ℝ f (‖x - θ i‖ ^ 2))
    (hfi : ∀ i, f (‖x - θ i‖ ^ 2) ≠ 0) (hm : multipleShrinkageMarginal w θ f x ≠ 0) :
    multipleShrinkageEstimator w θ f x =
      ∑ i : Fin k,
        adaptiveShrinkageWeight w θ f i x • brownEstimator (radialMarginal f (θ i)) x := by
  rw [multipleShrinkageEstimator_def, brownEstimator_def, gradient_multipleShrinkageMarginal w θ hf]
  simp_rw [brownEstimator_def, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    sum_adaptiveShrinkageWeight_eq_one hm, one_smul, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adaptiveShrinkageWeight_def, radialMarginal_apply, smul_smul, smul_smul]; congr 1
  have hne : f (‖x - θ i‖ ^ 2) ≠ 0 := hfi i
  field_simp [hne, hm]

/-- Adaptive convex-combination representation of `multipleShrinkageEstimator` in terms of the
component Baranchik shrinkage estimators `baranchikEstimator (radialShrinkageFun f) (θ i)`. -/
theorem multipleShrinkageEstimator_eq_sum_baranchikEstimator {d k : ℕ} {w : Fin k → ℝ}
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, DifferentiableAt ℝ f (‖x - θ i‖ ^ 2))
    (hfi : ∀ i, f (‖x - θ i‖ ^ 2) ≠ 0) (hm : multipleShrinkageMarginal w θ f x ≠ 0) :
    multipleShrinkageEstimator w θ f x = ∑ i : Fin k,
      adaptiveShrinkageWeight w θ f i x • baranchikEstimator (radialShrinkageFun f) (θ i) x := by
  rw [multipleShrinkageEstimator_eq_sum_brownEstimator hf hfi hm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [brownEstimator_radialMarginal_eq_baranchikEstimator (hf i)]

/-- Global boundedness of `‖∇ m_*(x)‖ / m_*(x)` whenever `w_i ≥ 0` with some `w_i > 0`, `f` is `C¹`
and positive on `[0, ∞)`, and `radialShrinkageFun f` is bounded on `[0, ∞)`. -/
theorem exists_bound_norm_gradient_div_multipleShrinkageMarginal {d k : ℕ}
    {w : Fin k → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_pos : ∃ i, 0 < w i)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr_bound : ∃ b : ℝ, ∀ t ≥ 0, |radialShrinkageFun f t| ≤ b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ‖∇ (multipleShrinkageMarginal w θ f) x‖ / multipleShrinkageMarginal w θ f x ≤ M := by
  choose M_i hM_nn hM_le using fun i : Fin k ↦
    exists_bound_norm_gradient_div_radialMarginal hf hf_pos hr_bound (θ i)
  let M : ℝ := ∑ i : Fin k, M_i i
  refine ⟨M, Finset.sum_nonneg fun i _ ↦ hM_nn i, fun x ↦ ?_⟩
  have hm_pos : 0 < multipleShrinkageMarginal w θ f x :=
    multipleShrinkageMarginal_pos_of_exists hw_nn hw_pos fun _ ↦ hf_pos _ (sq_nonneg _)
  rw [gradient_multipleShrinkageMarginal w θ fun _ ↦ hf.differentiable one_ne_zero _,
    div_le_iff₀ hm_pos]
  calc ‖∑ i : Fin k, w i • ∇ (radialMarginal f (θ i)) x‖
      ≤ ∑ i : Fin k, ‖w i • ∇ (radialMarginal f (θ i)) x‖ := norm_sum_le _ _
    _ = ∑ i : Fin k, w i * ‖∇ (radialMarginal f (θ i)) x‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw_nn i)]
    _ ≤ ∑ i : Fin k, w i * (M * radialMarginal f (θ i) x) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn i)
        have hmi_pos : 0 < radialMarginal f (θ i) x := radialMarginal_pos hf_pos (θ i) x
        have hi_le : M_i i ≤ M := Finset.single_le_sum (fun j _ ↦ hM_nn j) (Finset.mem_univ i)
        exact (div_le_iff₀ hmi_pos).1 ((hM_le i x).trans hi_le)
    _ = M * multipleShrinkageMarginal w θ f x := by
        rw [multipleShrinkageMarginal_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 2. Superharmonic Multiple Shrinkage Minimaxity -/

/-- Pointwise superharmonicity of the mixture marginal `m_*`: if `w_i ≥ 0` and at `t_i = ‖x - θ_i‖²`
each component satisfies `r'(t_i) ≥ 0` and `0 ≤ r(t_i) ≤ d - 2`, then `Δ m_*(x) ≤ 0`. -/
theorem laplacian_multipleShrinkageMarginal_nonpos {d k : ℕ} {w : Fin k → ℝ}
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, ContDiffAt ℝ 2 f (‖x - θ i‖ ^ 2))
    (hf_pos : ∀ i, 0 < f (‖x - θ i‖ ^ 2))
    (hr' : ∀ i, 0 ≤ deriv (radialShrinkageFun f) (‖x - θ i‖ ^ 2))
    (hr0 : ∀ i, 0 ≤ radialShrinkageFun f (‖x - θ i‖ ^ 2))
    (hr_le : ∀ i, radialShrinkageFun f (‖x - θ i‖ ^ 2) ≤ (d : ℝ) - 2) :
    Δ (multipleShrinkageMarginal w θ f) x ≤ 0 := by
  rw [laplacian_multipleShrinkageMarginal w θ hf]
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw i)
    (laplacian_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos
      (hf i) (hf_pos i) (hr' i) (hr0 i) (hr_le i)).1

/-- Superharmonic multiple-shrinkage minimaxity: if `w` is a positive probability weight vector,
`f` is `C²` and strictly positive on `[0, ∞)`, and `r'(t) ≥ 0` with `0 ≤ r(t) ≤ d - 2` for all
`t ≥ 0`, then `m_*` is globally superharmonic (`∀ x, Δ m_*(x) ≤ 0`) and `δ_*` is minimax. -/
theorem laplacian_nonpos_and_isMinimaxEstimator_multipleShrinkageEstimator_of_le_sub_two
    {d k : ℕ} {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 ≤ deriv (radialShrinkageFun f) t)
    (hr0 : ∀ t ≥ 0, 0 ≤ radialShrinkageFun f t)
    (hr_le : ∀ t ≥ 0, radialShrinkageFun f t ≤ (d : ℝ) - 2) :
    (∀ x, Δ (multipleShrinkageMarginal w θ f) x ≤ 0) ∧
      IsMinimaxEstimator (multipleShrinkageEstimator w θ f) := by
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  have hw_ex : ∃ i, 0 < w i := exists_pos_of_sum_eq_one hw_nn hw_sum
  have hlap : ∀ x, Δ (multipleShrinkageMarginal w θ f) x ≤ 0 := fun x ↦
    laplacian_multipleShrinkageMarginal_nonpos hw_nn (fun _ ↦ hf.contDiffAt)
      (fun _ ↦ hf_pos _ (sq_nonneg _)) (fun _ ↦ hr' _ (sq_nonneg _))
      (fun _ ↦ hr0 _ (sq_nonneg _)) (fun _ ↦ hr_le _ (sq_nonneg _))
  have hm_pos : ∀ x, 0 < multipleShrinkageMarginal w θ f x := fun x ↦
    multipleShrinkageMarginal_pos_of_exists hw_nn hw_ex fun _ ↦ hf_pos _ (sq_nonneg _)
  have hr_bd : ∃ b : ℝ, ∀ t ≥ 0, |radialShrinkageFun f t| ≤ b :=
    ⟨(d : ℝ) - 2, fun t ht ↦ by rw [abs_of_nonneg (hr0 t ht)]; exact hr_le t ht⟩
  obtain ⟨M, _, hM⟩ := exists_bound_norm_gradient_div_multipleShrinkageMarginal
    hw_nn hw_ex θ (hf.of_le one_le_two) hf_pos hr_bd
  exact ⟨hlap, isMinimaxEstimator_brownEstimator_of_bounded_score
    (contDiff_multipleShrinkageMarginal w θ hf) hm_pos ⟨M, hM⟩ fun x ↦
    steinRiskDiffEstimate_nonpos_of_laplacian_nonpos (hm_pos x) (hlap x)⟩

/-! ### 3. Square-Root Superharmonic Multiple Shrinkage: Regions `A` and `B` and Minimaxity -/

/-- Maximum squared Euclidean distance `D = max_{i ≠ j} ‖θ_i - θ_j‖²` between distinct targets
(equal to `0` when `k ≤ 1`). -/
def maxTargetDistSq {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2).sup
    (fun p ↦ (⟨‖θ p.1 - θ p.2‖ ^ 2, sq_nonneg _⟩ : ℝ≥0)) : ℝ≥0)

/-- Definitional unfolding of `maxTargetDistSq`. -/
lemma maxTargetDistSq_def {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d)) :
    maxTargetDistSq θ =
      (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2).sup
        (fun p ↦ (⟨‖θ p.1 - θ p.2‖ ^ 2, sq_nonneg _⟩ : ℝ≥0)) : ℝ≥0) := rfl

/-- `maxTargetDistSq θ` is always nonnegative. -/
lemma maxTargetDistSq_nonneg {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d)) :
    0 ≤ maxTargetDistSq θ := NNReal.coe_nonneg _

/-- Any distinct pair `i ≠ j` satisfies `‖θ i - θ j‖² ≤ maxTargetDistSq θ`. -/
lemma le_maxTargetDistSq_of_ne {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d))
    {i j : Fin k} (hij : i ≠ j) : ‖θ i - θ j‖ ^ 2 ≤ maxTargetDistSq θ := by
  rw [maxTargetDistSq_def]
  have hmem : (i, j) ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin k × Fin k ↦ p.1 ≠ p.2) := by simp [hij]
  exact NNReal.coe_le_coe.2
    (Finset.le_sup (f := fun p : Fin k × Fin k ↦ (⟨‖θ p.1 - θ p.2‖ ^ 2, sq_nonneg _⟩ : ℝ≥0)) hmem)

/-- Every pair `(i, j)` (including `i = j`) satisfies `‖θ i - θ j‖² ≤ maxTargetDistSq θ`. -/
lemma le_maxTargetDistSq {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d)) (i j : Fin k) :
    ‖θ i - θ j‖ ^ 2 ≤ maxTargetDistSq θ := by
  by_cases hij : i = j
  · subst hij; simp [maxTargetDistSq_nonneg]
  · exact le_maxTargetDistSq_of_ne θ hij

/-- Pairwise Euclidean target distance bound `‖θ i - θ j‖ ≤ √(maxTargetDistSq θ)`. -/
lemma norm_sub_le_sqrt_maxTargetDistSq {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d))
    (i j : Fin k) : ‖θ i - θ j‖ ≤ √(maxTargetDistSq θ) :=
  Real.le_sqrt_of_sq_le (le_maxTargetDistSq θ i j)

/-- When `k ≥ 2`, `maxTargetDistSq θ` is attained at some distinct pair `i ≠ j`. -/
lemma exists_ne_eq_maxTargetDistSq {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) :
    ∃ i j : Fin k, i ≠ j ∧ ‖θ i - θ j‖ ^ 2 = maxTargetDistSq θ := by
  let s := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
  have hs : s.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [s, Fin.ext_iff]⟩
  obtain ⟨⟨i, j⟩, hmem, heq⟩ := Finset.exists_mem_eq_sup s hs
    (fun p : Fin k × Fin k ↦ (⟨‖θ p.1 - θ p.2‖ ^ 2, sq_nonneg _⟩ : ℝ≥0))
  exact ⟨i, j, (Finset.mem_filter.1 hmem).2,
    (NNReal.coe_mk _ _).symm.trans (congrArg NNReal.toReal heq.symm)⟩

/-- If `maxTargetDistSq θ = 0`, all targets `θ i` coincide. -/
lemma eq_of_maxTargetDistSq_eq_zero {d k : ℕ} {θ : Fin k → EuclideanSpace ℝ (Fin d)}
    (hD : maxTargetDistSq θ = 0) (i j : Fin k) : θ i = θ j := by
  have h0 : ‖θ i - θ j‖ ^ 2 = 0 := le_antisymm (hD ▸ le_maxTargetDistSq θ i j) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))

/-- Outer shrinkage region `A(θ, t₀) = {x ∈ ℝ^d | ∀ i, t₀ ≤ ‖x - θ_i‖²}`. -/
def outerShrinkageRegion {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin k, t₀ ≤ ‖x - θ i‖ ^ 2}

/-- Definitional unfolding of `outerShrinkageRegion`. -/
lemma outerShrinkageRegion_def {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    outerShrinkageRegion θ t₀ = {x | ∀ i : Fin k, t₀ ≤ ‖x - θ i‖ ^ 2} := rfl

/-- Membership characterization for `outerShrinkageRegion`. -/
@[simp, grind =]
lemma mem_outerShrinkageRegion_iff {d k : ℕ} {θ : Fin k → EuclideanSpace ℝ (Fin d)}
    {t₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ outerShrinkageRegion θ t₀ ↔ ∀ i : Fin k, t₀ ≤ ‖x - θ i‖ ^ 2 := Iff.rfl

/-- Equivalence of `outerShrinkageRegion` with `min_{1 ≤ i ≤ k} ‖x - θ_i‖² ≥ t₀` for `k ≥ 1`. -/
lemma mem_outerShrinkageRegion_iff_le_inf' {d k : ℕ} [NeZero k]
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ outerShrinkageRegion θ t₀ ↔
      t₀ ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖x - θ i‖ ^ 2) := by
  rw [mem_outerShrinkageRegion_iff, Finset.le_inf'_iff]; simp

/-- Inner shrinkage region `B(θ, s₀) = {x ∈ ℝ^d | ∀ i, ‖x - θ_i‖² ≤ s₀}`. -/
def innerShrinkageRegion {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d)) (s₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin k, ‖x - θ i‖ ^ 2 ≤ s₀}

/-- Definitional unfolding of `innerShrinkageRegion`. -/
lemma innerShrinkageRegion_def {d k : ℕ} (θ : Fin k → EuclideanSpace ℝ (Fin d)) (s₀ : ℝ) :
    innerShrinkageRegion θ s₀ = {x | ∀ i : Fin k, ‖x - θ i‖ ^ 2 ≤ s₀} := rfl

/-- Membership characterization for `innerShrinkageRegion`. -/
@[simp, grind =]
lemma mem_innerShrinkageRegion_iff {d k : ℕ} {θ : Fin k → EuclideanSpace ℝ (Fin d)}
    {s₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ innerShrinkageRegion θ s₀ ↔ ∀ i : Fin k, ‖x - θ i‖ ^ 2 ≤ s₀ := Iff.rfl

/-- Equivalence of `innerShrinkageRegion` with `max_{1 ≤ i ≤ k} ‖x - θ_i‖² ≤ s₀` for `k ≥ 1`. -/
lemma mem_innerShrinkageRegion_iff_sup'_le {d k : ℕ} [NeZero k]
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {s₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ innerShrinkageRegion θ s₀ ↔
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖x - θ i‖ ^ 2) ≤ s₀ := by
  rw [mem_innerShrinkageRegion_iff, Finset.sup'_le_iff]; simp

/-- Diagonal and off-diagonal decomposition of `m_*(x)² * steinRiskDiffEstimate m_* x` in terms of
component Laplacians and pairwise gradient inner products. -/
theorem multipleShrinkageMarginal_sq_mul_steinRiskDiffEstimate {d k : ℕ} {w : Fin k → ℝ}
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, ContDiffAt ℝ 2 f (‖x - θ i‖ ^ 2))
    (hf_ne : ∀ i, f (‖x - θ i‖ ^ 2) ≠ 0) (hm : multipleShrinkageMarginal w θ f x ≠ 0) :
    (multipleShrinkageMarginal w θ f x) ^ 2 *
        steinRiskDiffEstimate (multipleShrinkageMarginal w θ f) x =
      (∑ i : Fin k, (w i) ^ 2 *
        (2 * Δ (radialMarginal f (θ i)) x * radialMarginal f (θ i) x -
          ‖∇ (radialMarginal f (θ i)) x‖ ^ 2)) +
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        w i * w j * radialMarginal f (θ i) x * radialMarginal f (θ j) x *
          (2 * Δ (radialMarginal f (θ i)) x / radialMarginal f (θ i) x -
            ⟪∇ (radialMarginal f (θ i)) x, ∇ (radialMarginal f (θ j)) x⟫ /
              (radialMarginal f (θ i) x * radialMarginal f (θ j) x)) := by
  have h1 : (multipleShrinkageMarginal w θ f x) ^ 2 *
        steinRiskDiffEstimate (multipleShrinkageMarginal w θ f) x =
      2 * Δ (multipleShrinkageMarginal w θ f) x * multipleShrinkageMarginal w θ f x -
        ‖∇ (multipleShrinkageMarginal w θ f) x‖ ^ 2 := by
    rw [steinRiskDiffEstimate_def]; field_simp [hm]
  have hnorm : ‖∇ (multipleShrinkageMarginal w θ f) x‖ ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k,
        w i * w j * ⟪∇ (radialMarginal f (θ i)) x, ∇ (radialMarginal f (θ j)) x⟫ := by
    rw [gradient_multipleShrinkageMarginal w θ (fun i ↦ (hf i).differentiableAt (by norm_num)),
      ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hprod : 2 * Δ (multipleShrinkageMarginal w θ f) x * multipleShrinkageMarginal w θ f x =
      ∑ i : Fin k, ∑ j : Fin k,
        w i * w j * (2 * Δ (radialMarginal f (θ i)) x * radialMarginal f (θ j) x) := by
    rw [laplacian_multipleShrinkageMarginal w θ hf, multipleShrinkageMarginal_def,
      mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, hprod, hnorm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · rw [real_inner_self_eq_norm_sq]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmi : radialMarginal f (θ i) x ≠ 0 := hf_ne i
    have hmj : radialMarginal f (θ j) x ≠ 0 := hf_ne j
    field_simp [hmi, hmj]

private lemma steinRiskDiffEstimate_const_mul {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) (hmx : m x ≠ 0) :
    steinRiskDiffEstimate (fun y ↦ c * m y) x = steinRiskDiffEstimate m x := by
  change steinRiskDiffEstimate (c • m) x = steinRiskDiffEstimate m x
  rw [steinRiskDiffEstimate_def, steinRiskDiffEstimate_def, laplacian_smul c hm,
    TauCeti.gradient_const_smul, conj_trivial, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp [hc, hmx]

private lemma monotoneOn_radialShrinkageFun {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 ≤ deriv (radialShrinkageFun f) t) :
    MonotoneOn (radialShrinkageFun f) (Ici 0) := by
  have hcont : ContinuousOn (radialShrinkageFun f) (Ici 0) := fun t ht ↦
    (contDiffAt_radialShrinkageFun hf.contDiffAt (hf_pos t ht).ne').continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (radialShrinkageFun f) (interior (Ici (0 : ℝ))) := by
    rw [interior_Ici]
    exact fun t ht ↦ (contDiffAt_radialShrinkageFun hf.contDiffAt
      (hf_pos t (le_of_lt ht)).ne').differentiableAt one_ne_zero |>.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun t ht ↦ ?_
  rw [interior_Ici] at ht; exact hr' t (le_of_lt ht)

private lemma outer_cross_fraction_ge {d : ℕ} {D ρ : ℝ}
    (hD_pos : 0 < D) (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    {x θ₁ θ₂ : EuclideanSpace ℝ (Fin d)}
    (ht₁ : D / ρ ^ 2 ≤ ‖x - θ₁‖ ^ 2) (hD₁₂ : ‖θ₁ - θ₂‖ ^ 2 ≤ D) (ht₂_pos : 0 < ‖x - θ₂‖ ^ 2) :
    1 / (1 + ρ) ≤ 1 / 2 + (‖x - θ₁‖ ^ 2 - ‖θ₁ - θ₂‖ ^ 2) / (2 * ‖x - θ₂‖ ^ 2) := by
  set u := ‖x - θ₁‖ ^ 2; set v := ‖x - θ₂‖ ^ 2; set δ := ‖θ₁ - θ₂‖ ^ 2; set t₀ := D / ρ ^ 2
  have hD_le_t₀ : D ≤ t₀ :=
    (le_div_iff₀ (pow_pos hρ_pos 2)).2 (mul_le_of_le_one_right hD_pos.le (by nlinarith))
  have hδ_le_u : δ ≤ u := hD₁₂.trans (hD_le_t₀.trans ht₁)
  have ht₀_pos : 0 < t₀ := div_pos hD_pos (pow_pos hρ_pos 2)
  have hu_pos : 0 < u := lt_of_lt_of_le ht₀_pos ht₁
  have htri : √v ≤ √u + √δ := by
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    calc ‖x - θ₂‖ = ‖(x - θ₁) + (θ₁ - θ₂)‖ := by congr 1; abel
      _ ≤ ‖x - θ₁‖ + ‖θ₁ - θ₂‖ := norm_add_le _ _
  have hv_le : v ≤ (√u + √δ) ^ 2 :=
    (Real.sq_sqrt ht₂_pos.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2)
  have hsum_pos : 0 < √u + √δ :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 hu_pos) (Real.sqrt_nonneg _)
  have hstep1 : (u - δ) / (2 * (√u + √δ) ^ 2) ≤ (u - δ) / (2 * v) :=
    div_le_div_of_nonneg_left (sub_nonneg.2 hδ_le_u) (by positivity) (by linarith)
  have hstep2 : (u - δ) / (2 * (√u + √δ) ^ 2) = 1 / 2 - √δ / (√u + √δ) := by
    rw [show u - δ = (√u + √δ) * (√u - √δ) by
      rw [← sq_sub_sq, Real.sq_sqrt hu_pos.le, Real.sq_sqrt (sq_nonneg _)]]
    field_simp [hsum_pos.ne']; ring
  have hsum₀_pos : 0 < √t₀ + √δ :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 ht₀_pos) (Real.sqrt_nonneg _)
  have hstep3 : √δ / (√u + √δ) ≤ ρ / (1 + ρ) := by
    have hle_t₀ : √δ / (√u + √δ) ≤ √δ / (√t₀ + √δ) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hsum₀_pos (by linarith [Real.sqrt_le_sqrt ht₁])
    refine hle_t₀.trans ((div_le_div_iff₀ hsum₀_pos (by linarith)).2 ?_)
    have hρt₀ : ρ * √t₀ = √D := by
      dsimp [t₀]; rw [Real.sqrt_div hD_pos.le, Real.sqrt_sq hρ_pos.le, mul_div_cancel₀ _ hρ_pos.ne']
    nlinarith [Real.sqrt_le_sqrt hD₁₂]
  have h1 : 1 / (1 + ρ) = 1 - ρ / (1 + ρ) := by field_simp [show (1 + ρ) ≠ 0 by linarith]; ring
  linarith

/-- Outer-region SURE nonpositivity: if `r'(t) ≥ 0`, `0 ≤ r(t) ≤ b` with `d - 2 < b < 2 (d - 2)`,
`r(t) / t` is non-increasing on `(0, ∞)`, and `0 < ρ ≤ 1` with
`ρ ≤ (2 (d - 2) - b) / (2 b - 2 (d - 2))`, then `steinRiskDiffEstimate m_* x ≤ 0` for all
`x ∈ outerShrinkageRegion θ (maxTargetDistSq θ / ρ²)`. -/
theorem steinRiskDiffEstimate_multipleShrinkageMarginal_nonpos_on_outer {d k : ℕ} [NeZero k]
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {b ρ : ℝ}
    (hw : ∀ i, 0 < w i) (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 ≤ deriv (radialShrinkageFun f) t)
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2))
    (hr_bounds : ∀ t ≥ 0, 0 ≤ radialShrinkageFun f t ∧ radialShrinkageFun f t ≤ b)
    (hr_anti : AntitoneOn (fun t ↦ radialShrinkageFun f t / t) (Ioi 0))
    (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hρ_bound : ρ ≤ (2 * ((d : ℝ) - 2) - b) / (2 * b - 2 * ((d : ℝ) - 2)))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ outerShrinkageRegion θ (maxTargetDistSq θ / ρ ^ 2)) :
    steinRiskDiffEstimate (multipleShrinkageMarginal w θ f) x ≤ 0 := by
  set D := maxTargetDistSq θ
  rcases eq_or_lt_of_le (maxTargetDistSq_nonneg θ) with hD0 | hD_pos
  · have hθ_eq : ∀ i, θ i = θ 0 := fun i ↦ eq_of_maxTargetDistSq_eq_zero hD0.symm i 0
    have hm_eq : multipleShrinkageMarginal w θ f =
        fun y ↦ (∑ i : Fin k, w i) * radialMarginal f (θ 0) y := by
      ext y; simp [hθ_eq, Finset.sum_mul]
    have hsum_pos : 0 < ∑ i : Fin k, w i := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
    rw [hm_eq, steinRiskDiffEstimate_const_mul hsum_pos.ne'
      (contDiff_radialMarginal hf (θ 0)).contDiffAt (radialMarginal_pos hf_pos (θ 0) x).ne']
    exact (laplacian_sqrt_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos
      hf.contDiffAt (hf_pos _ (sq_nonneg _)) (hr' _ (sq_nonneg _))
      (hr_bounds _ (sq_nonneg _)).1 ((hr_bounds _ (sq_nonneg _)).2.trans hb_hi.le)).2
  · have hm_pos : 0 < multipleShrinkageMarginal w θ f x :=
      multipleShrinkageMarginal_pos hw hf_pos x
    suffices hsq : (multipleShrinkageMarginal w θ f x) ^ 2 *
        steinRiskDiffEstimate (multipleShrinkageMarginal w θ f) x ≤ 0 by
      nlinarith [pow_pos hm_pos 2]
    rw [multipleShrinkageMarginal_sq_mul_steinRiskDiffEstimate
      (fun _ ↦ hf.contDiffAt) (fun _ ↦ (hf_pos _ (sq_nonneg _)).ne') hm_pos.ne']
    refine add_nonpos (Finset.sum_nonpos fun i _ ↦ ?_)
      (Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_)
    · refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
      have hmi_pos : 0 < radialMarginal f (θ i) x := radialMarginal_pos hf_pos (θ i) x
      have hsure_i := (laplacian_sqrt_radialMarginal_nonpos_and_steinRiskDiffEstimate_nonpos
        hf.contDiffAt hmi_pos (hr' _ (sq_nonneg _))
        (hr_bounds _ (sq_nonneg _)).1 ((hr_bounds _ (sq_nonneg _)).2.trans hb_hi.le)).2
      have hid : 2 * Δ (radialMarginal f (θ i)) x * radialMarginal f (θ i) x -
            ‖∇ (radialMarginal f (θ i)) x‖ ^ 2 =
          (radialMarginal f (θ i) x) ^ 2 * steinRiskDiffEstimate (radialMarginal f (θ i)) x := by
        rw [steinRiskDiffEstimate_def]; field_simp [hmi_pos.ne']
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hsure_i
    · have hw_prod : 0 ≤ w i * w j * radialMarginal f (θ i) x * radialMarginal f (θ j) x :=
        mul_nonneg (mul_nonneg (mul_nonneg (hw i).le (hw j).le)
          (radialMarginal_pos hf_pos (θ i) x).le) (radialMarginal_pos hf_pos (θ j) x).le
      refine mul_nonpos_of_nonneg_of_nonpos hw_prod ?_
      set ti := ‖x - θ i‖ ^ 2; set tj := ‖x - θ j‖ ^ 2
      set Dij := ‖θ i - θ j‖ ^ 2; set r := radialShrinkageFun f
      have ht₀_pos : 0 < D / ρ ^ 2 := div_pos hD_pos (pow_pos hρ_pos 2)
      have hti_pos : 0 < ti := lt_of_lt_of_le ht₀_pos (hx i)
      have htj_pos : 0 < tj := lt_of_lt_of_le ht₀_pos (hx j)
      have hxi : x ≠ θ i := fun h ↦ by simp [ti, h] at hti_pos
      rw [two_mul_laplacian_div_sub_inner_gradient_radialMarginal hxi hf.contDiffAt
        (hf.differentiable (by norm_num) _) (hf_pos _ (sq_nonneg _)).ne'
        (hf_pos _ (sq_nonneg _)).ne']
      have hpol : ⟪x - θ i, x - θ j⟫ = (ti + tj - Dij) / 2 := by
        have hns := norm_sub_sq_real (x - θ i) (x - θ j)
        rw [show (x - θ i) - (x - θ j) = θ j - θ i by abel, norm_sub_rev (θ j) (θ i)] at hns
        dsimp [ti, tj, Dij]; linarith
      rw [hpol]
      have hr'_nn : 0 ≤ deriv r ti := hr' ti hti_pos.le
      rcases eq_or_lt_of_le (hr_bounds ti hti_pos.le).1 with hrti0 | hrti_pos
      · change 2 * (r ti / ti) * (-((d : ℝ) - 2) + r ti) - 4 * deriv r ti -
            r ti / ti * (r tj / tj) * ((ti + tj - Dij) / 2) ≤ 0
        rw [← hrti0]; simp; linarith
      · have hmono := monotoneOn_radialShrinkageFun hf hf_pos hr'
        have hpos1 : 0 < 1 / (1 + ρ) := by positivity
        have hQ_ge : 1 / (1 + ρ) ≤ (r tj / r ti) * ((ti + tj - Dij) / (2 * tj)) := by
          rcases le_or_gt ti tj with hij_le | hij_gt
          · have hrat : 1 ≤ r tj / r ti :=
              (one_le_div hrti_pos).2 (hmono hti_pos.le htj_pos.le hij_le)
            have hfrac := outer_cross_fraction_ge hD_pos hρ_pos hρ_le_one (hx i)
              (le_maxTargetDistSq θ i j) htj_pos
            have hsplit : (ti + tj - Dij) / (2 * tj) = 1 / 2 + (ti - Dij) / (2 * tj) := by
              field_simp [htj_pos.ne']; ring
            calc 1 / (1 + ρ) ≤ (ti + tj - Dij) / (2 * tj) := by linarith
              _ = 1 * ((ti + tj - Dij) / (2 * tj)) := (one_mul _).symm
              _ ≤ (r tj / r ti) * ((ti + tj - Dij) / (2 * tj)) :=
                  mul_le_mul_of_nonneg_right hrat (by linarith)
          · have hrat : 1 ≤ (r tj / tj) / (r ti / ti) :=
              (one_le_div (div_pos hrti_pos hti_pos)).2 (hr_anti htj_pos hti_pos hij_gt.le)
            have hfrac := outer_cross_fraction_ge hD_pos hρ_pos hρ_le_one (hx j)
              (le_maxTargetDistSq θ j i) hti_pos
            rw [norm_sub_rev (θ j) (θ i)] at hfrac
            have hrew : (r tj / r ti) * ((ti + tj - Dij) / (2 * tj)) =
                ((r tj / tj) / (r ti / ti)) * ((ti + tj - Dij) / (2 * ti)) := by
              field_simp [hrti_pos.ne', hti_pos.ne', htj_pos.ne']
            have hsplit : (ti + tj - Dij) / (2 * ti) = 1 / 2 + (tj - Dij) / (2 * ti) := by
              field_simp [hti_pos.ne']; ring
            rw [hrew]
            calc 1 / (1 + ρ) ≤ (ti + tj - Dij) / (2 * ti) := by linarith
              _ = 1 * ((ti + tj - Dij) / (2 * ti)) := (one_mul _).symm
              _ ≤ ((r tj / tj) / (r ti / ti)) * ((ti + tj - Dij) / (2 * ti)) :=
                  mul_le_mul_of_nonneg_right hrat (by linarith)
        have hb_rho : b * (2 - 1 / (1 + ρ)) ≤ 2 * ((d : ℝ) - 2) := by
          have hρ_mul : ρ * (2 * b - 2 * ((d : ℝ) - 2)) ≤ 2 * ((d : ℝ) - 2) - b :=
            (le_div_iff₀ (by linarith)).1 hρ_bound
          have h1ρ_pos : 0 < 1 + ρ := by linarith
          rw [show 2 - 1 / (1 + ρ) = (1 + 2 * ρ) / (1 + ρ) by field_simp [h1ρ_pos.ne']; ring,
            ← mul_div_assoc, div_le_iff₀ h1ρ_pos]; linarith
        have h2rho_pos : 0 ≤ 2 - 1 / (1 + ρ) := by
          linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 1 + ρ) (by linarith)]
        have hmain_inner : -2 * ((d : ℝ) - 2) +
            r ti * (2 - (r tj / r ti) * ((ti + tj - Dij) / (2 * tj))) ≤ 0 := by
          have h1 : r ti * (2 - (r tj / r ti) * ((ti + tj - Dij) / (2 * tj))) ≤
              r ti * (2 - 1 / (1 + ρ)) := mul_le_mul_of_nonneg_left (by linarith) hrti_pos.le
          have h2 : r ti * (2 - 1 / (1 + ρ)) ≤ b * (2 - 1 / (1 + ρ)) :=
            mul_le_mul_of_nonneg_right (hr_bounds ti hti_pos.le).2 h2rho_pos
          linarith
        have halg : 2 * (r ti / ti) * (-((d : ℝ) - 2) + r ti) -
              r ti / ti * (r tj / tj) * ((ti + tj - Dij) / 2) =
            (r ti / ti) * (-2 * ((d : ℝ) - 2) +
              r ti * (2 - (r tj / r ti) * ((ti + tj - Dij) / (2 * tj)))) := by
          field_simp [hrti_pos.ne', hti_pos.ne', htj_pos.ne']; ring
        have hprod_nonpos :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg hrti_pos.le hti_pos.le) hmain_inner
        change 2 * (r ti / ti) * (-((d : ℝ) - 2) + r ti) - 4 * deriv r ti -
            r ti / ti * (r tj / tj) * ((ti + tj - Dij) / 2) ≤ 0
        linarith

/-- Covering decomposition of `ℝ^d` into overlapping outer and inner shrinkage regions: whenever
`0 ≤ s₀` and `√t₀ + √(maxTargetDistSq θ) ≤ √s₀`,
`outerShrinkageRegion θ t₀ ∪ innerShrinkageRegion θ s₀ = Set.univ`. -/
theorem outerShrinkageRegion_union_innerShrinkageRegion_eq_univ {d k : ℕ}
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) {t₀ s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) (h : √t₀ + √(maxTargetDistSq θ) ≤ √s₀) :
    outerShrinkageRegion θ t₀ ∪ innerShrinkageRegion θ s₀ = Set.univ := by
  ext x
  simp only [mem_union, mem_outerShrinkageRegion_iff, mem_innerShrinkageRegion_iff, mem_univ,
    iff_true]
  by_cases hx : ∀ i : Fin k, t₀ ≤ ‖x - θ i‖ ^ 2
  · exact Or.inl hx
  · push Not at hx; obtain ⟨i, hi⟩ := hx; refine Or.inr fun j ↦ ?_
    have htri : ‖x - θ j‖ ≤ √s₀ := by
      calc ‖x - θ j‖ = ‖(x - θ i) + (θ i - θ j)‖ := by congr 1; abel
        _ ≤ ‖x - θ i‖ + ‖θ i - θ j‖ := norm_add_le _ _
        _ ≤ √t₀ + √(maxTargetDistSq θ) :=
            add_le_add (Real.le_sqrt_of_sq_le hi.le) (norm_sub_le_sqrt_maxTargetDistSq θ i j)
        _ ≤ √s₀ := h
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (Real.sq_sqrt hs₀)

/-- Square-root superharmonic multiple-shrinkage minimaxity: if `r'(t) ≥ 0`, `0 ≤ r(t) ≤ b` with
`d - 2 < b < 2 (d - 2)`, `r(t) / t` is non-increasing on `(0, ∞)`, and `r(t) ≤ d - 2` on `[0, s₀]`
where `√s₀ ≥ √D (1 + 1 / ρ)` for some `0 < ρ ≤ 1` with
`ρ ≤ (2 (d - 2) - b) / (2 b - 2 (d - 2))`, then `steinRiskDiffEstimate m_* x ≤ 0` everywhere and
`multipleShrinkageEstimator w θ f` is minimax. -/
theorem isMinimaxEstimator_multipleShrinkageEstimator {d k : ℕ} {w : Fin k → ℝ}
    {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {b ρ s₀ : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 ≤ deriv (radialShrinkageFun f) t)
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2))
    (hr_bounds : ∀ t ≥ 0, 0 ≤ radialShrinkageFun f t ∧ radialShrinkageFun f t ≤ b)
    (hr_anti : AntitoneOn (fun t ↦ radialShrinkageFun f t / t) (Ioi 0))
    (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hρ_bound : ρ ≤ (2 * ((d : ℝ) - 2) - b) / (2 * b - 2 * ((d : ℝ) - 2)))
    (hs₀_nn : 0 ≤ s₀) (hs₀_ge : √(maxTargetDistSq θ) * (1 + 1 / ρ) ≤ √s₀)
    (hr_inner : ∀ t, 0 ≤ t → t ≤ s₀ → radialShrinkageFun f t ≤ (d : ℝ) - 2) :
    (∀ x, steinRiskDiffEstimate (multipleShrinkageMarginal w θ f) x ≤ 0) ∧
      IsMinimaxEstimator (multipleShrinkageEstimator w θ f) := by
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_eq_one hw_nn hw_sum
  let _ : NeZero k := ⟨(Fin.pos i₀).ne'⟩
  set t₀ := maxTargetDistSq θ / ρ ^ 2
  have hcover_ineq : √t₀ + √(maxTargetDistSq θ) ≤ √s₀ := by
    have hsqrt_t₀ : √t₀ = √(maxTargetDistSq θ) / ρ := by
      dsimp [t₀]; rw [Real.sqrt_div (maxTargetDistSq_nonneg θ), Real.sqrt_sq hρ_pos.le]
    linarith [show √(maxTargetDistSq θ) / ρ + √(maxTargetDistSq θ) =
      √(maxTargetDistSq θ) * (1 + 1 / ρ) by ring]
  have hcover := outerShrinkageRegion_union_innerShrinkageRegion_eq_univ θ hs₀_nn hcover_ineq
  have hm_pos : ∀ x, 0 < multipleShrinkageMarginal w θ f x :=
    fun x ↦ multipleShrinkageMarginal_pos hw hf_pos x
  have hsure : ∀ x, steinRiskDiffEstimate (multipleShrinkageMarginal w θ f) x ≤ 0 := fun x ↦ by
    have hmem : x ∈ outerShrinkageRegion θ t₀ ∪ innerShrinkageRegion θ s₀ := by
      rw [hcover]; trivial
    rcases hmem with hxA | hxB
    · exact steinRiskDiffEstimate_multipleShrinkageMarginal_nonpos_on_outer hw hf hf_pos hr'
        hb_lo hb_hi hr_bounds hr_anti hρ_pos hρ_le_one hρ_bound hxA
    · exact steinRiskDiffEstimate_nonpos_of_laplacian_nonpos (hm_pos x)
        (laplacian_multipleShrinkageMarginal_nonpos hw_nn (fun _ ↦ hf.contDiffAt)
          (fun _ ↦ hf_pos _ (sq_nonneg _)) (fun _ ↦ hr' _ (sq_nonneg _))
          (fun _ ↦ (hr_bounds _ (sq_nonneg _)).1) (fun i ↦ hr_inner _ (sq_nonneg _) (hxB i)))
  have hr_bd : ∃ M₀ : ℝ, ∀ t ≥ 0, |radialShrinkageFun f t| ≤ M₀ :=
    ⟨b, fun t ht ↦ by rw [abs_of_nonneg (hr_bounds t ht).1]; exact (hr_bounds t ht).2⟩
  obtain ⟨M, _, hM⟩ := exists_bound_norm_gradient_div_multipleShrinkageMarginal
    hw_nn ⟨i₀, hi₀⟩ θ (hf.of_le one_le_two) hf_pos hr_bd
  exact ⟨hsure, isMinimaxEstimator_brownEstimator_of_bounded_score
    (contDiff_multipleShrinkageMarginal w θ hf) hm_pos ⟨M, hM⟩ hsure⟩

/-! ### 4. Rescaling Marginals, Threshold Characterization, and Pseudo-Bayes Family -/

/-- Rescaled radial profile `f_a(t) = f(t / a) / a^{d / 2}` corresponding to the rescaled marginal
density `m_a(x) = a^{-d / 2} f(‖x‖² / a)`. -/
def rescaledRadialProfile (d : ℕ) (f : ℝ → ℝ) (a t : ℝ) : ℝ := f (t / a) / a ^ ((d : ℝ) / 2)

/-- Definitional unfolding of `rescaledRadialProfile`. -/
lemma rescaledRadialProfile_def (d : ℕ) (f : ℝ → ℝ) (a t : ℝ) :
    rescaledRadialProfile d f a t = f (t / a) / a ^ ((d : ℝ) / 2) := rfl

/-- Evaluation of `rescaledRadialProfile` at `t`. -/
@[simp, grind =]
lemma rescaledRadialProfile_apply (d : ℕ) (f : ℝ → ℝ) (a t : ℝ) :
    rescaledRadialProfile d f a t = f (t / a) / a ^ ((d : ℝ) / 2) := rfl

/-- At unit scale `a = 1`, `rescaledRadialProfile d f 1 = f`. -/
lemma rescaledRadialProfile_one (d : ℕ) (f : ℝ → ℝ) : rescaledRadialProfile d f 1 = f := by
  ext t; simp

/-- Positivity of `rescaledRadialProfile d f a` on `[0, ∞)` when `a > 0` and `f > 0` on `[0, ∞)`. -/
lemma rescaledRadialProfile_pos {d : ℕ} {f : ℝ → ℝ} {a t : ℝ}
    (ha : 0 < a) (hf : ∀ u ≥ 0, 0 < f u) (ht : 0 ≤ t) : 0 < rescaledRadialProfile d f a t :=
  div_pos (hf _ (div_nonneg ht ha.le)) (Real.rpow_pos_of_pos ha _)

/-- Smoothness transfer for `rescaledRadialProfile`. -/
lemma contDiff_rescaledRadialProfile {d : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (a : ℝ) : ContDiff ℝ n (rescaledRadialProfile d f a) :=
  (hf.comp (contDiff_id.div_const a)).div_const _

/-- Derivative of the rescaled radial profile: for `a > 0`,
`deriv (rescaledRadialProfile d f a) t = deriv f (t / a) / a^{d / 2 + 1}`. -/
theorem deriv_rescaledRadialProfile {d : ℕ} (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    deriv (rescaledRadialProfile d f a) t = deriv f (t / a) / a ^ ((d : ℝ) / 2 + 1) := by
  have hfun : rescaledRadialProfile d f a = fun u ↦ (a ^ ((d : ℝ) / 2))⁻¹ * f (a⁻¹ * u) := by
    ext u; rw [rescaledRadialProfile_def, div_eq_inv_mul (f _), div_eq_inv_mul u a]
  rw [hfun, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, ← div_eq_inv_mul t a,
    Real.rpow_add ha, Real.rpow_one]
  have ha_pow : a ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp [ha.ne', ha_pow]

/-- Scale-equivariance of the radial shrinkage function: for `a > 0`,
`radialShrinkageFun (rescaledRadialProfile d f a) t = radialShrinkageFun f (t / a)`. -/
theorem radialShrinkageFun_rescaledRadialProfile {d : ℕ} (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    radialShrinkageFun (rescaledRadialProfile d f a) t = radialShrinkageFun f (t / a) := by
  rw [radialShrinkageFun_def, radialShrinkageFun_def, deriv_rescaledRadialProfile f ha t,
    rescaledRadialProfile_def, Real.rpow_add ha, Real.rpow_one]
  have ha_pow : a ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  by_cases hft : f (t / a) = 0
  · simp [hft]
  · field_simp [ha.ne', ha_pow, hft]

/-- Derivative of the rescaled radial shrinkage function: for `a > 0`,
`deriv (radialShrinkageFun (rescaledRadialProfile d f a)) t` equals
`deriv (radialShrinkageFun f) (t / a) / a`. -/
theorem deriv_radialShrinkageFun_rescaledRadialProfile {d : ℕ} (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (t : ℝ) : deriv (radialShrinkageFun (rescaledRadialProfile d f a)) t =
      deriv (radialShrinkageFun f) (t / a) / a := by
  have hfun : radialShrinkageFun (rescaledRadialProfile d f a) =
      fun u ↦ radialShrinkageFun f (a⁻¹ * u) := by
    ext u; rw [radialShrinkageFun_rescaledRadialProfile f ha u, div_eq_inv_mul]
  rw [hfun, deriv_comp_mul_left, smul_eq_mul, ← div_eq_inv_mul t a, inv_mul_eq_div]

private lemma antitoneOn_radialShrinkageFun_div_rescaledRadialProfile {d : ℕ} {f : ℝ → ℝ}
    {a : ℝ} (ha : 0 < a) (hr_anti : AntitoneOn (fun t ↦ radialShrinkageFun f t / t) (Ioi 0)) :
    AntitoneOn (fun t ↦ radialShrinkageFun (rescaledRadialProfile d f a) t / t) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle; dsimp only
  have ht₁_pos : 0 < t₁ := ht₁; have ht₂_pos : 0 < t₂ := ht₂
  rw [radialShrinkageFun_rescaledRadialProfile f ha t₁,
    radialShrinkageFun_rescaledRadialProfile f ha t₂,
    show radialShrinkageFun f (t₂ / a) / t₂ =
      (radialShrinkageFun f (t₂ / a) / (t₂ / a)) / a by field_simp [ha.ne'],
    show radialShrinkageFun f (t₁ / a) / t₁ =
      (radialShrinkageFun f (t₁ / a) / (t₁ / a)) / a by field_simp [ha.ne']]
  exact div_le_div_of_nonneg_right
    (hr_anti (div_pos ht₁_pos ha) (div_pos ht₂_pos ha)
      (div_le_div_of_nonneg_right hle ha.le)) ha.le

/-- Generalized inverse threshold `r⁻¹(d - 2) = inf {t > 0 | d - 2 ≤ r(t)}` at which a shrinkage
function `r` reaches `d - 2`. -/
def shrinkageThreshold (d : ℕ) (r : ℝ → ℝ) : ℝ := sInf {t : ℝ | 0 < t ∧ (d : ℝ) - 2 ≤ r t}

/-- Definitional unfolding of `shrinkageThreshold`. -/
lemma shrinkageThreshold_def (d : ℕ) (r : ℝ → ℝ) :
    shrinkageThreshold d r = sInf {t : ℝ | 0 < t ∧ (d : ℝ) - 2 ≤ r t} := rfl

/-- Strict monotonicity of `radialShrinkageFun f` on `[0, ∞)` when `f` is `C²` and positive on
`[0, ∞)` with `deriv (radialShrinkageFun f) t > 0` for `t ≥ 0`. -/
theorem strictMonoOn_radialShrinkageFun {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ t ≥ 0, 0 < f t) (hr' : ∀ t ≥ 0, 0 < deriv (radialShrinkageFun f) t) :
    StrictMonoOn (radialShrinkageFun f) (Ici 0) := by
  have hcont : ContinuousOn (radialShrinkageFun f) (Ici 0) := fun t ht ↦
    (contDiffAt_radialShrinkageFun hf.contDiffAt (hf_pos t ht).ne').continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun t ht ↦ ?_
  rw [interior_Ici] at ht; exact hr' t (le_of_lt ht)

private lemma exists_unique_and_eq_shrinkageThreshold {d : ℕ} {f : ℝ → ℝ} {b : ℝ}
    (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 < deriv (radialShrinkageFun f) t)
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2))
    (hb_sup : sSup (radialShrinkageFun f '' Ici 0) = b) :
    0 < shrinkageThreshold d (radialShrinkageFun f) ∧
      radialShrinkageFun f (shrinkageThreshold d (radialShrinkageFun f)) = (d : ℝ) - 2 ∧
      (∃! t₀ : ℝ, 0 < t₀ ∧ radialShrinkageFun f t₀ = (d : ℝ) - 2) ∧
      (∀ t ≥ 0, radialShrinkageFun f t ≤ (d : ℝ) - 2 ↔
        t ≤ shrinkageThreshold d (radialShrinkageFun f)) := by
  set r := radialShrinkageFun f
  have hd2_pos : 0 < (d : ℝ) - 2 := by linarith
  have hstrict : StrictMonoOn r (Ici 0) := strictMonoOn_radialShrinkageFun hf hf_pos hr'
  have hcont : ContinuousOn r (Ici 0) := fun t ht ↦
    (contDiffAt_radialShrinkageFun hf.contDiffAt (hf_pos t ht).ne').continuousAt.continuousWithinAt
  have hex_gt : ∃ t₁ ≥ 0, (d : ℝ) - 2 < r t₁ := by
    by_contra! hall
    have hle : sSup (r '' Ici (0 : ℝ)) ≤ (d : ℝ) - 2 := by
      refine csSup_le ⟨r 0, 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩; exact hall t ht
    linarith [hb_sup ▸ hle]
  obtain ⟨t₁, ht₁_nn, ht₁_gt⟩ := hex_gt
  have hr0 : r 0 = 0 := radialShrinkageFun_zero f
  obtain ⟨t₀, ⟨ht₀_nn, _⟩, ht₀_eq⟩ :=
    intermediate_value_Icc ht₁_nn (hcont.mono Icc_subset_Ici_self) ⟨by linarith, ht₁_gt.le⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nn fun h0 ↦ by linarith [h0 ▸ ht₀_eq]
  have hset_eq : {t : ℝ | 0 < t ∧ (d : ℝ) - 2 ≤ r t} = Ici t₀ := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_Ici]
    refine ⟨fun ⟨ht_pos, hle⟩ ↦ ?_, fun hge ↦ ⟨lt_of_lt_of_le ht₀_pos hge,
      ht₀_eq ▸ hstrict.monotoneOn ht₀_pos.le (ht₀_pos.le.trans hge) hge⟩⟩
    by_contra hlt; push Not at hlt
    linarith [hstrict ht_pos.le ht₀_pos.le hlt]
  have hthresh_eq : shrinkageThreshold d r = t₀ := by
    rw [shrinkageThreshold_def, hset_eq, csInf_Ici]
  refine ⟨hthresh_eq ▸ ht₀_pos, hthresh_eq.symm ▸ ht₀_eq, ⟨t₀, ⟨ht₀_pos, ht₀_eq⟩, ?_⟩, ?_⟩
  · rintro y ⟨hy_pos, hy_eq⟩
    exact hstrict.injOn hy_pos.le ht₀_pos.le (hy_eq.trans ht₀_eq.symm)
  · intro t ht
    rw [hthresh_eq, ← ht₀_eq]
    exact ⟨fun hle ↦ by by_contra hgt; push Not at hgt; linarith [hstrict ht₀_pos.le ht hgt],
      fun hle ↦ hstrict.monotoneOn ht ht₀_pos.le hle⟩

/-- Under strict monotonicity of `r = radialShrinkageFun f` and
`d - 2 < sup_{t ≥ 0} r(t) < 2 (d - 2)`, there is a unique `t₀ > 0` with `r(t₀) = d - 2`, and
`shrinkageThreshold d r` is positive and attains `r (shrinkageThreshold d r) = d - 2`. -/
theorem shrinkageThreshold_pos_and_radialShrinkageFun_eq {d : ℕ} {f : ℝ → ℝ} {b : ℝ}
    (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 < deriv (radialShrinkageFun f) t)
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2))
    (hb_sup : sSup (radialShrinkageFun f '' Ici 0) = b) :
    0 < shrinkageThreshold d (radialShrinkageFun f) ∧
      radialShrinkageFun f (shrinkageThreshold d (radialShrinkageFun f)) = (d : ℝ) - 2 ∧
      ∃! t₀ : ℝ, 0 < t₀ ∧ radialShrinkageFun f t₀ = (d : ℝ) - 2 := by
  obtain ⟨hpos, heq, hex, _⟩ :=
    exists_unique_and_eq_shrinkageThreshold hf hf_pos hr' hb_lo hb_hi hb_sup
  exact ⟨hpos, heq, hex⟩

/-- Equivalence `r(t) ≤ d - 2 ↔ t ≤ shrinkageThreshold d r` for `t ≥ 0` when `r` is strictly
increasing on `[0, ∞)` with `d - 2 < sup_{t ≥ 0} r(t) < 2 (d - 2)`. -/
theorem radialShrinkageFun_le_sub_two_iff_le_shrinkageThreshold {d : ℕ} {f : ℝ → ℝ} {b : ℝ}
    (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 < deriv (radialShrinkageFun f) t)
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2))
    (hb_sup : sSup (radialShrinkageFun f '' Ici 0) = b) {t : ℝ} (ht : 0 ≤ t) :
    radialShrinkageFun f t ≤ (d : ℝ) - 2 ↔
      t ≤ shrinkageThreshold d (radialShrinkageFun f) :=
  (exists_unique_and_eq_shrinkageThreshold hf hf_pos hr' hb_lo hb_hi hb_sup).2.2.2 t ht

/-- Minimaxity of the multiple shrinkage estimator constructed from the rescaled radial profile
`rescaledRadialProfile d f a` whenever `a > 0` satisfies
`maxTargetDistSq θ / shrinkageThreshold d r * (1 + 1 / ρ)² ≤ a`. -/
theorem isMinimaxEstimator_multipleShrinkageEstimator_rescaledRadialProfile {d k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {b ρ a : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 < deriv (radialShrinkageFun f) t)
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2))
    (hr_bounds : ∀ t ≥ 0, 0 ≤ radialShrinkageFun f t ∧ radialShrinkageFun f t ≤ b)
    (hb_sup : sSup (radialShrinkageFun f '' Ici 0) = b)
    (hr_anti : AntitoneOn (fun t ↦ radialShrinkageFun f t / t) (Ioi 0))
    (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hρ_bound : ρ ≤ (2 * ((d : ℝ) - 2) - b) / (2 * b - 2 * ((d : ℝ) - 2))) (ha_pos : 0 < a)
    (ha_ge : maxTargetDistSq θ / shrinkageThreshold d (radialShrinkageFun f) *
      (1 + 1 / ρ) ^ 2 ≤ a) :
    IsMinimaxEstimator (multipleShrinkageEstimator w θ (rescaledRadialProfile d f a)) := by
  obtain ⟨ht_pos, _, _, hiff⟩ :=
    exists_unique_and_eq_shrinkageThreshold hf hf_pos hr' hb_lo hb_hi hb_sup
  set s₀ := maxTargetDistSq θ * (1 + 1 / ρ) ^ 2
  have hs₀_nn : 0 ≤ s₀ := mul_nonneg (maxTargetDistSq_nonneg θ) (sq_nonneg _)
  have hs₀_ge : √(maxTargetDistSq θ) * (1 + 1 / ρ) ≤ √s₀ := by
    dsimp [s₀]; rw [Real.sqrt_mul (maxTargetDistSq_nonneg θ), Real.sqrt_sq (by positivity)]
  refine (isMinimaxEstimator_multipleShrinkageEstimator hw hw_sum
    (contDiff_rescaledRadialProfile hf a) (fun t ht ↦ rescaledRadialProfile_pos ha_pos hf_pos ht)
    (fun t ht ↦ ?_) hb_lo hb_hi (fun t ht ↦ ?_)
    (antitoneOn_radialShrinkageFun_div_rescaledRadialProfile ha_pos hr_anti)
    hρ_pos hρ_le_one hρ_bound hs₀_nn hs₀_ge fun t ht hts₀ ↦ ?_).2
  · rw [deriv_radialShrinkageFun_rescaledRadialProfile f ha_pos t]
    exact div_nonneg (hr' _ (div_nonneg ht ha_pos.le)).le ha_pos.le
  · rw [radialShrinkageFun_rescaledRadialProfile f ha_pos t]
    exact hr_bounds _ (div_nonneg ht ha_pos.le)
  · rw [radialShrinkageFun_rescaledRadialProfile f ha_pos t, hiff (t / a) (div_nonneg ht ha_pos.le),
      div_le_iff₀ ha_pos]
    have hmul := mul_le_mul_of_nonneg_left ha_ge ht_pos.le
    have hrew : shrinkageThreshold d (radialShrinkageFun f) *
        (maxTargetDistSq θ / shrinkageThreshold d (radialShrinkageFun f) * (1 + 1 / ρ) ^ 2) =
        s₀ := by dsimp [s₀]; field_simp [ht_pos.ne']
    linarith

/-- Unrescaled multiple-shrinkage minimaxity (`a = 1`): when the targets are close enough that
`maxTargetDistSq θ ≤ shrinkageThreshold d r / (1 + 1 / ρ)²`, the unrescaled multiple shrinkage
estimator `multipleShrinkageEstimator w θ f` is minimax. -/
theorem isMinimaxEstimator_multipleShrinkageEstimator_of_maxTargetDistSq_le {d k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ} {b ρ : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hf : ContDiff ℝ 2 f) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hr' : ∀ t ≥ 0, 0 < deriv (radialShrinkageFun f) t)
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2))
    (hr_bounds : ∀ t ≥ 0, 0 ≤ radialShrinkageFun f t ∧ radialShrinkageFun f t ≤ b)
    (hb_sup : sSup (radialShrinkageFun f '' Ici 0) = b)
    (hr_anti : AntitoneOn (fun t ↦ radialShrinkageFun f t / t) (Ioi 0))
    (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hρ_bound : ρ ≤ (2 * ((d : ℝ) - 2) - b) / (2 * b - 2 * ((d : ℝ) - 2)))
    (hD_le : maxTargetDistSq θ ≤ shrinkageThreshold d (radialShrinkageFun f) / (1 + 1 / ρ) ^ 2) :
    IsMinimaxEstimator (multipleShrinkageEstimator w θ f) := by
  obtain ⟨ht_pos, _, _⟩ :=
    shrinkageThreshold_pos_and_radialShrinkageFun_eq hf hf_pos hr' hb_lo hb_hi hb_sup
  have ha_ge : maxTargetDistSq θ / shrinkageThreshold d (radialShrinkageFun f) *
      (1 + 1 / ρ) ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one ht_pos]; exact (le_div_iff₀ (by positivity)).1 hD_le
  simpa [rescaledRadialProfile_one] using
    isMinimaxEstimator_multipleShrinkageEstimator_rescaledRadialProfile hw hw_sum hf hf_pos hr'
      hb_lo hb_hi hr_bounds hb_sup hr_anti hρ_pos hρ_le_one hρ_bound zero_lt_one ha_ge

/-- Smooth globally positive pseudo-Bayes radial profile equal to `(1 + t)^{-b / 2}` for every
`t ≥ -1 / 4` (and hence identically `(1 + ‖x - θ_i‖²)^{-b / 2}` at every `x ∈ ℝ^d`). -/
def pseudoBayesProfile (b t : ℝ) : ℝ :=
  (1 + t * Real.smoothTransition (2 * t + 3 / 2)) ^ (-b / 2)

/-- Definitional unfolding of `pseudoBayesProfile`. -/
lemma pseudoBayesProfile_def (b t : ℝ) :
    pseudoBayesProfile b t = (1 + t * Real.smoothTransition (2 * t + 3 / 2)) ^ (-b / 2) := rfl

private lemma smooth_base_ge_quarter (t : ℝ) :
    1 / 4 ≤ 1 + t * Real.smoothTransition (2 * t + 3 / 2) := by
  rcases le_or_gt t (-3 / 4) with ht_lo | ht_gt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]; norm_num
  · rcases lt_or_ge t 0 with ht_neg | ht_nn
    · have hmul : t ≤ t * Real.smoothTransition (2 * t + 3 / 2) := by
        nlinarith [Real.smoothTransition.le_one (2 * t + 3 / 2),
          Real.smoothTransition.nonneg (2 * t + 3 / 2)]
      linarith
    · linarith [mul_nonneg ht_nn (Real.smoothTransition.nonneg (2 * t + 3 / 2))]

/-- Strict positivity of `pseudoBayesProfile b t` for all `b, t : ℝ`. -/
lemma pseudoBayesProfile_pos (b t : ℝ) : 0 < pseudoBayesProfile b t :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (smooth_base_ge_quarter t)) _

/-- Global `C^n` smoothness of `pseudoBayesProfile b` on all of `ℝ` for every `n : ℕ∞`. -/
lemma contDiff_pseudoBayesProfile (b : ℝ) {n : ℕ∞} : ContDiff ℝ n (pseudoBayesProfile b) := by
  rw [contDiff_iff_contDiffAt]; intro t
  have haff : ContDiff ℝ n (fun u : ℝ ↦ 2 * u + 3 / 2) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hbase : ContDiff ℝ n (fun u : ℝ ↦ 1 + u * Real.smoothTransition (2 * u + 3 / 2)) :=
    contDiff_const.add (contDiff_id.mul (Real.smoothTransition.contDiff.comp haff))
  exact hbase.contDiffAt.rpow_const_of_ne
    (lt_of_lt_of_le (by norm_num) (smooth_base_ge_quarter t)).ne'

/-- Exact agreement `pseudoBayesProfile b t = (1 + t)^{-b / 2}` for all `t ≥ -1 / 4`. -/
lemma pseudoBayesProfile_eq_of_ge_neg_quarter {b t : ℝ} (ht : -1 / 4 ≤ t) :
    pseudoBayesProfile b t = (1 + t) ^ (-b / 2) := by
  rw [pseudoBayesProfile_def, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Exact agreement `pseudoBayesProfile b t = (1 + t)^{-b / 2}` for all `t ≥ 0`. -/
lemma pseudoBayesProfile_of_nonneg {b t : ℝ} (ht : 0 ≤ t) :
    pseudoBayesProfile b t = (1 + t) ^ (-b / 2) :=
  pseudoBayesProfile_eq_of_ge_neg_quarter (by linarith)

/-- At `t = 0`, `pseudoBayesProfile b 0 = 1`. -/
@[simp, grind =] lemma pseudoBayesProfile_zero (b : ℝ) : pseudoBayesProfile b 0 = 1 := by
  rw [pseudoBayesProfile_of_nonneg le_rfl]; simp

/-- Exact formula `m_i(x) = (1 + ‖x - θ₀‖²)^{-b / 2}` for `radialMarginal (pseudoBayesProfile b)`
at every `x ∈ ℝ^d`. -/
theorem radialMarginal_pseudoBayesProfile {d : ℕ} (b : ℝ) (θ₀ x : EuclideanSpace ℝ (Fin d)) :
    radialMarginal (pseudoBayesProfile b) θ₀ x = (1 + ‖x - θ₀‖ ^ 2) ^ (-b / 2) :=
  pseudoBayesProfile_of_nonneg (sq_nonneg _)

/-- Exact rescaled mixture marginal formula
`m_{*a}(x) = ∑ i, w_i (1 + ‖x - θ_i‖² / a)^{-b / 2} / a^{d / 2}` at every `x ∈ ℝ^d` for `a > 0`. -/
theorem multipleShrinkageMarginal_rescaledRadialProfile_pseudoBayesProfile {d k : ℕ}
    (w : Fin k → ℝ) (θ : Fin k → EuclideanSpace ℝ (Fin d)) (b : ℝ) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) :
    multipleShrinkageMarginal w θ (rescaledRadialProfile d (pseudoBayesProfile b) a) x =
      ∑ i : Fin k, w i * ((1 + ‖x - θ i‖ ^ 2 / a) ^ (-b / 2) / a ^ ((d : ℝ) / 2)) :=
  Finset.sum_congr rfl fun _ _ ↦ by
    rw [radialMarginal_apply, rescaledRadialProfile_def,
      pseudoBayesProfile_of_nonneg (div_nonneg (sq_nonneg _) ha.le)]

private lemma deriv_pseudoBayesProfile_of_gt_neg_quarter {b t : ℝ} (ht : -1 / 4 < t) :
    deriv (pseudoBayesProfile b) t = -(b / 2) * (1 + t) ^ (-(b / 2 + 1)) := by
  have heq : pseudoBayesProfile b =ᶠ[𝓝 t] fun u ↦ (1 + u) ^ (-b / 2) := by
    filter_upwards [lt_mem_nhds ht] with u hu using pseudoBayesProfile_eq_of_ge_neg_quarter hu.le
  have hd : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (-b / 2))
      (1 * (-b / 2) * (1 + t) ^ (-b / 2 - 1)) t := by
    simpa using ((hasDerivAt_id t).const_add 1).rpow_const (Or.inl (by linarith : 1 + t ≠ 0))
  rw [heq.deriv_eq, hd.deriv, show -b / 2 - 1 = -(b / 2 + 1) by ring]; ring

/-- Derivative of `pseudoBayesProfile b` on `[0, ∞)`:
`deriv (pseudoBayesProfile b) t = -(b / 2) * (1 + t)^{-(b / 2 + 1)}`. -/
theorem deriv_pseudoBayesProfile_of_nonneg {b t : ℝ} (ht : 0 ≤ t) :
    deriv (pseudoBayesProfile b) t = -(b / 2) * (1 + t) ^ (-(b / 2 + 1)) :=
  deriv_pseudoBayesProfile_of_gt_neg_quarter (by linarith)

private lemma radialShrinkageFun_pseudoBayesProfile_of_gt_neg_quarter {b t : ℝ} (ht : -1 / 4 < t) :
    radialShrinkageFun (pseudoBayesProfile b) t = b * t / (1 + t) := by
  have hpos : 0 < 1 + t := by linarith
  have hp_pos : 0 < (1 + t) ^ (-b / 2) := Real.rpow_pos_of_pos hpos _
  rw [radialShrinkageFun_def, deriv_pseudoBayesProfile_of_gt_neg_quarter ht,
    pseudoBayesProfile_eq_of_ge_neg_quarter ht.le, show -(b / 2 + 1) = -b / 2 - 1 by ring,
    Real.rpow_sub_one hpos.ne']
  field_simp [hpos.ne', hp_pos.ne']

/-- Exact shrinkage function `r(t) = b * t / (1 + t)` of `pseudoBayesProfile b` for `t ≥ 0`. -/
theorem radialShrinkageFun_pseudoBayesProfile_of_nonneg {b t : ℝ} (ht : 0 ≤ t) :
    radialShrinkageFun (pseudoBayesProfile b) t = b * t / (1 + t) :=
  radialShrinkageFun_pseudoBayesProfile_of_gt_neg_quarter (by linarith)

/-- Derivative `r'(t) = b / (1 + t)²` of `radialShrinkageFun (pseudoBayesProfile b)` for `t ≥ 0`. -/
theorem deriv_radialShrinkageFun_pseudoBayesProfile_of_nonneg {b t : ℝ} (ht : 0 ≤ t) :
    deriv (radialShrinkageFun (pseudoBayesProfile b)) t = b / (1 + t) ^ 2 := by
  have heq : radialShrinkageFun (pseudoBayesProfile b) =ᶠ[𝓝 t] fun u ↦ b * u / (1 + u) := by
    filter_upwards [lt_mem_nhds (by linarith : (-1 / 4 : ℝ) < t)] with u hu
      using radialShrinkageFun_pseudoBayesProfile_of_gt_neg_quarter hu
  have hpos : 1 + t ≠ 0 := by linarith
  have hnum : HasDerivAt (fun u : ℝ ↦ b * u) b t := by simpa using (hasDerivAt_id t).const_mul b
  have hden : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  exact heq.deriv_eq.trans ((hnum.div hden hpos).deriv.trans (by field_simp [hpos]; ring))

private lemma sSup_radialShrinkageFun_pseudoBayesProfile {b : ℝ} (hb : 0 < b) :
    sSup (radialShrinkageFun (pseudoBayesProfile b) '' Ici 0) = b := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨0, 0, le_rfl, by simp⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩; have ht0 : 0 ≤ t := ht
    rw [radialShrinkageFun_pseudoBayesProfile_of_nonneg ht0, div_le_iff₀ (by linarith)]; nlinarith
  · intro c hc
    rcases lt_or_ge c 0 with hc_neg | hc_nn
    · exact ⟨0, ⟨0, le_rfl, by simp⟩, hc_neg⟩
    · let t := c / (b - c) + 1
      have hbc : 0 < b - c := sub_pos.2 hc
      have ht : 0 ≤ t := by positivity
      refine ⟨radialShrinkageFun (pseudoBayesProfile b) t, ⟨t, ht, rfl⟩, ?_⟩
      rw [radialShrinkageFun_pseudoBayesProfile_of_nonneg ht, lt_div_iff₀ (by linarith)]
      have hcalc : b * t - c * (1 + t) = b - c := by dsimp [t]; field_simp [hbc.ne']; ring
      linarith

private lemma antitoneOn_radialShrinkageFun_div_pseudoBayesProfile {b : ℝ} (hb : 0 ≤ b) :
    AntitoneOn (fun t ↦ radialShrinkageFun (pseudoBayesProfile b) t / t) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle; dsimp only
  have ht₁_pos : 0 < t₁ := ht₁; have ht₂_pos : 0 < t₂ := ht₂
  rw [radialShrinkageFun_pseudoBayesProfile_of_nonneg ht₁_pos.le,
    radialShrinkageFun_pseudoBayesProfile_of_nonneg ht₂_pos.le,
    show b * t₂ / (1 + t₂) / t₂ = b / (1 + t₂) by
      field_simp [ht₂_pos.ne', show 1 + t₂ ≠ 0 by linarith],
    show b * t₁ / (1 + t₁) / t₁ = b / (1 + t₁) by
      field_simp [ht₁_pos.ne', show 1 + t₁ ≠ 0 by linarith]]
  exact div_le_div_of_nonneg_left hb (by linarith) (by linarith)

/-- Exact inverse threshold `r⁻¹(d - 2) = (d - 2) / (b - (d - 2))` for `pseudoBayesProfile b` when
`d - 2 < b < 2 (d - 2)`. -/
theorem shrinkageThreshold_pseudoBayesProfile {d : ℕ} {b : ℝ}
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2)) :
    shrinkageThreshold d (radialShrinkageFun (pseudoBayesProfile b)) =
      ((d : ℝ) - 2) / (b - ((d : ℝ) - 2)) := by
  have hd2_pos : 0 < (d : ℝ) - 2 := by linarith
  have hb_pos : 0 < b := lt_trans hd2_pos hb_lo
  have hsub_pos : 0 < b - ((d : ℝ) - 2) := sub_pos.2 hb_lo
  obtain ⟨hpos_th, heq_th, _, _, huniq⟩ := shrinkageThreshold_pos_and_radialShrinkageFun_eq
    (contDiff_pseudoBayesProfile b (n := 2)) (fun t _ ↦ pseudoBayesProfile_pos b t)
    (fun t ht ↦ by
      rw [deriv_radialShrinkageFun_pseudoBayesProfile_of_nonneg ht]
      exact div_pos hb_pos (pow_pos (by linarith) 2))
    hb_lo hb_hi (sSup_radialShrinkageFun_pseudoBayesProfile hb_pos)
  set tStar := ((d : ℝ) - 2) / (b - ((d : ℝ) - 2))
  have ht_pos : 0 < tStar := div_pos hd2_pos hsub_pos
  have ht_val : radialShrinkageFun (pseudoBayesProfile b) tStar = (d : ℝ) - 2 := by
    rw [radialShrinkageFun_pseudoBayesProfile_of_nonneg ht_pos.le]; dsimp [tStar]
    have h1 : 1 + ((d : ℝ) - 2) / (b - ((d : ℝ) - 2)) ≠ 0 := by positivity
    field_simp [hsub_pos.ne', h1]; ring
  exact (huniq _ ⟨hpos_th, heq_th⟩).trans (huniq tStar ⟨ht_pos, ht_val⟩).symm

/-- Minimaxity of the rescaled pseudo-Bayes multiple shrinkage estimator induced by
`pseudoBayesProfile b` for `(d - 2) < b < 2 (d - 2)`, `0 < ρ ≤ 1` with
`ρ ≤ (2 (d - 2) - b) / (2 b - 2 (d - 2))`, and
`a ≥ maxTargetDistSq θ / ((d - 2) / (b - (d - 2))) * (1 + 1 / ρ)²`. -/
theorem isMinimaxEstimator_multipleShrinkageEstimator_pseudoBayesProfile {d k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {b ρ a : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2))
    (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hρ_bound : ρ ≤ (2 * ((d : ℝ) - 2) - b) / (2 * b - 2 * ((d : ℝ) - 2))) (ha_pos : 0 < a)
    (ha_ge : maxTargetDistSq θ / (((d : ℝ) - 2) / (b - ((d : ℝ) - 2))) * (1 + 1 / ρ) ^ 2 ≤ a) :
    IsMinimaxEstimator
      (multipleShrinkageEstimator w θ (rescaledRadialProfile d (pseudoBayesProfile b) a)) := by
  have hb_pos : 0 < b := by linarith
  refine isMinimaxEstimator_multipleShrinkageEstimator_rescaledRadialProfile hw hw_sum
    (contDiff_pseudoBayesProfile b (n := 2)) (fun t _ ↦ pseudoBayesProfile_pos b t)
    (fun t ht ↦ by
      rw [deriv_radialShrinkageFun_pseudoBayesProfile_of_nonneg ht]
      exact div_pos hb_pos (pow_pos (by linarith) 2))
    hb_lo hb_hi
    (fun t ht ↦ by
      rw [radialShrinkageFun_pseudoBayesProfile_of_nonneg ht]
      exact ⟨div_nonneg (mul_nonneg hb_pos.le ht) (by linarith),
        (div_le_iff₀ (by linarith)).2 (by nlinarith)⟩)
    (sSup_radialShrinkageFun_pseudoBayesProfile hb_pos)
    (antitoneOn_radialShrinkageFun_div_pseudoBayesProfile hb_pos.le)
    hρ_pos hρ_le_one hρ_bound ha_pos ?_
  rwa [shrinkageThreshold_pseudoBayesProfile hb_lo hb_hi]

/-- Specialization of `isMinimaxEstimator_multipleShrinkageEstimator_pseudoBayesProfile` to
dimension `d = 5` and exponent parameter `b = 5` (`r⁻¹(3) = 3 / 2`, `ρ ∈ (0, 1 / 4]`). -/
theorem isMinimaxEstimator_multipleShrinkageEstimator_pseudoBayesProfile_five {k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin 5)} {ρ a : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hρ_pos : 0 < ρ) (hρ_bound : ρ ≤ 1 / 4)
    (ha_pos : 0 < a) (ha_ge : maxTargetDistSq θ / (3 / 2) * (1 + 1 / ρ) ^ 2 ≤ a) :
    IsMinimaxEstimator
      (multipleShrinkageEstimator w θ (rescaledRadialProfile 5 (pseudoBayesProfile 5) a)) :=
  isMinimaxEstimator_multipleShrinkageEstimator_pseudoBayesProfile hw hw_sum
    (by norm_num) (by norm_num) hρ_pos (by linarith) (by linarith) ha_pos
    (by convert ha_ge using 2; norm_num)

/-- Unconditional two-target non-vacuity witness in `ℝ^5` (`d = 5, b = 5, k = 2`, distinct targets
`0` and `e₀`, equal weights `1 / 2`, `ρ = 1 / 4`, and rescaling `a = 50 / 3`). -/
theorem isMinimaxEstimator_twoTarget_pseudoBayesProfile_five_example :
    IsMinimaxEstimator
      (multipleShrinkageEstimator (![1 / 2, 1 / 2] : Fin 2 → ℝ)
        (![0, EuclideanSpace.single (0 : Fin 5) 1] : Fin 2 → EuclideanSpace ℝ (Fin 5))
        (rescaledRadialProfile 5 (pseudoBayesProfile 5) (50 / 3))) := by
  let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 5) := ![0, EuclideanSpace.single (0 : Fin 5) 1]
  have hw : ∀ i : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hw_sum : ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by
    rw [Fin.sum_univ_two]; norm_num
  obtain ⟨i, j, hij, hD_eq⟩ := exists_ne_eq_maxTargetDistSq θ₀ le_rfl
  have hD_val : maxTargetDistSq θ₀ = 1 := by
    rw [← hD_eq]; fin_cases i <;> fin_cases j <;> simp [θ₀] at hij ⊢
  refine isMinimaxEstimator_multipleShrinkageEstimator_pseudoBayesProfile_five
    hw hw_sum (ρ := 1 / 4) (by norm_num) le_rfl (by norm_num) ?_
  rw [hD_val]; norm_num

/-! ### 5. Minimaxity and Proper Bayes Optimality under Normal Variance Mixture Priors -/

private lemma integral_finset_sum_measure_aux {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable f (μ a) := hf a (Finset.mem_insert_self a s)
    have hfs_each : ∀ i ∈ s, Integrable f (μ i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfs : Integrable f (∑ i ∈ s, μ i) := by
      clear ha ih hfa hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact (hfs_each b (Finset.mem_insert_self b t)).add_measure
          (iht fun i hi ↦ hfs_each i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, integral_add_measure hfa hfs, Finset.sum_insert ha, ih hfs_each]

/-- Smoothness (`C²`) of `rescaledVarianceMixtureProfile d h a` for `0 < a` and integrable `h`. -/
lemma contDiff_rescaledVarianceMixtureProfile {d : ℕ} {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 2 (rescaledVarianceMixtureProfile d h a) := by
  rw [funext (rescaledVarianceMixtureProfile_eq_div_rpow d h ha)]
  exact contDiff_rescaledRadialProfile (contDiff_varianceMixtureProfile d hh_int) a

/-- Borel measurability of `multipleShrinkageEstimator w θ f` when `f` is `C¹`. -/
@[fun_prop]
theorem measurable_multipleShrinkageEstimator {d k : ℕ} (w : Fin k → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Measurable (multipleShrinkageEstimator w θ f) :=
  measurable_brownEstimator (contDiff_multipleShrinkageMarginal w θ hf).continuous.measurable

/-- Exact observation marginal density of the finite mixture prior
`varianceMixtureMultiplePrior w θ h a` for `a ≥ 1`:
`priorMarginalDensity (varianceMixtureMultiplePrior w θ h a)` equals
`multipleShrinkageMarginal w θ (rescaledVarianceMixtureProfile d h a)`. -/
theorem priorMarginalDensity_varianceMixtureMultiplePrior {d k : ℕ} {w : Fin k → ℝ}
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) {h : ℝ → ℝ} {a : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_nonneg : ∀ l ∈ Ioo (0 : ℝ) 1, 0 ≤ h l) (ha : 1 ≤ a) :
    priorMarginalDensity (varianceMixtureMultiplePrior w θ h a) =
      multipleShrinkageMarginal w θ (rescaledVarianceMixtureProfile d h a) := by
  ext x
  rw [priorMarginalDensity_def, varianceMixtureMultiplePrior_def, multipleShrinkageMarginal_def]
  set φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun θ' ↦ TauCeti.Probability.multivariateGaussianPDFReal θ' 1 x
  have hφ_symm : ∀ θ', φ θ' = TauCeti.Probability.multivariateGaussianPDFReal x 1 θ' := fun θ' ↦ by
    simp only [φ, TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
    congr 3; rw [← neg_sub x θ', map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hφ_meas : Measurable φ := by
    rw [funext hφ_symm]; exact TauCeti.Probability.measurable_multivariateGaussianPDFReal x 1
  have hφ_bdd : ∀ θ', ‖φ θ'‖ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := fun θ' ↦ by
    rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg θ' 1 x),
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    have hlin : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (x - θ') = x - θ' := by
      ext j; simp
    rw [Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one, hlin,
      real_inner_self_eq_norm_sq]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
      (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x - θ'‖]))
  have hmix_fin : IsFiniteMeasure (mixingMeasure h) := ⟨by
    rw [mixingMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl using hh_nonneg l hl
    rw [← ofReal_integral_eq_lintegral_ofReal hh_int hae]; exact ENNReal.ofReal_lt_top⟩
  have hprior_fin : ∀ i : Fin k, IsFiniteMeasure (varianceMixturePrior h a (θ i)) := fun i ↦ ⟨by
    have hK : Measurable fun l : ℝ ↦
        multivariateGaussian (θ i) (((a / l) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))
    rw [varianceMixturePrior_def, Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    simp_rw [measure_univ, lintegral_const, one_mul]; exact measure_lt_top _ _⟩
  have hφ_int : ∀ i : Fin k, Integrable φ
      (ENNReal.ofReal (w i) • varianceMixturePrior h a (θ i)) := fun i ↦ by
    have hi : Integrable φ (varianceMixturePrior h a (θ i)) :=
      (integrable_const ((2 * Real.pi) ^ (-(d : ℝ) / 2))).mono' hφ_meas.aestronglyMeasurable
        (.of_forall hφ_bdd)
    exact hi.smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure_aux Finset.univ _ fun i _ ↦ hφ_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul,
    integral_multivariateGaussianPDFReal_varianceMixturePrior hh_int hh_nonneg ha (θ i) x,
    radialMarginal_apply]

/-- Equality between Brown's estimator for `varianceMixtureMultiplePrior w θ h a` and
`multipleShrinkageEstimator w θ (rescaledVarianceMixtureProfile d h a)` when `a ≥ 1`. -/
theorem brownEstimator_varianceMixtureMultiplePrior_eq {d k : ℕ} {w : Fin k → ℝ}
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) {h : ℝ → ℝ} {a : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_nonneg : ∀ l ∈ Ioo (0 : ℝ) 1, 0 ≤ h l) (ha : 1 ≤ a) :
    brownEstimator (priorMarginalDensity (varianceMixtureMultiplePrior w θ h a)) =
      multipleShrinkageEstimator w θ (rescaledVarianceMixtureProfile d h a) := by
  rw [priorMarginalDensity_varianceMixtureMultiplePrior θ hw hh_int hh_nonneg ha]; rfl

/-- **Minimaxity of normal variance mixture multiple shrinkage estimators**: when `h` is positive,
integrable, and locally absolutely continuous on `(0, 1)` with monotone a.e. score `ℓ(λ) ≥ A`,
integrable `λ^(d/2) h(λ) |ℓ(λ)|`, boundary limits at `0` and `1`, `d + 2 - 2 A ≤ b`,
`d - 2 < b < 2 (d - 2)`, `0 < ρ < 1` satisfying `ρ ≤ (2 (d - 2) - b) / (2 b - 2 (d - 2))`, and
`a ≥ max 1 (D / t_⋆ * (1 + 1 / ρ)²)`, Brown's multiple-shrinkage estimator induced by
`varianceMixtureMultiplePrior w θ h a` is minimax. -/
theorem isMinimaxEstimator_varianceMixtureMultiplePrior {d k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {h : ℝ → ℝ} {A b ρ a : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    (hh_ac : ∀ u v, 0 < u → u ≤ v → v < 1 → AbsolutelyContinuousOnInterval h u v)
    (hℓ_mono : ∃ ℓ₀ : ℝ → ℝ, MonotoneOn ℓ₀ (Ioo (0 : ℝ) 1) ∧ (∀ l ∈ Ioo (0 : ℝ) 1, A ≤ ℓ₀ l) ∧
      ℓ₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] logDerivShrinkage h)
    (hℓ_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |logDerivShrinkage h l|)
      (Ioo (0 : ℝ) 1) volume)
    (h_zero : Tendsto (fun l ↦ l ^ ((d : ℝ) / 2 + 1) * h l) (𝓝[>] 0) (𝓝 0))
    (h_one : ∃ h₁ : ℝ, Tendsto h (𝓝[<] 1) (𝓝 h₁))
    (hb_A : (d : ℝ) + 2 - 2 * A ≤ b)
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2))
    (hρ_pos : 0 < ρ) (hρ_lt_one : ρ < 1)
    (hρ_bound : ρ ≤ (2 * ((d : ℝ) - 2) - b) / (2 * b - 2 * ((d : ℝ) - 2)))
    (ha : max 1 (maxTargetDistSq θ / varianceMixtureThreshold d h * (1 + 1 / ρ) ^ 2) ≤ a) :
    IsMinimaxEstimator
      (brownEstimator (priorMarginalDensity (varianceMixtureMultiplePrior w θ h a))) := by
  have hd : 3 ≤ d := by
    have hd_gt : (2 : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast Nat.lt_iff_add_one_le.mp (by exact_mod_cast hd_gt : 2 < d)
  have ha_ge_one : 1 ≤ a := (le_max_left _ _).trans ha
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge_one
  have ha_ge_D : maxTargetDistSq θ / varianceMixtureThreshold d h * (1 + 1 / ρ) ^ 2 ≤ a :=
    (le_max_right _ _).trans ha
  rw [brownEstimator_varianceMixtureMultiplePrior_eq θ (fun i ↦ (hw i).le) hh_int
    (fun l hl ↦ (hh_pos l hl).le) ha_ge_one]
  have hprof_eq : rescaledVarianceMixtureProfile d h a =
      rescaledRadialProfile d (varianceMixtureProfile d h) a :=
    funext (rescaledVarianceMixtureProfile_eq_div_rpow d h ha_pos)
  rw [hprof_eq]
  set f₀ := varianceMixtureProfile d h
  have ht_pos : 0 < varianceMixtureThreshold d h := varianceMixtureThreshold_pos hd hh_int hh_pos
  set s₀ := a * varianceMixtureThreshold d h
  have hs₀_nn : 0 ≤ s₀ := mul_nonneg ha_pos.le ht_pos.le
  have hs₀_ge : √(maxTargetDistSq θ) * (1 + 1 / ρ) ≤ √s₀ := by
    have hmul : maxTargetDistSq θ * (1 + 1 / ρ) ^ 2 ≤ s₀ := by
      have h1 := mul_le_mul_of_nonneg_right ha_ge_D ht_pos.le
      have h2 : maxTargetDistSq θ / varianceMixtureThreshold d h * (1 + 1 / ρ) ^ 2 *
          varianceMixtureThreshold d h = maxTargetDistSq θ * (1 + 1 / ρ) ^ 2 := by
        field_simp [ht_pos.ne']
      linarith
    calc √(maxTargetDistSq θ) * (1 + 1 / ρ)
        = √(maxTargetDistSq θ * (1 + 1 / ρ) ^ 2) := by
          rw [Real.sqrt_mul (maxTargetDistSq_nonneg θ), Real.sqrt_sq (by positivity)]
      _ ≤ √s₀ := Real.sqrt_le_sqrt hmul
  have hf₀_c2 : ContDiff ℝ 2 f₀ := contDiff_varianceMixtureProfile d hh_int
  have hf₀_pos : ∀ t ≥ 0, 0 < f₀ t := fun t _ ↦ varianceMixtureProfile_pos d hh_int hh_pos t
  refine (isMinimaxEstimator_multipleShrinkageEstimator hw hw_sum
    (contDiff_rescaledRadialProfile hf₀_c2 a)
    (fun t ht ↦ rescaledRadialProfile_pos ha_pos hf₀_pos ht)
    (fun t ht ↦ ?_) hb_lo hb_hi (fun t ht ↦ ?_)
    (antitoneOn_radialShrinkageFun_div_rescaledRadialProfile ha_pos
      (antitoneOn_varianceMixtureShrinkageFun_div d hh_int hh_pos))
    hρ_pos hρ_lt_one.le hρ_bound hs₀_nn hs₀_ge fun t ht hts₀ ↦ ?_).2
  · rw [deriv_radialShrinkageFun_rescaledRadialProfile f₀ ha_pos t]
    exact div_nonneg (deriv_varianceMixtureShrinkageFun_nonneg d hh_int hh_pos hh_ac hℓ_mono
      hℓ_int h_zero h_one (div_nonneg ht ha_pos.le)) ha_pos.le
  · rw [radialShrinkageFun_rescaledRadialProfile f₀ ha_pos t]
    exact varianceMixtureShrinkageFun_le_of_le d hh_int hh_pos hh_ac hℓ_mono hℓ_int h_zero h_one
      hb_A (div_nonneg ht ha_pos.le)
  · rw [radialShrinkageFun_rescaledRadialProfile f₀ ha_pos t]
    exact varianceMixtureShrinkageFun_le_sub_two_of_le_threshold hd hh_int hh_pos
      (div_nonneg ht ha_pos.le) ((div_le_iff₀' ha_pos).mpr hts₀)

/-- **Proper Bayes and minimax multiple shrinkage under normalized mixing densities**: when `h`
also integrates to `1` over `(0, 1)`, `varianceMixtureMultiplePrior w θ h a` is a proper
probability prior, and the resulting multiple-shrinkage estimator is simultaneously proper Bayes
and minimax. -/
theorem isBayesEstimator_and_isMinimaxEstimator_varianceMixtureMultiplePrior {d k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {h : ℝ → ℝ} {A b ρ a : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hh_norm : ∫ l in Ioo (0 : ℝ) 1, h l = 1)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    (hh_ac : ∀ u v, 0 < u → u ≤ v → v < 1 → AbsolutelyContinuousOnInterval h u v)
    (hℓ_mono : ∃ ℓ₀ : ℝ → ℝ, MonotoneOn ℓ₀ (Ioo (0 : ℝ) 1) ∧ (∀ l ∈ Ioo (0 : ℝ) 1, A ≤ ℓ₀ l) ∧
      ℓ₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] logDerivShrinkage h)
    (hℓ_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |logDerivShrinkage h l|)
      (Ioo (0 : ℝ) 1) volume)
    (h_zero : Tendsto (fun l ↦ l ^ ((d : ℝ) / 2 + 1) * h l) (𝓝[>] 0) (𝓝 0))
    (h_one : ∃ h₁ : ℝ, Tendsto h (𝓝[<] 1) (𝓝 h₁))
    (hb_A : (d : ℝ) + 2 - 2 * A ≤ b)
    (hb_lo : (d : ℝ) - 2 < b) (hb_hi : b < 2 * ((d : ℝ) - 2))
    (hρ_pos : 0 < ρ) (hρ_lt_one : ρ < 1)
    (hρ_bound : ρ ≤ (2 * ((d : ℝ) - 2) - b) / (2 * b - 2 * ((d : ℝ) - 2)))
    (ha : max 1 (maxTargetDistSq θ / varianceMixtureThreshold d h * (1 + 1 / ρ) ^ 2) ≤ a) :
    IsProbabilityMeasure (varianceMixtureMultiplePrior w θ h a) ∧
      IsBayesEstimator squaredErrorLoss (gaussianLocationKernel d)
        (Kernel.deterministic
          (multipleShrinkageEstimator w θ (rescaledVarianceMixtureProfile d h a))
          (measurable_multipleShrinkageEstimator w θ
            ((contDiff_rescaledVarianceMixtureProfile
              (Integrable.of_integral_ne_zero (by rw [hh_norm]; exact one_ne_zero))
              (zero_lt_one.trans_le ((le_max_left _ _).trans ha))).of_le one_le_two)))
        (varianceMixtureMultiplePrior w θ h a) ∧
      IsMinimaxEstimator
        (multipleShrinkageEstimator w θ (rescaledVarianceMixtureProfile d h a)) := by
  have hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume :=
    Integrable.of_integral_ne_zero (by rw [hh_norm]; exact one_ne_zero)
  have ha_ge_one : 1 ≤ a := (le_max_left _ _).trans ha
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge_one
  have : IsProbabilityMeasure (mixingMeasure h) :=
    isProbabilityMeasure_mixingMeasure (fun l hl ↦ (hh_pos l hl).le) hh_norm
  have hprob : IsProbabilityMeasure (varianceMixtureMultiplePrior w θ h a) :=
    isProbabilityMeasure_varianceMixtureMultiplePrior θ a (fun i ↦ (hw i).le) hw_sum
  have heq_est := brownEstimator_varianceMixtureMultiplePrior_eq θ (fun i ↦ (hw i).le) hh_int
    (fun l hl ↦ (hh_pos l hl).le) ha_ge_one
  have hmin := isMinimaxEstimator_varianceMixtureMultiplePrior hw hw_sum hh_int hh_pos hh_ac
    hℓ_mono hℓ_int h_zero h_one hb_A hb_lo hb_hi hρ_pos hρ_lt_one hρ_bound ha
  rw [heq_est] at hmin
  have hmeas_ms : Measurable
      (multipleShrinkageEstimator w θ (rescaledVarianceMixtureProfile d h a)) :=
    measurable_multipleShrinkageEstimator w θ
      ((contDiff_rescaledVarianceMixtureProfile hh_int ha_pos).of_le one_le_two)
  have hbayes := isBayesEstimator_brownEstimator (varianceMixtureMultiplePrior w θ h a)
  have hkern_eq :
      Kernel.deterministic
          (brownEstimator (priorMarginalDensity (varianceMixtureMultiplePrior w θ h a)))
          (measurable_brownEstimator
            (measurable_priorMarginalDensity (varianceMixtureMultiplePrior w θ h a))) =
        Kernel.deterministic
          (multipleShrinkageEstimator w θ (rescaledVarianceMixtureProfile d h a)) hmeas_ms := by
    ext x s hs
    simp [Kernel.deterministic_apply, heq_est]
  rw [hkern_eq] at hbayes
  exact ⟨hprob, hbayes, hmin⟩

end Papers.arxiv_2607_23717
