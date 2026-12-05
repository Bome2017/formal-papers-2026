module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_24939.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Strong Convexity of Negative Entropy and KL-Logit Inequalities

Linear (flat) derivatives on density spaces, `W`-strong convexity of negative entropy on
`W⁻¹`-bounded probability densities, and affine/simplex KL-logit inequalities for softmax and
log-linear policies in `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.HasFlatDerivative`: linear derivative (`def:app:flat_derivative`).
- `Papers.arxiv_2605_24939.negEntropyFun`, `Papers.arxiv_2605_24939.boundedDensitySet`,
  `Papers.arxiv_2605_24939.mul_log_strongConvex_ineq`,
  `Papers.arxiv_2605_24939.strongConvexity_negEntropy`,
  `Papers.arxiv_2605_24939.strongConvexity_negEntropy_measure`: negative entropy and `W`-strong
  convexity (`prp:app:Strong_convexity_of_negative_entropy`).
- `Papers.arxiv_2605_24939.klDiv_softmaxPolicy_le`,
  `Papers.arxiv_2605_24939.klDiv_piTheta_le_affine`,
  `Papers.arxiv_2605_24939.klDiv_piTheta_le_affine_exp`,
  `Papers.arxiv_2605_24939.klDiv_piTheta_softmaxPolicy_le_exp`: general and affine KL-logit
  inequalities (`lem:app:kl-logit_ineq_affine`).
- `Papers.arxiv_2605_24939.onesVec`, `Papers.arxiv_2605_24939.perpOnes`,
  `Papers.arxiv_2605_24939.klDiv_piTheta_le_simplex`,
  `Papers.arxiv_2605_24939.klDiv_piTheta_le_perpOnes`,
  `Papers.arxiv_2605_24939.klDiv_piTheta_le_perpOnes_exp`: all-ones vector, orthogonal projection
  `v_⊥`, and simplex KL-logit inequalities (`lem:app:kl-logit_ineq`).

## Source correspondence & errata

Corresponds to `log_lin_conv_arxiv.tex` (`L1761–2311`,
`arXiv:2605.24939v1`). In `def:app:flat_derivative` (`L1762`), `\mathcal{C} \times \mathbb{R}^p`
is written for `\mathcal{C} \times A` and `da` for `\mu(da)`; in
`prp:app:Strong_convexity_of_negative_entropy` (`L1904`), `\frac{d\nu}{d\mu}` is written for
`\frac{d\pi'}{d\mu}`, and well-definedness of the first variation (`L1791`) is formalized as
`μ`-integrability of `(1 + log f) * (g - f)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2605_24939

/-! ### Linear (Flat) Derivative -/

section FlatDerivative

/-- Linear (flat) derivative `δF` of `F : (A → ℝ) → E` on `C ⊆ (A → ℝ)` wrt `μ`
(`def:app:flat_derivative`). -/
def HasFlatDerivative {A E : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) (C : Set (A → ℝ)) (F : (A → ℝ) → E) (δF : (A → ℝ) → A → E) : Prop :=
  Continuous (fun p : C × A ↦ δF p.1 p.2) ∧
  (∀ m ∈ C, ∀ m' ∈ C, Integrable (fun a ↦ ‖δF m a‖ * m' a) μ) ∧
  (∀ m ∈ C, ∀ m' ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Integrable (fun a ↦ (m' a - m a) • δF (fun b ↦ m b + t * (m' b - m b)) a) μ) ∧
  (∀ m ∈ C, ∀ m' ∈ C, IntervalIntegrable
    (fun t ↦ ∫ a, (m' a - m a) • δF (fun b ↦ m b + t * (m' b - m b)) a ∂μ) volume 0 1) ∧
  (∀ m ∈ C, ∀ m' ∈ C,
    F m' - F m = ∫ t in (0 : ℝ)..1,
      ∫ a, (m' a - m a) • δF (fun b ↦ m b + t * (m' b - m b)) a ∂μ)

theorem hasFlatDerivative_def {A E : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) (C : Set (A → ℝ)) (F : (A → ℝ) → E) (δF : (A → ℝ) → A → E) :
    HasFlatDerivative μ C F δF =
      (Continuous (fun p : C × A ↦ δF p.1 p.2) ∧
      (∀ m ∈ C, ∀ m' ∈ C, Integrable (fun a ↦ ‖δF m a‖ * m' a) μ) ∧
      (∀ m ∈ C, ∀ m' ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Integrable (fun a ↦ (m' a - m a) • δF (fun b ↦ m b + t * (m' b - m b)) a) μ) ∧
      (∀ m ∈ C, ∀ m' ∈ C, IntervalIntegrable
        (fun t ↦ ∫ a, (m' a - m a) • δF (fun b ↦ m b + t * (m' b - m b)) a ∂μ) volume 0 1) ∧
      (∀ m ∈ C, ∀ m' ∈ C,
        F m' - F m = ∫ t in (0 : ℝ)..1,
          ∫ a, (m' a - m a) • δF (fun b ↦ m b + t * (m' b - m b)) a ∂μ)) := by rfl

theorem HasFlatDerivative.sub_eq_intervalIntegral {A E : Type*} [MeasurableSpace A]
    [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure A} {C : Set (A → ℝ)} {F : (A → ℝ) → E} {δF : (A → ℝ) → A → E}
    (h : HasFlatDerivative μ C F δF) {m m' : A → ℝ} (hm : m ∈ C) (hm' : m' ∈ C) :
    F m' - F m = ∫ t in (0 : ℝ)..1,
      ∫ a, (m' a - m a) • δF (fun b ↦ m b + t * (m' b - m b)) a ∂μ := h.2.2.2.2 m hm m' hm'

end FlatDerivative

/-! ### Negative Entropy and Strong Convexity -/

section NegEntropy

variable {A : Type*} [MeasurableSpace A]

/-- Negative entropy functional `F(p) = ∫ a, p a * log (p a) ∂μ` (with `0 * log 0 = 0`). -/
def negEntropyFun (μ : Measure A) (p : A → ℝ) : ℝ := ∫ a, p a * Real.log (p a) ∂μ

theorem negEntropyFun_def (μ : Measure A) (p : A → ℝ) :
    negEntropyFun μ p = ∫ a, p a * Real.log (p a) ∂μ := by rfl

/-- Set of measurable probability densities wrt `μ` bounded `μ`-a.e. by `W⁻¹`. -/
def boundedDensitySet (μ : Measure A) (W : ℝ) : Set (A → ℝ) :=
  {f | Measurable f ∧ (∀ a, 0 ≤ f a) ∧ (∫ a, f a ∂μ = 1) ∧ (∀ᵐ a ∂μ, f a ≤ W⁻¹)}

@[simp]
theorem mem_boundedDensitySet_iff (μ : Measure A) (W : ℝ) (f : A → ℝ) :
    f ∈ boundedDensitySet μ W ↔
      Measurable f ∧ (∀ a, 0 ≤ f a) ∧ (∫ a, f a ∂μ = 1) ∧ (∀ᵐ a ∂μ, f a ≤ W⁻¹) := Iff.rfl

private lemma integrable_of_mem_boundedDensitySet {μ : Measure A} [IsFiniteMeasure μ]
    {W : ℝ} {f : A → ℝ} (hf : f ∈ boundedDensitySet μ W) : Integrable f μ := by
  refine Integrable.of_bound hf.1.aestronglyMeasurable (max W⁻¹ 0) ?_
  filter_upwards [hf.2.2.2] with a ha
  rw [Real.norm_of_nonneg (hf.2.1 a)]; exact ha.trans (le_max_left _ _)

private lemma integrable_mul_log_of_mem_boundedDensitySet {μ : Measure A} [IsFiniteMeasure μ]
    {W : ℝ} {f : A → ℝ} (hf : f ∈ boundedDensitySet μ W) :
    Integrable (fun a ↦ f a * Real.log (f a)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := W⁻¹)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  refine Integrable.of_bound (hf.1.mul (Real.measurable_log.comp hf.1)).aestronglyMeasurable C ?_
  filter_upwards [hf.2.2.2] with a ha; exact hC (f a) ⟨hf.2.1 a, ha⟩

private lemma integrable_sub_sq_of_mem_boundedDensitySet {μ : Measure A} [IsFiniteMeasure μ]
    {W : ℝ} {f g : A → ℝ} (hf : f ∈ boundedDensitySet μ W) (hg : g ∈ boundedDensitySet μ W) :
    Integrable (fun a ↦ (g a - f a) ^ 2) μ := by
  refine Integrable.of_bound ((hg.1.sub hf.1).pow_const 2).aestronglyMeasurable (W⁻¹ ^ 2) ?_
  filter_upwards [hf.2.2.2, hg.2.2.2] with a hfa hga
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 : |g a - f a| ≤ W⁻¹ :=
    abs_le.mpr ⟨by linarith [hf.2.1 a, hg.2.1 a], by linarith [hf.2.1 a, hg.2.1 a]⟩
  gcongr

private lemma abs_one_add_log_le {W c x : ℝ} (hc : 0 < c) (hcx : c ≤ x) (hxW : x ≤ W⁻¹) :
    |1 + Real.log x| ≤ 1 + max |Real.log c| |Real.log W⁻¹| := by
  have hlog : |Real.log x| ≤ max |Real.log c| |Real.log W⁻¹| := abs_le.mpr
    ⟨(neg_le_neg (le_trans (neg_le_abs _) (le_max_left _ _))).trans
        (by linarith [Real.log_le_log hc hcx, neg_le_abs (Real.log c)]),
      (Real.log_le_log (lt_of_lt_of_le hc hcx) hxW).trans
        (le_trans (le_abs_self _) (le_max_right _ _))⟩
  exact (abs_add_le 1 (Real.log x)).trans (by rw [abs_one]; exact add_le_add_right hlog 1)

/-- The bounded density set `boundedDensitySet μ W` is convex. -/
theorem convex_boundedDensitySet (μ : Measure A) [IsFiniteMeasure μ] (W : ℝ) :
    Convex ℝ (boundedDensitySet μ W) := by
  intro f hf g hg a b ha hb hab
  refine ⟨(hf.1.const_smul a).add (hg.1.const_smul b),
    fun x ↦ add_nonneg (mul_nonneg ha (hf.2.1 x)) (mul_nonneg hb (hg.2.1 x)), ?_, ?_⟩
  · change ∫ x, (a * f x + b * g x) ∂μ = 1
    rw [integral_add ((integrable_of_mem_boundedDensitySet hf).const_mul a)
      ((integrable_of_mem_boundedDensitySet hg).const_mul b), integral_const_mul,
      integral_const_mul, hf.2.2.1, hg.2.2.1, mul_one, mul_one, hab]
  · filter_upwards [hf.2.2.2, hg.2.2.2] with x hfx hgx
    exact (add_le_add (mul_le_mul_of_nonneg_left hfx ha)
      (mul_le_mul_of_nonneg_left hgx hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- A softmax density bounded pointwise by `W⁻¹` lies in `boundedDensitySet μ W`. -/
theorem softmaxDensity_mem_boundedDensitySet {S : Type*} [MeasurableSpace S]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) (s : S)
    {W : ℝ} (hW : ∀ a, softmaxDensity μ f s a ≤ W⁻¹) :
    softmaxDensity μ f s ∈ boundedDensitySet μ W :=
  ⟨(measurable_softmaxDensity μ f).comp (measurable_const.prodMk measurable_id),
    fun a ↦ (softmaxDensity_pos μ f s a).le, integral_softmaxDensity μ f s, .of_forall hW⟩

/-- Radon-Nikodym density of a probability measure `p ≪ μ` bounded a.e. by `W⁻¹` lies in
`boundedDensitySet μ W`. -/
theorem rnDeriv_mem_boundedDensitySet (μ p : Measure A) [SigmaFinite μ] [IsProbabilityMeasure p]
    (hp : p ≪ μ) {W : ℝ} (hW : ∀ᵐ a ∂μ, (p.rnDeriv μ a).toReal ≤ W⁻¹) :
    (fun a ↦ (p.rnDeriv μ a).toReal) ∈ boundedDensitySet μ W :=
  ⟨(Measure.measurable_rnDeriv p μ).ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg,
    by simp [Measure.integral_toReal_rnDeriv hp], hW⟩

private lemma convexOn_mul_log_sub_quad {W : ℝ} :
    ConvexOn ℝ (Set.Icc (0 : ℝ) W⁻¹) (fun t ↦ t * Real.log t - (W / 2) * t ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 W⁻¹)
    (Real.continuous_mul_log.sub (continuous_const.mul (continuous_pow 2))).continuousOn
    (f' := fun t ↦ Real.log t + 1 - W * t) (f'' := fun t ↦ t⁻¹ - W) ?_ ?_ ?_
  · intro t ht; rw [interior_Icc] at ht
    exact ((Real.hasDerivAt_mul_log ht.1.ne').sub ((hasDerivAt_pow 2 t).const_mul (W / 2))
      |>.congr_deriv (by ring)).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht
    exact (((Real.hasDerivAt_log ht.1.ne').add_const 1).sub ((hasDerivAt_id' t).const_mul W)
      |>.congr_deriv (by ring)).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht
    linarith [show W ≤ t⁻¹ by rw [← inv_inv W]; exact inv_anti₀ ht.1 ht.2.le]

/-- Scalar `W`-strong convexity first-variation inequality for `x ↦ x * log x` on `[0, W⁻¹]`,
including `y = 0` via `0 * log 0 = 0`. -/
theorem mul_log_strongConvex_ineq {W x y : ℝ} (hW : 0 < W) (hx₀ : 0 < x) (hx₁ : x ≤ W⁻¹)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ W⁻¹) :
    x * Real.log x + (1 + Real.log x) * (y - x) + (W / 2) * (y - x) ^ 2 ≤ y * Real.log y := by
  let _ := hW
  let ψ : ℝ → ℝ := fun t ↦ t * Real.log t - (W / 2) * t ^ 2
  have hconv : ConvexOn ℝ (Set.Icc 0 W⁻¹) ψ := convexOn_mul_log_sub_quad
  have hdx : HasDerivAt ψ (Real.log x + 1 - W * x) x :=
    (Real.hasDerivAt_mul_log hx₀.ne').sub ((hasDerivAt_pow 2 x).const_mul (W / 2))
      |>.congr_deriv (by ring)
  have htan : (Real.log x + 1 - W * x) * (y - x) ≤ ψ y - ψ x := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hslope := hconv.le_slope_of_hasDerivAt ⟨hx₀.le, hx₁⟩ ⟨hy₀, hy₁⟩ hxy hdx
      rw [slope_def_field] at hslope; exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hslope
    · simp
    · have hslope := hconv.slope_le_of_hasDerivAt ⟨hy₀, hy₁⟩ ⟨hx₀.le, hx₁⟩ hyx hdx
      rw [slope_def_field] at hslope
      have hmul := (div_le_iff₀ (sub_pos.mpr hyx)).mp hslope
      dsimp only [ψ] at hmul ⊢; linarith
  linarith [show ψ y - ψ x =
    (y * Real.log y - x * Real.log x) - (W / 2) * (y - x) ^ 2 - W * x * (y - x) by dsimp [ψ]; ring]

/-- Strong convexity first-variation inequality for `negEntropyFun μ` on `boundedDensitySet μ W`
when `f > 0` `μ`-a.e. and `(1 + log f) * (g - f)` is `μ`-integrable. -/
theorem strongConvexity_negEntropy (μ : Measure A) [IsFiniteMeasure μ] {W : ℝ} (hW : 0 < W)
    {f g : A → ℝ} (hf : f ∈ boundedDensitySet μ W) (hg : g ∈ boundedDensitySet μ W)
    (hf_pos : ∀ᵐ a ∂μ, 0 < f a)
    (h_int : Integrable (fun a ↦ (1 + Real.log (f a)) * (g a - f a)) μ) :
    negEntropyFun μ f + ∫ a, (1 + Real.log (f a)) * (g a - f a) ∂μ +
        (W / 2) * ∫ a, (g a - f a) ^ 2 ∂μ ≤ negEntropyFun μ g := by
  have hf_ml := integrable_mul_log_of_mem_boundedDensitySet hf
  have hg_ml := integrable_mul_log_of_mem_boundedDensitySet hg
  have hsq := (integrable_sub_sq_of_mem_boundedDensitySet hf hg).const_mul (W / 2)
  have h12 : Integrable (fun a ↦ f a * Real.log (f a) + (1 + Real.log (f a)) * (g a - f a)) μ :=
    hf_ml.add h_int
  have h_le : ∫ a, (f a * Real.log (f a) + (1 + Real.log (f a)) * (g a - f a) +
      (W / 2) * (g a - f a) ^ 2) ∂μ ≤ negEntropyFun μ g := by
    refine integral_mono_ae (h12.add hsq) hg_ml ?_
    filter_upwards [hf_pos, hf.2.2.2, hg.2.2.2] with a hfa0 hfa hga
    exact mul_log_strongConvex_ineq hW hfa0 hfa (hg.2.1 a) hga
  rwa [integral_add h12 hsq, integral_add hf_ml h_int, integral_const_mul] at h_le

/-- Strong convexity first-variation inequality for `negEntropyFun μ` with the constant `1`
eliminated via `∫ (g - f) dμ = 0`. -/
theorem strongConvexity_negEntropy_log (μ : Measure A) [IsFiniteMeasure μ] {W : ℝ} (hW : 0 < W)
    {f g : A → ℝ} (hf : f ∈ boundedDensitySet μ W) (hg : g ∈ boundedDensitySet μ W)
    (hf_pos : ∀ᵐ a ∂μ, 0 < f a)
    (h_int : Integrable (fun a ↦ Real.log (f a) * (g a - f a)) μ) :
    negEntropyFun μ f + ∫ a, Real.log (f a) * (g a - f a) ∂μ +
        (W / 2) * ∫ a, (g a - f a) ^ 2 ∂μ ≤ negEntropyFun μ g := by
  have h_diff_int : Integrable (fun a ↦ g a - f a) μ :=
    (integrable_of_mem_boundedDensitySet hg).sub (integrable_of_mem_boundedDensitySet hf)
  have h_one_int : Integrable (fun a ↦ (1 + Real.log (f a)) * (g a - f a)) μ :=
    (h_diff_int.add h_int).congr (.of_forall fun a ↦ by dsimp only [Pi.add_apply]; ring)
  rw [← show ∫ a, (1 + Real.log (f a)) * (g a - f a) ∂μ =
      ∫ a, Real.log (f a) * (g a - f a) ∂μ by
    rw [show (fun a ↦ (1 + Real.log (f a)) * (g a - f a)) =
        fun a ↦ (g a - f a) + Real.log (f a) * (g a - f a) by ext a; ring,
      integral_add h_diff_int h_int, integral_sub (integrable_of_mem_boundedDensitySet hg)
      (integrable_of_mem_boundedDensitySet hf), hg.2.2.1, hf.2.2.1, sub_self, zero_add] ]
  exact strongConvexity_negEntropy μ hW hf hg hf_pos h_one_int

/-- Strong convexity of `negEntropyFun μ` when `f ≥ c > 0` `μ`-a.e., guaranteeing first-variation
integrability. -/
theorem strongConvexity_negEntropy_of_bddBelow (μ : Measure A) [IsFiniteMeasure μ]
    {W c : ℝ} (hW : 0 < W) (hc : 0 < c) {f g : A → ℝ}
    (hf : f ∈ boundedDensitySet μ W) (hg : g ∈ boundedDensitySet μ W)
    (hf_low : ∀ᵐ a ∂μ, c ≤ f a) :
    negEntropyFun μ f + ∫ a, (1 + Real.log (f a)) * (g a - f a) ∂μ +
        (W / 2) * ∫ a, (g a - f a) ^ 2 ∂μ ≤ negEntropyFun μ g := by
  have hm : AEStronglyMeasurable (fun a ↦ (1 + Real.log (f a)) * (g a - f a)) μ :=
    ((measurable_const.add (Real.measurable_log.comp hf.1)).mul
      (hg.1.sub hf.1)).aestronglyMeasurable
  refine strongConvexity_negEntropy μ hW hf hg (hf_low.mono fun _ ha ↦ lt_of_lt_of_le hc ha)
    (Integrable.of_bound hm ((1 + max |Real.log c| |Real.log W⁻¹|) * W⁻¹) ?_)
  filter_upwards [hf_low, hf.2.2.2, hg.2.2.2] with a hfc hfa hga
  have hdiff : |g a - f a| ≤ W⁻¹ :=
    abs_le.mpr ⟨by linarith [hf.2.1 a, hg.2.1 a], by linarith [hf.2.1 a, hg.2.1 a]⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_one_add_log_le hc hfc hfa) hdiff (abs_nonneg _) (by positivity)

/-- For probability measures `p ≪ μ`, `(klDiv p μ).toReal = negEntropyFun μ (dp/dμ)`. -/
theorem toReal_klDiv_eq_negEntropy (μ p : Measure A) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure p] (hp : p ≪ μ) :
    (klDiv p μ).toReal = negEntropyFun μ (fun a ↦ (p.rnDeriv μ a).toReal) := by
  rw [toReal_klDiv_of_measure_eq hp (by simp), ← integral_rnDeriv_mul_log hp, negEntropyFun_def]

/-- Probability-measure form of strong convexity of negative entropy
(`prp:app:Strong_convexity_of_negative_entropy`). -/
theorem strongConvexity_negEntropy_measure (μ p q : Measure A) [IsFiniteMeasure μ]
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {W : ℝ} (hW : 0 < W)
    (hp : p ≪ μ) (hq : q ≪ μ) (hp_le : ∀ᵐ a ∂μ, (p.rnDeriv μ a).toReal ≤ W⁻¹)
    (hq_le : ∀ᵐ a ∂μ, (q.rnDeriv μ a).toReal ≤ W⁻¹)
    (hp_pos : ∀ᵐ a ∂μ, 0 < (p.rnDeriv μ a).toReal)
    (h_int : Integrable (fun a ↦ (1 + Real.log (p.rnDeriv μ a).toReal) *
      ((q.rnDeriv μ a).toReal - (p.rnDeriv μ a).toReal)) μ) :
    negEntropyFun μ (fun a ↦ (p.rnDeriv μ a).toReal) +
        ∫ a, (1 + Real.log (p.rnDeriv μ a).toReal) *
          ((q.rnDeriv μ a).toReal - (p.rnDeriv μ a).toReal) ∂μ +
        (W / 2) * ∫ a, ((q.rnDeriv μ a).toReal - (p.rnDeriv μ a).toReal) ^ 2 ∂μ ≤
      negEntropyFun μ (fun a ↦ (q.rnDeriv μ a).toReal) :=
  strongConvexity_negEntropy μ hW (rnDeriv_mem_boundedDensitySet μ p hp hp_le)
    (rnDeriv_mem_boundedDensitySet μ q hq hq_le) hp_pos h_int

/-- Lower bound `(W / 2) * ‖dq/dμ - dp/dμ‖_{L²(μ)}^2 ≤ (klDiv q p).toReal` for bounded densities
with integrable first variation. -/
theorem mul_integral_sq_rnDeriv_le_toReal_klDiv (μ p q : Measure A) [IsFiniteMeasure μ]
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {W : ℝ} (hW : 0 < W)
    (hp : p ≪ μ) (hq : q ≪ μ) (hp_le : ∀ᵐ a ∂μ, (p.rnDeriv μ a).toReal ≤ W⁻¹)
    (hq_le : ∀ᵐ a ∂μ, (q.rnDeriv μ a).toReal ≤ W⁻¹)
    (hp_pos : ∀ᵐ a ∂μ, 0 < (p.rnDeriv μ a).toReal)
    (h_int : Integrable (fun a ↦ (1 + Real.log (p.rnDeriv μ a).toReal) *
      ((q.rnDeriv μ a).toReal - (p.rnDeriv μ a).toReal)) μ) :
    (W / 2) * ∫ a, ((q.rnDeriv μ a).toReal - (p.rnDeriv μ a).toReal) ^ 2 ∂μ ≤
      (klDiv q p).toReal := by
  have hμp : μ ≪ p := by
    rw [← Measure.withDensity_rnDeriv_eq p μ hp]
    refine Measure.AbsolutelyContinuous.mk fun E hE h0 ↦ ?_
    have h_ae := (setLIntegral_eq_zero_iff' hE (Measure.measurable_rnDeriv p μ).aemeasurable).mp
      (by rwa [withDensity_apply _ hE] at h0)
    have h_zero : ∀ᵐ a ∂μ, a ∉ E := by
      filter_upwards [hp_pos, h_ae] with a hpos haE ha
      exact absurd (haE ha) (fun h0' ↦ by simp [h0'] at hpos)
    simpa using ae_iff.mp h_zero
  let fp : A → ℝ := fun a ↦ (p.rnDeriv μ a).toReal
  let fq : A → ℝ := fun a ↦ (q.rnDeriv μ a).toReal
  have hfp_mem := rnDeriv_mem_boundedDensitySet μ p hp hp_le
  have hfq_mem := rnDeriv_mem_boundedDensitySet μ q hq hq_le
  have hfp_ml := integrable_mul_log_of_mem_boundedDensitySet hfp_mem
  have hfq_ml := integrable_mul_log_of_mem_boundedDensitySet hfq_mem
  have hdiff_int : Integrable (fun a ↦ fq a - fp a) μ :=
    (integrable_of_mem_boundedDensitySet hfq_mem).sub (integrable_of_mem_boundedDensitySet hfp_mem)
  have h_fq_log_fp_int : Integrable (fun a ↦ fq a * Real.log (fp a)) μ :=
    ((h_int.sub hdiff_int).add hfp_ml).congr (.of_forall fun a ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  have h2 : Integrable (fun a ↦ fq a * Real.log (fp a) - fp a * Real.log (fp a)) μ :=
    h_fq_log_fp_int.sub hfp_ml
  have h_ae : (fun a ↦ fq a * llr q p a) =ᵐ[μ]
      fun a ↦ fq a * Real.log (fq a) - fq a * Real.log (fp a) := by
    filter_upwards [hμp.ae_le (Measure.rnDeriv_eq_div hq hp), hp_pos,
      Measure.rnDeriv_lt_top p μ, Measure.rnDeriv_lt_top q μ] with a ha hpos _ _
    change fq a * Real.log ((q.rnDeriv p a).toReal) = _
    rw [ha, ENNReal.toReal_div]
    rcases eq_or_ne (fq a) 0 with hqz | hqz
    · simp [fq, hqz]
    · rw [Real.log_div hqz hpos.ne', mul_sub]
  have h_lin : ∫ a, (1 + Real.log (fp a)) * (fq a - fp a) ∂μ =
      ∫ a, fq a * Real.log (fp a) ∂μ - negEntropyFun μ fp := by
    rw [show (fun a ↦ (1 + Real.log (fp a)) * (fq a - fp a)) =
        fun a ↦ (fq a - fp a) + (fq a * Real.log (fp a) - fp a * Real.log (fp a)) by ext a; ring,
      integral_add hdiff_int h2, integral_sub (integrable_of_mem_boundedDensitySet hfq_mem)
      (integrable_of_mem_boundedDensitySet hfp_mem), hfq_mem.2.2.1, hfp_mem.2.2.1, sub_self,
      zero_add, integral_sub h_fq_log_fp_int hfp_ml, negEntropyFun_def]
  have h_kl : (klDiv q p).toReal = negEntropyFun μ fq - negEntropyFun μ fp -
      ∫ a, (1 + Real.log (fp a)) * (fq a - fp a) ∂μ := by
    rw [toReal_klDiv_of_measure_eq (hq.trans hμp) (by simp), ← integral_toReal_rnDeriv_mul hq,
      integral_congr_ae h_ae, integral_sub hfq_ml h_fq_log_fp_int, h_lin, negEntropyFun_def]; ring
  have hsc := strongConvexity_negEntropy_measure μ p q hW hp hq hp_le hq_le hp_pos h_int
  rw [h_kl]; linarith

end NegEntropy

/-! ### KL-Logit Inequality: General Softmax & Affine Forms -/

section KLLogitAffine

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Symmetric KL sum identity:
`KL(π_f ‖ π_h) + KL(π_h ‖ π_f) = ∫ (f(s, a) - h(s, a)) * (dπ_f/dμ - dπ_h/dμ) dμ`. -/
theorem toReal_klDiv_softmaxPolicy_add_symm (μ : Measure A) [IsProbabilityMeasure μ]
    (f h : BoundedBorelMap (S × A) ℝ) (s : S) :
    (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal +
        (klDiv (softmaxPolicy μ h s) (softmaxPolicy μ f s)).toReal =
      ∫ a, (f (s, a) - h (s, a)) *
        (softmaxDensity μ f s a - softmaxDensity μ h s a) ∂μ := by
  let fp : A → ℝ := softmaxDensity μ f s
  let fq : A → ℝ := softmaxDensity μ h s
  let lfp : A → ℝ := fun a ↦ logSoftmaxDensity μ f (s, a)
  let lfq : A → ℝ := fun a ↦ logSoftmaxDensity μ h (s, a)
  have hkl_pq : (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal =
      ∫ a, fp a * (lfp a - lfq a) ∂μ := by
    rw [toReal_klDiv_softmaxPolicy_softmaxPolicy, integral_softmaxPolicy]; rfl
  have hkl_qp : (klDiv (softmaxPolicy μ h s) (softmaxPolicy μ f s)).toReal =
      ∫ a, (-fq a) * (lfp a - lfq a) ∂μ := by
    rw [toReal_klDiv_softmaxPolicy_softmaxPolicy, integral_softmaxPolicy]
    exact integral_congr_ae (.of_forall fun a ↦ by dsimp only [fq, lfp, lfq, smul_eq_mul]; ring)
  have hint_l : Integrable (fun a ↦ lfp a - lfq a) μ :=
    ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
      (logSoftmaxDensity μ f - logSoftmaxDensity μ h)).integrable μ).congr
      (.of_forall fun a ↦ by simp [lfp, lfq])
  have hfp_bdd : ∀ a, |fp a| ≤ Real.exp (2 * ‖f‖) := fun a ↦
    (abs_of_nonneg (softmaxDensity_pos μ f s a).le).trans_le
      (softmaxDensity_le_exp_two_norm μ f s a)
  have hfq_bdd : ∀ a, |fq a| ≤ Real.exp (2 * ‖h‖) := fun a ↦
    (abs_of_nonneg (softmaxDensity_pos μ h s a).le).trans_le
      (softmaxDensity_le_exp_two_norm μ h s a)
  have hfp_int := integrable_softmaxDensity μ f s
  have hfq_int := integrable_softmaxDensity μ h s
  have hint1 : Integrable (fun a ↦ fp a * (lfp a - lfq a)) μ :=
    hint_l.bdd_mul hfp_int.aestronglyMeasurable (.of_forall hfp_bdd)
  have hint2 : Integrable (fun a ↦ (-fq a) * (lfp a - lfq a)) μ :=
    hint_l.bdd_mul hfq_int.neg.aestronglyMeasurable
      (.of_forall fun a ↦ by rw [Real.norm_eq_abs, abs_neg]; exact hfq_bdd a)
  have hint_fh : Integrable (fun a ↦ (f (s, a) - h (s, a)) * (fp a - fq a)) μ := by
    have hint_diff_fh : Integrable (fun a ↦ f (s, a) - h (s, a)) μ :=
      ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
        (f - h)).integrable μ).congr (.of_forall fun a ↦ by simp)
    refine (hint_diff_fh.bdd_mul (hfp_int.aestronglyMeasurable.sub hfq_int.aestronglyMeasurable)
      (.of_forall fun a ↦ (abs_sub _ _).trans (add_le_add (hfp_bdd a) (hfq_bdd a)))).congr
      (.of_forall fun a ↦ ?_)
    dsimp only [Pi.sub_apply, fp, fq]; ring
  let C : ℝ := Real.log (softmaxPartition μ f s) - Real.log (softmaxPartition μ h s)
  have hC_int : Integrable (fun a ↦ C * (fp a - fq a)) μ := (hfp_int.sub hfq_int).const_mul C
  rw [hkl_pq, hkl_qp, ← integral_add hint1 hint2,
    show (fun a ↦ fp a * (lfp a - lfq a) + (-fq a) * (lfp a - lfq a)) =
      fun a ↦ (f (s, a) - h (s, a)) * (fp a - fq a) - C * (fp a - fq a) by
      ext a; dsimp only [lfp, lfq, C]; rw [logSoftmaxDensity_apply, logSoftmaxDensity_apply]; ring,
    integral_sub hint_fh hC_int, integral_const_mul,
    integral_sub hfp_int hfq_int, integral_softmaxDensity, integral_softmaxDensity,
    sub_self, mul_zero, sub_zero]

/-- Quadratic density lower bound on `klDiv (softmaxPolicy μ h s) (softmaxPolicy μ f s)` when both
densities are bounded by `W⁻¹`. -/
theorem mul_integral_sq_sub_le_toReal_klDiv_softmaxPolicy (μ : Measure A)
    [IsProbabilityMeasure μ] (f h : BoundedBorelMap (S × A) ℝ) (s : S) {W : ℝ}
    (hW : 0 < W) (hfW : ∀ a, softmaxDensity μ f s a ≤ W⁻¹)
    (hhW : ∀ a, softmaxDensity μ h s a ≤ W⁻¹) :
    (W / 2) * ∫ a, (softmaxDensity μ h s a - softmaxDensity μ f s a) ^ 2 ∂μ ≤
      (klDiv (softmaxPolicy μ h s) (softmaxPolicy μ f s)).toReal := by
  have hfp_mem := softmaxDensity_mem_boundedDensitySet μ f s hfW
  have hfq_mem := softmaxDensity_mem_boundedDensitySet μ h s hhW
  have hsc := strongConvexity_negEntropy_of_bddBelow μ hW (Real.exp_pos (-(2 * ‖f‖))) hfp_mem
    hfq_mem (.of_forall (exp_neg_two_norm_le_softmaxDensity μ f s))
  have hfp_int := integrable_softmaxDensity μ f s
  have hfq_int := integrable_softmaxDensity μ h s
  have hfp_ml := integrable_mul_log_of_mem_boundedDensitySet hfp_mem
  have hfq_ml := integrable_mul_log_of_mem_boundedDensitySet hfq_mem
  have hlfp_int : Integrable (fun a ↦ logSoftmaxDensity μ f (s, a)) μ :=
    ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
      (logSoftmaxDensity μ f)).integrable μ).congr (.of_forall fun a ↦ by simp)
  have hfq_lfp_int : Integrable (fun a ↦ softmaxDensity μ h s a *
      Real.log (softmaxDensity μ f s a)) μ := by
    refine (hlfp_int.bdd_mul hfq_int.aestronglyMeasurable (.of_forall fun a ↦
      (abs_of_nonneg (softmaxDensity_pos μ h s a).le).trans_le
        (softmaxDensity_le_exp_two_norm μ h s a))).congr (.of_forall fun a ↦ ?_)
    dsimp only; rw [log_softmaxDensity_eq, mul_comm]
  have hdiff_int : Integrable (fun a ↦ softmaxDensity μ h s a - softmaxDensity μ f s a) μ :=
    hfq_int.sub hfp_int
  have h2 : Integrable (fun a ↦ softmaxDensity μ h s a * Real.log (softmaxDensity μ f s a) -
      softmaxDensity μ f s a * Real.log (softmaxDensity μ f s a)) μ := hfq_lfp_int.sub hfp_ml
  have h_kl_eq : (klDiv (softmaxPolicy μ h s) (softmaxPolicy μ f s)).toReal =
      negEntropyFun μ (softmaxDensity μ h s) - negEntropyFun μ (softmaxDensity μ f s) -
        ∫ a, (1 + Real.log (softmaxDensity μ f s a)) *
          (softmaxDensity μ h s a - softmaxDensity μ f s a) ∂μ := by
    rw [toReal_klDiv_softmaxPolicy_softmaxPolicy, integral_softmaxPolicy,
      show (fun a ↦ softmaxDensity μ h s a •
        (logSoftmaxDensity μ h (s, a) - logSoftmaxDensity μ f (s, a))) =
        fun a ↦ softmaxDensity μ h s a * Real.log (softmaxDensity μ h s a) -
          softmaxDensity μ h s a * Real.log (softmaxDensity μ f s a) by
        ext a; rw [smul_eq_mul, log_softmaxDensity_eq, log_softmaxDensity_eq, mul_sub],
      integral_sub hfq_ml hfq_lfp_int,
      show (fun a ↦ (1 + Real.log (softmaxDensity μ f s a)) *
        (softmaxDensity μ h s a - softmaxDensity μ f s a)) =
        fun a ↦ (softmaxDensity μ h s a - softmaxDensity μ f s a) +
          (softmaxDensity μ h s a * Real.log (softmaxDensity μ f s a) -
            softmaxDensity μ f s a * Real.log (softmaxDensity μ f s a)) by ext a; ring,
      integral_add hdiff_int h2, integral_sub hfq_int hfp_int, integral_softmaxDensity,
      integral_softmaxDensity, sub_self, zero_add, integral_sub hfq_lfp_int hfp_ml,
      negEntropyFun_def, negEntropyFun_def]; ring
  rw [h_kl_eq]; linarith

/-- Shift-invariant KL-logit bound: if `f(s, ·) - h(s, ·) = φ + c` for a constant `c`, and both
softmax densities are bounded by `W⁻¹`, then `KL(π_f(·|s) ‖ π_h(·|s)) ≤ (2W)⁻¹ ∫ φ² dμ`. -/
theorem klDiv_softmaxPolicy_le_of_sub_eq_add_const (μ : Measure A) [IsProbabilityMeasure μ]
    (f h : BoundedBorelMap (S × A) ℝ) (s : S) {W : ℝ} (hW : 0 < W)
    (hfW : ∀ a, softmaxDensity μ f s a ≤ W⁻¹) (hhW : ∀ a, softmaxDensity μ h s a ≤ W⁻¹)
    (φ : A → ℝ) (hφ_meas : AEStronglyMeasurable φ μ) (hφ_sq : Integrable (fun a ↦ φ a ^ 2) μ)
    (c : ℝ) (h_shift : ∀ a, f (s, a) - h (s, a) = φ a + c) :
    (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal ≤
      (2 * W)⁻¹ * ∫ a, φ a ^ 2 ∂μ := by
  have hsym := toReal_klDiv_softmaxPolicy_add_symm μ f h s
  have hlow := mul_integral_sq_sub_le_toReal_klDiv_softmaxPolicy μ f h s hW hfW hhW
  have hfp_int := integrable_softmaxDensity μ f s
  have hfq_int := integrable_softmaxDensity μ h s
  have hsq_int : Integrable (fun a ↦ (softmaxDensity μ f s a - softmaxDensity μ h s a) ^ 2) μ :=
    (integrable_sub_sq_of_mem_boundedDensitySet
      (softmaxDensity_mem_boundedDensitySet μ h s hhW)
      (softmaxDensity_mem_boundedDensitySet μ f s hfW)).congr (.of_forall fun a ↦ by ring)
  have hcross_int : Integrable
      (fun a ↦ φ a * (softmaxDensity μ f s a - softmaxDensity μ h s a)) μ := by
    refine Integrable.mono' ((hφ_sq.add hsq_int).div_const 2)
      (hφ_meas.mul (hfp_int.aestronglyMeasurable.sub hfq_int.aestronglyMeasurable))
      (.of_forall fun a ↦ ?_)
    dsimp only [Pi.div_apply, Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|φ a| - |softmaxDensity μ f s a - softmaxDensity μ h s a|),
      sq_abs (φ a), sq_abs (softmaxDensity μ f s a - softmaxDensity μ h s a)]
  have hC_int : Integrable (fun a ↦ c * (softmaxDensity μ f s a - softmaxDensity μ h s a)) μ :=
    (hfp_int.sub hfq_int).const_mul c
  have h_shift_int :
      ∫ a, (f (s, a) - h (s, a)) * (softmaxDensity μ f s a - softmaxDensity μ h s a) ∂μ =
        ∫ a, φ a * (softmaxDensity μ f s a - softmaxDensity μ h s a) ∂μ := by
    rw [show (fun a ↦ (f (s, a) - h (s, a)) * (softmaxDensity μ f s a - softmaxDensity μ h s a)) =
        fun a ↦ φ a * (softmaxDensity μ f s a - softmaxDensity μ h s a) +
          c * (softmaxDensity μ f s a - softmaxDensity μ h s a) by ext a; rw [h_shift a]; ring,
      integral_add hcross_int hC_int, integral_const_mul, integral_sub hfp_int hfq_int,
      integral_softmaxDensity, integral_softmaxDensity, sub_self, mul_zero, add_zero]
  have h_sq_symm : ∫ a, (softmaxDensity μ h s a - softmaxDensity μ f s a) ^ 2 ∂μ =
      ∫ a, (softmaxDensity μ f s a - softmaxDensity μ h s a) ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun a ↦ by ring)
  have hquad_int : Integrable
      (fun a ↦ (W / 2) * (softmaxDensity μ f s a - softmaxDensity μ h s a) ^ 2) μ :=
    hsq_int.const_mul (W / 2)
  rw [h_shift_int] at hsym; rw [h_sq_symm] at hlow
  have h_sub_le : (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal ≤
      ∫ a, (φ a * (softmaxDensity μ f s a - softmaxDensity μ h s a) -
        (W / 2) * (softmaxDensity μ f s a - softmaxDensity μ h s a) ^ 2) ∂μ := by
    rw [integral_sub hcross_int hquad_int, integral_const_mul]; linarith [hsym, hlow]
  have h_quad : ∫ a, (φ a * (softmaxDensity μ f s a - softmaxDensity μ h s a) -
        (W / 2) * (softmaxDensity μ f s a - softmaxDensity μ h s a) ^ 2) ∂μ ≤
      ∫ a, (2 * W)⁻¹ * φ a ^ 2 ∂μ := by
    refine integral_mono (hcross_int.sub hquad_int) (hφ_sq.const_mul (2 * W)⁻¹) fun a ↦ ?_
    dsimp only [Pi.sub_apply]
    have hWne : W ≠ 0 := hW.ne'
    have hmul : 0 ≤ (W / 2) *
        ((softmaxDensity μ f s a - softmaxDensity μ h s a) - W⁻¹ * φ a) ^ 2 :=
      mul_nonneg (half_pos hW).le (sq_nonneg _)
    linarith [show (2 * W)⁻¹ * φ a ^ 2 -
        (φ a * (softmaxDensity μ f s a - softmaxDensity μ h s a) -
          (W / 2) * (softmaxDensity μ f s a - softmaxDensity μ h s a) ^ 2) =
        (W / 2) * ((softmaxDensity μ f s a - softmaxDensity μ h s a) - W⁻¹ * φ a) ^ 2 by
      field_simp; ring]
  rw [integral_const_mul] at h_quad; exact h_sub_le.trans h_quad

/-- General bounded-Borel KL-logit inequality (`lem:app:kl-logit_ineq_affine` for general logits):
`KL(π_f(·|s) ‖ π_h(·|s)) ≤ (2W)⁻¹ ∫ (f(s, a) - h(s, a))² dμ`. -/
theorem klDiv_softmaxPolicy_le (μ : Measure A) [IsProbabilityMeasure μ]
    (f h : BoundedBorelMap (S × A) ℝ) (s : S) {W : ℝ} (hW : 0 < W)
    (hfW : ∀ a, softmaxDensity μ f s a ≤ W⁻¹) (hhW : ∀ a, softmaxDensity μ h s a ≤ W⁻¹) :
    (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal ≤
      (2 * W)⁻¹ * ∫ a, (f (s, a) - h (s, a)) ^ 2 ∂μ := by
  let diff := BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
    (f - h)
  have hφ_meas : AEStronglyMeasurable (fun a ↦ f (s, a) - h (s, a)) μ :=
    ((f.measurable.sub h.measurable).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hφ_sq : Integrable (fun a ↦ (f (s, a) - h (s, a)) ^ 2) μ := by
    refine Integrable.of_bound (hφ_meas.pow 2) (‖diff‖ ^ 2) (.of_forall fun a ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have ha : |f (s, a) - h (s, a)| ≤ ‖diff‖ := by
      simpa only [diff, BoundedBorelMap.compL_apply, BoundedBorelMap.sub_apply, Real.norm_eq_abs]
        using diff.norm_coe_le_norm a
    gcongr
  exact klDiv_softmaxPolicy_le_of_sub_eq_add_const μ f h s hW hfW hhW
    (fun a ↦ f (s, a) - h (s, a)) hφ_meas hφ_sq 0 (fun _ ↦ (add_zero _).symm)

private lemma softmaxDensity_le_exp_of_norm_logSoftmaxDensity_le (μ : Measure A)
    [IsProbabilityMeasure μ] {f : BoundedBorelMap (S × A) ℝ} {R : ℝ}
    (hf : ‖logSoftmaxDensity μ f‖ ≤ R) (s : S) (a : A) :
    softmaxDensity μ f s a ≤ (Real.exp (-R))⁻¹ := by
  rw [← exp_logSoftmaxDensity_eq, Real.exp_neg, inv_inv]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    ((logSoftmaxDensity μ f).norm_coe_le_norm (s, a) |>.trans hf))

private lemma softmaxDensity_piTheta_le_exp (μ : Measure A) [IsProbabilityMeasure μ] {p : ℕ}
    {g : S × A → EuclideanSpace ℝ (Fin p)} {hg : Measurable g}
    {hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1} {θ : EuclideanSpace ℝ (Fin p)} {R : ℝ}
    (hθR : θ ∈ paramBall μ g hg hg_bdd R) (s : S) (a : A) :
    softmaxDensity μ (featureScore g hg hg_bdd θ) s a ≤ (Real.exp (-R))⁻¹ := by
  have hnorm : ‖logSoftmaxDensity μ (featureScore g hg hg_bdd θ)‖ ≤ R := by
    rwa [← logPiThetaDensity_def, ← mem_paramBall_iff]
  exact softmaxDensity_le_exp_of_norm_logSoftmaxDensity_le μ hnorm s a

private lemma klDiv_piTheta_softmaxPolicy_le_aux (μ : Measure A) [IsProbabilityMeasure μ] {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) (f : BoundedBorelMap (S × A) ℝ) (s : S)
    {W : ℝ} (hW : 0 < W)
    (hθW : ∀ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a ≤ W⁻¹)
    (hfW : ∀ a, softmaxDensity μ f s a ≤ W⁻¹)
    (v : EuclideanSpace ℝ (Fin p)) (c : ℝ)
    (h_eq : ∀ a, ⟪θ, g (s, a)⟫_ℝ - f (s, a) = ⟪v, g (s, a)⟫_ℝ + c) :
    (klDiv (piTheta μ g hg hg_bdd θ s) (softmaxPolicy μ f s)).toReal ≤
      (2 * W)⁻¹ * ‖v‖ ^ 2 := by
  let φ : A → ℝ := fun a ↦ ⟪v, g (s, a)⟫_ℝ
  have hφ_meas : AEStronglyMeasurable φ μ :=
    ((continuous_const.inner continuous_id).measurable.comp
      (hg.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have hφ_bdd : ∀ a, φ a ^ 2 ≤ ‖v‖ ^ 2 := fun a ↦ by
    have h1 : |φ a| ≤ ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hg_bdd s a) (norm_nonneg _)).trans (by simp))
    rw [← sq_abs]; gcongr
  have hφ_sq : Integrable (fun a ↦ φ a ^ 2) μ :=
    Integrable.of_bound (hφ_meas.pow 2) (‖v‖ ^ 2) (.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hφ_bdd a)
  have h_le := klDiv_softmaxPolicy_le_of_sub_eq_add_const μ (featureScore g hg hg_bdd θ) f s hW
    hθW hfW φ hφ_meas hφ_sq c fun a ↦ by rw [featureScore_apply]; exact h_eq a
  have hint_le : ∫ a, φ a ^ 2 ∂μ ≤ ‖v‖ ^ 2 :=
    (integral_mono hφ_sq (integrable_const _) hφ_bdd).trans (by simp)
  rw [piTheta_def]
  exact h_le.trans (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity)))

/-- KL-logit bound comparing `piTheta μ g θ` with `softmaxPolicy μ f` when `f(s, ·) = ⟨θ', g(s, ·)⟩`
and both densities are bounded by `W⁻¹`. -/
theorem klDiv_piTheta_softmaxPolicy_le (μ : Measure A) [IsProbabilityMeasure μ] {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ θ' : EuclideanSpace ℝ (Fin p)) (f : BoundedBorelMap (S × A) ℝ) (s : S)
    (hf_eq : ∀ a, f (s, a) = ⟪θ', g (s, a)⟫_ℝ) {W : ℝ} (hW : 0 < W)
    (hθW : ∀ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a ≤ W⁻¹)
    (hfW : ∀ a, softmaxDensity μ f s a ≤ W⁻¹) :
    (klDiv (piTheta μ g hg hg_bdd θ s) (softmaxPolicy μ f s)).toReal ≤
      (2 * W)⁻¹ * ‖θ - θ'‖ ^ 2 :=
  klDiv_piTheta_softmaxPolicy_le_aux μ g hg hg_bdd θ f s hW hθW hfW (θ - θ') 0 fun a ↦ by
    rw [hf_eq a, inner_sub_left, add_zero]

/-- Exponential `paramBall` form comparing `piTheta μ g θ` with `softmaxPolicy μ f` when
`θ ∈ paramBall μ g hg hg_bdd R`, `‖logSoftmaxDensity μ f‖ ≤ R`, and `f(s, ·) = ⟨θ', g(s, ·)⟩`. -/
theorem klDiv_piTheta_softmaxPolicy_le_exp (μ : Measure A) [IsProbabilityMeasure μ] {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ θ' : EuclideanSpace ℝ (Fin p)) (f : BoundedBorelMap (S × A) ℝ) (s : S)
    (hf_eq : ∀ a, f (s, a) = ⟪θ', g (s, a)⟫_ℝ) {R : ℝ}
    (hθR : θ ∈ paramBall μ g hg hg_bdd R) (hfR : ‖logSoftmaxDensity μ f‖ ≤ R) :
    (klDiv (piTheta μ g hg hg_bdd θ s) (softmaxPolicy μ f s)).toReal ≤
      (1 / 2) * Real.exp R * ‖θ - θ'‖ ^ 2 := by
  have h_le := klDiv_piTheta_softmaxPolicy_le μ g hg hg_bdd θ θ' f s hf_eq (Real.exp_pos (-R))
    (softmaxDensity_piTheta_le_exp μ hθR s)
    (softmaxDensity_le_exp_of_norm_logSoftmaxDensity_le μ hfR s)
  rwa [mul_inv, Real.exp_neg, inv_inv, ← one_div] at h_le

/-- Affine KL-logit inequality (`lem:app:kl-logit_ineq_affine`):
`KL(π_θ(·|s) ‖ π_{θ'}(·|s)) ≤ (2W)⁻¹ ‖θ - θ'‖²` when both densities are bounded by `W⁻¹`. -/
theorem klDiv_piTheta_le_affine (μ : Measure A) [IsProbabilityMeasure μ] {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ θ' : EuclideanSpace ℝ (Fin p)) (s : S) {W : ℝ} (hW : 0 < W)
    (hθW : ∀ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a ≤ W⁻¹)
    (hθ'W : ∀ a, softmaxDensity μ (featureScore g hg hg_bdd θ') s a ≤ W⁻¹) :
    (klDiv (piTheta μ g hg hg_bdd θ s) (piTheta μ g hg hg_bdd θ' s)).toReal ≤
      (2 * W)⁻¹ * ‖θ - θ'‖ ^ 2 := by
  rw [piTheta_def μ g hg hg_bdd θ']
  exact klDiv_piTheta_softmaxPolicy_le μ g hg hg_bdd θ θ' (featureScore g hg hg_bdd θ') s
    (fun a ↦ featureScore_apply g hg hg_bdd θ' s a) hW hθW hθ'W

/-- Exponential `paramBall` form of the affine KL-logit inequality:
for `θ, θ' ∈ paramBall μ g hg hg_bdd R`, `KL(π_θ(·|s) ‖ π_{θ'}(·|s)) ≤ (1/2) e^R ‖θ - θ'‖²`. -/
theorem klDiv_piTheta_le_affine_exp (μ : Measure A) [IsProbabilityMeasure μ] {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ θ' : EuclideanSpace ℝ (Fin p)) (s : S) {R : ℝ}
    (hθR : θ ∈ paramBall μ g hg hg_bdd R) (hθ'R : θ' ∈ paramBall μ g hg hg_bdd R) :
    (klDiv (piTheta μ g hg hg_bdd θ s) (piTheta μ g hg hg_bdd θ' s)).toReal ≤
      (1 / 2) * Real.exp R * ‖θ - θ'‖ ^ 2 := by
  rw [piTheta_def μ g hg hg_bdd θ']
  have hnorm : ‖logSoftmaxDensity μ (featureScore g hg hg_bdd θ')‖ ≤ R := by
    rwa [← logPiThetaDensity_def, ← mem_paramBall_iff]
  exact klDiv_piTheta_softmaxPolicy_le_exp μ g hg hg_bdd θ θ' (featureScore g hg hg_bdd θ') s
    (fun a ↦ featureScore_apply g hg hg_bdd θ' s a) hθR hnorm

end KLLogitAffine

/-! ### KL-Logit Inequality: Simplex Form and Projection Orthogonal to `1` -/

section KLLogitSimplex

/-- All-ones vector `1 = (1, …, 1) ∈ ℝ^p`. -/
def onesVec (p : ℕ) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun _ ↦ 1)

theorem onesVec_def (p : ℕ) : onesVec p = WithLp.toLp 2 (fun _ ↦ 1) := by rfl

@[simp] theorem onesVec_apply (p : ℕ) (i : Fin p) : onesVec p i = 1 := by rfl

@[simp] theorem inner_onesVec_right {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ⟪v, onesVec p⟫_ℝ = ∑ i : Fin p, v i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

@[simp] theorem inner_onesVec_left {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ⟪onesVec p, v⟫_ℝ = ∑ i : Fin p, v i := by rw [real_inner_comm, inner_onesVec_right]

theorem norm_sq_onesVec (p : ℕ) : ‖onesVec p‖ ^ 2 = (p : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]; simp

/-- Orthogonal projection `v_⊥ = v - p⁻¹ ⟨v, 1⟩ 1` onto `1^⊥`. -/
def perpOnes (p : ℕ) (v : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  v - ((p : ℝ)⁻¹ * ⟪v, onesVec p⟫_ℝ) • onesVec p

theorem perpOnes_def (p : ℕ) (v : EuclideanSpace ℝ (Fin p)) :
    perpOnes p v = v - ((p : ℝ)⁻¹ * ⟪v, onesVec p⟫_ℝ) • onesVec p := by rfl

theorem inner_perpOnes_onesVec {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ⟪perpOnes p v, onesVec p⟫_ℝ = 0 := by
  by_cases hp : p = 0
  · subst hp; simp [perpOnes_def]
  · have hp_real : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    rw [perpOnes_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_sq_onesVec]
    field_simp; ring

theorem inner_onesVec_perpOnes {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ⟪onesVec p, perpOnes p v⟫_ℝ = 0 := by rw [real_inner_comm, inner_perpOnes_onesVec]

theorem perpOnes_sub {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    perpOnes p (u - v) = perpOnes p u - perpOnes p v := by
  simp only [perpOnes_def, inner_sub_left, mul_sub, sub_smul]; abel

theorem perpOnes_smul {p : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    perpOnes p (c • v) = c • perpOnes p v := by
  simp only [perpOnes_def, real_inner_smul_left, smul_sub, smul_smul]; ring_nf

theorem norm_perpOnes_le {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖perpOnes p v‖ ≤ ‖v‖ := by
  have hsq : ‖perpOnes p v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    conv_rhs => rw [show v = perpOnes p v + ((p : ℝ)⁻¹ * ⟪v, onesVec p⟫_ℝ) • onesVec p by
      simp [perpOnes_def] ]
    rw [norm_add_sq_real, real_inner_smul_right, inner_perpOnes_onesVec, mul_zero]
    nlinarith [sq_nonneg ‖((p : ℝ)⁻¹ * ⟪v, onesVec p⟫_ℝ) • onesVec p‖]
  nlinarith [norm_nonneg (perpOnes p v), norm_nonneg v]

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Simplex shift-invariant KL-logit bound comparing `piTheta μ g θ` with `softmaxPolicy μ f`
when `∑ i, g(s, a) i = 1` and `f(s, ·) = ⟨θ', g(s, ·)⟩`. -/
theorem klDiv_piTheta_softmaxPolicy_le_simplex (μ : Measure A) [IsProbabilityMeasure μ] {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (s : S) (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1)
    (θ θ' : EuclideanSpace ℝ (Fin p)) (f : BoundedBorelMap (S × A) ℝ)
    (hf_eq : ∀ a, f (s, a) = ⟪θ', g (s, a)⟫_ℝ) {W : ℝ} (hW : 0 < W)
    (hθW : ∀ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a ≤ W⁻¹)
    (hfW : ∀ a, softmaxDensity μ f s a ≤ W⁻¹) (c : ℝ) :
    (klDiv (piTheta μ g hg hg_bdd θ s) (softmaxPolicy μ f s)).toReal ≤
      (2 * W)⁻¹ * ‖θ - θ' - c • onesVec p‖ ^ 2 :=
  klDiv_piTheta_softmaxPolicy_le_aux μ g hg hg_bdd θ f s hW hθW hfW
    (θ - θ' - c • onesVec p) c fun a ↦ by
    rw [hf_eq a, inner_sub_left, inner_sub_left, real_inner_smul_left, inner_onesVec_left,
      hg_sum a, mul_one, sub_add_cancel]

/-- Simplex KL-logit inequality (`lem:app:kl-logit_ineq`): under `∑ i, g(s, a) i = 1`,
`KL(π_θ(·|s) ‖ π_{θ'}(·|s)) ≤ (2W)⁻¹ ‖θ - θ' - c • 1‖²` for every `c : ℝ`. -/
theorem klDiv_piTheta_le_simplex (μ : Measure A) [IsProbabilityMeasure μ] {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (s : S) (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1)
    (θ θ' : EuclideanSpace ℝ (Fin p)) {W : ℝ} (hW : 0 < W)
    (hθW : ∀ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a ≤ W⁻¹)
    (hθ'W : ∀ a, softmaxDensity μ (featureScore g hg hg_bdd θ') s a ≤ W⁻¹) (c : ℝ) :
    (klDiv (piTheta μ g hg hg_bdd θ s) (piTheta μ g hg hg_bdd θ' s)).toReal ≤
      (2 * W)⁻¹ * ‖θ - θ' - c • onesVec p‖ ^ 2 := by
  rw [piTheta_def μ g hg hg_bdd θ']
  exact klDiv_piTheta_softmaxPolicy_le_simplex μ g hg hg_bdd s hg_sum θ θ'
    (featureScore g hg hg_bdd θ') (fun a ↦ featureScore_apply g hg hg_bdd θ' s a) hW hθW hθ'W c

/-- Projected simplex KL-logit inequality in terms of `perpOnes p (θ - θ')`. -/
theorem klDiv_piTheta_le_perpOnes (μ : Measure A) [IsProbabilityMeasure μ] {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (s : S) (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1)
    (θ θ' : EuclideanSpace ℝ (Fin p)) {W : ℝ} (hW : 0 < W)
    (hθW : ∀ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a ≤ W⁻¹)
    (hθ'W : ∀ a, softmaxDensity μ (featureScore g hg hg_bdd θ') s a ≤ W⁻¹) :
    (klDiv (piTheta μ g hg hg_bdd θ s) (piTheta μ g hg hg_bdd θ' s)).toReal ≤
      (2 * W)⁻¹ * ‖perpOnes p (θ - θ')‖ ^ 2 :=
  klDiv_piTheta_le_simplex μ g hg hg_bdd s hg_sum θ θ' hW hθW hθ'W
    ((p : ℝ)⁻¹ * ⟪θ - θ', onesVec p⟫_ℝ)

/-- Exponential `paramBall` simplex KL-logit inequality in terms of `perpOnes p (θ - θ')`. -/
theorem klDiv_piTheta_le_perpOnes_exp (μ : Measure A) [IsProbabilityMeasure μ] {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (s : S) (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1)
    (θ θ' : EuclideanSpace ℝ (Fin p)) {R : ℝ}
    (hθR : θ ∈ paramBall μ g hg hg_bdd R) (hθ'R : θ' ∈ paramBall μ g hg hg_bdd R) :
    (klDiv (piTheta μ g hg hg_bdd θ s) (piTheta μ g hg hg_bdd θ' s)).toReal ≤
      (1 / 2) * Real.exp R * ‖perpOnes p (θ - θ')‖ ^ 2 := by
  have h_le := klDiv_piTheta_le_perpOnes μ g hg hg_bdd s hg_sum θ θ' (Real.exp_pos (-R))
    (softmaxDensity_piTheta_le_exp μ hθR s) (softmaxDensity_piTheta_le_exp μ hθ'R s)
  rwa [mul_inv, Real.exp_neg, inv_inv, ← one_div] at h_le

/-- Exponential `paramBall` simplex KL-logit inequality comparing `piTheta μ g θ` with
`softmaxPolicy μ f` when `f(s, ·) = ⟨θ', g(s, ·)⟩` and `‖logSoftmaxDensity μ f‖ ≤ R`. -/
theorem klDiv_piTheta_softmaxPolicy_le_perpOnes_exp (μ : Measure A) [IsProbabilityMeasure μ]
    {p : ℕ} (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (s : S) (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1)
    (θ θ' : EuclideanSpace ℝ (Fin p)) (f : BoundedBorelMap (S × A) ℝ)
    (hf_eq : ∀ a, f (s, a) = ⟪θ', g (s, a)⟫_ℝ) {R : ℝ}
    (hθR : θ ∈ paramBall μ g hg hg_bdd R) (hfR : ‖logSoftmaxDensity μ f‖ ≤ R) :
    (klDiv (piTheta μ g hg hg_bdd θ s) (softmaxPolicy μ f s)).toReal ≤
      (1 / 2) * Real.exp R * ‖perpOnes p (θ - θ')‖ ^ 2 := by
  have h_le := klDiv_piTheta_softmaxPolicy_le_simplex μ g hg hg_bdd s hg_sum θ θ' f hf_eq
    (Real.exp_pos (-R)) (softmaxDensity_piTheta_le_exp μ hθR s)
    (softmaxDensity_le_exp_of_norm_logSoftmaxDensity_le μ hfR s)
    ((p : ℝ)⁻¹ * ⟪θ - θ', onesVec p⟫_ℝ)
  rwa [mul_inv, Real.exp_neg, inv_inv, ← one_div] at h_le

end KLLogitSimplex

end Papers.arxiv_2605_24939

end
