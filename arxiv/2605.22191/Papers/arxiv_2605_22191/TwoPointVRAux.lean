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

public import Papers.arxiv_2605_22191.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# Auxiliary Deterministic, Projection, and Sphere-Moment Lemmas for `TP-VR-Opt`

Supporting definitions and lemmas for `Papers.arxiv_2605_22191.TwoPointVR` (`arXiv:2605.22191v1`):
* Measurability and nonnegativity of parameters for `SmoothConvexLoss`;
* One-step estimator decompositions (`diffRemainder`, `centeredDiff`, `tpvrGradEst`,
  `sphereZeroMean`, `smoothnessBias`), smoothness remainder (`lem:smoothness-remainder`),
  gradient stability (`lem:gradient-stability`), and regret decomposition
  (`lem:regret-decomposition`);
* Optimistic projected-gradient inequalities (`lem:optimistic-ogd`, tight and half-coefficient);
* Uniform sphere covariance (`lem:sphere-covariance`) and canonical product sphere space.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Measurability and Parameter Bounds for `SmoothConvexLoss` -/

namespace SmoothConvexLoss

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}

lemma continuous_fn (f : SmoothConvexLoss X L β) : Continuous f.fn :=
  continuous_iff_continuousAt.2 fun x ↦ (f.hasFDeriv x).differentiableAt.continuousAt

lemma measurable_fn (f : SmoothConvexLoss X L β) : Measurable f.fn :=
  f.continuous_fn.measurable

lemma measurable_grad (f : SmoothConvexLoss X L β) : Measurable f.grad := by
  have hcoord : ∀ i : Fin d, Measurable (fun x ↦ (f.grad x) i) := fun i ↦ by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let gSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
      ((n : ℝ) + 1) * (f.fn (x + ((n : ℝ) + 1)⁻¹ • e) - f.fn x)
    have hgSeq : ∀ n : ℕ, Measurable (gSeq n) := fun n ↦
      measurable_const.mul ((f.measurable_fn.comp (measurable_id.add_const _)).sub f.measurable_fn)
    refine measurable_of_tendsto_metrizable hgSeq (tendsto_pi_nhds.2 fun x ↦ ?_)
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hφ : HasDerivAt (fun t : ℝ ↦ f.fn (x + t • e)) ⟪f.grad x, e⟫_ℝ 0 := by
      simpa [Function.comp_def] using
        (by simpa using f.hasFDeriv x :
          HasFDerivAt f.fn (innerSL ℝ (f.grad x)) (x + (0 : ℝ) • e)).comp_hasDerivAt 0 hline
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f.fn (x + t • e) - f.fn x)) (𝓝[>] 0)
        (𝓝 ((f.grad x) i)) := by
      have hderiv := hφ.tendsto_slope_zero_right
      rw [show ⟪f.grad x, e⟫_ℝ = (f.grad x) i by
        simp [e, EuclideanSpace.inner_single_right]] at hderiv
      exact hderiv.congr' (by filter_upwards [self_mem_nhdsWithin] with t _; simp [smul_eq_mul])
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun _ ↦ mem_Ioi.2 (by positivity)⟩
    exact (hslope.comp ht).congr fun n ↦ by simp [gSeq]
  have hrep : f.grad = fun x ↦ ∑ i : Fin d, ((f.grad x) i) • EuclideanSpace.single i (1 : ℝ) := by
    ext1 x
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (f.grad x)).symm
  rw [hrep]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hcoord i).smul_const _

lemma nonneg_L_of_nonempty (f : SmoothConvexLoss X L β) (hX : X.Nonempty) : 0 ≤ L :=
  let ⟨x, hx⟩ := hX; (norm_nonneg (f.grad x)).trans (f.grad_norm_le x hx)

lemma nonneg_beta_of_domain [NeZero d] (dom : BcoDomain d)
    (f : SmoothConvexLoss dom.X L β) : 0 ≤ β := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hr : dom.r • e ∈ dom.X := dom.ball_subset (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg dom.r_pos.le, he]
    simp)
  have hs := f.smoothOn (dom.r • e) hr 0 dom.zero_mem
  rw [sub_zero, norm_smul, Real.norm_of_nonneg dom.r_pos.le, he, mul_one] at hs
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hs) dom.r_pos

end SmoothConvexLoss

/-! ### One-Step Estimator Definitions and Deterministic Lemmas -/

/-- Symmetric finite-difference smoothness remainder: `f(y + δ v) - f(y - δ v) - 2 δ ⟪g y, v⟫`. -/
def diffRemainder {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y v : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : ℝ :=
  f (y + δ • v) - f (y - δ • v) - 2 * δ * ⟪g y, v⟫_ℝ

/-- Centered finite difference: `f(y + δ v) - f(y - δ v) - 2 δ ⟪m, v⟫`. -/
def centeredDiff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y m v : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : ℝ :=
  f (y + δ • v) - f (y - δ • v) - 2 * δ * ⟪m, v⟫_ℝ

/-- Variance-reduced two-point gradient estimator `gHat = m + (d / (2 δ)) Δ v`. -/
def tpvrGradEst (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y m v : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  m + ((d : ℝ) / (2 * δ) * centeredDiff f y m v δ) • v

/-- Zero-mean sphere sampling fluctuation `(d ⟪a, v⟫) • v - a`. -/
def sphereZeroMean (d : ℕ) (a v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) * ⟪a, v⟫_ℝ) • v - a

/-- Finite-difference smoothness bias term `(d / (2 δ) * r) • v`. -/
def smoothnessBias (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y v : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / (2 * δ) * diffRemainder f g y v δ) • v

lemma centeredDiff_eq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y m v : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    centeredDiff f y m v δ = 2 * δ * ⟪g y - m, v⟫_ℝ + diffRemainder f g y v δ := by
  unfold centeredDiff diffRemainder; rw [inner_sub_left]; ring

lemma tpvrGradEst_sub_pred {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y m v : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : δ ≠ 0) :
    tpvrGradEst d f y m v δ - m =
      ((d : ℝ) * ⟪g y - m, v⟫_ℝ) • v + smoothnessBias d f g y v δ := by
  unfold tpvrGradEst smoothnessBias
  rw [centeredDiff_eq f g y m v δ, add_sub_cancel_left, mul_add, add_smul]
  congr 1; congr 1; field_simp [hδ]

lemma tpvrGradEst_sub_grad {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y m v : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : δ ≠ 0) :
    tpvrGradEst d f y m v δ - g y =
      sphereZeroMean d (g y - m) v + smoothnessBias d f g y v δ := by
  rw [show tpvrGradEst d f y m v δ - g y = (tpvrGradEst d f y m v δ - m) - (g y - m) by abel,
    tpvrGradEst_sub_pred f g y m v hδ]
  unfold sphereZeroMean; abel

lemma measurable_inner_of {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {mΩ : MeasurableSpace Ω}
    {f g : Ω → E} (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    Measurable[mΩ] (fun ω ↦ ⟪f ω, g ω⟫_ℝ) :=
  continuous_inner.measurable.comp (hf.prodMk hg)

lemma measurable_smoothnessBias_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ} (f : SmoothConvexLoss X L β)
    {y : Ω → EuclideanSpace ℝ (Fin d)} (hy : Measurable[mΩ] y)
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hv : Measurable[mΩ] v) (δ : ℝ) :
    Measurable[mΩ]
      (fun ω ↦ smoothnessBias d f.fn f.grad (y ω) (v ω : EuclideanSpace ℝ (Fin d)) δ) := by
  have hv0 := continuous_subtype_val.measurable.comp hv
  unfold smoothnessBias diffRemainder
  exact ((measurable_const.mul (((f.measurable_fn.comp (hy.add (hv0.const_smul δ))).sub
    (f.measurable_fn.comp (hy.sub (hv0.const_smul δ)))).sub
    (measurable_const.mul (measurable_inner_of (f.measurable_grad.comp hy) hv0)))).smul hv0)

lemma measurable_tpvrGradEst_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Measurable f)
    {y mPred : Ω → EuclideanSpace ℝ (Fin d)} (hy : Measurable[mΩ] y) (hm : Measurable[mΩ] mPred)
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hv : Measurable[mΩ] v) (δ : ℝ) :
    Measurable[mΩ]
      (fun ω ↦ tpvrGradEst d f (y ω) (mPred ω) (v ω : EuclideanSpace ℝ (Fin d)) δ) := by
  have hv0 := continuous_subtype_val.measurable.comp hv
  unfold tpvrGradEst centeredDiff
  exact hm.add ((measurable_const.mul (((hf.comp (hy.add (hv0.const_smul δ))).sub
    (hf.comp (hy.sub (hv0.const_smul δ)))).sub
    (measurable_const.mul (measurable_inner_of hm hv0)))).smul hv0)

lemma measurable_sphereZeroMean_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha : Measurable[mΩ] a)
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hv : Measurable[mΩ] v) :
    Measurable[mΩ] (fun ω ↦ sphereZeroMean d (a ω) (v ω : EuclideanSpace ℝ (Fin d))) := by
  have hv0 := continuous_subtype_val.measurable.comp hv
  unfold sphereZeroMean
  exact ((measurable_const.mul (measurable_inner_of ha hv0)).smul hv0).sub ha

lemma continuous_sphereZeroMean {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      sphereZeroMean d a (u : EuclideanSpace ℝ (Fin d))) := by
  unfold sphereZeroMean; fun_prop

lemma sphereZeroMean_sum_basis {Ω : Type*} {d : ℕ}
    (a : Ω → EuclideanSpace ℝ (Fin d)) (v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (fun ω ↦ sphereZeroMean d (a ω) (v ω : EuclideanSpace ℝ (Fin d))) =
      ∑ j : Fin d, fun ω ↦ ((a ω) j) •
        sphereZeroMean d (EuclideanSpace.single j (1 : ℝ)) (v ω : EuclideanSpace ℝ (Fin d)) := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  ext1 ω; simp only [Finset.sum_apply]
  have hsum_a : ∑ j : Fin d, ((a ω) j) • e j = a ω := by
    simpa [e, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (a ω)
  have hsum_in : ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      ∑ j : Fin d, ((a ω) j) * ⟪e j, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    conv_lhs => rw [← hsum_a]; simp [sum_inner, inner_smul_left]
  unfold sphereZeroMean; simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [hsum_a, hsum_in, Finset.mul_sum, Finset.sum_smul]
  exact congrArg (· - a ω) (Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; congr 1; ring)

/-- **Lemma `lem:smoothness-remainder`**: for `β`-smooth `f` along `[y - δ v, y + δ v] ⊆ X`
with `‖v‖ ≤ 1`, `|r_t| ≤ β δ^2`. -/
lemma abs_diffRemainder_le {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : SmoothConvexLoss X L β) (hβ : 0 ≤ β) {y v : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hv : ‖v‖ ≤ 1) (hseg : ∀ s ∈ Set.Icc (-δ) δ, y + s • v ∈ X) :
    |diffRemainder f.fn f.grad y v δ| ≤ β * δ ^ 2 := by
  have hφ : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ f.fn (y + t • v)) ⟪f.grad (y + s • v), v⟫_ℝ s :=
    fun s ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add y
      simpa [Function.comp_def] using (f.hasFDeriv (y + s • v)).comp_hasDerivAt s hline
  have hcont_grad : ContinuousOn (fun s ↦ f.grad (y + s • v)) (Set.Icc (-δ) δ) := by
    rw [Metric.continuousOn_iff]
    refine fun s hs ε hε ↦ ⟨ε / (β + 1), div_pos hε (by linarith), fun t ht hts ↦ ?_⟩
    rw [dist_eq_norm] at hts ⊢
    have hdiff : ‖(y + t • v) - (y + s • v)‖ ≤ |t - s| := by
      rw [show (y + t • v) - (y + s • v) = (t - s) • v by module, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hv
    have hsm := (f.smoothOn _ (hseg t ht) _ (hseg s hs)).trans (mul_le_mul_of_nonneg_left hdiff hβ)
    have h1 : β * |t - s| < (β + 1) * (ε / (β + 1)) := by
      rcases hβ.eq_or_lt with rfl | hβpos
      · simp only [zero_mul]; positivity
      · exact (mul_lt_mul_of_pos_left hts hβpos).trans_le
          (mul_le_mul_of_nonneg_right (by linarith) (div_pos hε (by linarith)).le)
    exact hsm.trans_lt (h1.trans_eq (mul_div_cancel₀ ε (by linarith)))
  have hint1 : IntervalIntegrable (fun s ↦ ⟪f.grad (y + s • v), v⟫_ℝ) volume (-δ) δ :=
    (by rw [Set.uIcc_of_le (by linarith)]; exact hcont_grad.inner continuousOn_const :
      ContinuousOn _ (Set.uIcc (-δ) δ)).intervalIntegrable
  have hftc : ∫ s in (-δ)..δ, ⟪f.grad (y + s • v), v⟫_ℝ = f.fn (y + δ • v) - f.fn (y - δ • v) := by
    simpa [neg_smul, sub_eq_add_neg] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ s) hint1
  have hrem : diffRemainder f.fn f.grad y v δ =
      ∫ s in (-δ)..δ, (⟪f.grad (y + s • v), v⟫_ℝ - ⟪f.grad y, v⟫_ℝ) := by
    unfold diffRemainder
    rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const, hftc,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hy_mem : y ∈ X := by simpa using hseg 0 ⟨neg_nonpos.2 hδ, hδ⟩
  have hnorm_le : |diffRemainder f.fn f.grad y v δ| ≤ ∫ s in (-δ)..δ, β * |s| := by
    rw [hrem, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
      (intervalIntegral.integral_mono_on (by linarith) (hint1.sub intervalIntegrable_const).norm
        ((continuous_const.mul continuous_abs).intervalIntegrable (-δ) δ) fun s hs ↦ ?_)
    rw [← inner_sub_left, Real.norm_eq_abs]
    have hdiff : ‖(y + s • v) - y‖ ≤ |s| := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg s) hv
    exact (abs_real_inner_le_norm _ v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
      ((f.smoothOn _ (hseg s hs) y hy_mem).trans (mul_le_mul_of_nonneg_left hdiff hβ)))
  have h_abs_int : ∫ s in (-δ)..δ, |s| = δ ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_abs.intervalIntegrable (-δ) 0) (continuous_abs.intervalIntegrable 0 δ),
      intervalIntegral.integral_congr fun s hs ↦
        abs_of_nonpos (by rw [Set.uIcc_of_le (neg_nonpos.2 hδ)] at hs; exact hs.2),
      intervalIntegral.integral_congr fun s hs ↦
        abs_of_nonneg (by rw [Set.uIcc_of_le hδ] at hs; exact hs.1),
      intervalIntegral.integral_neg, integral_id, integral_id]; ring
  rw [intervalIntegral.integral_const_mul, h_abs_int] at hnorm_le; exact hnorm_le

/-- Version of `lem:smoothness-remainder` on `dom.shrunkSet (δ / dom.r)`. -/
lemma abs_diffRemainder_le_of_mem_shrunkSet {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β) {y v : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδr : δ ≤ dom.r) (hy : y ∈ dom.shrunkSet (δ / dom.r)) (hv : ‖v‖ ≤ 1) :
    |diffRemainder f.fn f.grad y v δ| ≤ β * δ ^ 2 := by
  refine abs_diffRemainder_le f hβ hδ0 hv fun s hs ↦ ?_
  rcases hδ0.eq_or_lt with rfl | hδpos
  · have hs0 : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
    simpa [hs0] using
      dom.add_perturbation_mem_X le_rfl hδr hy (by simp : ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ 1)
  · have hsv : ‖(s / δ) • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hδpos]
      exact (mul_le_mul_of_nonneg_right ((div_le_one hδpos).2 (abs_le.2 hs))
        (norm_nonneg v)).trans (by simpa using hv)
    rw [show y + s • v = y + δ • ((s / δ) • v) by rw [smul_smul, mul_div_cancel₀ _ hδpos.ne']]
    exact dom.add_perturbation_mem_X hδ0 hδr hy hsv

lemma norm_sphereZeroMean_le {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖sphereZeroMean d a (v : EuclideanSpace ℝ (Fin d))‖ ≤ ((d : ℝ) + 1) * ‖a‖ := by
  have hv1 : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have hcs := abs_real_inner_le_norm a (v : EuclideanSpace ℝ (Fin d))
  rw [hv1, mul_one] at hcs
  unfold sphereZeroMean
  have h1 := norm_sub_le
    (((d : ℝ) * ⟪a, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ) • (v : EuclideanSpace ℝ (Fin d))) a
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), hv1, mul_one] at h1
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

lemma norm_smoothnessBias_le {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ dom.shrunkSet (δ / dom.r))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖smoothnessBias d f.fn f.grad y (v : EuclideanSpace ℝ (Fin d)) δ‖ ≤ ((d : ℝ) / 2) * β * δ := by
  unfold smoothnessBias
  have hv1 : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have hrem := abs_diffRemainder_le_of_mem_shrunkSet dom f hβ hδ0.le hδr hy hv1.le
  rw [norm_smul, Real.norm_eq_abs, abs_mul, hv1, mul_one,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) (by positivity))]
  calc ((d : ℝ) / (2 * δ)) * |diffRemainder f.fn f.grad y (v : EuclideanSpace ℝ (Fin d)) δ|
      ≤ ((d : ℝ) / (2 * δ)) * (β * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hrem (div_nonneg (Nat.cast_nonneg d) (by positivity))
    _ = ((d : ℝ) / 2) * β * δ := by field_simp [hδ0.ne']

lemma norm_tpvrGradEst_sub_pred_le {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {y mPred : EuclideanSpace ℝ (Fin d)} (hy : y ∈ dom.shrunkSet (δ / dom.r)) (hm : ‖mPred‖ ≤ L)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖tpvrGradEst d f.fn y mPred (v : EuclideanSpace ℝ (Fin d)) δ - mPred‖ ≤
      2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ := by
  have hy_X := dom.shrunkSet_subset_X (div_nonneg hδ0.le dom.r_pos.le)
    ((div_le_one dom.r_pos).2 hδr) hy
  have hv1 : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have hcs := abs_real_inner_le_norm (f.grad y - mPred) (v : EuclideanSpace ℝ (Fin d))
  rw [hv1, mul_one] at hcs
  have ha : ‖f.grad y - mPred‖ ≤ 2 * L := by
    linarith [f.grad_norm_le y hy_X, hm, norm_sub_le (f.grad y) mPred]
  have h1 : ‖((d : ℝ) * ⟪f.grad y - mPred, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ) •
      (v : EuclideanSpace ℝ (Fin d))‖ ≤ 2 * (d : ℝ) * L := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), hv1, mul_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  rw [tpvrGradEst_sub_pred f.fn f.grad y mPred (v : EuclideanSpace ℝ (Fin d)) hδ0.ne']
  exact (norm_add_le _ _).trans
    (add_le_add h1 (norm_smoothnessBias_le dom f hβ hδ0 hδr hy v))

/-- **Lemma `lem:gradient-stability`** (general pair `(x, y)` in `X`). -/
lemma norm_grad_sub_sq_le {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : SmoothConvexLoss X L β) {x y m : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) :
    ‖f.grad y - m‖ ^ 2 ≤ 2 * ‖f.grad x - m‖ ^ 2 + 2 * β ^ 2 * ‖x - y‖ ^ 2 := by
  have htri : ‖f.grad y - m‖ ≤ ‖f.grad y - f.grad x‖ + ‖f.grad x - m‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (f.grad y - f.grad x) (f.grad x - m)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsm : ‖f.grad y - f.grad x‖ ^ 2 ≤ β ^ 2 * ‖x - y‖ ^ 2 := by
    simpa [mul_pow, norm_sub_rev x y] using
      pow_le_pow_left₀ (norm_nonneg _) (f.smoothOn y hy x hx) 2
  nlinarith [sq_nonneg (‖f.grad y - f.grad x‖ - ‖f.grad x - m‖)]

/-- **Lemma `lem:gradient-stability`** at `x = y + δ v` (`‖v‖ ≤ 1`), symmetric pair of bounds. -/
lemma norm_grad_sub_sq_le_of_add {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {L β : ℝ}
    (f : SmoothConvexLoss X L β) {y m v : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hx : y + δ • v ∈ X) (hy : y ∈ X) (hv : ‖v‖ ≤ 1) :
    ‖f.grad y - m‖ ^ 2 ≤ 2 * ‖f.grad (y + δ • v) - m‖ ^ 2 + 2 * β ^ 2 * δ ^ 2 ∧
    ‖f.grad (y + δ • v) - m‖ ^ 2 ≤ 2 * ‖f.grad y - m‖ ^ 2 + 2 * β ^ 2 * δ ^ 2 := by
  have hdiff : ‖(y + δ • v) - y‖ ^ 2 ≤ δ ^ 2 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hv2 : ‖v‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg v) hv 2
    exact mul_le_of_le_one_right (sq_nonneg δ) hv2
  have h1 := norm_grad_sub_sq_le f (m := m) hx hy
  have h2 := norm_grad_sub_sq_le f (m := m) hy hx; rw [norm_sub_rev y (y + δ • v)] at h2
  have hβ2 : 0 ≤ 2 * β ^ 2 := by positivity
  exact ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩

/-- **Lemma `lem:regret-decomposition`** over an arbitrary finset `J : Finset ℕ`. -/
lemma finsetStaticRegret_le_shrunk {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss dom.X L β)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {J : Finset ℕ} {α δ : ℝ} (hL : 0 ≤ L) (hxStar : xStar ∈ dom.X) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : ∀ t ∈ J, x t ∈ dom.X) (hy : ∀ t ∈ J, y t ∈ dom.X) (hxy : ∀ t ∈ J, ‖x t - y t‖ ≤ δ) :
    finsetStaticRegret (fun t ↦ (f t).fn) x xStar J ≤
      ∑ t ∈ J, ((f t).fn (y t) - (f t).fn ((1 - α) • xStar)) +
        (L * δ + L * α * dom.D) * J.card := by
  let yStar : EuclideanSpace ℝ (Fin d) := (1 - α) • xStar
  have hyStar : yStar ∈ dom.X := dom.shrunkSet_subset_X hα0 hα1 (dom.smul_mem_shrunkSet hxStar)
  have hstep : ∀ t ∈ J, (f t).fn (x t) - (f t).fn xStar ≤
      ((f t).fn (y t) - (f t).fn yStar) + (L * δ + L * α * dom.D) := fun t ht ↦ by
    have hA := ((f t).sub_le_of_mem hL (hx t ht) (hy t ht)).trans
      (mul_le_mul_of_nonneg_left (hxy t ht) hL)
    have h2 := dom.norm_shrunk_sub_le (α := α) hxStar; rw [abs_of_nonneg hα0] at h2
    have hB : (f t).fn yStar - (f t).fn xStar ≤ L * α * dom.D :=
      ((f t).sub_le_of_mem hL hyStar hxStar).trans
        ((mul_le_mul_of_nonneg_left h2 hL).trans_eq (by ring))
    linarith
  calc finsetStaticRegret (fun t ↦ (f t).fn) x xStar J
      ≤ ∑ t ∈ J, (((f t).fn (y t) - (f t).fn yStar) + (L * δ + L * α * dom.D)) :=
        Finset.sum_le_sum hstep
    _ = ∑ t ∈ J, ((f t).fn (y t) - (f t).fn yStar) + (L * δ + L * α * dom.D) * J.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (J.card : ℝ)]

/-- **Lemma `lem:regret-decomposition`** over `Finset.range T` with `α = δ / dom.r`. -/
lemma staticRegret_le_shrunk {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss dom.X L β)
    {x y v : ℕ → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {δ : ℝ} (T : ℕ) (hL : 0 ≤ L) (hxStar : xStar ∈ dom.X) (hδ0 : 0 ≤ δ) (hδr : δ ≤ dom.r)
    (hy : ∀ t ∈ Finset.range T, y t ∈ dom.shrunkSet (δ / dom.r))
    (hv : ∀ t ∈ Finset.range T, ‖v t‖ ≤ 1) (hx : ∀ t ∈ Finset.range T, x t = y t + δ • v t) :
    staticRegret (fun t ↦ (f t).fn) x xStar T ≤
      ∑ t ∈ Finset.range T, ((f t).fn (y t) - (f t).fn ((1 - δ / dom.r) • xStar)) +
        (L + L * dom.D / dom.r) * δ * T := by
  have hα0 : 0 ≤ δ / dom.r := div_nonneg hδ0 dom.r_pos.le
  have hα1 : δ / dom.r ≤ 1 := (div_le_one dom.r_pos).2 hδr
  have hfin := finsetStaticRegret_le_shrunk dom f (x := x) (y := y) hL hxStar hα0 hα1
    (fun t ht ↦ by rw [hx t ht]; exact dom.add_perturbation_mem_X hδ0 hδr (hy t ht) (hv t ht))
    (fun t ht ↦ dom.shrunkSet_subset_X hα0 hα1 (hy t ht))
    (fun t ht ↦ by
      rw [hx t ht, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0]
      exact mul_le_of_le_one_right hδ0 (hv t ht))
  rw [show (L * δ + L * (δ / dom.r) * dom.D) * (Finset.range T).card =
    (L + L * dom.D / dom.r) * δ * T by rw [Finset.card_range]; ring] at hfin
  exact hfin

/-! ### Optimistic Projected-Gradient Inequality (`lem:optimistic-ogd`) -/

section OptimisticOGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Three-point inequality for Euclidean projection `x⁺ = Π_C(x - η g)`. -/
lemma proj_three_point_le {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C)
    {x g z : E} {η : ℝ} (hη : 0 < η) (hz : z ∈ C) :
    let xPlus := Optimization.metricProj C (x - η • g)
    ⟪g, xPlus - z⟫_ℝ ≤ (‖z - x‖ ^ 2 - ‖z - xPlus‖ ^ 2 - ‖xPlus - x‖ ^ 2) / (2 * η) := by
  intro xPlus
  have hopt := Optimization.inner_sub_metricProj_le_zero hCne hCcl hCcv (x - η • g) hz
  change ⟪(x - η • g) - xPlus, z - xPlus⟫_ℝ ≤ 0 at hopt
  rw [show (x - η • g) - xPlus = (x - xPlus) - η • g by abel, inner_sub_left, inner_smul_left,
    conj_trivial, show z - xPlus = -(xPlus - z) by abel, inner_neg_right, inner_neg_right] at hopt
  have hsq := norm_add_sq_real (x - xPlus) (xPlus - z)
  rw [show (x - xPlus) + (xPlus - z) = x - z by abel,
    norm_sub_rev x z, norm_sub_rev xPlus z, norm_sub_rev x xPlus] at hsq
  rw [le_div_iff₀ (by positivity)]; linarith

private lemma ogd_step_base {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) {y' m gHat z : E} {η : ℝ} (hη : 0 < η) (hz : z ∈ C) :
    let y := Optimization.metricProj C (y' - η • m)
    let y'Next := Optimization.metricProj C (y' - η • gHat)
    ⟪gHat, y - z⟫_ℝ ≤
      (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2 - ‖y - y'‖ ^ 2 - ‖y'Next - y‖ ^ 2) / (2 * η) +
        ⟪gHat - m, y - y'Next⟫_ℝ := by
  intro y y'Next
  have h1 := proj_three_point_le hCne hCcl hCcv hη
    (Optimization.metricProj_mem hCne hCcl hCcv (y' - η • gHat)) (x := y') (g := m)
  have h2 := proj_three_point_le hCne hCcl hCcv hη hz (x := y') (g := gHat)
  change ⟪m, y - y'Next⟫_ℝ ≤ (‖y'Next - y'‖ ^ 2 - ‖y'Next - y‖ ^ 2 - ‖y - y'‖ ^ 2) / (2 * η) at h1
  change ⟪gHat, y'Next - z⟫_ℝ ≤
    (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2 - ‖y'Next - y'‖ ^ 2) / (2 * η) at h2
  have hadd : ⟪gHat, y - z⟫_ℝ = ⟪gHat, y'Next - z⟫_ℝ +
      (⟪gHat, y - y'Next⟫_ℝ - ⟪m, y - y'Next⟫_ℝ) + ⟪m, y - y'Next⟫_ℝ := by
    rw [add_assoc, sub_add_cancel, ← inner_add_right,
      show (y'Next - z) + (y - y'Next) = y - z by abel]
  rw [← inner_sub_left] at hadd
  have halg : (‖y'Next - y'‖ ^ 2 - ‖y'Next - y‖ ^ 2 - ‖y - y'‖ ^ 2) / (2 * η) +
      (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2 - ‖y'Next - y'‖ ^ 2) / (2 * η) =
      (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2 - ‖y - y'‖ ^ 2 - ‖y'Next - y‖ ^ 2) / (2 * η) := by
    field_simp [hη.ne']; ring
  linarith

/-- One-step **tight** optimistic projected-gradient inequality (`lem:optimistic-ogd` with
negative drift terms `-(‖y - y'‖^2 + ‖y'_next - y‖^2)/(2 η)` and coefficient `η`). -/
lemma optimistic_ogd_step_tight {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) {y' m gHat z : E} {η : ℝ} (hη : 0 < η) (hz : z ∈ C) :
    let y := Optimization.metricProj C (y' - η • m)
    let y'Next := Optimization.metricProj C (y' - η • gHat)
    ⟪gHat, y - z⟫_ℝ ≤ (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2) / (2 * η) + η * ‖gHat - m‖ ^ 2 -
      (‖y - y'‖ ^ 2 + ‖y'Next - y‖ ^ 2) / (2 * η) := by
  intro y y'Next
  have hbase := ogd_step_base hCne hCcl hCcv hη hz (y' := y') (m := m) (gHat := gHat)
  have hlip := (Optimization.lipschitzWith_one_metricProj C).dist_le_mul
    (y' - η • m) (y' - η • gHat)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  rw [show (y' - η • m) - (y' - η • gHat) = η • (gHat - m) by module, norm_smul,
    Real.norm_of_nonneg hη.le] at hlip
  have hcross : ⟪gHat - m, y - y'Next⟫_ℝ ≤ η * ‖gHat - m‖ ^ 2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hlip (norm_nonneg _)).trans_eq
      (by ring))
  have halg : (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2 - ‖y - y'‖ ^ 2 - ‖y'Next - y‖ ^ 2) / (2 * η) =
      (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2) / (2 * η) -
        (‖y - y'‖ ^ 2 + ‖y'Next - y‖ ^ 2) / (2 * η) := by field_simp [hη.ne']; ring
  linarith

/-- One-step **half-coefficient** optimistic projected-gradient inequality using Young's
inequality (`(η / 2) * ‖gHat - m‖^2` and retaining `-‖y - y'‖^2 / (2 η)`). -/
lemma optimistic_ogd_step_half_sharp {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) {y' m gHat z : E} {η : ℝ} (hη : 0 < η) (hz : z ∈ C) :
    let y := Optimization.metricProj C (y' - η • m)
    let y'Next := Optimization.metricProj C (y' - η • gHat)
    ⟪gHat, y - z⟫_ℝ ≤ (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2) / (2 * η) + (η / 2) * ‖gHat - m‖ ^ 2 -
      ‖y - y'‖ ^ 2 / (2 * η) := by
  intro y y'Next
  have hbase := ogd_step_base hCne hCcl hCcv hη hz (y' := y') (m := m) (gHat := gHat)
  have hcs := real_inner_le_norm (gHat - m) (y - y'Next); rw [norm_sub_rev y y'Next] at hcs
  have hsq : 0 ≤ (η * ‖gHat - m‖ - ‖y'Next - y‖) ^ 2 / (2 * η) := by positivity
  have halg : (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2 - ‖y - y'‖ ^ 2 - ‖y'Next - y‖ ^ 2) / (2 * η) +
      (η / 2) * ‖gHat - m‖ ^ 2 + ‖y'Next - y‖ ^ 2 / (2 * η) =
      (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2) / (2 * η) + (η / 2) * ‖gHat - m‖ ^ 2 -
        ‖y - y'‖ ^ 2 / (2 * η) := by field_simp [hη.ne']; ring
  have hident : (η / 2) * ‖gHat - m‖ ^ 2 + ‖y'Next - y‖ ^ 2 / (2 * η) -
      ‖gHat - m‖ * ‖y'Next - y‖ = (η * ‖gHat - m‖ - ‖y'Next - y‖) ^ 2 / (2 * η) := by
    field_simp [hη.ne']; ring
  linarith

/-- One-step **half-coefficient** optimistic projected-gradient inequality without drift terms. -/
lemma optimistic_ogd_step_half {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) {y' m gHat z : E} {η : ℝ} (hη : 0 < η) (hz : z ∈ C) :
    let y := Optimization.metricProj C (y' - η • m)
    let y'Next := Optimization.metricProj C (y' - η • gHat)
    ⟪gHat, y - z⟫_ℝ ≤ (‖z - y'‖ ^ 2 - ‖z - y'Next‖ ^ 2) / (2 * η) + (η / 2) * ‖gHat - m‖ ^ 2 := by
  have h := optimistic_ogd_step_half_sharp hCne hCcl hCcv hη hz (y' := y') (m := m) (gHat := gHat)
  have hnn : 0 ≤ ‖Optimization.metricProj C (y' - η • m) - y'‖ ^ 2 / (2 * η) := by positivity
  linarith

private lemma sum_Ico_sub_eq {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (f t - f (t + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

/-- Summed **tight** optimistic projected-gradient inequality over `Finset.Ico a b`. -/
lemma optimistic_ogd_ico_tight {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) (y' y m gHat : ℕ → E) {z : E} {η : ℝ} (hη : 0 < η) (hz : z ∈ C)
    (hy : ∀ t, y t = Optimization.metricProj C (y' t - η • m t))
    (hy' : ∀ t, y' (t + 1) = Optimization.metricProj C (y' t - η • gHat t))
    {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, ⟪gHat t, y t - z⟫_ℝ ≤
      (‖z - y' a‖ ^ 2 - ‖z - y' b‖ ^ 2) / (2 * η) + η * ∑ t ∈ Finset.Ico a b, ‖gHat t - m t‖ ^ 2 -
        ∑ t ∈ Finset.Ico a b, (‖y t - y' t‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2) / (2 * η) := by
  have hstep : ∀ t ∈ Finset.Ico a b, ⟪gHat t, y t - z⟫_ℝ ≤
      (‖z - y' t‖ ^ 2 / (2 * η) - ‖z - y' (t + 1)‖ ^ 2 / (2 * η)) + η * ‖gHat t - m t‖ ^ 2 -
        (‖y t - y' t‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2) / (2 * η) := fun t _ ↦ by
    have h := optimistic_ogd_step_tight hCne hCcl hCcv hη hz
      (y' := y' t) (m := m t) (gHat := gHat t)
    dsimp only at h; rw [← hy t, ← hy' t, sub_div] at h; exact h
  have htele : ∑ t ∈ Finset.Ico a b, (‖z - y' t‖ ^ 2 / (2 * η) - ‖z - y' (t + 1)‖ ^ 2 / (2 * η)) =
      (‖z - y' a‖ ^ 2 - ‖z - y' b‖ ^ 2) / (2 * η) := by rw [sum_Ico_sub_eq hab, sub_div]
  exact (Finset.sum_le_sum hstep).trans_eq (by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, htele])

/-- Summed **half-coefficient** optimistic projected-gradient inequality over `Finset.Ico a b`. -/
lemma optimistic_ogd_ico_half {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) (y' y m gHat : ℕ → E) {z : E} {η : ℝ} (hη : 0 < η) (hz : z ∈ C)
    (hy : ∀ t, y t = Optimization.metricProj C (y' t - η • m t))
    (hy' : ∀ t, y' (t + 1) = Optimization.metricProj C (y' t - η • gHat t))
    {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, ⟪gHat t, y t - z⟫_ℝ ≤
      (‖z - y' a‖ ^ 2 - ‖z - y' b‖ ^ 2) / (2 * η) +
        (η / 2) * ∑ t ∈ Finset.Ico a b, ‖gHat t - m t‖ ^ 2 -
        ∑ t ∈ Finset.Ico a b, ‖y t - y' t‖ ^ 2 / (2 * η) := by
  have hstep : ∀ t ∈ Finset.Ico a b, ⟪gHat t, y t - z⟫_ℝ ≤
      (‖z - y' t‖ ^ 2 / (2 * η) - ‖z - y' (t + 1)‖ ^ 2 / (2 * η)) +
        (η / 2) * ‖gHat t - m t‖ ^ 2 - ‖y t - y' t‖ ^ 2 / (2 * η) := fun t _ ↦ by
    have h := optimistic_ogd_step_half_sharp hCne hCcl hCcv hη hz
      (y' := y' t) (m := m t) (gHat := gHat t)
    dsimp only at h; rw [← hy t, ← hy' t, sub_div] at h; exact h
  have htele : ∑ t ∈ Finset.Ico a b, (‖z - y' t‖ ^ 2 / (2 * η) - ‖z - y' (t + 1)‖ ^ 2 / (2 * η)) =
      (‖z - y' a‖ ^ 2 - ‖z - y' b‖ ^ 2) / (2 * η) := by rw [sum_Ico_sub_eq hab, sub_div]
  exact (Finset.sum_le_sum hstep).trans_eq (by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, htele])

/-- **Lemma `lem:optimistic-ogd`** (tight form over `Finset.range T`). -/
lemma optimistic_ogd_sum_tight {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) (y' y m gHat : ℕ → E) {z : E} {η : ℝ} (hη : 0 < η) (hz : z ∈ C)
    (hy : ∀ t, y t = Optimization.metricProj C (y' t - η • m t))
    (hy' : ∀ t, y' (t + 1) = Optimization.metricProj C (y' t - η • gHat t)) (T : ℕ) :
    ∑ t ∈ Finset.range T, ⟪gHat t, y t - z⟫_ℝ ≤
      (‖z - y' 0‖ ^ 2 - ‖z - y' T‖ ^ 2) / (2 * η) + η * ∑ t ∈ Finset.range T, ‖gHat t - m t‖ ^ 2 -
        ∑ t ∈ Finset.range T, (‖y t - y' t‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2) / (2 * η) := by
  simpa [Nat.Ico_zero_eq_range] using
    optimistic_ogd_ico_tight hCne hCcl hCcv y' y m gHat hη hz hy hy' (Nat.zero_le T)

/-- **Lemma `lem:optimistic-ogd`** exact paper statement over `Finset.range T`. -/
lemma optimistic_ogd_sum {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) (y' y m gHat : ℕ → E) {z : E} {η : ℝ} (hη : 0 < η) (hz : z ∈ C)
    (hy : ∀ t, y t = Optimization.metricProj C (y' t - η • m t))
    (hy' : ∀ t, y' (t + 1) = Optimization.metricProj C (y' t - η • gHat t)) (T : ℕ) :
    ∑ t ∈ Finset.range T, ⟪gHat t, y t - z⟫_ℝ ≤
      ‖z - y' 0‖ ^ 2 / (2 * η) + η * ∑ t ∈ Finset.range T, ‖gHat t - m t‖ ^ 2 := by
  have h := optimistic_ogd_sum_tight hCne hCcl hCcv y' y m gHat hη hz hy hy' T
  have h1 : 0 ≤ ‖z - y' T‖ ^ 2 / (2 * η) := by positivity
  have h2 : 0 ≤ ∑ t ∈ Finset.range T, (‖y t - y' t‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2) / (2 * η) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [sub_div] at h; linarith

/-- Half-coefficient **Lemma `lem:optimistic-ogd`** over `Finset.range T`. -/
lemma optimistic_ogd_sum_half {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) (y' y m gHat : ℕ → E) {z : E} {η : ℝ} (hη : 0 < η) (hz : z ∈ C)
    (hy : ∀ t, y t = Optimization.metricProj C (y' t - η • m t))
    (hy' : ∀ t, y' (t + 1) = Optimization.metricProj C (y' t - η • gHat t)) (T : ℕ) :
    ∑ t ∈ Finset.range T, ⟪gHat t, y t - z⟫_ℝ ≤
      ‖z - y' 0‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖gHat t - m t‖ ^ 2 := by
  have h := optimistic_ogd_ico_half hCne hCcl hCcv y' y m gHat hη hz hy hy' (Nat.zero_le T)
  rw [Nat.Ico_zero_eq_range, sub_div] at h
  have h1 : 0 ≤ ‖z - y' T‖ ^ 2 / (2 * η) := by positivity
  have h2 : 0 ≤ ∑ t ∈ Finset.range T, ‖y t - y' t‖ ^ 2 / (2 * η) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

end OptimisticOGD

/-! ### Uniform Sphere Second Moments (`lem:sphere-covariance`) -/

section SphereMoments

/-- **Lemma `lem:sphere-covariance`** (inner-product form): `E[⟪u, v⟫ ⟪w, v⟫] = ⟪u, w⟫ / d`. -/
lemma sphereCovariance_inner {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪u, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ * ⟪w, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ⟪u, w⟫_ℝ / (d : ℝ) := by
  simp

/-- Coordinate second moments on the unit sphere: `E[v_i v_j] = δ_{ij} / d`. -/
lemma integral_sphere_coord_mul_coord {d : ℕ} (i j : Fin d) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (v : EuclideanSpace ℝ (Fin d)) i * (v : EuclideanSpace ℝ (Fin d)) j
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      if i = j then (1 : ℝ) / d else 0 := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hcoord : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (v : EuclideanSpace ℝ (Fin d)) i * (v : EuclideanSpace ℝ (Fin d)) j =
        ⟪ei, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ * ⟪ej, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
    fun v ↦ by simp [ei, ej, EuclideanSpace.inner_single_left]
  simp_rw [hcoord, sphereCovariance_inner]
  rw [show ⟪ei, ej⟫_ℝ = if i = j then (1 : ℝ) else 0 by
    simp [ei, ej, EuclideanSpace.inner_single_left, PiLp.single_apply]]
  split_ifs <;> simp

/-- **Lemma `lem:sphere-covariance`** (matrix form): `covMatrix(Unif(S^{d-1})) = (1 / d) I_d`. -/
lemma sphereCovarianceMatrix_eq {d : ℕ} :
    TauCeti.covMatrix ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))) =
      (1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp

/-- Mean-zero sphere fluctuation: `E[(d ⟪a, v⟫) v - a] = 0` for `v ~ Unif(S^{d-1})`. -/
lemma integral_sphereZeroMean_eq_zero {d : ℕ} [NeZero d] (a : EuclideanSpace ℝ (Fin d)) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      sphereZeroMean d a (v : EuclideanSpace ℝ (Fin d))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hint : Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      sphereZeroMean d a (v : EuclideanSpace ℝ (Fin d))) μ :=
    Integrable.of_bound (continuous_sphereZeroMean a).measurable.aestronglyMeasurable
      (((d : ℝ) + 1) * ‖a‖) (Eventually.of_forall (norm_sphereZeroMean_le a))
  ext i
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have hinner_lhs : (innerSL ℝ ei) (∫ v, sphereZeroMean d a (v : EuclideanSpace ℝ (Fin d)) ∂μ) =
      (∫ v, sphereZeroMean d a (v : EuclideanSpace ℝ (Fin d)) ∂μ) i := by
    simp [ei, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  rw [← hinner_lhs, ← ContinuousLinearMap.integral_comp_comm _ hint]
  have hfun : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (innerSL ℝ ei) (sphereZeroMean d a (v : EuclideanSpace ℝ (Fin d))) =
        (d : ℝ) * (⟪a, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪ei, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ) - ⟪ei, a⟫_ℝ := fun v ↦ by
    unfold sphereZeroMean; rw [innerSL_apply_apply, inner_sub_right, inner_smul_right]; ring
  simp_rw [hfun]
  have hint1 : Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (d : ℝ) * (⟪a, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ *
        ⟪ei, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ)) μ :=
    Integrable.of_bound (by fun_prop) ((d : ℝ) * ‖a‖) (Eventually.of_forall fun v ↦ by
      have hv1 : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
      have h1 : |⟪a, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ| ≤ ‖a‖ :=
        (abs_real_inner_le_norm a _).trans_eq (by rw [hv1, mul_one])
      have h2 : |⟪ei, (v : EuclideanSpace ℝ (Fin d))⟫_ℝ| ≤ 1 :=
        (abs_real_inner_le_norm ei _).trans_eq (by rw [hv1, mul_one, show ‖ei‖ = 1 by simp [ei]])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg a)).trans_eq (mul_one _))
        (Nat.cast_nonneg d))
  rw [integral_sub hint1 (integrable_const _), integral_const_mul, integral_const,
    sphereCovariance_inner, smul_eq_mul, probReal_univ, one_mul, real_inner_comm a ei]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  field_simp [hd]; simp

end SphereMoments

/-! ### Canonical Infinite-Product Sphere Space and Filtration -/

/-- Canonical sequence sample space of independent uniform directions `v_0, v_1, ...` on
`S^{d-1}`. -/
abbrev sphereSampleSpace (d : ℕ) : Type :=
  ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- Natural causal filtration `F_t = σ(v_0, ..., v_{t-1})` (`F_0 = ⊥`) on `sphereSampleSpace d`. -/
def sphereFiltration (d : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (sphereSampleSpace d)) where
  seq t := ⨆ s, ⨆ (_ : s < t),
    MeasurableSpace.comap (fun ω : sphereSampleSpace d ↦ ω s) inferInstance
  mono' _ _ h := iSup₂_le fun s hs ↦ le_iSup₂_of_le s (lt_of_lt_of_le hs h) le_rfl
  le' _ := iSup₂_le fun s _ ↦ (measurable_pi_apply s).comap_le

/-- Canonical product probability measure `⊗_{t ∈ ℕ} Unif(S^{d-1})` on `sphereSampleSpace d`. -/
def sphereMeasure (d : ℕ) : Measure (sphereSampleSpace d) :=
  Measure.infinitePi (fun _ : ℕ ↦
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))

scoped instance isProbabilityMeasure_sphereMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (sphereMeasure d) := by
  unfold sphereMeasure; infer_instance

lemma measurable_eval_sphereFiltration (d t : ℕ) :
    Measurable[sphereFiltration d (t + 1)] (fun ω : sphereSampleSpace d ↦ ω t) :=
  (comap_measurable _).mono (le_iSup₂ (f := fun s (_ : s < t + 1) ↦
    MeasurableSpace.comap (fun ω : sphereSampleSpace d ↦ ω s) inferInstance)
    t (Nat.lt_succ_self t)) le_rfl

lemma hasLaw_eval_sphereMeasure (d : ℕ) [NeZero d] (t : ℕ) :
    HasLaw (fun ω : sphereSampleSpace d ↦ ω t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
      (sphereMeasure d) where
  aemeasurable := (measurable_pi_apply t).aemeasurable
  map_eq := Measure.infinitePi_map_eval _ t

lemma indep_sphereFiltration_eval (d : ℕ) [NeZero d] (t : ℕ) :
    Indep (sphereFiltration d t)
      (MeasurableSpace.comap (fun ω : sphereSampleSpace d ↦ ω t) inferInstance)
      (sphereMeasure d) := by
  have hi : iIndepFun (fun s (ω : sphereSampleSpace d) ↦ ω s) (sphereMeasure d) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hdisj : Disjoint {s : ℕ | s < t} ({t} : Set ℕ) :=
    Set.disjoint_singleton_right.2 (by simp)
  have hind := indep_iSup_of_disjoint
    (m := fun s : ℕ ↦ MeasurableSpace.comap (fun ω : sphereSampleSpace d ↦ ω s) inferInstance)
    (fun s ↦ (measurable_pi_apply s).comap_le) hi.iIndep hdisj
  have hr : (⨆ s ∈ ({t} : Set ℕ),
      MeasurableSpace.comap (fun ω : sphereSampleSpace d ↦ ω s) inferInstance) =
      MeasurableSpace.comap (fun ω : sphereSampleSpace d ↦ ω t) inferInstance := by simp
  rwa [hr] at hind

end Papers.arxiv_2605_22191

end
