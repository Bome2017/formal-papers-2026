module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Yu, Zhi Chang, Shiwei Lan,
   "Probabilistic Geodesic Flow Matching on Location-Scale Families", arXiv:2609.34613 (v1),
   https://arxiv.org/abs/2609.34613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_34613.Basic
public import Papers.arxiv_2609_34613.LocationScaleFlow

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Vector Variance, CFM Pushforward Equivalence, and Bayes Disintegration

This module formalizes the foundational measure-theoretic infrastructure for Conditional Flow
Matching (CFM) variance analysis in Zeyuan Yu, Zhi Chang, and Shiwei Lan, *Probabilistic
Geodesic Flow Matching on Location-Scale Families* (`arXiv:2609.34613v1`), under standard Lean
axioms.

## Main declarations

* `vectorVariance`, `vectorVariance_eq_sum_variance`, `vectorVariance_orthogonal_decomp`,
  `vectorVariance_le_integral_norm_sq`, `vectorVariance_smul_add`: total Euclidean variance of a
  random vector, agreement with the sum of coordinate variances, bias–variance orthogonality, and
  affine scaling.
* `hasDerivAt_affineFlow`, `cfmFlowLoss`, `cfmLoss`, `cfmFlowLoss_eq_cfmLoss_locationScale`,
  `cfmFlowLoss_eq_cfmLoss_isoExpPower`: sample-flow and conditional-path CFM losses and their
  pushforward equivalence.
* `marginalDensity`, `marginalPathMeasure`, `posteriorMeasure`, `marginalVectorField`, `fmLoss`,
  `posteriorVecFieldVar`, `isProbabilityMeasure_marginalPathMeasure`,
  `isProbabilityMeasure_posteriorMeasure`, `marginalVectorField_eq_posterior_integral`,
  `bayes_disintegration_integral`: marginal path density, Bayes posterior law, marginal vector
  field, and Fubini–Bayes disintegration.
* `measurePreserving_triple`, `integrable_condDensity_triple`,
  `integrable_mul_sq_of_marginal_L2`, `marginalVectorField_aestronglyMeasurable_and_L2`: joint
  product-measure regularity and `L²(P_t)` membership of the marginal vector field.

## Source correspondence

* `pgFM_arXiv.tex` (`arXiv:2609.34613v1`): Section 3, Section 4, and
  Appendix A.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped ENNReal RealInnerProductSpace

local instance instContinuousSMulEuclideanVD {ι : Type*} [Finite ι] :
    ContinuousSMul ℝ (EuclideanSpace ℝ ι) := by cases nonempty_fintype ι; infer_instance

/-! ### Total Euclidean Variance of Random Vectors -/

section VectorVariance

/-- Total Euclidean variance `∫ ω, ‖X ω - ∫ y, X y ∂μ‖ ^ 2 ∂μ` of a random vector `X` under
`μ`. -/
def vectorVariance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) : ℝ :=
  ∫ ω, ‖X ω - ∫ y, X y ∂μ‖ ^ 2 ∂μ

/-- Unapplied definitional expansion of `vectorVariance`. -/
theorem vectorVariance_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) :
    vectorVariance (ι := ι) μ = fun X ↦ ∫ ω, ‖X ω - ∫ y, X y ∂μ‖ ^ 2 ∂μ := by rfl

/-- Pointwise evaluation of `vectorVariance`. -/
@[simp] theorem vectorVariance_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    vectorVariance μ X = ∫ ω, ‖X ω - ∫ y, X y ∂μ‖ ^ 2 ∂μ := by rfl

/-- Nonnegativity of `vectorVariance`. -/
theorem vectorVariance_nonneg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    0 ≤ vectorVariance μ X := by
  rw [vectorVariance_apply]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Total Euclidean variance equals the sum of the coordinate variances
`ProbabilityTheory.variance` for any `L²` random vector under a probability measure. -/
theorem vectorVariance_eq_sum_variance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) :
    vectorVariance μ X = ∑ i : ι, variance (fun ω ↦ X ω i) μ := by
  have hint_X : Integrable X μ := hX.integrable one_le_two
  have hint_coord : ∀ i : ι, Integrable (fun ω ↦ (X ω i - (∫ y, X y ∂μ) i) ^ 2) μ := fun i ↦ by
    have hproj : Continuous (fun v : EuclideanSpace ℝ ι ↦ v i) :=
      (EuclideanSpace.proj i).continuous
    have hmem_sub : MemLp (fun ω ↦ X ω - ∫ y, X y ∂μ) 2 μ := hX.sub (memLp_const _)
    have hnorm_int : Integrable (fun ω ↦ ‖X ω - ∫ y, X y ∂μ‖ ^ 2) μ :=
      hmem_sub.integrable_norm_pow two_ne_zero
    refine hnorm_int.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((hproj.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub
        aestronglyMeasurable_const).pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
      have hterm : (X ω i - (∫ y, X y ∂μ) i) ^ 2 = ‖(X ω - ∫ y, X y ∂μ) i‖ ^ 2 := by
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [hterm]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(X ω - ∫ y, X y ∂μ) j‖)
        (Finset.mem_univ i)
  rw [vectorVariance_apply]
  have hsum : (fun ω ↦ ‖X ω - ∫ y, X y ∂μ‖ ^ 2) =
      fun ω ↦ ∑ i : ι, (X ω i - (∫ y, X y ∂μ) i) ^ 2 := by
    funext ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hsum, integral_finsetSum _ fun i _ ↦ hint_coord i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmeas_i : AEMeasurable (fun ω ↦ X ω i) μ :=
    ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
      hX.aestronglyMeasurable).aemeasurable
  rw [variance_eq_integral hmeas_i]
  have hmean_i : (∫ y, X y ∂μ) i = ∫ y, X y i ∂μ := by
    simpa [EuclideanSpace.proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_X).symm
  simp_rw [hmean_i]

/-- Orthogonal bias–variance decomposition of `∫ ω, ‖v - X ω‖ ^ 2 ∂μ` around the mean
`∫ y, X y ∂μ` for any `L²` random vector `X` under a probability measure `μ`. -/
theorem vectorVariance_orthogonal_decomp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ)
    (v : EuclideanSpace ℝ ι) :
    ∫ ω, ‖v - X ω‖ ^ 2 ∂μ = ‖v - ∫ y, X y ∂μ‖ ^ 2 + vectorVariance μ X := by
  set m := ∫ y, X y ∂μ
  have hint_X : Integrable X μ := hX.integrable one_le_two
  have hint_sub : Integrable (fun ω ↦ X ω - m) μ := hint_X.sub (integrable_const m)
  have hint_sq : Integrable (fun ω ↦ ‖X ω - m‖ ^ 2) μ :=
    (hX.sub (memLp_const m)).integrable_norm_pow two_ne_zero
  have hint_in : Integrable (fun ω ↦ 2 * ⟪v - m, X ω - m⟫) μ :=
    ((innerSL ℝ (v - m)).integrable_comp hint_sub).const_mul 2
  have hexp : ∀ ω, ‖v - X ω‖ ^ 2 =
      (‖v - m‖ ^ 2 - 2 * ⟪v - m, X ω - m⟫) + ‖X ω - m‖ ^ 2 := fun ω ↦ by
    have heq : v - X ω = (v - m) - (X ω - m) := by abel
    rw [heq, norm_sub_sq_real]
  simp_rw [hexp]
  rw [integral_add (f := fun ω ↦ ‖v - m‖ ^ 2 - 2 * ⟪v - m, X ω - m⟫)
      (g := fun ω ↦ ‖X ω - m‖ ^ 2) ((integrable_const _).sub hint_in) hint_sq,
    integral_sub (f := fun _ ↦ ‖v - m‖ ^ 2) (g := fun ω ↦ 2 * ⟪v - m, X ω - m⟫)
      (integrable_const _) hint_in,
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hcross : ∫ ω, ⟪v - m, X ω - m⟫ ∂μ = 0 := by
    change ∫ ω, (innerSL ℝ (v - m)) (X ω - m) ∂μ = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hint_sub, integral_sub hint_X (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self, map_zero]
  rw [hcross, mul_zero, sub_zero, vectorVariance_apply]

/-- Second-moment upper bound `vectorVariance μ X ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ` (setting `v = 0`). -/
theorem vectorVariance_le_integral_norm_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) :
    vectorVariance μ X ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  have h := vectorVariance_orthogonal_decomp μ hX 0
  simp only [zero_sub, norm_neg] at h
  linarith [sq_nonneg ‖∫ y, X y ∂μ‖]

/-- Affine transformation law for `vectorVariance` under a probability measure. -/
theorem vectorVariance_smul_add {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} (hX : Integrable X μ)
    (a : ℝ) (b : EuclideanSpace ℝ ι) :
    vectorVariance μ (fun ω ↦ a • X ω + b) = a ^ 2 * vectorVariance μ X := by
  rw [vectorVariance_apply, vectorVariance_apply]
  have hmean : ∫ y, (a • X y + b) ∂μ = a • (∫ y, X y ∂μ) + b := by
    rw [integral_add (f := fun y ↦ a • X y) (g := fun _ ↦ b) (hX.smul a) (integrable_const b),
      integral_smul, integral_const, probReal_univ, one_smul]
  rw [hmean]
  have hsub : ∀ ω, ‖(a • X ω + b) - (a • (∫ y, X y ∂μ) + b)‖ ^ 2 =
      a ^ 2 * ‖X ω - ∫ y, X y ∂μ‖ ^ 2 := fun ω ↦ by
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hsub]
  exact integral_const_mul _ _

end VectorVariance

/-! ### Flow-Based and Conditional-Path CFM Loss Equivalence (`eq:loss_epd`) -/

section CFMPushforward

/-- Time derivative of `affineFlow μ σ s z = μ s + σ s • z` equals
`locationScaleVectorField μ σ t (affineFlow μ σ t z)` whenever `σ t ≠ 0`. -/
theorem hasDerivAt_affineFlow {ι : Type*} [Finite ι] {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ}
    {t : ℝ} (hμ : DifferentiableAt ℝ μ t) (hσ : DifferentiableAt ℝ σ t) (hσt : σ t ≠ 0)
    (z : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ affineFlow μ σ s z)
      (locationScaleVectorField μ σ t (affineFlow μ σ t z)) t := by
  cases nonempty_fintype ι
  rw [show (fun s ↦ affineFlow μ σ s z) = fun s ↦ μ s + σ s • z from funext fun s ↦ by simp]
  refine (hμ.hasDerivAt.add (hσ.hasDerivAt.smul_const z)).congr_deriv ?_
  rw [locationScaleVectorField_apply, affineFlow_apply, add_sub_cancel_left, smul_smul,
    div_mul_cancel₀ _ hσt]

/-- Sample-flow Conditional Flow Matching loss (`eq:loss_epd`), regressing `v t` against the time
derivative of the conditional affine flow `affineFlow (μ x₁) (σ x₁)` under `t ~ Uniform[0, 1]`,
`x₁ ~ q_data`, and `z ~ P₀`. -/
def cfmFlowLoss {ι : Type*} [Fintype ι]
    (q_data P₀ : Measure (EuclideanSpace ℝ ι))
    (μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (σ : EuclideanSpace ℝ ι → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, (∫ x₁, (∫ z,
    ‖v t (affineFlow (μ x₁) (σ x₁) t z) -
      deriv (fun s ↦ affineFlow (μ x₁) (σ x₁) s z) t‖ ^ 2 ∂P₀) ∂q_data)

/-- Unapplied definitional expansion of `cfmFlowLoss`. -/
theorem cfmFlowLoss_def {ι : Type*} [Fintype ι]
    (q_data P₀ : Measure (EuclideanSpace ℝ ι))
    (μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (σ : EuclideanSpace ℝ ι → ℝ → ℝ) :
    cfmFlowLoss q_data P₀ μ σ = fun v ↦
      ∫ t in Icc (0 : ℝ) 1, (∫ x₁, (∫ z,
        ‖v t (affineFlow (μ x₁) (σ x₁) t z) -
          deriv (fun s ↦ affineFlow (μ x₁) (σ x₁) s z) t‖ ^ 2 ∂P₀) ∂q_data) := by rfl

/-- Pointwise evaluation of `cfmFlowLoss`. -/
@[simp] theorem cfmFlowLoss_apply {ι : Type*} [Fintype ι]
    (q_data P₀ : Measure (EuclideanSpace ℝ ι))
    (μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (σ : EuclideanSpace ℝ ι → ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    cfmFlowLoss q_data P₀ μ σ v =
      ∫ t in Icc (0 : ℝ) 1, (∫ x₁, (∫ z,
        ‖v t (affineFlow (μ x₁) (σ x₁) t z) -
          deriv (fun s ↦ affineFlow (μ x₁) (σ x₁) s z) t‖ ^ 2 ∂P₀) ∂q_data) := by rfl

/-- Conditional-path Flow Matching loss regressing `v t` against `u_cond t x₁` under
`t ~ Uniform[0, 1]`, `x₁ ~ q_data`, and `x ~ P_cond t x₁`. -/
def cfmLoss {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι))
    (P_cond : ℝ → EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι))
    (u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, (∫ x₁, (∫ x, ‖v t x - u_cond t x₁ x‖ ^ 2 ∂(P_cond t x₁)) ∂q_data)

/-- Unapplied definitional expansion of `cfmLoss`. -/
theorem cfmLoss_def {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι))
    (P_cond : ℝ → EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι))
    (u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    cfmLoss q_data P_cond u_cond = fun v ↦
      ∫ t in Icc (0 : ℝ) 1,
        (∫ x₁, (∫ x, ‖v t x - u_cond t x₁ x‖ ^ 2 ∂(P_cond t x₁)) ∂q_data) := by rfl

/-- Pointwise evaluation of `cfmLoss`. -/
@[simp] theorem cfmLoss_apply {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι))
    (P_cond : ℝ → EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι))
    (u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    cfmLoss q_data P_cond u_cond v =
      ∫ t in Icc (0 : ℝ) 1,
        (∫ x₁, (∫ x, ‖v t x - u_cond t x₁ x‖ ^ 2 ∂(P_cond t x₁)) ∂q_data) := by rfl

/-- Pushforward equivalence between sample-flow CFM loss (`eq:loss_epd`) and conditional-path CFM
loss for any location–scale family generated from `P₀`. -/
theorem cfmFlowLoss_eq_cfmLoss_locationScale {ι : Type*} [Fintype ι]
    (q_data P₀ : Measure (EuclideanSpace ℝ ι))
    {μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι} {σ : EuclideanSpace ℝ ι → ℝ → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hμ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, DifferentiableAt ℝ (μ x₁) t)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, DifferentiableAt ℝ (σ x₁) t)
    (hσ_ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, σ x₁ t ≠ 0)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      AEStronglyMeasurable (v t) (locationScaleMeasure P₀ (μ x₁ t) (σ x₁ t))) :
    cfmFlowLoss q_data P₀ μ σ v =
      cfmLoss q_data
        (fun t x₁ ↦ locationScaleMeasure P₀ (μ x₁ t) (σ x₁ t))
        (fun t x₁ ↦ locationScaleVectorField (μ x₁) (σ x₁) t) v := by
  rw [cfmFlowLoss_apply, cfmLoss_apply]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  refine integral_congr_ae ?_
  filter_upwards [hμ t ht, hσ t ht, hσ_ne t ht, hv t ht] with x₁ hμx hσx hσnx hvx
  have hderiv : ∀ z, deriv (fun s ↦ affineFlow (μ x₁) (σ x₁) s z) t =
      locationScaleVectorField (μ x₁) (σ x₁) t (affineFlow (μ x₁) (σ x₁) t z) := fun z ↦
    (hasDerivAt_affineFlow hμx hσx hσnx z).deriv
  simp_rw [hderiv]
  have hcont_u : Continuous (locationScaleVectorField (μ x₁) (σ x₁) t) := by
    rw [show locationScaleVectorField (μ x₁) (σ x₁) t =
        fun x ↦ deriv (μ x₁) t + (deriv (σ x₁) t / σ x₁ t) • (x - μ x₁ t) from
      funext fun x ↦ by simp]
    fun_prop
  have hmeas_g : AEStronglyMeasurable
      (fun x ↦ ‖v t x - locationScaleVectorField (μ x₁) (σ x₁) t x‖ ^ 2)
      (P₀.map (affineFlow (μ x₁) (σ x₁) t)) := by
    rw [(map_affineFlow_eq_locationScaleMeasure P₀ (μ x₁) (σ x₁) t).1]
    exact ((hvx.sub hcont_u.aestronglyMeasurable).norm).pow 2
  have hmeas_flow : Measurable (affineFlow (μ x₁) (σ x₁) t) := by
    rw [show affineFlow (μ x₁) (σ x₁) t = locationScaleTransform (μ x₁ t) (σ x₁ t) from
      funext (affineFlow_eq_locationScaleTransform (μ x₁) (σ x₁) t)]
    exact measurable_locationScaleTransform (μ x₁ t) (σ x₁ t)
  rw [← (map_affineFlow_eq_locationScaleMeasure P₀ (μ x₁) (σ x₁) t).1,
    integral_map hmeas_flow.aemeasurable hmeas_g]

/-- Pushforward equivalence specialized to `isoExpPowerMeasure` (`0 < q`), relating
`eq:loss_epd` under the standard exponential-power prior `expPowerMeasure 0 1 q` to the
conditional-path CFM loss. -/
theorem cfmFlowLoss_eq_cfmLoss_isoExpPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) {q : ℝ} (hq : 0 < q)
    {μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι} {σ : EuclideanSpace ℝ ι → ℝ → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hμ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, DifferentiableAt ℝ (μ x₁) t)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, DifferentiableAt ℝ (σ x₁) t)
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, 0 < σ x₁ t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      AEStronglyMeasurable (v t) (isoExpPowerMeasure (μ x₁ t) (σ x₁ t) q)) :
    cfmFlowLoss q_data (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) μ σ v =
      cfmLoss q_data
        (fun t x₁ ↦ isoExpPowerMeasure (μ x₁ t) (σ x₁ t) q)
        (fun t x₁ ↦ locationScaleVectorField (μ x₁) (σ x₁) t) v := by
  have hv' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      AEStronglyMeasurable (v t)
        (locationScaleMeasure (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) (μ x₁ t) (σ x₁ t)) := by
    intro t ht
    filter_upwards [hσ_pos t ht, hv t ht] with x₁ hpos hvx
    rwa [isoExpPowerMeasure_eq_locationScaleMeasure hq hpos]
  rw [cfmFlowLoss_eq_cfmLoss_locationScale q_data _ hμ hσ
    (fun t ht ↦ (hσ_pos t ht).mono fun _ h ↦ h.ne') hv', cfmLoss_apply, cfmLoss_apply]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ integral_congr_ae ?_
  filter_upwards [hσ_pos t ht] with x₁ hpos
  rw [isoExpPowerMeasure_eq_locationScaleMeasure hq hpos]

end CFMPushforward

/-! ### Marginal Probability Path, Bayes Posterior, and Disintegration -/

section BayesMarginal

/-- Marginal probability density `p_t(x) = ∫ x₁, p_cond t x₁ x ∂q_data`. -/
def marginalDensity {ι : Type*} (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x₁, p_cond t x₁ x ∂q_data

/-- Unapplied definitional expansion of `marginalDensity`. -/
theorem marginalDensity_def {ι : Type*} (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) :
    marginalDensity q_data p_cond = fun t x ↦ ∫ x₁, p_cond t x₁ x ∂q_data := by rfl

/-- Pointwise evaluation of `marginalDensity`. -/
@[simp] theorem marginalDensity_apply {ι : Type*} (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    marginalDensity q_data p_cond t x = ∫ x₁, p_cond t x₁ x ∂q_data := by rfl

/-- Marginal probability path measure `P_t = volume.withDensity (ofReal ∘ marginalDensity)`. -/
def marginalPathMeasure {ι : Type*} [Fintype ι] (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (marginalDensity q_data p_cond t x)

/-- Unapplied definitional expansion of `marginalPathMeasure`. -/
theorem marginalPathMeasure_def {ι : Type*} [Fintype ι] (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) :
    marginalPathMeasure q_data p_cond =
      fun t ↦ volume.withDensity fun x ↦ ENNReal.ofReal (marginalDensity q_data p_cond t x) := by
  rfl

/-- Evaluation of `marginalPathMeasure` at time `t`. -/
@[simp] theorem marginalPathMeasure_apply {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (t : ℝ) :
    marginalPathMeasure q_data p_cond t =
      volume.withDensity fun x ↦ ENNReal.ofReal (marginalDensity q_data p_cond t x) := by rfl

/-- Bayes posterior law `p(dx₁ | x_t = x) = (p_cond t x₁ x / p_t(x)) • q_data`. -/
def posteriorMeasure {ι : Type*} (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  q_data.withDensity fun x₁ ↦
    ENNReal.ofReal (p_cond t x₁ x / marginalDensity q_data p_cond t x)

/-- Unapplied definitional expansion of `posteriorMeasure`. -/
theorem posteriorMeasure_def {ι : Type*} (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) :
    posteriorMeasure q_data p_cond = fun t x ↦
      q_data.withDensity fun x₁ ↦
        ENNReal.ofReal (p_cond t x₁ x / marginalDensity q_data p_cond t x) := by rfl

/-- Evaluation of `posteriorMeasure` at `(t, x)`. -/
@[simp] theorem posteriorMeasure_apply {ι : Type*} (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    posteriorMeasure q_data p_cond t x =
      q_data.withDensity fun x₁ ↦
        ENNReal.ofReal (p_cond t x₁ x / marginalDensity q_data p_cond t x) := by rfl

/-- Marginal vector field `u_t(x) = (p_t(x))⁻¹ • ∫ x₁, p_t(x | x₁) • u_t(x | x₁) ∂q_data`. -/
def marginalVectorField {ι : Type*} [Fintype ι] (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (marginalDensity q_data p_cond t x)⁻¹ • ∫ x₁, p_cond t x₁ x • u_cond t x₁ x ∂q_data

/-- Unapplied definitional expansion of `marginalVectorField`. -/
theorem marginalVectorField_def {ι : Type*} [Fintype ι] (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    marginalVectorField q_data p_cond u_cond = fun t x ↦
      (marginalDensity q_data p_cond t x)⁻¹ • ∫ x₁, p_cond t x₁ x • u_cond t x₁ x ∂q_data := by
  rfl

/-- Pointwise evaluation of `marginalVectorField`. -/
@[simp] theorem marginalVectorField_apply {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    marginalVectorField q_data p_cond u_cond t x =
      (marginalDensity q_data p_cond t x)⁻¹ • ∫ x₁, p_cond t x₁ x • u_cond t x₁ x ∂q_data := by
  rfl

/-- Marginal Flow Matching loss `∫ t in Icc 0 1, ∫ x, ‖v t x - u_marg t x‖ ^ 2 ∂(P_marg t)`. -/
def fmLoss {ι : Type*} [Fintype ι]
    (P_marg : ℝ → Measure (EuclideanSpace ℝ ι))
    (u_marg : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, (∫ x, ‖v t x - u_marg t x‖ ^ 2 ∂(P_marg t))

/-- Unapplied definitional expansion of `fmLoss`. -/
theorem fmLoss_def {ι : Type*} [Fintype ι]
    (P_marg : ℝ → Measure (EuclideanSpace ℝ ι))
    (u_marg : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    fmLoss P_marg u_marg = fun v ↦
      ∫ t in Icc (0 : ℝ) 1, (∫ x, ‖v t x - u_marg t x‖ ^ 2 ∂(P_marg t)) := by rfl

/-- Pointwise evaluation of `fmLoss`. -/
@[simp] theorem fmLoss_apply {ι : Type*} [Fintype ι]
    (P_marg : ℝ → Measure (EuclideanSpace ℝ ι))
    (u_marg : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    fmLoss P_marg u_marg v =
      ∫ t in Icc (0 : ℝ) 1, (∫ x, ‖v t x - u_marg t x‖ ^ 2 ∂(P_marg t)) := by rfl

/-- Expected posterior variance `C = E_{t, P_t}[V_{x₁ | x_t = x}[u_t(x | x₁)]]` of the
conditional vector field, independent of any regression network `v`. -/
def posteriorVecFieldVar {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, (∫ x,
    vectorVariance (posteriorMeasure q_data p_cond t x) (fun x₁ ↦ u_cond t x₁ x)
    ∂(marginalPathMeasure q_data p_cond t))

/-- Unapplied definitional expansion of `posteriorVecFieldVar`. -/
theorem posteriorVecFieldVar_def {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) :
    posteriorVecFieldVar q_data p_cond = fun u_cond ↦
      ∫ t in Icc (0 : ℝ) 1, (∫ x,
        vectorVariance (posteriorMeasure q_data p_cond t x) (fun x₁ ↦ u_cond t x₁ x)
        ∂(marginalPathMeasure q_data p_cond t)) := by rfl

/-- Pointwise evaluation of `posteriorVecFieldVar`. -/
@[simp] theorem posteriorVecFieldVar_apply {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι))
    (p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    posteriorVecFieldVar q_data p_cond u_cond =
      ∫ t in Icc (0 : ℝ) 1, (∫ x,
        vectorVariance (posteriorMeasure q_data p_cond t x) (fun x₁ ↦ u_cond t x₁ x)
        ∂(marginalPathMeasure q_data p_cond t)) := by rfl

/-- A jointly measurable family of conditional probability densities is jointly integrable on
`q_data.prod volume`. -/
theorem integrable_condDensity_prod {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} {t : ℝ}
    (hp_meas : AEStronglyMeasurable (Function.uncurry (p_cond t)) (q_data.prod volume))
    (hp_nonneg : ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ᵐ x₁ ∂q_data, Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1) :
    Integrable (Function.uncurry (p_cond t)) (q_data.prod volume) := by
  rw [integrable_prod_iff hp_meas]
  refine ⟨hp_prob.mono fun _ h ↦ h.1, ?_⟩
  have h1 : (fun x₁ ↦ ∫ x, ‖p_cond t x₁ x‖) =ᵐ[q_data] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hp_prob] with x₁ hx₁
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg x₁ _)]
    exact hx₁.2
  exact (integrable_const (1 : ℝ)).congr h1.symm

/-- `marginalPathMeasure q_data p_cond t` is a probability measure whenever `p_cond t` is a
jointly measurable family of conditional probability densities. -/
theorem isProbabilityMeasure_marginalPathMeasure {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} {t : ℝ}
    (hp_meas : AEStronglyMeasurable (Function.uncurry (p_cond t)) (q_data.prod volume))
    (hp_nonneg : ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ᵐ x₁ ∂q_data, Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1) :
    IsProbabilityMeasure (marginalPathMeasure q_data p_cond t) := by
  have hp_int := integrable_condDensity_prod q_data hp_meas hp_nonneg hp_prob
  have hmarg_int : Integrable (marginalDensity q_data p_cond t) volume :=
    hp_int.integral_prod_right
  have hmarg_nn : 0 ≤ᵐ[volume] marginalDensity q_data p_cond t :=
    ae_of_all _ fun x ↦ integral_nonneg fun x₁ ↦ hp_nonneg x₁ x
  constructor
  rw [marginalPathMeasure_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hmarg_int hmarg_nn]
  have hint_eq : ∫ x, marginalDensity q_data p_cond t x = 1 := by
    rw [show (∫ x, marginalDensity q_data p_cond t x) =
        ∫ x, (∫ x₁, p_cond t x₁ x ∂q_data) from rfl, ← integral_integral_swap hp_int]
    rw [integral_congr_ae (hp_prob.mono fun _ h ↦ h.2), integral_const, probReal_univ, one_smul]
  rw [hint_eq, ENNReal.ofReal_one]

/-- `posteriorMeasure q_data p_cond t x` is a probability measure whenever `p_cond t · x` is
nonnegative and `q_data`-integrable with strictly positive marginal density `p_t(x) > 0`. -/
theorem isProbabilityMeasure_posteriorMeasure {ι : Type*}
    (q_data : Measure (EuclideanSpace ℝ ι))
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ ι}
    (hp_nonneg : ∀ x₁, 0 ≤ p_cond t x₁ x)
    (hp_int : Integrable (fun x₁ ↦ p_cond t x₁ x) q_data)
    (hpos : 0 < marginalDensity q_data p_cond t x) :
    IsProbabilityMeasure (posteriorMeasure q_data p_cond t x) := by
  constructor
  rw [posteriorMeasure_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hp_int.div_const _)
      (ae_of_all _ fun x₁ ↦ div_nonneg (hp_nonneg x₁) hpos.le),
    integral_div, show ∫ x₁, p_cond t x₁ x ∂q_data = marginalDensity q_data p_cond t x from rfl,
    div_self hpos.ne', ENNReal.ofReal_one]

/-- The marginal vector field `marginalVectorField` equals the Bayes posterior expectation of
`u_cond t · x` under `posteriorMeasure q_data p_cond t x`. -/
theorem marginalVectorField_eq_posterior_integral {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι))
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {t : ℝ} {x : EuclideanSpace ℝ ι}
    (hp_meas : AEMeasurable (fun x₁ ↦ p_cond t x₁ x) q_data)
    (hp_nonneg : ∀ x₁, 0 ≤ p_cond t x₁ x) :
    marginalVectorField q_data p_cond u_cond t x =
      ∫ x₁, u_cond t x₁ x ∂(posteriorMeasure q_data p_cond t x) := by
  have hmarg_nn : 0 ≤ marginalDensity q_data p_cond t x := integral_nonneg hp_nonneg
  rw [posteriorMeasure_apply, TauCeti.Probability.integral_withDensity_ofReal
    (hp_meas.div_const _) (ae_of_all _ fun x₁ ↦ div_nonneg (hp_nonneg x₁) hmarg_nn)]
  simp_rw [div_eq_inv_mul, mul_smul]
  rw [integral_smul, marginalVectorField_apply]

/-- Fubini–Bayes disintegration identity at fixed time `t`:
`E_{x₁ ~ q_data} E_{x ~ p_t(·|x₁)} [F x₁ x] = E_{x ~ P_t} E_{x₁ ~ p(·|x)} [F x₁ x]`. -/
theorem bayes_disintegration_integral {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} {t : ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hp_meas : AEStronglyMeasurable (Function.uncurry (p_cond t)) (q_data.prod volume))
    (hp_nonneg : ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_int : Integrable (Function.uncurry (p_cond t)) (q_data.prod volume))
    (hF_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      p_cond t z.1 z.2 * F z.1 z.2) (q_data.prod volume)) :
    ∫ x₁, (∫ x, F x₁ x
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))) ∂q_data =
      ∫ x, (∫ x₁, F x₁ x ∂(posteriorMeasure q_data p_cond t x))
        ∂(marginalPathMeasure q_data p_cond t) := by
  have hmarg_int : Integrable (marginalDensity q_data p_cond t) volume :=
    hp_int.integral_prod_right
  have hmarg_nn : ∀ x, 0 ≤ marginalDensity q_data p_cond t x := fun x ↦
    integral_nonneg fun x₁ ↦ hp_nonneg x₁ x
  have hp_meas_x : ∀ᵐ x₁ ∂q_data, AEMeasurable (p_cond t x₁) volume :=
    ((integrable_prod_iff hp_meas).mp hp_int).1.mono fun _ h ↦ h.aestronglyMeasurable.aemeasurable
  have hp_int_x₁ : ∀ᵐ x ∂volume, Integrable (fun x₁ ↦ p_cond t x₁ x) q_data :=
    ((integrable_prod_iff' hp_meas).mp hp_int).1
  have hlhs : ∫ x₁, (∫ x, F x₁ x
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))) ∂q_data =
      ∫ x₁, (∫ x, p_cond t x₁ x * F x₁ x) ∂q_data := by
    refine integral_congr_ae (hp_meas_x.mono fun x₁ hx₁ ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.integral_withDensity_ofReal hx₁ (ae_of_all _ (hp_nonneg x₁))]
    simp only [smul_eq_mul]
  rw [hlhs, integral_integral_swap hF_int, marginalPathMeasure_apply,
    TauCeti.Probability.integral_withDensity_ofReal
      hmarg_int.aestronglyMeasurable.aemeasurable (ae_of_all _ hmarg_nn)]
  refine integral_congr_ae ?_
  filter_upwards [hp_int_x₁] with x hpx
  simp only [smul_eq_mul]
  rw [posteriorMeasure_apply, TauCeti.Probability.integral_withDensity_ofReal
    (hpx.aestronglyMeasurable.aemeasurable.div_const _)
    (ae_of_all _ fun x₁ ↦ div_nonneg (hp_nonneg x₁ x) (hmarg_nn x))]
  simp_rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]
  rw [integral_const_mul]
  by_cases h0 : marginalDensity q_data p_cond t x = 0
  · rw [h0, zero_mul]
    have hae0 : ∀ᵐ x₁ ∂q_data, p_cond t x₁ x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x₁ ↦ hp_nonneg x₁ x) hpx).mp h0
    exact integral_eq_zero_of_ae (hae0.mono fun x₁ hx₁ ↦ by simp [hx₁])
  · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]

end BayesMarginal

/-! ### Triple Product Regularity and `L²` Marginal Vector Field -/

section TripleRegularity

/-- Measure-preserving reassociation `((α × γ) × β) → (α × (β × γ))` swapping the last two
factors. -/
theorem measurePreserving_triple {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (κ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite κ] :
    MeasurePreserving (fun p : (α × γ) × β ↦ (p.1.1, p.2, p.1.2))
      ((μ.prod κ).prod ν) (μ.prod (ν.prod κ)) :=
  ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := κ) (ν := ν))).comp
    (measurePreserving_prodAssoc μ κ ν)

/-- Joint integrability on `(volume.restrict (Icc 0 1)).prod (q_data.prod volume)` of a jointly
measurable family of normalized conditional probability densities. -/
theorem integrable_condDensity_triple {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1) :
    Integrable (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [integrable_prod_iff hp_meas]
  have hae_slice : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      AEStronglyMeasurable (Function.uncurry (p_cond t)) (q_data.prod volume) :=
    hp_meas.prodMk_left
  have hae_mem : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_slice, hae_mem] with t htm ht
    exact integrable_condDensity_prod q_data htm (hp_nonneg t ht) (hp_prob t ht)
  · have h1 : (fun t ↦ ∫ z, ‖p_cond t z.1 z.2‖ ∂(q_data.prod volume)) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae_slice, hae_mem] with t htm ht
      have hint := integrable_condDensity_prod q_data htm (hp_nonneg t ht) (hp_prob t ht)
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg t ht _ _)]
      change ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Function.uncurry (p_cond t) z ∂(q_data.prod volume) = 1
      rw [integral_prod (Function.uncurry (p_cond t)) hint]
      dsimp only [Function.uncurry]
      rw [integral_congr_ae ((hp_prob t ht).mono fun _ h ↦ h.2),
        integral_const, probReal_univ, one_smul]
    exact (integrable_const (1 : ℝ)).congr h1.symm

/-- Lifting `L²(P_t)` integrability of a spatial vector field `w` to joint `p_cond * ‖w‖²`
integrability on `q_data.prod volume`. -/
theorem integrable_mul_sq_of_marginal_L2 {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} {t : ℝ}
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hp_meas : AEStronglyMeasurable (Function.uncurry (p_cond t)) (q_data.prod volume))
    (hp_nonneg : ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_int : Integrable (Function.uncurry (p_cond t)) (q_data.prod volume))
    (hw_meas : AEStronglyMeasurable w volume)
    (hw_L2 : Integrable (fun x ↦ ‖w x‖ ^ 2) (marginalPathMeasure q_data p_cond t)) :
    Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      p_cond t z.1 z.2 * ‖w z.2‖ ^ 2) (q_data.prod volume) := by
  have hmarg_int : Integrable (marginalDensity q_data p_cond t) volume :=
    hp_int.integral_prod_right
  have hmarg_nn : ∀ x, 0 ≤ marginalDensity q_data p_cond t x := fun x ↦
    integral_nonneg fun x₁ ↦ hp_nonneg x₁ x
  have hw_vol : Integrable (fun x ↦ marginalDensity q_data p_cond t x * ‖w x‖ ^ 2) volume := by
    rw [marginalPathMeasure_apply, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hmarg_int.aestronglyMeasurable.aemeasurable (ae_of_all _ hmarg_nn)] at hw_L2
    simpa [smul_eq_mul] using hw_L2
  have hmeas_prod : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      p_cond t z.1 z.2 * ‖w z.2‖ ^ 2) (q_data.prod volume) :=
    hp_meas.mul ((hw_meas.comp_snd.norm).pow 2)
  rw [integrable_prod_iff' hmeas_prod]
  have hp_int_x₁ : ∀ᵐ x ∂volume, Integrable (fun x₁ ↦ p_cond t x₁ x) q_data :=
    ((integrable_prod_iff' hp_meas).mp hp_int).1
  refine ⟨hp_int_x₁.mono fun x hx ↦ hx.mul_const (‖w x‖ ^ 2), ?_⟩
  refine hw_vol.congr (hp_int_x₁.mono fun x _ ↦ ?_)
  dsimp only
  have hnn : ∀ x₁, ‖p_cond t x₁ x * ‖w x‖ ^ 2‖ = p_cond t x₁ x * ‖w x‖ ^ 2 := fun x₁ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp_nonneg x₁ x) (sq_nonneg _))]
  simp_rw [hnn, integral_mul_const]; rfl

/-- Joint `(t, x)` strong measurability and `L²(P_t)` integrability of `marginalVectorField`
under the standing conditional density and velocity assumptions. -/
theorem marginalVectorField_aestronglyMeasurable_and_L2 {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume))) :
    AEStronglyMeasurable (Function.uncurry (marginalVectorField q_data p_cond u_cond))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) ∧
      Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
          marginalDensity q_data p_cond z.1 z.2 *
            ‖marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2)
        ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) := by
  set μI := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hp_triple := integrable_condDensity_triple q_data hp_meas hp_nonneg hp_prob
  have hmp := measurePreserving_triple μI q_data (volume : Measure (EuclideanSpace ℝ ι))
  have hpu_triple : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 • u_cond z.1 z.2.1 z.2.2) (μI.prod (q_data.prod volume)) := by
    refine (hp_triple.fun_add hu_L2).mono' (hp_meas.smul hu_meas) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with z hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nonneg z.1 hz z.2.1 z.2.2)]
    nlinarith [hp_nonneg z.1 hz z.2.1 z.2.2, sq_nonneg (‖u_cond z.1 z.2.1 z.2.2‖ - 1)]
  have hp_tx_int : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      marginalDensity q_data p_cond z.1 z.2) (μI.prod volume) :=
    (hmp.integrable_comp_of_integrable hp_triple).integral_prod_left
  have hu2_tx_int : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      ∫ x₁, p_cond z.1 x₁ z.2 * ‖u_cond z.1 x₁ z.2‖ ^ 2 ∂q_data) (μI.prod volume) :=
    (hmp.integrable_comp_of_integrable hu_L2).integral_prod_left
  have hu_marg_meas : AEStronglyMeasurable
      (Function.uncurry (marginalVectorField q_data p_cond u_cond)) (μI.prod volume) := by
    change AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      (marginalDensity q_data p_cond z.1 z.2)⁻¹ •
        ∫ x₁, p_cond z.1 x₁ z.2 • u_cond z.1 x₁ z.2 ∂q_data) (μI.prod volume)
    exact (hp_tx_int.aestronglyMeasurable.inv₀).smul
      (hmp.integrable_comp_of_integrable hpu_triple).integral_prod_left.aestronglyMeasurable
  have hu_marg_L2 : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      marginalDensity q_data p_cond z.1 z.2 *
        ‖marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2) (μI.prod volume) := by
    refine hu2_tx_int.mono' (hp_tx_int.aestronglyMeasurable.mul (hu_marg_meas.norm.pow 2)) ?_
    have hp_int_x₁ : ∀ᵐ z ∂(μI.prod volume), Integrable (fun x₁ ↦ p_cond z.1 x₁ z.2) q_data :=
      ((integrable_prod_iff (hmp.integrable_comp_of_integrable hp_triple).aestronglyMeasurable).mp
        (hmp.integrable_comp_of_integrable hp_triple)).1
    have hu2_int_x₁ : ∀ᵐ z ∂(μI.prod volume),
        Integrable (fun x₁ ↦ p_cond z.1 x₁ z.2 * ‖u_cond z.1 x₁ z.2‖ ^ 2) q_data :=
      ((integrable_prod_iff (hmp.integrable_comp_of_integrable hu_L2).aestronglyMeasurable).mp
        (hmp.integrable_comp_of_integrable hu_L2)).1
    have hu_meas_x₁ : ∀ᵐ z ∂(μI.prod volume),
        AEStronglyMeasurable (fun x₁ ↦ u_cond z.1 x₁ z.2) q_data :=
      (hu_meas.comp_measurePreserving hmp).prodMk_left
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      hp_int_x₁, hu2_int_x₁, hu_meas_x₁] with z hz hpx hux humx
    have hpt_nn : 0 ≤ marginalDensity q_data p_cond z.1 z.2 :=
      integral_nonneg fun x₁ ↦ hp_nonneg z.1 hz x₁ z.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpt_nn (sq_nonneg _))]
    rcases eq_or_lt_of_le hpt_nn with h0 | hpos
    · rw [← h0, zero_mul]
      exact integral_nonneg fun x₁ ↦ mul_nonneg (hp_nonneg z.1 hz x₁ z.2) (sq_nonneg _)
    · have : IsProbabilityMeasure (posteriorMeasure q_data p_cond z.1 z.2) :=
        isProbabilityMeasure_posteriorMeasure q_data (fun x₁ ↦ hp_nonneg z.1 hz x₁ z.2) hpx hpos
      have hpost_ll : posteriorMeasure q_data p_cond z.1 z.2 ≪ q_data :=
        withDensity_absolutelyContinuous _ _
      have hu_memLp : MemLp (fun x₁ ↦ u_cond z.1 x₁ z.2) 2
          (posteriorMeasure q_data p_cond z.1 z.2) := by
        rw [memLp_two_iff_integrable_sq_norm (humx.mono_ac hpost_ll), posteriorMeasure_apply,
          TauCeti.Probability.integrable_withDensity_ofReal_iff
            (hpx.aestronglyMeasurable.aemeasurable.div_const _)
            (ae_of_all _ fun x₁ ↦ div_nonneg (hp_nonneg z.1 hz x₁ z.2) hpos.le)]
        have heq : (fun x₁ ↦ (p_cond z.1 x₁ z.2 / marginalDensity q_data p_cond z.1 z.2) •
            ‖u_cond z.1 x₁ z.2‖ ^ 2) = fun x₁ ↦ (marginalDensity q_data p_cond z.1 z.2)⁻¹ *
              (p_cond z.1 x₁ z.2 * ‖u_cond z.1 x₁ z.2‖ ^ 2) := by
          funext x₁; simp only [smul_eq_mul]; ring
        rw [heq]; exact hux.const_mul _
      have hdecomp0 := vectorVariance_orthogonal_decomp (posteriorMeasure q_data p_cond z.1 z.2)
        hu_memLp 0
      simp only [zero_sub, norm_neg] at hdecomp0
      have hle0 : ‖marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2 ≤
          ∫ x₁, ‖u_cond z.1 x₁ z.2‖ ^ 2 ∂(posteriorMeasure q_data p_cond z.1 z.2) := by
        rw [marginalVectorField_eq_posterior_integral q_data u_cond
          hpx.aestronglyMeasurable.aemeasurable (fun x₁ ↦ hp_nonneg z.1 hz x₁ z.2)]
        linarith [vectorVariance_nonneg (posteriorMeasure q_data p_cond z.1 z.2)
          (fun x₁ ↦ u_cond z.1 x₁ z.2)]
      have hpost_eq : marginalDensity q_data p_cond z.1 z.2 *
          ∫ x₁, ‖u_cond z.1 x₁ z.2‖ ^ 2 ∂(posteriorMeasure q_data p_cond z.1 z.2) =
          ∫ x₁, p_cond z.1 x₁ z.2 * ‖u_cond z.1 x₁ z.2‖ ^ 2 ∂q_data := by
        rw [posteriorMeasure_apply, TauCeti.Probability.integral_withDensity_ofReal
          (hpx.aestronglyMeasurable.aemeasurable.div_const _)
          (ae_of_all _ fun x₁ ↦ div_nonneg (hp_nonneg z.1 hz x₁ z.2) hpos.le)]
        simp_rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]
        rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      calc marginalDensity q_data p_cond z.1 z.2 *
            ‖marginalVectorField q_data p_cond u_cond z.1 z.2‖ ^ 2
          ≤ marginalDensity q_data p_cond z.1 z.2 *
              ∫ x₁, ‖u_cond z.1 x₁ z.2‖ ^ 2 ∂(posteriorMeasure q_data p_cond z.1 z.2) :=
            mul_le_mul_of_nonneg_left hle0 hpos.le
        _ = ∫ x₁, p_cond z.1 x₁ z.2 * ‖u_cond z.1 x₁ z.2‖ ^ 2 ∂q_data := hpost_eq
  exact ⟨hu_marg_meas, hu_marg_L2⟩

end TripleRegularity

end Papers.arxiv_2609_34613

end
end
