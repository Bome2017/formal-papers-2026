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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Papers.arxiv_2605_24939.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Log-Policy Smoothness, Value Bounds, and Occupancy TV Continuity

This module establishes log-density differentiability, boundedness, variance, and
Lipschitz smoothness of log-linear softmax policies, uniform value/Q-function bounds, and
total-variation Lipschitz continuity for occupancy kernels and measures in `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.hasGradientAt_logPiThetaDensity`,
  `Papers.arxiv_2605_24939.norm_gradLogPiTheta_le`,
  `Papers.arxiv_2605_24939.integral_sq_norm_centeredFeature_le_one`,
  `Papers.arxiv_2605_24939.integral_norm_centeredFeature_le_one`,
  `Papers.arxiv_2605_24939.norm_gradLogPiTheta_sub_le`,
  `Papers.arxiv_2605_24939.abs_logPiThetaDensity_sub_le`,
  `Papers.arxiv_2605_24939.norm_logPiThetaDensity_segment_le`:
  gradient, centered-feature variance bounds, Lipschitz smoothness, and segment density bounds
  for log-linear policies.
- `Papers.arxiv_2605_24939.norm_valueFun_le`, `Papers.arxiv_2605_24939.norm_qValueFun_le`:
  uniform supremum bounds for regularized value and action-value functions.
- `Papers.arxiv_2605_24939.norm_integral_sub_integral_le_tvDist`,
  `Papers.arxiv_2605_24939.tvDist_policyTransition_pow_le`,
  `Papers.arxiv_2605_24939.tvDist_occupancyKernel_le`,
  `Papers.arxiv_2605_24939.tvDist_occupancyMeasure_le`,
  `Papers.arxiv_2605_24939.tvDist_piTheta_le`,
  `Papers.arxiv_2605_24939.tvDist_occupancyKernel_piTheta_le`,
  `Papers.arxiv_2605_24939.tvDist_occupancyMeasure_piTheta_le`:
  total-variation variational bound, kernel power contraction, and Lipschitz continuity of
  policies and occupancy kernels/measures.
- `Papers.arxiv_2605_24939.hasFDerivAt_integral_piTheta`,
  `Papers.arxiv_2605_24939.integrable_smulRight_piTheta`:
  parametric differentiation and score-weighted integrability under `piTheta`.

## Source correspondence

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- `lem:app:mdp:grad_of_log_policy` (`L942–954`): `hasGradientAt_logPiThetaDensity`.
- `lem:app:mdp:bounded_grad_of_log_policy` (`L965–970`): `norm_gradLogPiTheta_le`.
- `lem: smooth of log policy` (`L972–993`): `norm_gradLogPiTheta_sub_le`.
- `lem:bounds` (`L995–1015`): `norm_valueFun_le`, `norm_qValueFun_le`.
- `lem:app:mdp:lip_occ_kernel` (`L1018–1023`): `tvDist_occupancyKernel_le`.
- `cor:app:mdp:Lip_occ` (`L1025–1047`): `tvDist_piTheta_le`, `tvDist_occupancyKernel_piTheta_le`.
## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2605_24939

/-! ### Helper Measurability and Integration Lemmas -/

section Helpers

variable {α E S A : Type*} [MeasurableSpace α] [MeasurableSpace S] [MeasurableSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}

private lemma norm_integral_le_of_prob {m : Measure α} [IsProbabilityMeasure m]
    {f : α → E} (hf : Integrable f m) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂m‖ ≤ C :=
  (norm_integral_le_integral_norm _).trans
    ((integral_mono hf.norm (integrable_const C) hC).trans_eq (by simp))

private lemma abs_integral_le_of_prob {m : Measure α} [IsProbabilityMeasure m]
    {f : α → ℝ} (hf : Integrable f m) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂m| ≤ C := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_prob hf (fun x ↦ by
    simpa only [Real.norm_eq_abs] using hC x)

private lemma inner_integral_left_eq {m : Measure α}
    {f : α → EuclideanSpace ℝ (Fin p)} (hf : Integrable f m) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪∫ x, f x ∂m, v⟫_ℝ = ∫ x, ⟪f x, v⟫_ℝ ∂m := by
  have hcomm := ContinuousLinearMap.integral_comp_comm
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v) hf
  rw [real_inner_comm]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v) (∫ x, f x ∂m) = _
  rw [← hcomm]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm])

private lemma integrable_inner_left {m : Measure α}
    {f : α → EuclideanSpace ℝ (Fin p)} (hf : Integrable f m) (v : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun x ↦ ⟪f x, v⟫_ℝ) m := by
  have heq : (fun x ↦ ⟪f x, v⟫_ℝ) = fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v) (f x) := by
    ext x; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [heq]; exact ContinuousLinearMap.integrable_comp _ hf

private lemma integrable_g_kernel (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    Integrable (fun a ↦ g (s, a)) (π s) :=
  Integrable.of_bound (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    1 (.of_forall fun a ↦ hg_bdd s a)

private lemma norm_centeredFeature_le_two (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) (a : A) :
    ‖centeredFeature g π s a‖ ≤ 2 := by
  calc ‖centeredFeature g π s a‖ = ‖g (s, a) - meanFeature g π s‖ := by rw [centeredFeature_def]
    _ ≤ ‖g (s, a)‖ + ‖meanFeature g π s‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (hg_bdd s a) (norm_meanFeature_le_one g hg hg_bdd π s)
    _ = 2 := one_add_one_eq_two

theorem measurable_meanFeature_piTheta (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    Measurable (meanFeature g (piTheta μ g hg hg_bdd θ)) := by
  have h_eq : meanFeature g (piTheta μ g hg hg_bdd θ) =
      fun s ↦ ∫ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a • g (s, a) ∂μ := by
    ext s; rw [meanFeature_def, piTheta_def, integral_softmaxPolicy]
  rw [h_eq]
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right
    ((measurable_softmaxDensity μ (featureScore g hg hg_bdd θ)).smul hg).stronglyMeasurable
    ).measurable

theorem measurable_centeredFeature_piTheta (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    Measurable (Function.uncurry (centeredFeature g (piTheta μ g hg hg_bdd θ))) := by
  have h_eq : Function.uncurry (centeredFeature g (piTheta μ g hg hg_bdd θ)) =
      fun sa : S × A ↦ g sa - meanFeature g (piTheta μ g hg hg_bdd θ) sa.1 := by
    funext ⟨s, a⟩; exact centeredFeature_def g (piTheta μ g hg hg_bdd θ) s a
  rw [h_eq]
  exact hg.sub ((measurable_meanFeature_piTheta μ g hg hg_bdd θ).comp measurable_fst)

theorem measurable_centeredFeature_at (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (π : Kernel S A) (s : S) :
    Measurable (fun a ↦ centeredFeature g π s a) := by
  have h_eq : (fun a ↦ centeredFeature g π s a) = fun a ↦ g (s, a) - meanFeature g π s := by
    funext a; exact centeredFeature_def g π s a
  rw [h_eq]; exact (hg.comp (measurable_const.prodMk measurable_id)).sub measurable_const

end Helpers

/-! ### Log-Policy Gradient, Variance Bounds, and Smoothness -/

section LogPolicy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

private lemma hasGradientAt_inner_right (v θ : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fun θ' ↦ ⟪θ', v⟫_ℝ) v θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hL : HasFDerivAt
      (fun θ' ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v θ')
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v) θ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v).hasFDerivAt (x := θ)
  have h_eq : (fun θ' ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v θ') =
      fun θ' ↦ ⟪θ', v⟫_ℝ := by ext θ'; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rwa [h_eq] at hL

private lemma hasGradientAt_softmaxPartition (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) (s : S) :
    HasGradientAt (fun θ' ↦ softmaxPartition μ (featureScore g hg hg_bdd θ') s)
      (∫ a, Real.exp ⟪θ, g (s, a)⟫_ℝ • g (s, a) ∂μ) θ := by
  let F : EuclideanSpace ℝ (Fin p) → A → ℝ := fun θ' a ↦ Real.exp ⟪θ', g (s, a)⟫_ℝ
  let F' : EuclideanSpace ℝ (Fin p) → A → StrongDual ℝ (EuclideanSpace ℝ (Fin p)) :=
    fun θ' a ↦ Real.exp ⟪θ', g (s, a)⟫_ℝ •
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (g (s, a))
  have hga : Measurable (fun a ↦ g (s, a)) := hg.comp (measurable_const.prodMk measurable_id)
  have hF_meas : ∀ θ', Measurable (F θ') := fun θ' ↦
    Real.continuous_exp.measurable.comp ((continuous_const.inner continuous_id).measurable.comp hga)
  have hin_le : ∀ (x : EuclideanSpace ℝ (Fin p)) (a : A), ⟪x, g (s, a)⟫_ℝ ≤ ‖x‖ := fun x a ↦
    (le_abs_self _).trans ((abs_real_inner_le_norm x _).trans
      (mul_le_of_le_one_right (norm_nonneg x) (hg_bdd s a)))
  have hF_int : Integrable (F θ) μ :=
    Integrable.of_bound (hF_meas θ).aestronglyMeasurable (Real.exp ‖θ‖) (.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (hin_le θ a))
  have hF'_meas : AEStronglyMeasurable (F' θ) μ :=
    ((Real.continuous_exp.comp (continuous_const.inner continuous_id)).smul
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).continuous
      ).comp_aestronglyMeasurable hga.aestronglyMeasurable
  have h_bound : ∀ᵐ a ∂μ, ∀ θ' ∈ Metric.ball θ 1, ‖F' θ' a‖ ≤ Real.exp (‖θ‖ + 1) := by
    refine .of_forall fun a θ' hθ' ↦ ?_
    have h1 : ‖θ' - θ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hθ'
    have hnorm : ‖θ'‖ ≤ ‖θ‖ + 1 := by
      calc ‖θ'‖ = ‖(θ' - θ) + θ‖ := by simp
        _ ≤ ‖θ' - θ‖ + ‖θ‖ := norm_add_le _ _
        _ ≤ ‖θ‖ + 1 := by linarith
    dsimp only [F']
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, LinearIsometryEquiv.norm_map]
    exact (mul_le_mul (Real.exp_le_exp.mpr ((hin_le θ' a).trans hnorm)) (hg_bdd s a)
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds θ zero_lt_one)
    (.of_forall fun θ' ↦ (hF_meas θ').aestronglyMeasurable) hF_int hF'_meas h_bound
    (integrable_const _) (.of_forall fun a θ' _ ↦
      (hasGradientAt_inner_right (g (s, a)) θ').hasFDerivAt.exp)
  have hint_vec : Integrable (fun a ↦ Real.exp ⟪θ, g (s, a)⟫_ℝ • g (s, a)) μ :=
    Integrable.of_bound ((hF_meas θ).smul hga).aestronglyMeasurable (Real.exp ‖θ‖)
      (.of_forall fun a ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_mul (Real.exp_le_exp.mpr (hin_le θ a)) (hg_bdd s a)
          (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _))
  have hcomm : ∫ a, F' θ a ∂μ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
      (∫ a, Real.exp ⟪θ, g (s, a)⟫_ℝ • g (s, a) ∂μ) := by
    have hL : (fun a ↦ F' θ a) = fun a ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).toContinuousLinearMap
          (Real.exp ⟪θ, g (s, a)⟫_ℝ • g (s, a)) := by ext a v; simp [F']
    rw [hL, ContinuousLinearMap.integral_comp_comm _ hint_vec]; rfl
  rw [hcomm] at hfd
  have heq : (fun θ' ↦ softmaxPartition μ (featureScore g hg hg_bdd θ') s) =
      fun θ' ↦ ∫ a, F θ' a ∂μ := by ext θ'; simp [softmaxPartition_def, featureScore_apply, F]
  rw [heq]; simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt

/-- Gradient of the log-policy density (`lem:app:mdp:grad_of_log_policy`, `L942–954`). -/
theorem hasGradientAt_logPiThetaDensity (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    HasGradientAt (fun θ' ↦ logPiThetaDensity μ g hg hg_bdd θ' (s, a))
      (centeredFeature g (piTheta μ g hg hg_bdd θ) s a) θ := by
  have hlog := (hasGradientAt_softmaxPartition μ g hg hg_bdd θ s).hasFDerivAt.log
    (softmaxPartition_pos μ (featureScore g hg hg_bdd θ) s).ne'
  have hmean : (softmaxPartition μ (featureScore g hg hg_bdd θ) s)⁻¹ •
      ∫ a', Real.exp ⟪θ, g (s, a')⟫_ℝ • g (s, a') ∂μ =
      meanFeature g (piTheta μ g hg hg_bdd θ) s := by
    rw [meanFeature_def, piTheta_def, integral_softmaxPolicy, ← integral_smul]
    exact integral_congr_ae (.of_forall fun a' ↦ by
      dsimp only; rw [softmaxDensity_def, featureScore_apply, smul_smul])
  have hlog_grad : HasGradientAt
      (fun θ' ↦ Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ') s))
      (meanFeature g (piTheta μ g hg hg_bdd θ) s) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hmean]; simpa [map_smul] using hlog
  have hsub := ((hasGradientAt_inner_right (g (s, a)) θ).hasFDerivAt.sub
    hlog_grad.hasFDerivAt).hasGradientAt
  have heq : ((fun θ' ↦ ⟪θ', g (s, a)⟫_ℝ) -
      fun θ' ↦ Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ') s)) =
      fun θ' ↦ logPiThetaDensity μ g hg hg_bdd θ' (s, a) := by
    ext θ'; exact (logPiThetaDensity_apply μ g hg hg_bdd θ' s a).symm
  have hgrad_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (g (s, a)) -
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (meanFeature g (piTheta μ g hg hg_bdd θ) s)) =
      centeredFeature g (piTheta μ g hg hg_bdd θ) s a := by
    rw [← map_sub, LinearIsometryEquiv.symm_apply_apply, centeredFeature_def]
  rwa [heq, hgrad_eq] at hsub

/-- Uniform norm bound on the log-policy gradient (`lem:app:mdp:bounded_grad_of_log_policy`,
`L965–970`). -/
theorem norm_gradLogPiTheta_le (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    ‖centeredFeature g (piTheta μ g hg hg_bdd θ) s a‖ ≤ 2 :=
  norm_centeredFeature_le_two g hg hg_bdd (piTheta μ g hg hg_bdd θ) s a

/-- Second-moment bound for centered features under any Markov kernel:
`∫ a, ‖centeredFeature g π s a‖ ^ 2 ∂(π s) ≤ 1`. -/
theorem integral_sq_norm_centeredFeature_le_one (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    ∫ a, ‖centeredFeature g π s a‖ ^ 2 ∂(π s) ≤ 1 := by
  let gbar := meanFeature g π s
  have hint_g := integrable_g_kernel g hg hg_bdd π s
  have hint_sq : Integrable (fun a ↦ ‖g (s, a)‖ ^ 2) (π s) :=
    Integrable.of_bound ((hg.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2
      ).aestronglyMeasurable 1 (.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (g (s, a)), hg_bdd s a])
  have hint_in : Integrable (fun a ↦ 2 * ⟪g (s, a), gbar⟫_ℝ) (π s) :=
    (integrable_inner_left hint_g gbar).const_mul 2
  have hexp : (fun a ↦ ‖centeredFeature g π s a‖ ^ 2) =
      fun a ↦ (‖g (s, a)‖ ^ 2 - 2 * ⟪g (s, a), gbar⟫_ℝ) + ‖gbar‖ ^ 2 := by
    ext a; rw [centeredFeature_def]; exact norm_sub_sq_real (g (s, a)) gbar
  have hin_eq : ∫ a, 2 * ⟪g (s, a), gbar⟫_ℝ ∂(π s) = 2 * ‖gbar‖ ^ 2 := by
    rw [integral_const_mul, ← inner_integral_left_eq hint_g gbar, ← meanFeature_def,
      real_inner_self_eq_norm_sq]
  rw [hexp, integral_add (f := fun a ↦ ‖g (s, a)‖ ^ 2 - 2 * ⟪g (s, a), gbar⟫_ℝ)
      (g := fun _ ↦ ‖gbar‖ ^ 2) (hint_sq.sub hint_in) (integrable_const _),
    integral_sub hint_sq hint_in, hin_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hle : ∫ a, ‖g (s, a)‖ ^ 2 ∂(π s) ≤ 1 :=
    (integral_mono hint_sq (integrable_const (1 : ℝ)) fun a ↦ by
      nlinarith [norm_nonneg (g (s, a)), hg_bdd s a]).trans_eq (by simp)
  nlinarith [sq_nonneg ‖gbar‖]

/-- First-moment bound for centered features under any Markov kernel:
`∫ a, ‖centeredFeature g π s a‖ ∂(π s) ≤ 1`. -/
theorem integral_norm_centeredFeature_le_one (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    ∫ a, ‖centeredFeature g π s a‖ ∂(π s) ≤ 1 := by
  have hga := measurable_centeredFeature_at g hg π s
  have hint_n : Integrable (fun a ↦ ‖centeredFeature g π s a‖) (π s) :=
    Integrable.of_bound hga.norm.aestronglyMeasurable 2 (.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_centeredFeature_le_two g hg hg_bdd π s a)
  have hint_sq : Integrable (fun a ↦ ‖centeredFeature g π s a‖ ^ 2) (π s) :=
    Integrable.of_bound (hga.norm.pow_const 2).aestronglyMeasurable 4 (.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (centeredFeature g π s a),
        norm_centeredFeature_le_two g hg hg_bdd π s a])
  have hpt := integral_mono hint_n ((hint_sq.add (integrable_const (1 : ℝ))).div_const 2) fun a ↦ by
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖centeredFeature g π s a‖ - 1)]
  rw [integral_div] at hpt
  dsimp only [Pi.add_apply] at hpt
  rw [integral_add hint_sq (integrable_const 1), integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hpt
  linarith [integral_sq_norm_centeredFeature_le_one g hg hg_bdd π s]

/-- Convex-combination density bound on `paramBall` (`|log p_{θ^ε}| ≤ 2 * R`). -/
theorem norm_logPiThetaDensity_segment_le (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {R : ℝ} {θ θ' : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ∈ paramBall μ g hg hg_bdd R) (hθ' : θ' ∈ paramBall μ g hg hg_bdd R)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ‖logPiThetaDensity μ g hg hg_bdd ((1 - ε) • θ + ε • θ')‖ ≤ 2 * R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ((mem_paramBall_iff μ g hg hg_bdd R θ).mp hθ)
  refine (BoundedBorelMap.norm_le (mul_nonneg zero_le_two hR)).mpr fun ⟨s, a⟩ ↦ ?_
  let θe := (1 - ε) • θ + ε • θ'
  let c : ℝ := (1 - ε) * Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ) s) +
    ε * Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ') s)
  let w : A → ℝ := fun a' ↦
    (1 - ε) * logPiThetaDensity μ g hg hg_bdd θ (s, a') +
    ε * logPiThetaDensity μ g hg hg_bdd θ' (s, a')
  have hw_le : ∀ a', |w a'| ≤ R := fun a' ↦ by
    have h1 : |logPiThetaDensity μ g hg hg_bdd θ (s, a')| ≤ R :=
      (BoundedBorelMap.norm_coe_le_norm _ (s, a')).trans
        ((mem_paramBall_iff μ g hg hg_bdd R θ).mp hθ)
    have h2 : |logPiThetaDensity μ g hg hg_bdd θ' (s, a')| ≤ R :=
      (BoundedBorelMap.norm_coe_le_norm _ (s, a')).trans
        ((mem_paramBall_iff μ g hg hg_bdd R θ').mp hθ')
    calc |w a'| ≤ (1 - ε) * |logPiThetaDensity μ g hg hg_bdd θ (s, a')| +
            ε * |logPiThetaDensity μ g hg hg_bdd θ' (s, a')| := by
          dsimp only [w]
          calc |(1 - ε) * logPiThetaDensity μ g hg hg_bdd θ (s, a') +
                  ε * logPiThetaDensity μ g hg hg_bdd θ' (s, a')|
              ≤ |(1 - ε) * logPiThetaDensity μ g hg hg_bdd θ (s, a')| +
                  |ε * logPiThetaDensity μ g hg hg_bdd θ' (s, a')| := abs_add_le _ _
            _ = (1 - ε) * |logPiThetaDensity μ g hg hg_bdd θ (s, a')| +
                  ε * |logPiThetaDensity μ g hg hg_bdd θ' (s, a')| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε₁), abs_of_nonneg hε₀]
      _ ≤ (1 - ε) * R + ε * R := by gcongr
      _ = R := by ring
  have hsplit : ∀ a', ⟪θe, g (s, a')⟫_ℝ = c + w a' := fun a' ↦ by
    simp only [θe, inner_add_left, inner_smul_left, RCLike.conj_to_real, w, c,
      logPiThetaDensity_apply]; ring
  have hZ : softmaxPartition μ (featureScore g hg hg_bdd θe) s =
      Real.exp c * ∫ a', Real.exp (w a') ∂μ := by
    rw [softmaxPartition_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun a' ↦ by
      dsimp only; rw [featureScore_apply, hsplit a', Real.exp_add])
  have hw_meas : Measurable (fun a' ↦ Real.exp (w a')) := Real.continuous_exp.measurable.comp
    ((((logPiThetaDensity μ g hg hg_bdd θ).measurable.comp
        (measurable_const.prodMk measurable_id)).const_mul _).add
      (((logPiThetaDensity μ g hg hg_bdd θ').measurable.comp
        (measurable_const.prodMk measurable_id)).const_mul _))
  have hw_int : Integrable (fun a' ↦ Real.exp (w a')) μ :=
    Integrable.of_bound hw_meas.aestronglyMeasurable (Real.exp R) (.of_forall fun a' ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hw_le a')))
  have hlow : Real.exp (-R) ≤ ∫ a', Real.exp (w a') ∂μ :=
    (by simp : Real.exp (-R) = ∫ _a' : A, Real.exp (-R) ∂μ).trans_le
      (integral_mono (integrable_const _) hw_int fun a' ↦
        Real.exp_le_exp.mpr (neg_le_of_abs_le (hw_le a')))
  have hint_pos : 0 < ∫ a', Real.exp (w a') ∂μ := lt_of_lt_of_le (Real.exp_pos _) hlow
  have hhi : ∫ a', Real.exp (w a') ∂μ ≤ Real.exp R :=
    (integral_mono hw_int (integrable_const _) fun a' ↦
      Real.exp_le_exp.mpr ((le_abs_self _).trans (hw_le a'))).trans_eq (by simp)
  have hint_abs : |Real.log (∫ a', Real.exp (w a') ∂μ)| ≤ R :=
    abs_le.mpr ⟨by simpa using Real.log_le_log (Real.exp_pos _) hlow,
      by simpa using Real.log_le_log hint_pos hhi⟩
  rw [logPiThetaDensity_apply, Real.norm_eq_abs, hsplit a, hZ,
    Real.log_mul (Real.exp_pos _).ne' hint_pos.ne', Real.log_exp]
  calc |(c + w a) - (c + Real.log (∫ a', Real.exp (w a') ∂μ))|
      = |w a - Real.log (∫ a', Real.exp (w a') ∂μ)| := by ring_nf
    _ ≤ |w a| + |Real.log (∫ a', Real.exp (w a') ∂μ)| := abs_sub _ _
    _ ≤ R + R := add_le_add (hw_le a) hint_abs
    _ = 2 * R := (two_mul R).symm

/-- Lipschitz continuity of `θ ↦ logPiThetaDensity ... θ (s, a)`. -/
theorem abs_logPiThetaDensity_sub_le (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ' θ : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    |logPiThetaDensity μ g hg hg_bdd θ' (s, a) -
      logPiThetaDensity μ g hg hg_bdd θ (s, a)| ≤ 2 * ‖θ' - θ‖ := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hasGradientAt_logPiThetaDensity μ g hg hg_bdd x s a).differentiableAt)
    (fun x _ ↦ by
      rw [(hasGradientAt_logPiThetaDensity μ g hg hg_bdd x s a).hasFDerivAt.fderiv,
        LinearIsometryEquiv.norm_map]
      exact norm_gradLogPiTheta_le μ g hg hg_bdd x s a)
    (mem_univ θ) (mem_univ θ')

end LogPolicy

/-! ### Value and Action-Value Function Bounds -/

section ValueBounds

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Uniform bound on the entropy-regularized value function (`lem:bounds`, `L995–1015`). -/
theorem norm_valueFun_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) :
    ‖valueFun P c γ τ hγ₀ hγ₁ μ f‖ ≤ (1 - γ)⁻¹ * (1 + τ * ‖logSoftmaxDensity μ f‖) := by
  have hstep : ‖policyExpectedStepCost c τ μ f‖ ≤ 1 + τ * ‖logSoftmaxDensity μ f‖ := by
    refine (BoundedBorelMap.norm_le (by positivity)).mpr fun s ↦ ?_
    rw [policyExpectedStepCost_apply, Real.norm_eq_abs]
    have hint : Integrable (fun a ↦ c (s, a) + τ * logSoftmaxDensity μ f (s, a))
        (softmaxPolicy μ f s) :=
      ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
        (c + τ • logSoftmaxDensity μ f)).integrable _).congr (.of_forall fun a ↦ by
          rw [BoundedBorelMap.compL_apply, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
            smul_eq_mul])
    refine abs_integral_le_of_prob hint fun a ↦ ?_
    calc |c (s, a) + τ * logSoftmaxDensity μ f (s, a)|
        ≤ |c (s, a)| + τ * |logSoftmaxDensity μ f (s, a)| := by
          simpa [abs_mul, abs_of_nonneg hτ] using
            abs_add_le (c (s, a)) (τ * logSoftmaxDensity μ f (s, a))
      _ ≤ 1 + τ * ‖logSoftmaxDensity μ f‖ := by
          gcongr
          · exact (c.norm_coe_le_norm (s, a)).trans hc
          · exact (logSoftmaxDensity μ f).norm_coe_le_norm (s, a)
  have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le)
  refine (BoundedBorelMap.norm_le (mul_nonneg hinv_nn (by positivity))).mpr fun s ↦ ?_
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ (softmaxPolicy μ f)
  rw [valueFun_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hinv_nn]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_prob
    ((policyExpectedStepCost c τ μ f).integrable _) fun s' ↦
      ((policyExpectedStepCost c τ μ f).norm_coe_le_norm s').trans hstep) hinv_nn

/-- Pointwise bound on the entropy-regularized value function (`lem:bounds`, `L995–1015`). -/
theorem abs_valueFun_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    |valueFun P c γ τ hγ₀ hγ₁ μ f s| ≤ (1 - γ)⁻¹ * (1 + τ * ‖logSoftmaxDensity μ f‖) :=
  (BoundedBorelMap.norm_coe_le_norm _ s).trans (norm_valueFun_le P hc hγ₀ hγ₁ hτ μ f)

/-- Uniform bound on the entropy-regularized action-value function (`lem:bounds`, `L995–1015`). -/
theorem norm_qValueFun_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) :
    ‖qValueFun P c γ τ hγ₀ hγ₁ μ f‖ ≤ (1 - γ)⁻¹ * (1 + γ * τ * ‖logSoftmaxDensity μ f‖) := by
  have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le)
  have halg : 1 + γ * ((1 - γ)⁻¹ * (1 + τ * ‖logSoftmaxDensity μ f‖)) =
      (1 - γ)⁻¹ * (1 + γ * τ * ‖logSoftmaxDensity μ f‖) := by
    field_simp [(sub_pos.mpr hγ₁).ne']; ring
  refine (BoundedBorelMap.norm_le (mul_nonneg hinv_nn (by positivity))).mpr fun ⟨s, a⟩ ↦ ?_
  rw [qValueFun_apply, Real.norm_eq_abs]
  calc |c (s, a) + γ * ∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P (s, a)|
      ≤ |c (s, a)| + γ * |∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P (s, a)| := by
        simpa [abs_mul, abs_of_nonneg hγ₀] using
          abs_add_le (c (s, a)) (γ * ∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P (s, a))
    _ ≤ 1 + γ * ((1 - γ)⁻¹ * (1 + τ * ‖logSoftmaxDensity μ f‖)) := add_le_add
        ((c.norm_coe_le_norm (s, a)).trans hc) (mul_le_mul_of_nonneg_left
          (abs_integral_le_of_prob ((valueFun P c γ τ hγ₀ hγ₁ μ f).integrable _)
            (abs_valueFun_le P hc hγ₀ hγ₁ hτ μ f)) hγ₀)
    _ = (1 - γ)⁻¹ * (1 + γ * τ * ‖logSoftmaxDensity μ f‖) := halg

/-- Pointwise bound on the entropy-regularized action-value function (`lem:bounds`, `L995–1015`). -/
theorem abs_qValueFun_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    |qValueFun P c γ τ hγ₀ hγ₁ μ f (s, a)| ≤ (1 - γ)⁻¹ * (1 + γ * τ * ‖logSoftmaxDensity μ f‖) :=
  (BoundedBorelMap.norm_coe_le_norm _ (s, a)).trans (norm_qValueFun_le P hc hγ₀ hγ₁ hτ μ f)

end ValueBounds

/-! ### Total Variation and Occupancy Lipschitz Continuity -/

section TVAndOccupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

theorem hasFDerivAt_integral_piTheta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) (s : S)
    {φ : A → E} (hφ_meas : AEStronglyMeasurable φ μ) {M : ℝ} (hφ_bdd : ∀ a, ‖φ a‖ ≤ M) :
    HasFDerivAt (fun θ' ↦ ∫ a, φ a ∂(piTheta μ g hg hg_bdd θ' s))
      (∫ a, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (centeredFeature g (piTheta μ g hg hg_bdd θ) s a)).smulRight (φ a)
        ∂(piTheta μ g hg hg_bdd θ s)) θ := by
  let F : EuclideanSpace ℝ (Fin p) → A → E := fun θ' a ↦
    softmaxDensity μ (featureScore g hg hg_bdd θ') s a • φ a
  let F' : EuclideanSpace ℝ (Fin p) → A → (EuclideanSpace ℝ (Fin p) →L[ℝ] E) := fun θ' a ↦
    softmaxDensity μ (featureScore g hg hg_bdd θ') s a •
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (centeredFeature g (piTheta μ g hg hg_bdd θ') s a)).smulRight (φ a)
  have hdens_meas : ∀ θ', Measurable (fun a ↦
      softmaxDensity μ (featureScore g hg hg_bdd θ') s a) := fun θ' ↦
    (measurable_softmaxDensity μ (featureScore g hg hg_bdd θ')).comp
      (measurable_const.prodMk measurable_id)
  have hF_meas : ∀ θ', AEStronglyMeasurable (F θ') μ := fun θ' ↦
    (hdens_meas θ').aestronglyMeasurable.smul hφ_meas
  have hF_int : Integrable (F θ) μ :=
    Integrable.of_bound (hF_meas θ) (Real.exp (2 * ‖θ‖) * M) (.of_forall fun a ↦ by
      dsimp only [F]; rw [norm_smul, Real.norm_of_nonneg (softmaxDensity_pos μ _ s a).le]
      exact mul_le_mul ((softmaxDensity_le_exp_two_norm μ _ s a).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (norm_featureScore_le g hg hg_bdd θ) zero_le_two)))
        (hφ_bdd a) (norm_nonneg _) (Real.exp_pos _).le)
  have hF'_meas : AEStronglyMeasurable (F' θ) μ := (hdens_meas θ).aestronglyMeasurable.smul
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin p)) E).continuous₂
      |>.comp_aestronglyMeasurable
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).continuous
          |>.comp_aestronglyMeasurable
            (measurable_centeredFeature_at g hg (piTheta μ g hg hg_bdd θ) s).aestronglyMeasurable
          ).prodMk hφ_meas))
  have h_bound : ∀ᵐ a ∂μ, ∀ θ' ∈ Metric.ball θ 1,
      ‖F' θ' a‖ ≤ Real.exp (2 * (‖θ‖ + 1)) * (2 * M) := by
    refine .of_forall fun a θ' hθ' ↦ ?_
    have h1 : ‖θ' - θ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hθ'
    have hnorm : ‖θ'‖ ≤ ‖θ‖ + 1 := by
      calc ‖θ'‖ = ‖(θ' - θ) + θ‖ := by simp
        _ ≤ ‖θ' - θ‖ + ‖θ‖ := norm_add_le _ _
        _ ≤ ‖θ‖ + 1 := by linarith
    dsimp only [F']
    rw [norm_smul, Real.norm_of_nonneg (softmaxDensity_pos μ _ s a).le,
      ContinuousLinearMap.norm_smulRight_apply, LinearIsometryEquiv.norm_map]
    exact mul_le_mul ((softmaxDensity_le_exp_two_norm μ _ s a).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((norm_featureScore_le g hg hg_bdd θ').trans hnorm)
          zero_le_two)))
      (mul_le_mul (norm_gradLogPiTheta_le μ g hg hg_bdd θ' s a) (hφ_bdd a)
        (norm_nonneg _) zero_le_two) (by positivity) (Real.exp_pos _).le
  have h_diff : ∀ᵐ a ∂μ, ∀ θ' ∈ Metric.ball θ 1, HasFDerivAt (F · a) (F' θ' a) θ' := by
    refine .of_forall fun a θ' _ ↦ ?_
    have hexp := (hasGradientAt_logPiThetaDensity μ g hg hg_bdd θ' s a).hasFDerivAt.exp
    have heq_d : (fun y ↦ Real.exp (logPiThetaDensity μ g hg hg_bdd y (s, a))) =
        fun y ↦ softmaxDensity μ (featureScore g hg hg_bdd y) s a := by
      ext y; rw [logPiThetaDensity_def, exp_logSoftmaxDensity_eq]
    rw [heq_d, logPiThetaDensity_def, exp_logSoftmaxDensity_eq] at hexp
    have hsm := hexp.smul_const (φ a)
    rwa [show (softmaxDensity μ (featureScore g hg hg_bdd θ') s a •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (centeredFeature g (piTheta μ g hg hg_bdd θ') s a)).smulRight (φ a) = F' θ' a by
      ext v; simp [F', ContinuousLinearMap.smulRight_apply, smul_apply, mul_smul]] at hsm
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds θ zero_lt_one)
    (.of_forall hF_meas) hF_int hF'_meas h_bound (integrable_const _) h_diff
  have heq_lhs : (fun θ' ↦ ∫ a, φ a ∂(piTheta μ g hg hg_bdd θ' s)) = fun θ' ↦ ∫ a, F θ' a ∂μ := by
    ext θ'; rw [piTheta_def, integral_softmaxPolicy]
  have heq_rhs : ∫ a, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (centeredFeature g (piTheta μ g hg hg_bdd θ) s a)).smulRight (φ a)
        ∂(piTheta μ g hg hg_bdd θ s) = ∫ a, F' θ a ∂μ := by
    conv_lhs => rw [show piTheta μ g hg hg_bdd θ s =
      softmaxPolicy μ (featureScore g hg hg_bdd θ) s by rw [piTheta_def]]
    rw [integral_softmaxPolicy]
  rwa [← heq_lhs, ← heq_rhs] at hfd

theorem integrable_smulRight_piTheta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) (s : S)
    {φ : A → E} (hφ_meas : AEStronglyMeasurable φ (piTheta μ g hg hg_bdd θ s))
    {M : ℝ} (hφ_bdd : ∀ a, ‖φ a‖ ≤ M) :
    Integrable (fun a ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (centeredFeature g (piTheta μ g hg hg_bdd θ) s a)).smulRight (φ a))
      (piTheta μ g hg hg_bdd θ s) :=
  Integrable.of_bound
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin p)) E).continuous₂
      |>.comp_aestronglyMeasurable
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).continuous
          |>.comp_aestronglyMeasurable
            (measurable_centeredFeature_at g hg (piTheta μ g hg hg_bdd θ) s).aestronglyMeasurable
          ).prodMk hφ_meas))
    (2 * M) (.of_forall fun a ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply, LinearIsometryEquiv.norm_map]
      exact mul_le_mul (norm_gradLogPiTheta_le μ g hg hg_bdd θ s a) (hφ_bdd a)
        (norm_nonneg _) zero_le_two)

/-- Lipschitz smoothness of the log-policy gradient (`lem: smooth of log policy`, `L972–993`). -/
theorem norm_gradLogPiTheta_sub_le (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ' θ : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    ‖centeredFeature g (piTheta μ g hg hg_bdd θ') s a -
      centeredFeature g (piTheta μ g hg hg_bdd θ) s a‖ ≤ 2 * ‖θ' - θ‖ := by
  have hga : Measurable (fun a' ↦ g (s, a')) := hg.comp (measurable_const.prodMk measurable_id)
  have hm_eq : (fun y ↦ meanFeature g (piTheta μ g hg hg_bdd y) s) =
      fun y ↦ ∫ a', g (s, a') ∂(piTheta μ g hg hg_bdd y s) := by
    funext y; exact meanFeature_def g (piTheta μ g hg hg_bdd y) s
  have hsub_eq : centeredFeature g (piTheta μ g hg hg_bdd θ') s a -
      centeredFeature g (piTheta μ g hg hg_bdd θ) s a =
      -(meanFeature g (piTheta μ g hg hg_bdd θ') s -
        meanFeature g (piTheta μ g hg hg_bdd θ) s) := by
    rw [centeredFeature_def, centeredFeature_def]; abel
  rw [hsub_eq, norm_neg]
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (f := fun y ↦ meanFeature g (piTheta μ g hg hg_bdd y) s)
    (fun x _ ↦ by
      rw [hm_eq]
      exact (hasFDerivAt_integral_piTheta μ g hg hg_bdd x s hga.aestronglyMeasurable
        (fun a' ↦ hg_bdd s a')).differentiableAt)
    (fun x _ ↦ by
      rw [hm_eq, (hasFDerivAt_integral_piTheta μ g hg hg_bdd x s hga.aestronglyMeasurable
        (fun a' ↦ hg_bdd s a')).fderiv]
      refine norm_integral_le_of_prob (integrable_smulRight_piTheta μ g hg hg_bdd x s
        hga.aestronglyMeasurable (fun a' ↦ hg_bdd s a')) fun a' ↦ ?_
      rw [ContinuousLinearMap.norm_smulRight_apply, LinearIsometryEquiv.norm_map]
      exact (mul_le_mul (norm_gradLogPiTheta_le μ g hg hg_bdd x s a') (hg_bdd s a')
        (norm_nonneg _) zero_le_two).trans_eq (mul_one 2))
    (mem_univ θ) (mem_univ θ')

/-- Variational Bochner-integral bound in terms of `tvDist`: for finite measures `p, q` and
bounded `(p + q)`-strongly measurable `φ : α → E` with `∀ x, ‖φ x‖ ≤ C`,
`‖∫ x, φ x ∂p - ∫ x, φ x ∂q‖ ≤ C * tvDist p q`. -/
theorem norm_integral_sub_integral_le_tvDist {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : Measure α) [IsFiniteMeasure p] [IsFiniteMeasure q]
    {φ : α → E} (hφ_meas : AEStronglyMeasurable φ (p + q))
    {C : ℝ} (hφ_bdd : ∀ x, ‖φ x‖ ≤ C) :
    ‖∫ x, φ x ∂p - ∫ x, φ x ∂q‖ ≤ C * tvDist p q := by
  have hp_meas := hφ_meas.mono_ac (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hq_meas := hφ_meas.mono_ac (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  have : IsFiniteMeasure (q.withDensity (p.rnDeriv q)) :=
    isFiniteMeasure_of_le p (p.withDensity_rnDeriv_le q)
  have hint_w : Integrable φ (q.withDensity (p.rnDeriv q)) :=
    Integrable.of_bound (hp_meas.mono_ac (Measure.absolutelyContinuous_of_le
      (p.withDensity_rnDeriv_le q))) C (.of_forall hφ_bdd)
  have hint_s : Integrable φ (p.singularPart q) :=
    Integrable.of_bound (hp_meas.mono_ac (Measure.absolutelyContinuous_of_le
      (p.singularPart_le q))) C (.of_forall hφ_bdd)
  have hint_q : Integrable φ q := Integrable.of_bound hq_meas C (.of_forall hφ_bdd)
  have hp_decomp : ∫ x, φ x ∂p =
      ∫ x, φ x ∂(q.withDensity (p.rnDeriv q)) + ∫ x, φ x ∂(p.singularPart q) := by
    conv_lhs => rw [← p.rnDeriv_add_singularPart q]
    exact integral_add_measure hint_w hint_s
  have hint_rn : Integrable (fun x ↦ (p.rnDeriv q x).toReal • φ x) q :=
    (Measure.integrable_toReal_rnDeriv (μ := p) (ν := q)).mul_const C |>.mono'
      ((p.measurable_rnDeriv q).ennreal_toReal.aestronglyMeasurable.smul hq_meas)
      (.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hφ_bdd x) ENNReal.toReal_nonneg)
  have hac_le : ‖∫ x, (p.rnDeriv q x).toReal • φ x ∂q - ∫ x, φ x ∂q‖ ≤
      C * ∫ x, |1 - (p.rnDeriv q x).toReal| ∂q := by
    rw [← integral_sub hint_rn hint_q, ← integral_const_mul]
    calc ‖∫ x, ((p.rnDeriv q x).toReal • φ x - φ x) ∂q‖
        ≤ ∫ x, ‖(p.rnDeriv q x).toReal • φ x - φ x‖ ∂q := norm_integral_le_integral_norm _
      _ ≤ ∫ x, C * |1 - (p.rnDeriv q x).toReal| ∂q :=
          integral_mono (hint_rn.sub hint_q).norm
            (((integrable_const (1 : ℝ)).sub Measure.integrable_toReal_rnDeriv).abs.const_mul C)
            fun x ↦ by
              rw [show (p.rnDeriv q x).toReal • φ x - φ x = ((p.rnDeriv q x).toReal - 1) • φ x
                by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_sub_comm, mul_comm C]
              exact mul_le_mul_of_nonneg_left (hφ_bdd x) (abs_nonneg _)
  have hsing_le : ‖∫ x, φ x ∂(p.singularPart q)‖ ≤ C * (p.singularPart q).real univ :=
    (norm_integral_le_integral_norm _).trans ((integral_mono hint_s.norm (integrable_const C)
      hφ_bdd).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]))
  rw [hp_decomp, integral_withDensity_eq_integral_toReal_smul (p.measurable_rnDeriv q)
    (p.rnDeriv_lt_top q) φ, add_sub_right_comm, tvDist_eq_integral_abs_rnDeriv_add_singularPart,
    mul_add]
  exact (norm_add_le _ _).trans (add_le_add hac_le hsing_le)

private lemma tvDist_le_of_measureReal_sub_le {α : Type*} [MeasurableSpace α]
    (p q : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {B : ℝ} (hB : 0 ≤ B) (hle : ∀ E, MeasurableSet E → p.real E - q.real E ≤ B / 2) :
    tvDist p q ≤ B := by
  have hetv : etvDist p q ≤ 2 * ENNReal.ofReal (B / 2) :=
    (etvDist_le_two_mul_iff (by simp)).mpr fun E hE ↦ by
      have hof := ENNReal.ofReal_le_ofReal (show p.real E ≤ q.real E + B / 2 by linarith [hle E hE])
      rwa [ENNReal.ofReal_add measureReal_nonneg (by positivity),
        ofReal_measureReal, ofReal_measureReal] at hof
  have hto := ENNReal.toReal_mono (by finiteness) hetv
  rwa [← tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity), mul_div_cancel₀ _ two_ne_zero] at hto

private lemma measure_le_add_ofReal_of_tvDist_le {α : Type*} [MeasurableSpace α]
    {p q : Measure α} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {B : ℝ} (hle : tvDist p q ≤ B) {E : Set α} (hE : MeasurableSet E) :
    p E ≤ q E + ENNReal.ofReal (B / 2) := by
  refine (etvDist_le_two_mul_iff (by simp)).mp ?_ E hE
  rw [← ofReal_tvDist]
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero])

private lemma tvDist_le_of_ennreal_add {α : Type*} [MeasurableSpace α]
    (p q : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {B : ℝ} (hB : 0 ≤ B) (hle : ∀ E, MeasurableSet E → p E ≤ q E + ENNReal.ofReal (B / 2)) :
    tvDist p q ≤ B :=
  tvDist_le_of_measureReal_sub_le p q hB fun E hE ↦ by
    have htr := ENNReal.toReal_mono (by finiteness) (hle E hE)
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg hB zero_le_two)] at htr
    change p.real E ≤ q.real E + B / 2 at htr; linarith

private lemma tvDist_bind_le_of_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (p q : Measure α)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    tvDist (p.bind κ) (q.bind κ) ≤ tvDist p q := by
  have : IsProbabilityMeasure (p.bind κ) :=
    MeasureTheory.isProbabilityMeasure_bind κ.aemeasurable (.of_forall fun _ ↦ inferInstance)
  have : IsProbabilityMeasure (q.bind κ) :=
    MeasureTheory.isProbabilityMeasure_bind κ.aemeasurable (.of_forall fun _ ↦ inferInstance)
  refine tvDist_le_of_measureReal_sub_le _ _ tvDist_nonneg fun E hE ↦ ?_
  let ψ : α → ℝ := fun x ↦ (κ x).real E - 1 / 2
  have hψ_bdd : ∀ x, ‖ψ x‖ ≤ 1 / 2 := fun x ↦ by
    change |(κ x).real E - 1 / 2| ≤ 1 / 2
    rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := κ x) (s := E),
      measureReal_le_one (μ := κ x) (s := E)]
  have hbind_int : ∀ (m : Measure α) [IsProbabilityMeasure m],
      (m.bind κ).real E - 1 / 2 = ∫ x, ψ x ∂m := by
    intro m _
    have hint_k : Integrable (fun x ↦ (κ x).real E) m :=
      Integrable.of_bound (κ.measurable_coe hE).ennreal_toReal.aestronglyMeasurable 1
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hof := ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun _ ↦ measureReal_nonneg)
    rw [lintegral_congr fun x ↦ ofReal_measureReal, ← Measure.bind_apply hE κ.aemeasurable] at hof
    have hreal : (m.bind κ).real E = ∫ x, (κ x).real E ∂m := by
      have ht := congrArg ENNReal.toReal hof.symm
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)] at ht
    rw [hreal]
    change (∫ x, (κ x).real E ∂m) - 1 / 2 = ∫ x, ((κ x).real E - 1 / 2) ∂m
    rw [integral_sub hint_k (integrable_const (1 / 2)), integral_const, probReal_univ, one_smul]
  have hv := norm_integral_sub_integral_le_tvDist p q
    (((κ.measurable_coe hE).ennreal_toReal).sub measurable_const).aestronglyMeasurable hψ_bdd
  dsimp only [Pi.sub_apply] at hv
  change ‖∫ x, ψ x ∂p - ∫ x, ψ x ∂q‖ ≤ 1 / 2 * tvDist p q at hv
  rw [Real.norm_eq_abs, show ∫ x, ψ x ∂p - ∫ x, ψ x ∂q = (p.bind κ).real E - (q.bind κ).real E
    by linarith [hbind_int p, hbind_int q]] at hv
  linarith [le_abs_self ((p.bind κ).real E - (q.bind κ).real E)]

private lemma tvDist_policyTransition_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π' π : Kernel S A) [IsMarkovKernel π'] [IsMarkovKernel π]
    {B : ℝ} (hπ : ∀ s', tvDist (π' s') (π s') ≤ B) (s : S) :
    tvDist (policyTransition P π' s) (policyTransition P π s) ≤ B := by
  have hbind : ∀ (κ : Kernel S A) [IsMarkovKernel κ],
      policyTransition P κ s = ((κ s).map (Prod.mk s)).bind P := fun κ _ ↦ by
    rw [policyTransition_def, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod]
  rw [hbind π', hbind π]
  have hm : Measurable (Prod.mk s : A → S × A) := measurable_const.prodMk measurable_id
  have : IsProbabilityMeasure ((π' s).map (Prod.mk s)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((π s).map (Prod.mk s)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine (tvDist_bind_le_of_prob P _ _).trans
    ((tvDist_le_of_ennreal_add _ _ tvDist_nonneg fun E hE ↦ ?_).trans (hπ s))
  rw [Measure.map_apply hm hE, Measure.map_apply hm hE]
  exact measure_le_add_ofReal_of_tvDist_le le_rfl (hm hE)

/-- Total-variation Lipschitz bound for `t`-step policy transition powers. -/
theorem tvDist_policyTransition_pow_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π' π : Kernel S A) [IsMarkovKernel π'] [IsMarkovKernel π]
    {B : ℝ} (hπ : ∀ s', tvDist (π' s') (π s') ≤ B) :
    ∀ (t : ℕ) (s : S),
      tvDist ((policyTransition P π' ^ t) s) ((policyTransition P π ^ t) s) ≤ t * B
  | 0, s => by
    rw [show (policyTransition P π' ^ 0 : Kernel S S) = Kernel.id from _root_.pow_zero _,
      show (policyTransition P π ^ 0 : Kernel S S) = Kernel.id from _root_.pow_zero _]
    simp
  | t + 1, s => by
    let κ' : Kernel S S := policyTransition P π' ^ t
    let κ : Kernel S S := policyTransition P π ^ t
    have : IsMarkovKernel κ' := isMarkovKernel_policyTransition_pow P π' t
    have : IsMarkovKernel κ := isMarkovKernel_policyTransition_pow P π t
    rw [show (policyTransition P π' ^ (t + 1) : Kernel S S) s = (policyTransition P π' s).bind κ'
        by rw [show (policyTransition P π' ^ (t + 1) : Kernel S S) =
          κ' ∘ₖ policyTransition P π' from _root_.pow_succ _ t, Kernel.comp_apply],
      show (policyTransition P π ^ (t + 1) : Kernel S S) s = (policyTransition P π s).bind κ
        by rw [show (policyTransition P π ^ (t + 1) : Kernel S S) =
          κ ∘ₖ policyTransition P π from _root_.pow_succ _ t, Kernel.comp_apply]]
    have : IsProbabilityMeasure ((policyTransition P π' s).bind κ') :=
      MeasureTheory.isProbabilityMeasure_bind κ'.aemeasurable (.of_forall fun _ ↦ inferInstance)
    have : IsProbabilityMeasure ((policyTransition P π s).bind κ') :=
      MeasureTheory.isProbabilityMeasure_bind κ'.aemeasurable (.of_forall fun _ ↦ inferInstance)
    have : IsProbabilityMeasure ((policyTransition P π s).bind κ) :=
      MeasureTheory.isProbabilityMeasure_bind κ.aemeasurable (.of_forall fun _ ↦ inferInstance)
    calc tvDist ((policyTransition P π' s).bind κ') ((policyTransition P π s).bind κ)
        ≤ tvDist ((policyTransition P π' s).bind κ') ((policyTransition P π s).bind κ') +
          tvDist ((policyTransition P π s).bind κ') ((policyTransition P π s).bind κ) :=
          tvDist_triangle _ _ _
      _ ≤ B + t * B := add_le_add
          ((tvDist_bind_le_of_prob κ' _ _).trans (tvDist_policyTransition_le P π' π hπ s))
          (tvDist_le_of_ennreal_add _ _
            (mul_nonneg (Nat.cast_nonneg t) (tvDist_nonneg.trans (hπ s))) fun E hE ↦ by
              rw [Measure.bind_apply hE κ'.aemeasurable, Measure.bind_apply hE κ.aemeasurable]
              calc ∫⁻ s₁, κ' s₁ E ∂(policyTransition P π s)
                  ≤ ∫⁻ s₁, (κ s₁ E + ENNReal.ofReal (t * B / 2)) ∂(policyTransition P π s) :=
                    lintegral_mono fun s₁ ↦ measure_le_add_ofReal_of_tvDist_le
                      (tvDist_policyTransition_pow_le P π' π hπ t s₁) hE
                _ = (∫⁻ s₁, κ s₁ E ∂(policyTransition P π s)) + ENNReal.ofReal (t * B / 2) := by
                    rw [lintegral_add_right _ measurable_const, lintegral_const,
                      measure_univ, mul_one])
      _ = (t + 1 : ℕ) * B := by push_cast; ring

/-- Lipschitz continuity of the occupancy kernel with respect to policy total variation
(`lem:app:mdp:lip_occ_kernel`, `L1018–1023`). -/
theorem tvDist_occupancyKernel_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π' π : Kernel S A) [IsMarkovKernel π'] [IsMarkovKernel π]
    {B : ℝ} (hπ : ∀ s', tvDist (π' s') (π s') ≤ B) (s : S) :
    tvDist (occupancyKernel P γ π' s) (occupancyKernel P γ π s) ≤ γ * (1 - γ)⁻¹ * B := by
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π'
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π
  have hB : 0 ≤ B := tvDist_nonneg.trans (hπ s)
  have hnorm_γ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  have hsum_err : Summable (fun t : ℕ ↦ (1 - γ) * γ ^ t * (t * B / 2)) := by
    rw [show (fun t : ℕ ↦ (1 - γ) * γ ^ t * (t * B / 2)) =
      fun t : ℕ ↦ ((1 - γ) * (B / 2)) * ((t : ℝ) * γ ^ t) by ext t; ring]
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm_γ).summable.mul_left _
  have htsum_val : (∑' t : ℕ, (1 - γ) * γ ^ t * (t * B / 2)) = γ * (1 - γ)⁻¹ * B / 2 := by
    rw [show (fun t : ℕ ↦ (1 - γ) * γ ^ t * (t * B / 2)) =
      fun t : ℕ ↦ ((1 - γ) * (B / 2)) * ((t : ℝ) * γ ^ t) by ext t; ring,
      tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hnorm_γ]
    field_simp [(sub_pos.mpr hγ₁).ne']
  refine tvDist_le_of_ennreal_add _ _
    (mul_nonneg (mul_nonneg hγ₀ (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))) hB) fun E hE ↦ ?_
  rw [occupancyKernel_apply' P γ π' s hE, occupancyKernel_apply' P γ π s hE, ← htsum_val,
    ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ₁.le)
      (pow_nonneg hγ₀ t)) (div_nonneg (mul_nonneg (Nat.cast_nonneg t) hB) zero_le_two)) hsum_err,
    ← tsum_add]
  refine tsum_le_tsum fun t ↦ ?_
  have := isMarkovKernel_policyTransition_pow P π' t
  have := isMarkovKernel_policyTransition_pow P π t
  have hw_nn : 0 ≤ (1 - γ) * γ ^ t := mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ t)
  calc ENNReal.ofReal ((1 - γ) * γ ^ t) * (policyTransition P π' ^ t) s E
      ≤ ENNReal.ofReal ((1 - γ) * γ ^ t) *
          ((policyTransition P π ^ t) s E + ENNReal.ofReal (t * B / 2)) :=
        mul_le_mul_right (measure_le_add_ofReal_of_tvDist_le
          (tvDist_policyTransition_pow_le P π' π hπ t s) hE) _
    _ = ENNReal.ofReal ((1 - γ) * γ ^ t) * (policyTransition P π ^ t) s E +
          ENNReal.ofReal ((1 - γ) * γ ^ t * (t * B / 2)) := by
        rw [mul_add, ← ENNReal.ofReal_mul hw_nn]

/-- Lipschitz continuity of the occupancy measure `d_ρ^π` with respect to policy total variation.
-/
theorem tvDist_occupancyMeasure_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π' π : Kernel S A) [IsMarkovKernel π'] [IsMarkovKernel π]
    {B : ℝ} (hB : 0 ≤ B) (hπ : ∀ s', tvDist (π' s') (π s') ≤ B) :
    tvDist (occupancyMeasure P γ ρ π') (occupancyMeasure P γ ρ π) ≤ γ * (1 - γ)⁻¹ * B := by
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π'
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π
  have := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π'
  have := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π
  refine tvDist_le_of_ennreal_add _ _
    (mul_nonneg (mul_nonneg hγ₀ (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))) hB) fun E hE ↦ ?_
  rw [occupancyMeasure_def, occupancyMeasure_def,
    Measure.bind_apply hE (occupancyKernel P γ π').aemeasurable,
    Measure.bind_apply hE (occupancyKernel P γ π).aemeasurable]
  calc ∫⁻ s₀, occupancyKernel P γ π' s₀ E ∂ρ
      ≤ ∫⁻ s₀, (occupancyKernel P γ π s₀ E + ENNReal.ofReal (γ * (1 - γ)⁻¹ * B / 2)) ∂ρ :=
        lintegral_mono fun s₀ ↦ measure_le_add_ofReal_of_tvDist_le
          (tvDist_occupancyKernel_le P hγ₀ hγ₁ π' π hπ s₀) hE
    _ = (∫⁻ s₀, occupancyKernel P γ π s₀ E ∂ρ) + ENNReal.ofReal (γ * (1 - γ)⁻¹ * B / 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- Sharper parameter Lipschitz bound `tvDist (π_{θ'}(s)) (π_θ(s)) ≤ ‖θ' - θ‖` via the centered
feature first-moment bound `integral_norm_centeredFeature_le_one`. -/
theorem tvDist_piTheta_le (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ' θ : EuclideanSpace ℝ (Fin p)) (s : S) :
    tvDist (piTheta μ g hg hg_bdd θ' s) (piTheta μ g hg hg_bdd θ s) ≤ ‖θ' - θ‖ := by
  refine tvDist_le_of_measureReal_sub_le _ _ (norm_nonneg _) fun E hE ↦ ?_
  let ψ : A → ℝ := fun a ↦ E.indicator (1 : A → ℝ) a - 1 / 2
  have hψ_meas : Measurable ψ := (measurable_const.indicator hE).sub measurable_const
  have hψ_bdd : ∀ a, ‖ψ a‖ ≤ 1 / 2 := fun a ↦ by
    dsimp only [ψ]
    by_cases ha : a ∈ E
    · simp [ha]; norm_num
    · simp [ha]
  have hdiff_eval : ∀ x, ∫ a, ψ a ∂(piTheta μ g hg hg_bdd x s) =
      (piTheta μ g hg hg_bdd x s).real E - 1 / 2 := fun x ↦ by
    have hind_int : Integrable (E.indicator (fun _ : A ↦ (1 : ℝ))) (piTheta μ g hg hg_bdd x s) :=
      (integrable_const (1 : ℝ)).indicator hE
    have hind_eq : ∫ a, E.indicator (fun _ : A ↦ (1 : ℝ)) a ∂(piTheta μ g hg hg_bdd x s) =
        (piTheta μ g hg hg_bdd x s).real E := by
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    change ∫ a, (E.indicator (fun _ : A ↦ (1 : ℝ)) a - 1 / 2) ∂(piTheta μ g hg hg_bdd x s) = _
    rw [integral_sub hind_int (integrable_const (1 / 2)), hind_eq, integral_const, probReal_univ,
      one_smul]
  have hfd_at := fun x ↦
    hasFDerivAt_integral_piTheta μ g hg hg_bdd x s hψ_meas.aestronglyMeasurable hψ_bdd
  have hnorm_fd : ∀ x, ‖fderiv ℝ (fun y ↦ ∫ a, ψ a ∂(piTheta μ g hg hg_bdd y s)) x‖ ≤ 1 / 2 := by
    intro x
    rw [(hfd_at x).fderiv]
    have hint_cf : Integrable (fun a ↦ ‖centeredFeature g (piTheta μ g hg hg_bdd x) s a‖)
        (piTheta μ g hg hg_bdd x s) :=
      Integrable.of_bound
        (measurable_centeredFeature_at g hg (piTheta μ g hg hg_bdd x) s).norm.aestronglyMeasurable 2
        (.of_forall fun a ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact norm_gradLogPiTheta_le μ g hg hg_bdd x s a)
    calc ‖∫ a, _ ∂(piTheta μ g hg hg_bdd x s)‖
        ≤ ∫ a, ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
            (centeredFeature g (piTheta μ g hg hg_bdd x) s a)).smulRight (ψ a)‖
            ∂(piTheta μ g hg hg_bdd x s) := norm_integral_le_integral_norm _
      _ ≤ ∫ a, (1 / 2 : ℝ) * ‖centeredFeature g (piTheta μ g hg hg_bdd x) s a‖
            ∂(piTheta μ g hg hg_bdd x s) :=
          integral_mono (integrable_smulRight_piTheta μ g hg hg_bdd x s hψ_meas.aestronglyMeasurable
            hψ_bdd).norm (hint_cf.const_mul (1 / 2)) fun a ↦ by
              rw [ContinuousLinearMap.norm_smulRight_apply, LinearIsometryEquiv.norm_map, mul_comm]
              exact mul_le_mul_of_nonneg_right (hψ_bdd a) (norm_nonneg _)
      _ = (1 / 2) * ∫ a, ‖centeredFeature g (piTheta μ g hg hg_bdd x) s a‖
            ∂(piTheta μ g hg hg_bdd x s) := integral_const_mul _ _
      _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left
          (integral_norm_centeredFeature_le_one g hg hg_bdd (piTheta μ g hg hg_bdd x) s)
          (by positivity)
      _ = 1 / 2 := mul_one _
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hfd_at x).differentiableAt) (fun x _ ↦ hnorm_fd x) (mem_univ θ) (mem_univ θ')
  rw [hdiff_eval θ', hdiff_eval θ, Real.norm_eq_abs,
    show ((piTheta μ g hg hg_bdd θ' s).real E - 1 / 2) -
      ((piTheta μ g hg hg_bdd θ s).real E - 1 / 2) =
      (piTheta μ g hg hg_bdd θ' s).real E - (piTheta μ g hg hg_bdd θ s).real E by ring] at hmvt
  linarith [le_abs_self ((piTheta μ g hg hg_bdd θ' s).real E - (piTheta μ g hg hg_bdd θ s).real E)]

/-- Paper-stated `2 * ‖θ' - θ‖` Lipschitz bound on `piTheta` (`ineq:Lip_pi`, `L1033–1035`). -/
theorem tvDist_piTheta_le_two_mul (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ' θ : EuclideanSpace ℝ (Fin p)) (s : S) :
    tvDist (piTheta μ g hg hg_bdd θ' s) (piTheta μ g hg hg_bdd θ s) ≤ 2 * ‖θ' - θ‖ :=
  (tvDist_piTheta_le μ g hg hg_bdd θ' θ s).trans (by linarith [norm_nonneg (θ' - θ)])

/-- Sharper parameter Lipschitz bound `γ * (1 - γ)⁻¹ * ‖θ' - θ‖` on the occupancy kernel. -/
theorem tvDist_occupancyKernel_piTheta_le_one_mul (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ' θ : EuclideanSpace ℝ (Fin p)) (s : S) :
    tvDist (occupancyKernel P γ (piTheta μ g hg hg_bdd θ') s)
      (occupancyKernel P γ (piTheta μ g hg hg_bdd θ) s) ≤ γ * (1 - γ)⁻¹ * ‖θ' - θ‖ :=
  tvDist_occupancyKernel_le P hγ₀ hγ₁ _ _ (tvDist_piTheta_le μ g hg hg_bdd θ' θ) s

/-- Parameter Lipschitz continuity of the occupancy kernel (`cor:app:mdp:Lip_occ`, `L1025–1047`). -/
theorem tvDist_occupancyKernel_piTheta_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ' θ : EuclideanSpace ℝ (Fin p)) (s : S) :
    tvDist (occupancyKernel P γ (piTheta μ g hg hg_bdd θ') s)
      (occupancyKernel P γ (piTheta μ g hg hg_bdd θ) s) ≤ 2 * γ * (1 - γ)⁻¹ * ‖θ' - θ‖ := by
  have h1 := tvDist_occupancyKernel_piTheta_le_one_mul P hγ₀ hγ₁ μ g hg hg_bdd θ' θ s
  have hnn : 0 ≤ γ * (1 - γ)⁻¹ * ‖θ' - θ‖ :=
    mul_nonneg (mul_nonneg hγ₀ (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))) (norm_nonneg _)
  linarith

/-- Sharper parameter Lipschitz bound `γ * (1 - γ)⁻¹ * ‖θ' - θ‖` on the occupancy measure. -/
theorem tvDist_occupancyMeasure_piTheta_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ' θ : EuclideanSpace ℝ (Fin p)) :
    tvDist (occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ'))
      (occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ)) ≤ γ * (1 - γ)⁻¹ * ‖θ' - θ‖ :=
  tvDist_occupancyMeasure_le P hγ₀ hγ₁ ρ _ _ (norm_nonneg _) (tvDist_piTheta_le μ g hg hg_bdd θ' θ)

end TVAndOccupancy

end Papers.arxiv_2605_24939

end
