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

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Core Definitions and APIs for Entropy-Regularized Log-Linear Policy Gradient

Core objects, canonical spaces, stochastic kernels, softmax and log-linear policies, occupancy
kernels/measures, entropy-regularized value and action-value functions, Fisher information and
uncentered feature covariance matrices, and `Q`-realizability for `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.softmaxPartition`, `softmaxDensity`, `logSoftmaxDensity`,
  `softmaxPolicy`: partition function, normalized density, bounded Borel log-density, and Markov
  kernel for softmax policies over a reference probability measure `μ`.
- `Papers.arxiv_2605_24939.featureScore`, `piTheta`, `logPiThetaDensity`, `paramBall`:
  log-linear feature parameterization and bounded log-density parameter balls `Θ_R`.
- `Papers.arxiv_2605_24939.policyTransition`, `occupancyKernel`, `occupancyMeasure`:
  controlled state transition kernel `P_π`, discounted occupancy kernel `d^π`, and initial-state
  occupancy measure `d_ρ^π`.
- `Papers.arxiv_2605_24939.valueFun`, `valueRho`, `qValueFun`, `valueFun_bellman`,
  `valueFun_eq_tsum`: entropy-regularized state value function, expected value under `ρ`,
  action-value function, Bellman equation, and discounted trajectory series.
- `Papers.arxiv_2605_24939.meanFeature`, `centeredFeature`, `fimAt`, `fimRho`, `featureCovAt`,
  `objGrad`, `QRealizability`: Fisher information matrix, uncentered feature second-moment matrix,
  policy gradient expression, and Assumption 1 (`Q^π_τ`-realizability).

## Source correspondence

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- Standing MDP setup (`L227–284`, `L574–631`): `softmaxPolicy`, `featureScore`, `piTheta`,
  `occupancyKernel`, `occupancyMeasure`, `valueFun`, `valueRho`, `qValueFun`.
- Assumption 1 (`\label{asp:app:mdp:Q_realisability}`, `L287–289`): `QRealizability`.
- Definition (`\label{def:app:mdp:FIM}`, `L956–963` & `L2356`): `fimAt`, `fimRho`,
  `featureCovAt`.

## Formalization Notes

None in this module; note that `‖g (s, a)‖ ≤ 1` pointwise is used as the feature bound
(implied by `∑ i, ‖g_i‖_{B_b}^2 ≤ 1` via `norm_le_one_of_sum_sq_supNorm_le_one`, and satisfied
directly by simplex features such as Bernstein polynomials).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2605_24939

/-! ### Helper Bounds for Feature Vectors -/

section FeatureHelpers

/-- Pointwise Euclidean norm bound `‖g (s, a)‖ ≤ 1` follows from the coordinate-wise supremum
squared norm sum bound `∑ i, ‖g_i‖^2 ≤ 1` in the problem setup. -/
theorem norm_le_one_of_sum_sq_supNorm_le_one {S A : Type*} {p : ℕ}
    [MeasurableSpace S] [MeasurableSpace A]
    (g : S × A → EuclideanSpace ℝ (Fin p))
    (gCoord : Fin p → BoundedBorelMap (S × A) ℝ)
    (hgCoord : ∀ i s a, gCoord i (s, a) = g (s, a) i)
    (hsum : (∑ i : Fin p, ‖gCoord i‖ ^ 2) ≤ 1) (s : S) (a : A) :
    ‖g (s, a)‖ ≤ 1 := by
  have hsq : ‖g (s, a)‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin p, ‖g (s, a) i‖ ^ 2
        = ∑ i : Fin p, ‖gCoord i (s, a)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hgCoord]
      _ ≤ ∑ i : Fin p, ‖gCoord i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : ‖gCoord i (s, a)‖ ≤ ‖gCoord i‖ :=
            BoundedBorelMap.norm_coe_le_norm (gCoord i) (s, a)
          exact sq_le_sq' (by linarith [norm_nonneg (gCoord i (s, a)), norm_nonneg (gCoord i)]) h1
      _ ≤ 1 := hsum
  nlinarith [norm_nonneg (g (s, a))]

end FeatureHelpers

/-! ### Softmax Policies and Log-Densities -/

section Softmax

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Partition function `Z_f(s) = ∫ exp (f (s, a)) ∂μ` of a bounded Borel log-weight `f`. -/
def softmaxPartition (μ : Measure A) (f : BoundedBorelMap (S × A) ℝ) (s : S) : ℝ :=
  ∫ a, Real.exp (f (s, a)) ∂μ

theorem softmaxPartition_def (μ : Measure A) (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    softmaxPartition μ f s = ∫ a, Real.exp (f (s, a)) ∂μ := by rfl

/-- Measurability of `s ↦ softmaxPartition μ f s` for any `[SFinite μ]`. -/
@[fun_prop]
theorem measurable_softmaxPartition (μ : Measure A) [SFinite μ]
    (f : BoundedBorelMap (S × A) ℝ) :
    Measurable (softmaxPartition μ f) := by
  change Measurable fun s ↦ ∫ a, Real.exp (f (s, a)) ∂μ
  have hsm : StronglyMeasurable (Function.uncurry fun s a ↦ Real.exp (f (s, a))) :=
    (Real.continuous_exp.measurable.comp f.measurable).stronglyMeasurable
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right hsm).measurable

/-- Exponential lower bound for `softmaxPartition μ f s` under a probability measure. -/
theorem exp_neg_norm_le_softmaxPartition (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    Real.exp (-‖f‖) ≤ softmaxPartition μ f s := by
  rw [softmaxPartition_def]
  have hint : Integrable (fun a ↦ Real.exp (f (s, a))) μ := by
    refine Integrable.of_bound ?_ (Real.exp ‖f‖) ?_
    · exact (Real.continuous_exp.measurable.comp
        (f.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · refine .of_forall fun a ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (f.norm_coe_le_norm (s, a)))
  calc Real.exp (-‖f‖) = ∫ _a : A, Real.exp (-‖f‖) ∂μ := by simp
    _ ≤ ∫ a, Real.exp (f (s, a)) ∂μ := by
        refine integral_mono (integrable_const _) hint fun a ↦ ?_
        exact Real.exp_le_exp.mpr (neg_le_of_abs_le (f.norm_coe_le_norm (s, a)))

/-- Exponential upper bound for `softmaxPartition μ f s` under a probability measure. -/
theorem softmaxPartition_le_exp_norm (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    softmaxPartition μ f s ≤ Real.exp ‖f‖ := by
  rw [softmaxPartition_def]
  have hint : Integrable (fun a ↦ Real.exp (f (s, a))) μ := by
    refine Integrable.of_bound ?_ (Real.exp ‖f‖) ?_
    · exact (Real.continuous_exp.measurable.comp
        (f.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · refine .of_forall fun a ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (f.norm_coe_le_norm (s, a)))
  calc ∫ a, Real.exp (f (s, a)) ∂μ ≤ ∫ _a : A, Real.exp ‖f‖ ∂μ := by
        refine integral_mono hint (integrable_const _) fun a ↦ ?_
        exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (f.norm_coe_le_norm (s, a)))
    _ = Real.exp ‖f‖ := by simp

theorem softmaxPartition_pos (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    0 < softmaxPartition μ f s :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_norm_le_softmaxPartition μ f s)

theorem abs_log_softmaxPartition_le (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    |Real.log (softmaxPartition μ f s)| ≤ ‖f‖ := by
  rw [abs_le]
  have hpos := softmaxPartition_pos μ f s
  refine ⟨?_, ?_⟩
  · have h1 := Real.log_le_log (Real.exp_pos _) (exp_neg_norm_le_softmaxPartition μ f s)
    rwa [Real.log_exp] at h1
  · have h2 := Real.log_le_log hpos (softmaxPartition_le_exp_norm μ f s)
    rwa [Real.log_exp] at h2

/-- Normalized softmax Radon-Nikodym density `dπ_f(·|s)/dμ(a) = exp(f(s,a)) / Z_f(s)`. -/
def softmaxDensity (μ : Measure A) (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) : ℝ :=
  (softmaxPartition μ f s)⁻¹ * Real.exp (f (s, a))

theorem softmaxDensity_def (μ : Measure A) (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    softmaxDensity μ f s a = (softmaxPartition μ f s)⁻¹ * Real.exp (f (s, a)) := by rfl

@[fun_prop]
theorem measurable_softmaxDensity (μ : Measure A) [SFinite μ]
    (f : BoundedBorelMap (S × A) ℝ) :
    Measurable (Function.uncurry (softmaxDensity μ f)) := by
  change Measurable fun sa : S × A ↦ (softmaxPartition μ f sa.1)⁻¹ * Real.exp (f sa)
  refine Measurable.mul ?_ (Real.continuous_exp.measurable.comp f.measurable)
  exact ((measurable_softmaxPartition μ f).comp measurable_fst).inv

theorem softmaxDensity_pos (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    0 < softmaxDensity μ f s a := by
  rw [softmaxDensity_def]
  exact mul_pos (inv_pos.mpr (softmaxPartition_pos μ f s)) (Real.exp_pos _)

theorem softmaxDensity_le_exp_two_norm (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    softmaxDensity μ f s a ≤ Real.exp (2 * ‖f‖) := by
  rw [softmaxDensity_def]
  have hpart : (softmaxPartition μ f s)⁻¹ ≤ Real.exp ‖f‖ := by
    have h1 := inv_anti₀ (Real.exp_pos (-‖f‖)) (exp_neg_norm_le_softmaxPartition μ f s)
    rwa [← Real.exp_neg, neg_neg] at h1
  have hexp : Real.exp (f (s, a)) ≤ Real.exp ‖f‖ :=
    Real.exp_le_exp.mpr (le_trans (le_abs_self _) (f.norm_coe_le_norm (s, a)))
  calc (softmaxPartition μ f s)⁻¹ * Real.exp (f (s, a))
      ≤ Real.exp ‖f‖ * Real.exp ‖f‖ :=
        mul_le_mul hpart hexp (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (2 * ‖f‖) := by rw [← Real.exp_add, two_mul]

theorem exp_neg_two_norm_le_softmaxDensity (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    Real.exp (-(2 * ‖f‖)) ≤ softmaxDensity μ f s a := by
  rw [softmaxDensity_def]
  have hpart : Real.exp (-‖f‖) ≤ (softmaxPartition μ f s)⁻¹ := by
    have h1 := inv_anti₀ (softmaxPartition_pos μ f s) (softmaxPartition_le_exp_norm μ f s)
    rwa [← Real.exp_neg] at h1
  have hexp : Real.exp (-‖f‖) ≤ Real.exp (f (s, a)) :=
    Real.exp_le_exp.mpr (neg_le_of_abs_le (f.norm_coe_le_norm (s, a)))
  calc Real.exp (-(2 * ‖f‖)) = Real.exp (-‖f‖) * Real.exp (-‖f‖) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ (softmaxPartition μ f s)⁻¹ * Real.exp (f (s, a)) :=
        mul_le_mul hpart hexp (Real.exp_pos _).le
          (inv_nonneg.mpr (softmaxPartition_pos μ f s).le)

theorem integrable_softmaxDensity (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    Integrable (softmaxDensity μ f s) μ := by
  refine Integrable.of_bound ?_ (Real.exp (2 * ‖f‖)) ?_
  · exact ((measurable_softmaxDensity μ f).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · refine .of_forall fun a ↦ ?_
    rw [Real.norm_of_nonneg (softmaxDensity_pos μ f s a).le]
    exact softmaxDensity_le_exp_two_norm μ f s a

theorem integral_softmaxDensity (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    ∫ a, softmaxDensity μ f s a ∂μ = 1 := by
  simp only [softmaxDensity_def, integral_const_mul]
  rw [← softmaxPartition_def]
  exact inv_mul_cancel₀ (softmaxPartition_pos μ f s).ne'

/-- Log-density `log (dπ_f(·|s)/dμ(a)) = f(s,a) - log Z_f(s)` as a bounded Borel map. -/
def logSoftmaxDensity (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) : BoundedBorelMap (S × A) ℝ :=
  BoundedBorelMap.ofFunction
    (fun sa ↦ f sa - Real.log (softmaxPartition μ f sa.1))
    (f.measurable.sub (Real.measurable_log.comp
      ((measurable_softmaxPartition μ f).comp measurable_fst)))
    ⟨2 * ‖f‖, mul_nonneg zero_le_two (norm_nonneg f), fun sa ↦ by
      rw [Real.norm_eq_abs]
      calc |f sa - Real.log (softmaxPartition μ f sa.1)|
          ≤ |f sa| + |Real.log (softmaxPartition μ f sa.1)| := abs_sub _ _
        _ ≤ ‖f‖ + ‖f‖ :=
            add_le_add (f.norm_coe_le_norm sa) (abs_log_softmaxPartition_le μ f sa.1)
        _ = 2 * ‖f‖ := (two_mul _).symm⟩

@[simp]
theorem logSoftmaxDensity_apply (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    logSoftmaxDensity μ f (s, a) = f (s, a) - Real.log (softmaxPartition μ f s) := by
  exact BoundedBorelMap.ofFunction_apply _ _ _ (s, a)

theorem norm_logSoftmaxDensity_le (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) :
    ‖logSoftmaxDensity μ f‖ ≤ 2 * ‖f‖ := by
  refine (BoundedBorelMap.norm_le (mul_nonneg zero_le_two (norm_nonneg f))).mpr fun ⟨s, a⟩ ↦ ?_
  rw [logSoftmaxDensity_apply, Real.norm_eq_abs]
  calc |f (s, a) - Real.log (softmaxPartition μ f s)|
      ≤ |f (s, a)| + |Real.log (softmaxPartition μ f s)| := abs_sub _ _
    _ ≤ ‖f‖ + ‖f‖ :=
        add_le_add (f.norm_coe_le_norm (s, a)) (abs_log_softmaxPartition_le μ f s)
    _ = 2 * ‖f‖ := (two_mul _).symm

theorem exp_logSoftmaxDensity_eq (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    Real.exp (logSoftmaxDensity μ f (s, a)) = softmaxDensity μ f s a := by
  rw [logSoftmaxDensity_apply, Real.exp_sub, softmaxDensity_def,
    Real.exp_log (softmaxPartition_pos μ f s), mul_comm, div_eq_mul_inv]

theorem log_softmaxDensity_eq (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    Real.log (softmaxDensity μ f s a) = logSoftmaxDensity μ f (s, a) := by
  rw [← exp_logSoftmaxDensity_eq, Real.log_exp]

/-- Softmax stochastic policy kernel `π_f(da|s) = softmaxDensity μ f s a ⋅ μ(da)`. -/
def softmaxPolicy (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) : Kernel S A :=
  Kernel.withDensity (Kernel.const S μ) (fun s a ↦ ENNReal.ofReal (softmaxDensity μ f s a))

theorem softmaxPolicy_def (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) :
    softmaxPolicy μ f =
      Kernel.withDensity (Kernel.const S μ)
        (fun s a ↦ ENNReal.ofReal (softmaxDensity μ f s a)) := by
  rfl

theorem softmaxPolicy_apply (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    softmaxPolicy μ f s = μ.withDensity (fun a ↦ ENNReal.ofReal (softmaxDensity μ f s a)) := by
  rw [softmaxPolicy_def]
  have hm : Measurable (Function.uncurry fun s a ↦ ENNReal.ofReal (softmaxDensity μ f s a)) :=
    ENNReal.measurable_ofReal.comp (measurable_softmaxDensity μ f)
  rw [Kernel.withDensity_apply _ hm, Kernel.const_apply]

instance instIsMarkovKernelSoftmaxPolicy (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) :
    IsMarkovKernel (softmaxPolicy μ f) where
  isProbabilityMeasure s := by
    constructor
    rw [softmaxPolicy_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h1 := ofReal_integral_eq_lintegral_ofReal (integrable_softmaxDensity μ f s)
      (.of_forall fun a ↦ (softmaxDensity_pos μ f s a).le)
    rw [← h1, integral_softmaxDensity μ f s, ENNReal.ofReal_one]

theorem softmaxPolicy_ac_mu (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    softmaxPolicy μ f s ≪ μ := by
  rw [softmaxPolicy_apply]
  exact withDensity_absolutelyContinuous _ _

theorem mu_ac_softmaxPolicy (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    μ ≪ softmaxPolicy μ f s := by
  rw [softmaxPolicy_apply]
  refine Measure.AbsolutelyContinuous.mk fun E hE h0 ↦ ?_
  rw [withDensity_apply _ hE] at h0
  have hm : Measurable (fun a ↦ ENNReal.ofReal (softmaxDensity μ f s a)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_softmaxDensity μ f).comp (measurable_const.prodMk measurable_id))
  have h_ae := (setLIntegral_eq_zero_iff' hE hm.aemeasurable).mp h0
  have hsub : E ⊆ {a | ¬ (a ∈ E → ENNReal.ofReal (softmaxDensity μ f s a) = 0)} := by
    intro a ha h_imp
    exact (ENNReal.ofReal_pos.mpr (softmaxDensity_pos μ f s a)).ne' (h_imp ha)
  exact measure_mono_null hsub h_ae

theorem rnDeriv_softmaxPolicy_mu (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    (softmaxPolicy μ f s).rnDeriv μ =ᵐ[μ] fun a ↦ ENNReal.ofReal (softmaxDensity μ f s a) := by
  rw [softmaxPolicy_apply]
  exact Measure.rnDeriv_withDensity μ (ENNReal.measurable_ofReal.comp
    ((measurable_softmaxDensity μ f).comp (measurable_const.prodMk measurable_id)))

theorem integral_softmaxPolicy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) (s : S)
    (φ : A → E) :
    ∫ a, φ a ∂(softmaxPolicy μ f s) = ∫ a, softmaxDensity μ f s a • φ a ∂μ := by
  rw [softmaxPolicy_apply]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (softmaxDensity_pos μ f s a).le]
  · exact ENNReal.measurable_ofReal.comp
      ((measurable_softmaxDensity μ f).comp (measurable_const.prodMk measurable_id))
  · exact .of_forall fun _ ↦ ENNReal.ofReal_lt_top

theorem integrable_softmaxPolicy_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) (s : S)
    {φ : A → E} :
    Integrable φ (softmaxPolicy μ f s) ↔
      Integrable (fun a ↦ softmaxDensity μ f s a • φ a) μ := by
  rw [softmaxPolicy_apply]
  let w : A → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (softmaxDensity μ f s a)
  have hwm : Measurable w :=
    ENNReal.measurable_ofReal.comp
      ((measurable_softmaxDensity μ f).comp (measurable_const.prodMk measurable_id))
  change Integrable φ (μ.withDensity w) ↔ Integrable (fun a ↦ softmaxDensity μ f s a • φ a) μ
  rw [MeasureTheory.integrable_withDensity_iff_integrable_smul' hwm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ⟨fun h ↦ h.congr (.of_forall fun a ↦ ?_), fun h ↦ h.congr (.of_forall fun a ↦ ?_)⟩
  · dsimp only [w]
    rw [ENNReal.toReal_ofReal (softmaxDensity_pos μ f s a).le]
  · dsimp only [w]
    rw [ENNReal.toReal_ofReal (softmaxDensity_pos μ f s a).le]

theorem llr_softmaxPolicy_mu (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    llr (softmaxPolicy μ f s) μ =ᵐ[μ] fun a ↦ logSoftmaxDensity μ f (s, a) := by
  have h1 := rnDeriv_softmaxPolicy_mu μ f s
  filter_upwards [h1] with a ha
  change Real.log (((softmaxPolicy μ f s).rnDeriv μ a).toReal) = logSoftmaxDensity μ f (s, a)
  rw [ha, ENNReal.toReal_ofReal (softmaxDensity_pos μ f s a).le, log_softmaxDensity_eq]

theorem llr_softmaxPolicy_softmaxPolicy (μ : Measure A) [IsProbabilityMeasure μ]
    (f h : BoundedBorelMap (S × A) ℝ) (s : S) :
    llr (softmaxPolicy μ f s) (softmaxPolicy μ h s) =ᵐ[μ]
      fun a ↦ logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ h (s, a) := by
  have h1 : (softmaxPolicy μ f s).rnDeriv (softmaxPolicy μ h s) =ᵐ[μ]
      fun a ↦ ENNReal.ofReal (softmaxDensity μ f s a / softmaxDensity μ h s a) := by
    let w : A → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (softmaxDensity μ h s a)
    have hwm : Measurable w :=
      ENNReal.measurable_ofReal.comp
        ((measurable_softmaxDensity μ h).comp (measurable_const.prodMk measurable_id))
    have hr := Measure.rnDeriv_withDensity_right (softmaxPolicy μ f s) μ hwm.aemeasurable
      (.of_forall fun a ↦ (ENNReal.ofReal_pos.mpr (softmaxDensity_pos μ h s a)).ne')
      (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
    have hEq : μ.withDensity w = softmaxPolicy μ h s := (softmaxPolicy_apply μ h s).symm
    rw [hEq] at hr
    filter_upwards [hr, rnDeriv_softmaxPolicy_mu μ f s] with a ha1 ha2
    dsimp only [w] at ha1
    rw [ha1, ha2, div_eq_mul_inv, ENNReal.ofReal_mul (softmaxDensity_pos μ f s a).le,
      ENNReal.ofReal_inv_of_pos (softmaxDensity_pos μ h s a), mul_comm]
  filter_upwards [h1] with a ha
  change Real.log (((softmaxPolicy μ f s).rnDeriv (softmaxPolicy μ h s) a).toReal) =
    logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ h (s, a)
  rw [ha, ENNReal.toReal_ofReal
    (div_pos (softmaxDensity_pos μ f s a) (softmaxDensity_pos μ h s a)).le,
    Real.log_div (softmaxDensity_pos μ f s a).ne' (softmaxDensity_pos μ h s a).ne',
    log_softmaxDensity_eq, log_softmaxDensity_eq]

theorem klDiv_softmaxPolicy_mu_ne_top (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    klDiv (softmaxPolicy μ f s) μ ≠ ∞ := by
  refine klDiv_ne_top (softmaxPolicy_ac_mu μ f s) ?_
  have h_ae : llr (softmaxPolicy μ f s) μ =ᵐ[softmaxPolicy μ f s]
      fun a ↦ logSoftmaxDensity μ f (s, a) :=
    (softmaxPolicy_ac_mu μ f s).ae_le (llr_softmaxPolicy_mu μ f s)
  refine Integrable.congr ?_ h_ae.symm
  have hint := (BoundedBorelMap.compL (fun a ↦ (s, a))
    (measurable_const.prodMk measurable_id) (logSoftmaxDensity μ f)).integrable
    (softmaxPolicy μ f s)
  exact hint.congr (.of_forall fun a ↦ BoundedBorelMap.compL_apply _ _ _ a)

theorem toReal_klDiv_softmaxPolicy_mu (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    (klDiv (softmaxPolicy μ f s) μ).toReal =
      ∫ a, logSoftmaxDensity μ f (s, a) ∂(softmaxPolicy μ f s) := by
  rw [toReal_klDiv_of_measure_eq (softmaxPolicy_ac_mu μ f s) (by simp)]
  refine integral_congr_ae ?_
  exact (softmaxPolicy_ac_mu μ f s).ae_le (llr_softmaxPolicy_mu μ f s)

theorem klDiv_softmaxPolicy_softmaxPolicy_ne_top (μ : Measure A) [IsProbabilityMeasure μ]
    (f h : BoundedBorelMap (S × A) ℝ) (s : S) :
    klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s) ≠ ∞ := by
  have hac : softmaxPolicy μ f s ≪ softmaxPolicy μ h s :=
    (softmaxPolicy_ac_mu μ f s).trans (mu_ac_softmaxPolicy μ h s)
  refine klDiv_ne_top hac ?_
  have h_ae : llr (softmaxPolicy μ f s) (softmaxPolicy μ h s) =ᵐ[softmaxPolicy μ f s]
      fun a ↦ logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ h (s, a) :=
    (softmaxPolicy_ac_mu μ f s).ae_le (llr_softmaxPolicy_softmaxPolicy μ f h s)
  refine Integrable.congr ?_ h_ae.symm
  have hint := (BoundedBorelMap.compL (fun a ↦ (s, a))
    (measurable_const.prodMk measurable_id)
    (logSoftmaxDensity μ f - logSoftmaxDensity μ h)).integrable (softmaxPolicy μ f s)
  exact hint.congr (.of_forall fun a ↦ by
    rw [BoundedBorelMap.compL_apply, BoundedBorelMap.sub_apply])

theorem toReal_klDiv_softmaxPolicy_softmaxPolicy (μ : Measure A) [IsProbabilityMeasure μ]
    (f h : BoundedBorelMap (S × A) ℝ) (s : S) :
    (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal =
      ∫ a, (logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ h (s, a))
        ∂(softmaxPolicy μ f s) := by
  have hac : softmaxPolicy μ f s ≪ softmaxPolicy μ h s :=
    (softmaxPolicy_ac_mu μ f s).trans (mu_ac_softmaxPolicy μ h s)
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  refine integral_congr_ae ?_
  exact (softmaxPolicy_ac_mu μ f s).ae_le (llr_softmaxPolicy_softmaxPolicy μ f h s)

end Softmax

/-! ### Log-Linear Parametrization -/

section LogLinear

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Linear feature inner product `(s, a) ↦ ⟪θ, g (s, a)⟫_ℝ` as a bounded Borel map. -/
def featureScore (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    BoundedBorelMap (S × A) ℝ :=
  BoundedBorelMap.ofFunction
    (fun sa ↦ ⟪θ, g sa⟫_ℝ)
    ((continuous_const.inner continuous_id).measurable.comp hg)
    ⟨‖θ‖, norm_nonneg θ, fun sa ↦ by
      rw [Real.norm_eq_abs]
      calc |⟪θ, g sa⟫_ℝ| ≤ ‖θ‖ * ‖g sa‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖θ‖ * 1 := mul_le_mul_of_nonneg_left (hg_bdd sa.1 sa.2) (norm_nonneg θ)
        _ = ‖θ‖ := mul_one _⟩

@[simp]
theorem featureScore_apply (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    featureScore g hg hg_bdd θ (s, a) = ⟪θ, g (s, a)⟫_ℝ := by
  exact BoundedBorelMap.ofFunction_apply _ _ _ (s, a)

theorem norm_featureScore_le (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    ‖featureScore g hg hg_bdd θ‖ ≤ ‖θ‖ := by
  refine (BoundedBorelMap.norm_le (norm_nonneg θ)).mpr fun ⟨s, a⟩ ↦ ?_
  rw [featureScore_apply, Real.norm_eq_abs]
  calc |⟪θ, g (s, a)⟫_ℝ| ≤ ‖θ‖ * ‖g (s, a)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖θ‖ * 1 := mul_le_mul_of_nonneg_left (hg_bdd s a) (norm_nonneg θ)
    _ = ‖θ‖ := mul_one _

/-- Log-linear softmax policy kernel `π_θ`. -/
def piTheta (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) : Kernel S A :=
  softmaxPolicy μ (featureScore g hg hg_bdd θ)

theorem piTheta_def (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    piTheta μ g hg hg_bdd θ = softmaxPolicy μ (featureScore g hg hg_bdd θ) := by rfl

instance instIsMarkovKernelPiTheta (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    IsMarkovKernel (piTheta μ g hg hg_bdd θ) := by
  rw [piTheta_def]
  infer_instance

/-- Log-density `log (dπ_θ(·|s)/dμ(a))` as a bounded Borel map on `S × A`. -/
def logPiThetaDensity (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    BoundedBorelMap (S × A) ℝ :=
  logSoftmaxDensity μ (featureScore g hg hg_bdd θ)

theorem logPiThetaDensity_def (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    logPiThetaDensity μ g hg hg_bdd θ = logSoftmaxDensity μ (featureScore g hg hg_bdd θ) := by rfl

@[simp]
theorem logPiThetaDensity_apply (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    logPiThetaDensity μ g hg hg_bdd θ (s, a) =
      ⟪θ, g (s, a)⟫_ℝ - Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ) s) := by
  rw [logPiThetaDensity_def, logSoftmaxDensity_apply, featureScore_apply]

theorem norm_logPiThetaDensity_le (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    ‖logPiThetaDensity μ g hg hg_bdd θ‖ ≤ 2 * ‖θ‖ :=
  (norm_logSoftmaxDensity_le μ (featureScore g hg hg_bdd θ)).trans
    (mul_le_mul_of_nonneg_left (norm_featureScore_le g hg hg_bdd θ) zero_le_two)

/-- Sublevel parameter set `Θ_R = {θ : ‖log(dπ_θ/dμ)‖_{B_b(S×A)} ≤ R}`. -/
def paramBall (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (R : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {θ | ‖logPiThetaDensity μ g hg hg_bdd θ‖ ≤ R}

theorem mem_paramBall_iff (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (R : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    θ ∈ paramBall μ g hg hg_bdd R ↔ ‖logPiThetaDensity μ g hg hg_bdd θ‖ ≤ R := by rfl

end LogLinear

/-! ### Controlled Transition Kernel, Occupancy Kernel & Occupancy Measure -/

section Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- State transition kernel `P_π(ds'|s) = ∫ P(ds'|s,a) π(da|s)` induced by a policy `π`. -/
def policyTransition (P : Kernel (S × A) S) (π : Kernel S A) : Kernel S S :=
  P ∘ₖ (Kernel.id ×ₖ π)

theorem policyTransition_def (P : Kernel (S × A) S) (π : Kernel S A) :
    policyTransition P π = P ∘ₖ (Kernel.id ×ₖ π) := by rfl

instance instIsMarkovKernelPolicyTransition (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π : Kernel S A) [IsMarkovKernel π] :
    IsMarkovKernel (policyTransition P π) := by
  rw [policyTransition_def]
  infer_instance

theorem integral_policyTransition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Kernel (S × A) S) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) {φ : S → E} (hφ : Integrable φ (policyTransition P π s)) :
    ∫ s', φ s' ∂(policyTransition P π s) = ∫ a, ∫ s', φ s' ∂P (s, a) ∂π s := by
  rw [policyTransition_def] at hφ ⊢
  rw [Kernel.integral_comp hφ]
  have h1 : Integrable (fun sa : S × A ↦ ∫ s', φ s' ∂P sa) ((Kernel.id ×ₖ π) s) :=
    hφ.integral_comp
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod] at h1 ⊢
  exact MeasureTheory.integral_map (by fun_prop : Measurable (Prod.mk s)).aemeasurable
    h1.aestronglyMeasurable

private theorem isMarkovKernel_pow (κ : Kernel S S) [IsMarkovKernel κ] :
    ∀ t : ℕ, IsMarkovKernel (κ ^ t)
  | 0 => by
    have h0 : κ ^ 0 = Kernel.id := _root_.pow_zero κ
    rw [h0]
    infer_instance
  | t + 1 => by
    have : IsMarkovKernel (κ ^ t) := isMarkovKernel_pow κ t
    have h1 : κ ^ (t + 1) = (κ ^ t) ∘ₖ κ := _root_.pow_succ κ t
    rw [h1]
    infer_instance

theorem isMarkovKernel_policyTransition_pow (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π : Kernel S A) [IsMarkovKernel π] (t : ℕ) :
    IsMarkovKernel (policyTransition P π ^ t) :=
  isMarkovKernel_pow (policyTransition P π) t

/-- Discounted occupancy kernel `d^π(ds'|s) = (1 - γ) ∑_{t ≥ 0} γ^t P_π^t(ds'|s)`. -/
def occupancyKernel (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π] : Kernel S S :=
  Kernel.sum (fun t : ℕ ↦
    have : IsMarkovKernel (policyTransition P π ^ t) :=
      isMarkovKernel_policyTransition_pow P π t
    (policyTransition P π ^ t).withDensity (fun _ _ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t)))

theorem occupancyKernel_def (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π] :
    occupancyKernel P γ π =
      Kernel.sum (fun t : ℕ ↦
        have : IsMarkovKernel (policyTransition P π ^ t) :=
          isMarkovKernel_policyTransition_pow P π t
        (policyTransition P π ^ t).withDensity (fun _ _ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t))) := by
  rfl

theorem occupancyKernel_apply' (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π] (s : S) {E : Set S} (hE : MeasurableSet E) :
    occupancyKernel P γ π s E =
      ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) * (policyTransition P π ^ t) s E := by
  rw [occupancyKernel_def, Kernel.sum_apply' _ _ hE]
  refine tsum_congr fun t ↦ ?_
  have : IsMarkovKernel (policyTransition P π ^ t) :=
    isMarkovKernel_policyTransition_pow P π t
  rw [Kernel.withDensity_apply' _ measurable_const s E, setLIntegral_const]

theorem isMarkovKernel_occupancyKernel (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Kernel S A) [IsMarkovKernel π] :
    IsMarkovKernel (occupancyKernel P γ π) where
  isProbabilityMeasure s := by
    constructor
    rw [occupancyKernel_apply' P γ π s MeasurableSet.univ]
    have hsum : Summable (fun t : ℕ ↦ (1 - γ) * γ ^ t) :=
      (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (1 - γ)
    have hnonneg : ∀ t : ℕ, 0 ≤ (1 - γ) * γ ^ t := fun t ↦
      mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ t)
    have htsum : (∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) *
        (policyTransition P π ^ t) s Set.univ) =
        ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) := by
      refine tsum_congr fun t ↦ ?_
      have : IsMarkovKernel (policyTransition P π ^ t) :=
        isMarkovKernel_policyTransition_pow P π t
      rw [measure_univ, mul_one]
    rw [htsum, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum, tsum_mul_left,
      tsum_geometric_of_lt_one hγ₀ hγ₁, mul_inv_cancel₀ (sub_pos.mpr hγ₁).ne', ENNReal.ofReal_one]

/-- Integral of a bounded Borel function against `occupancyKernel` equals the discounted series. -/
theorem integral_occupancyKernel (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Kernel S A) [IsMarkovKernel π] (s : S)
    (φ : BoundedBorelMap S ℝ) :
    ∫ s', φ s' ∂(occupancyKernel P γ π s) =
      (1 - γ) * ∑' t : ℕ, γ ^ t * ∫ s', φ s' ∂((policyTransition P π ^ t) s) := by
  let κs : ℕ → Kernel S S := fun t ↦
    have : IsMarkovKernel (policyTransition P π ^ t) :=
      isMarkovKernel_policyTransition_pow P π t
    (policyTransition P π ^ t).withDensity (fun _ _ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t))
  have hsum_terms : ∀ t : ℕ,
      (∫⁻ s', ENNReal.ofReal ‖φ s'‖ ∂(κs t s)) ≤
        ENNReal.ofReal ((1 - γ) * γ ^ t * ‖φ‖) := by
    intro t
    have : IsMarkovKernel (policyTransition P π ^ t) :=
      isMarkovKernel_policyTransition_pow P π t
    dsimp only [κs]
    rw [Kernel.withDensity_apply _ measurable_const,
      lintegral_withDensity_eq_lintegral_mul _ measurable_const (by fun_prop)]
    calc ∫⁻ s', ENNReal.ofReal ((1 - γ) * γ ^ t) * ENNReal.ofReal ‖φ s'‖
          ∂((policyTransition P π ^ t) s)
        ≤ ∫⁻ _s', ENNReal.ofReal ((1 - γ) * γ ^ t * ‖φ‖) ∂((policyTransition P π ^ t) s) := by
          refine lintegral_mono fun s' ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ t))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm s')
            (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ t)))
      _ = ENNReal.ofReal ((1 - γ) * γ ^ t * ‖φ‖) := by simp
  have hsummable_real : Summable (fun t : ℕ ↦ (1 - γ) * γ ^ t * ‖φ‖) :=
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (1 - γ)).mul_right ‖φ‖
  have hint_t : ∀ t : ℕ, Integrable φ (κs t s) := by
    intro t
    have : IsMarkovKernel (policyTransition P π ^ t) :=
      isMarkovKernel_policyTransition_pow P π t
    have : IsFiniteMeasure (κs t s) := by
      constructor
      dsimp only [κs]
      rw [Kernel.withDensity_apply' _ measurable_const s Set.univ, setLIntegral_const,
        measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    exact φ.integrable (κs t s)
  have hsum_norm : Summable (fun t : ℕ ↦ ∫ s', ‖φ s'‖ ∂(κs t s)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) hsummable_real
    have : IsMarkovKernel (policyTransition P π ^ t) :=
      isMarkovKernel_policyTransition_pow P π t
    dsimp only [κs]
    rw [Kernel.withDensity_apply _ measurable_const,
      integral_withDensity_eq_integral_toReal_smul measurable_const
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ t)),
      smul_eq_mul, integral_const_mul]
    calc (1 - γ) * γ ^ t * ∫ s', ‖φ s'‖ ∂((policyTransition P π ^ t) s)
        ≤ (1 - γ) * γ ^ t * ∫ _s' : S, ‖φ‖ ∂((policyTransition P π ^ t) s) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ t))
          exact integral_mono (φ.integrable _).norm (integrable_const _) fun s' ↦
            φ.norm_coe_le_norm s'
      _ = (1 - γ) * γ ^ t * ‖φ‖ := by simp
  have hint_sum : Integrable φ (Measure.sum fun t ↦ κs t s) :=
    MeasureTheory.integrable_sum_measure hint_t hsum_norm
  rw [occupancyKernel_def]
  change ∫ s', φ s' ∂(Kernel.sum κs s) = _
  rw [Kernel.sum_apply, MeasureTheory.integral_sum_measure hint_sum]
  have hterm : ∀ t : ℕ, ∫ s', φ s' ∂(κs t s) =
      (1 - γ) * (γ ^ t * ∫ s', φ s' ∂((policyTransition P π ^ t) s)) := by
    intro t
    have : IsMarkovKernel (policyTransition P π ^ t) :=
      isMarkovKernel_policyTransition_pow P π t
    dsimp only [κs]
    rw [Kernel.withDensity_apply _ measurable_const, integral_withDensity_eq_integral_toReal_smul
      measurable_const (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ t)),
      smul_eq_mul, integral_const_mul, mul_assoc]
  simp only [hterm, tsum_mul_left]

/-- Occupancy measure `d_ρ^π = ρ.bind d^π` for an initial distribution `ρ`. -/
def occupancyMeasure (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ) (ρ : Measure S)
    (π : Kernel S A) [IsMarkovKernel π] : Measure S :=
  ρ.bind (occupancyKernel P γ π)

theorem occupancyMeasure_def (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ) (ρ : Measure S)
    (π : Kernel S A) [IsMarkovKernel π] :
    occupancyMeasure P γ ρ π = ρ.bind (occupancyKernel P γ π) := by rfl

theorem isProbabilityMeasure_occupancyMeasure (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : Kernel S A) [IsMarkovKernel π] :
    IsProbabilityMeasure (occupancyMeasure P γ ρ π) := by
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π
  rw [occupancyMeasure_def]
  exact MeasureTheory.isProbabilityMeasure_bind (occupancyKernel P γ π).aemeasurable
    (.of_forall fun _ ↦ inferInstance)

theorem integral_occupancyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : Measure S) (π : Kernel S A) [IsMarkovKernel π]
    {φ : S → E} (hφ : Integrable φ (occupancyMeasure P γ ρ π)) :
    ∫ s, φ s ∂(occupancyMeasure P γ ρ π) =
      ∫ s₀, ∫ s, φ s ∂(occupancyKernel P γ π s₀) ∂ρ := by
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π
  rw [occupancyMeasure_def] at hφ ⊢
  exact Measure.integral_bind (occupancyKernel P γ π).aemeasurable hφ

/-- Lower bound `((1 - γ) • ρ) E ≤ d_ρ^π E` from the zeroth term of the occupancy series. -/
theorem one_sub_mul_le_occupancyMeasure (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S) (π : Kernel S A) [IsMarkovKernel π]
    {E : Set S} (hE : MeasurableSet E) :
    ENNReal.ofReal (1 - γ) * ρ E ≤ occupancyMeasure P γ ρ π E := by
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π
  rw [occupancyMeasure_def, Measure.bind_apply hE (occupancyKernel P γ π).aemeasurable]
  calc ENNReal.ofReal (1 - γ) * ρ E
      = ∫⁻ s₀ : S, E.indicator (fun _ ↦ ENNReal.ofReal (1 - γ)) s₀ ∂ρ := by
        rw [lintegral_indicator hE, setLIntegral_const]
    _ = ∫⁻ s₀ : S, ENNReal.ofReal (1 - γ) * Measure.dirac s₀ E ∂ρ := by
        refine lintegral_congr fun s₀ ↦ ?_
        rw [Measure.dirac_apply' _ hE]
        by_cases hs : s₀ ∈ E <;> simp [hs]
    _ ≤ ∫⁻ s₀ : S, occupancyKernel P γ π s₀ E ∂ρ := by
        refine lintegral_mono fun s₀ ↦ ?_
        rw [occupancyKernel_apply' P γ π s₀ hE]
        have h0 := le_tsum (f := fun t : ℕ ↦
          ENNReal.ofReal ((1 - γ) * γ ^ t) * (policyTransition P π ^ t) s₀ E) 0
        have h1 : (1 : Kernel S S) s₀ = Measure.dirac s₀ := Kernel.id_apply s₀
        simpa [pow_zero, h1] using h0

end Occupancy

/-! ### Value Function, Action-Value Function, and Bellman Equation -/

section ValueAndQ

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- One-step expected cost plus entropy regularization under `π_f`:
`s ↦ ∫ a, (c (s, a) + τ * log (dπ_f(a|s)/dμ)) ∂π_f(s)`. -/
def policyExpectedStepCost (c : BoundedBorelMap (S × A) ℝ) (τ : ℝ) (μ : Measure A)
    [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction
    (fun s ↦ ∫ a, (c (s, a) + τ * logSoftmaxDensity μ f (s, a)) ∂(softmaxPolicy μ f s))
    (by
      have h_eq : (fun s ↦ ∫ a, (c (s, a) + τ * logSoftmaxDensity μ f (s, a))
          ∂(softmaxPolicy μ f s)) =
          fun s ↦ ∫ a, softmaxDensity μ f s a *
            (c (s, a) + τ * logSoftmaxDensity μ f (s, a)) ∂μ := by
        ext s
        exact integral_softmaxPolicy μ f s _
      rw [h_eq]
      have hsm : StronglyMeasurable (Function.uncurry fun s a ↦
          softmaxDensity μ f s a * (c (s, a) + τ * logSoftmaxDensity μ f (s, a))) :=
        ((measurable_softmaxDensity μ f).mul
          (c.measurable.add ((logSoftmaxDensity μ f).measurable.const_mul τ))).stronglyMeasurable
      exact (MeasureTheory.StronglyMeasurable.integral_prod_right hsm).measurable)
    ⟨‖c‖ + |τ| * ‖logSoftmaxDensity μ f‖,
      add_nonneg (norm_nonneg c) (mul_nonneg (abs_nonneg τ) (norm_nonneg _)), fun s ↦ by
      rw [Real.norm_eq_abs]
      have hint : Integrable (fun a ↦ c (s, a) + τ * logSoftmaxDensity μ f (s, a))
          (softmaxPolicy μ f s) := by
        have h1 := (BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
          (c + τ • logSoftmaxDensity μ f)).integrable (softmaxPolicy μ f s)
        exact h1.congr (.of_forall fun a ↦ by
          rw [BoundedBorelMap.compL_apply, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
            smul_eq_mul])
      calc |∫ a, (c (s, a) + τ * logSoftmaxDensity μ f (s, a)) ∂(softmaxPolicy μ f s)|
          ≤ ∫ a, |c (s, a) + τ * logSoftmaxDensity μ f (s, a)| ∂(softmaxPolicy μ f s) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _a : A, (‖c‖ + |τ| * ‖logSoftmaxDensity μ f‖) ∂(softmaxPolicy μ f s) := by
            refine integral_mono hint.abs (integrable_const _) fun a ↦ ?_
            calc |c (s, a) + τ * logSoftmaxDensity μ f (s, a)|
                ≤ |c (s, a)| + |τ * logSoftmaxDensity μ f (s, a)| := abs_add_le _ _
              _ = |c (s, a)| + |τ| * |logSoftmaxDensity μ f (s, a)| := by rw [abs_mul]
              _ ≤ ‖c‖ + |τ| * ‖logSoftmaxDensity μ f‖ :=
                  add_le_add (c.norm_coe_le_norm (s, a)) (mul_le_mul_of_nonneg_left
                    ((logSoftmaxDensity μ f).norm_coe_le_norm (s, a)) (abs_nonneg τ))
        _ = ‖c‖ + |τ| * ‖logSoftmaxDensity μ f‖ := by simp⟩

@[simp]
theorem policyExpectedStepCost_apply (c : BoundedBorelMap (S × A) ℝ) (τ : ℝ) (μ : Measure A)
    [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    policyExpectedStepCost c τ μ f s =
      ∫ a, (c (s, a) + τ * logSoftmaxDensity μ f (s, a)) ∂(softmaxPolicy μ f s) := by
  exact BoundedBorelMap.ofFunction_apply _ _ _ s

/-- Entropy-regularized value function `V_τ^{π_f}` as a bounded Borel map on `S`. -/
def valueFun (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) :
    BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction
    (fun s ↦ (1 - γ)⁻¹ * ∫ s', policyExpectedStepCost c τ μ f s'
      ∂(occupancyKernel P γ (softmaxPolicy μ f) s))
    (by
      have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ (softmaxPolicy μ f)
      have hm : Measurable (fun s ↦ ∫ s', policyExpectedStepCost c τ μ f s'
          ∂(occupancyKernel P γ (softmaxPolicy μ f) s)) :=
        (MeasureTheory.StronglyMeasurable.integral_kernel
          (policyExpectedStepCost c τ μ f).measurable.stronglyMeasurable).measurable
      exact hm.const_mul _)
    ⟨(1 - γ)⁻¹ * ‖policyExpectedStepCost c τ μ f‖,
      mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le)) (norm_nonneg _), fun s ↦ by
      have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ (softmaxPolicy μ f)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))
      calc |∫ s', policyExpectedStepCost c τ μ f s'
              ∂(occupancyKernel P γ (softmaxPolicy μ f) s)|
          ≤ ∫ s', |policyExpectedStepCost c τ μ f s'|
              ∂(occupancyKernel P γ (softmaxPolicy μ f) s) := abs_integral_le_integral_abs
        _ ≤ ∫ _s' : S, ‖policyExpectedStepCost c τ μ f‖
              ∂(occupancyKernel P γ (softmaxPolicy μ f) s) :=
            integral_mono ((policyExpectedStepCost c τ μ f).integrable _).abs (integrable_const _)
              fun s' ↦ (policyExpectedStepCost c τ μ f).norm_coe_le_norm s'
        _ = ‖policyExpectedStepCost c τ μ f‖ := by simp⟩

@[simp]
theorem valueFun_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    valueFun P c γ τ hγ₀ hγ₁ μ f s =
      (1 - γ)⁻¹ * ∫ s', policyExpectedStepCost c τ μ f s'
        ∂(occupancyKernel P γ (softmaxPolicy μ f) s) := by
  exact BoundedBorelMap.ofFunction_apply _ _ _ s

/-- Value function expressed as the discounted infinite-horizon trajectory series. -/
theorem valueFun_eq_tsum (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    valueFun P c γ τ hγ₀ hγ₁ μ f s =
      ∑' t : ℕ, γ ^ t * ∫ s', policyExpectedStepCost c τ μ f s'
        ∂((policyTransition P (softmaxPolicy μ f) ^ t) s) := by
  rw [valueFun_apply, integral_occupancyKernel P hγ₀ hγ₁ (softmaxPolicy μ f) s]
  rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hγ₁).ne', one_mul]

/-- On-policy Bellman equation for `V_τ^{π_f}`. -/
theorem valueFun_bellman (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    valueFun P c γ τ hγ₀ hγ₁ μ f s =
      ∫ a, (c (s, a) + τ * logSoftmaxDensity μ f (s, a) +
        γ * ∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P (s, a)) ∂(softmaxPolicy μ f s) := by
  let ψ := policyExpectedStepCost c τ μ f
  let κ := policyTransition P (softmaxPolicy μ f)
  have hsumm : ∀ s₀, Summable (fun t : ℕ ↦ γ ^ t * ∫ s', ψ s' ∂((κ ^ t) s₀)) := by
    intro s₀
    refine Summable.of_norm_bounded (g := fun t : ℕ ↦ γ ^ t * ‖ψ‖)
      ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖ψ‖) fun t ↦ ?_
    have := isMarkovKernel_policyTransition_pow P (softmaxPolicy μ f) t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ t)
    calc |∫ s', ψ s' ∂((κ ^ t) s₀)|
        ≤ ∫ s', |ψ s'| ∂((κ ^ t) s₀) := abs_integral_le_integral_abs
      _ ≤ ∫ _s' : S, ‖ψ‖ ∂((κ ^ t) s₀) :=
          integral_mono (ψ.integrable _).abs (integrable_const _) fun s' ↦ ψ.norm_coe_le_norm s'
      _ = ‖ψ‖ := by simp
  have hshift : ∀ s₀, valueFun P c γ τ hγ₀ hγ₁ μ f s₀ =
      ψ s₀ + γ * ∫ s₁, valueFun P c γ τ hγ₀ hγ₁ μ f s₁ ∂κ s₀ := by
    intro s₀
    rw [valueFun_eq_tsum]
    change (∑' t : ℕ, γ ^ t * ∫ s', ψ s' ∂((κ ^ t) s₀)) =
      ψ s₀ + γ * ∫ s₁, valueFun P c γ τ hγ₀ hγ₁ μ f s₁ ∂κ s₀
    rw [(hsumm s₀).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, _root_.pow_succ' γ, mul_assoc]
    have hpow0 : (1 : Kernel S S) s₀ = Measure.dirac s₀ := Kernel.id_apply s₀
    rw [hpow0, MeasureTheory.integral_dirac' (fun s' ↦ ψ s') s₀ ψ.measurable.stronglyMeasurable,
      tsum_mul_left]
    congr 2
    have hstep : ∀ t : ℕ, ∫ s', ψ s' ∂((κ ^ (t + 1)) s₀) =
        ∫ s₁, ∫ s', ψ s' ∂((κ ^ t) s₁) ∂κ s₀ := by
      intro t
      have := isMarkovKernel_policyTransition_pow P (softmaxPolicy μ f) t
      have hpow1 : κ ^ (t + 1) = (κ ^ t) ∘ₖ κ := _root_.pow_succ κ t
      rw [hpow1]
      exact Kernel.integral_comp (ψ.integrable _)
    simp only [hstep]
    have hint_seq : ∀ t : ℕ, Integrable (fun s₁ ↦ γ ^ t * ∫ s', ψ s' ∂((κ ^ t) s₁)) (κ s₀) := by
      intro t
      have := isMarkovKernel_policyTransition_pow P (softmaxPolicy μ f) t
      refine Integrable.of_bound
        ((MeasureTheory.StronglyMeasurable.integral_kernel
          ψ.measurable.stronglyMeasurable (κ := κ ^ t)).aestronglyMeasurable.const_mul _)
        (γ ^ t * ‖ψ‖) (.of_forall fun s₁ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ t)
      calc |∫ s', ψ s' ∂((κ ^ t) s₁)|
          ≤ ∫ s', |ψ s'| ∂((κ ^ t) s₁) := abs_integral_le_integral_abs
        _ ≤ ∫ _s' : S, ‖ψ‖ ∂((κ ^ t) s₁) :=
            integral_mono (ψ.integrable _).abs (integrable_const _) fun s' ↦
              ψ.norm_coe_le_norm s'
        _ = ‖ψ‖ := by simp
    have hsum_norms : Summable (fun t : ℕ ↦
        ∫ s₁, ‖γ ^ t * ∫ s', ψ s' ∂((κ ^ t) s₁)‖ ∂κ s₀) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun t ↦ ?_) ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖ψ‖)
      calc ∫ s₁, ‖γ ^ t * ∫ s', ψ s' ∂((κ ^ t) s₁)‖ ∂κ s₀
          ≤ ∫ _s₁ : S, γ ^ t * ‖ψ‖ ∂κ s₀ := by
            refine integral_mono (hint_seq t).norm (integrable_const _) fun s₁ ↦ ?_
            have := isMarkovKernel_policyTransition_pow P (softmaxPolicy μ f) t
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ t)
            calc |∫ s', ψ s' ∂((κ ^ t) s₁)|
                ≤ ∫ s', |ψ s'| ∂((κ ^ t) s₁) := abs_integral_le_integral_abs
              _ ≤ ∫ _s' : S, ‖ψ‖ ∂((κ ^ t) s₁) :=
                  integral_mono (ψ.integrable _).abs (integrable_const _) fun s' ↦
                    ψ.norm_coe_le_norm s'
              _ = ‖ψ‖ := by simp
        _ = γ ^ t * ‖ψ‖ := by simp
    have hcongr : ∀ t : ℕ, γ ^ t * ∫ s₁, ∫ s', ψ s' ∂((κ ^ t) s₁) ∂κ s₀ =
        ∫ s₁, γ ^ t * ∫ s', ψ s' ∂((κ ^ t) s₁) ∂κ s₀ :=
      fun t ↦ (integral_const_mul _ _).symm
    simp only [hcongr]
    rw [integral_tsum_of_summable_integral_norm hint_seq hsum_norms]
    refine integral_congr_ae (.of_forall fun s₁ ↦ ?_)
    rw [valueFun_eq_tsum]
  rw [hshift s, policyExpectedStepCost_apply]
  have hint1 : Integrable (fun a ↦ c (s, a) + τ * logSoftmaxDensity μ f (s, a))
      (softmaxPolicy μ f s) := by
    have h1 := (BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
      (c + τ • logSoftmaxDensity μ f)).integrable (softmaxPolicy μ f s)
    exact h1.congr (.of_forall fun a ↦ by
      rw [BoundedBorelMap.compL_apply, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
        smul_eq_mul])
  have hint2 : Integrable (fun a ↦ γ * ∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P (s, a))
      (softmaxPolicy μ f s) := by
    have hm : StronglyMeasurable (fun a ↦ ∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P (s, a)) :=
      (MeasureTheory.StronglyMeasurable.integral_kernel
        (valueFun P c γ τ hγ₀ hγ₁ μ f).measurable.stronglyMeasurable (κ := P)).comp_measurable
        (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound (hm.aestronglyMeasurable.const_mul γ)
      (γ * ‖valueFun P c γ τ hγ₀ hγ₁ μ f‖) (.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
    refine mul_le_mul_of_nonneg_left ?_ hγ₀
    calc |∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P (s, a)|
        ≤ ∫ s', |valueFun P c γ τ hγ₀ hγ₁ μ f s'| ∂P (s, a) := abs_integral_le_integral_abs
      _ ≤ ∫ _s' : S, ‖valueFun P c γ τ hγ₀ hγ₁ μ f‖ ∂P (s, a) :=
          integral_mono ((valueFun P c γ τ hγ₀ hγ₁ μ f).integrable _).abs (integrable_const _)
            fun s' ↦ (valueFun P c γ τ hγ₀ hγ₁ μ f).norm_coe_le_norm s'
      _ = ‖valueFun P c γ τ hγ₀ hγ₁ μ f‖ := by simp
  rw [integral_add hint1 hint2, integral_const_mul,
    integral_policyTransition P (softmaxPolicy μ f) s
      ((valueFun P c γ τ hγ₀ hγ₁ μ f).integrable _)]

/-- Expected value `V_τ^{π_f}(ρ) = ∫ V_τ^{π_f}(s) ∂ρ` under initial distribution `ρ`. -/
def valueRho (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S)
    (f : BoundedBorelMap (S × A) ℝ) : ℝ :=
  ∫ s, valueFun P c γ τ hγ₀ hγ₁ μ f s ∂ρ

theorem valueRho_def (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S)
    (f : BoundedBorelMap (S × A) ℝ) :
    valueRho P c γ τ hγ₀ hγ₁ μ ρ f = ∫ s, valueFun P c γ τ hγ₀ hγ₁ μ f s ∂ρ := by rfl

/-- Regularized state-action value function `Q_τ^{π_f}(s,a)`. -/
def qValueFun (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) :
    BoundedBorelMap (S × A) ℝ :=
  BoundedBorelMap.ofFunction
    (fun sa ↦ c sa + γ * ∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P sa)
    (c.measurable.add ((MeasureTheory.StronglyMeasurable.integral_kernel
      (valueFun P c γ τ hγ₀ hγ₁ μ f).measurable.stronglyMeasurable
      (κ := P)).measurable.const_mul γ))
    ⟨‖c‖ + γ * ‖valueFun P c γ τ hγ₀ hγ₁ μ f‖,
      add_nonneg (norm_nonneg c) (mul_nonneg hγ₀ (norm_nonneg _)), fun sa ↦ by
      rw [Real.norm_eq_abs]
      calc |c sa + γ * ∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P sa|
          ≤ |c sa| + γ * |∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P sa| := by
            calc |c sa + γ * _| ≤ |c sa| + |γ * _| := abs_add_le _ _
              _ = |c sa| + γ * |_| := by rw [abs_mul, abs_of_nonneg hγ₀]
        _ ≤ ‖c‖ + γ * ‖valueFun P c γ τ hγ₀ hγ₁ μ f‖ := by
            refine add_le_add (c.norm_coe_le_norm sa) (mul_le_mul_of_nonneg_left ?_ hγ₀)
            calc |∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P sa|
                ≤ ∫ s', |valueFun P c γ τ hγ₀ hγ₁ μ f s'| ∂P sa := abs_integral_le_integral_abs
              _ ≤ ∫ _s' : S, ‖valueFun P c γ τ hγ₀ hγ₁ μ f‖ ∂P sa :=
                  integral_mono ((valueFun P c γ τ hγ₀ hγ₁ μ f).integrable _).abs
                    (integrable_const _) fun s' ↦ (valueFun P c γ τ hγ₀ hγ₁ μ f).norm_coe_le_norm s'
              _ = ‖valueFun P c γ τ hγ₀ hγ₁ μ f‖ := by simp⟩

@[simp]
theorem qValueFun_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ)
    (s : S) (a : A) :
    qValueFun P c γ τ hγ₀ hγ₁ μ f (s, a) =
      c (s, a) + γ * ∫ s', valueFun P c γ τ hγ₀ hγ₁ μ f s' ∂P (s, a) := by
  exact BoundedBorelMap.ofFunction_apply _ _ _ (s, a)

end ValueAndQ

/-! ### Fisher Information Matrix, Feature Covariance, Objective Gradient & Realizability -/

section FisherAndRealizability

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Mean feature vector `ḡ_π(s) = ∫ g(s, a) ∂π(s)`. -/
def meanFeature (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S) :
    EuclideanSpace ℝ (Fin p) :=
  ∫ a, g (s, a) ∂(π s)

theorem meanFeature_def (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S) :
    meanFeature g π s = ∫ a, g (s, a) ∂(π s) := by rfl

/-- Centered feature vector `g(s, a) - ḡ_π(s)` (equal to `∇_θ log(dπ_θ/dμ)` when `π = π_θ`). -/
def centeredFeature (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A)
    (s : S) (a : A) : EuclideanSpace ℝ (Fin p) :=
  g (s, a) - meanFeature g π s

theorem centeredFeature_def (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A)
    (s : S) (a : A) :
    centeredFeature g π s a = g (s, a) - meanFeature g π s := by rfl

/-- Mean of the centered feature vector under `π(·|s)` is zero. -/
theorem integral_centeredFeature (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    ∫ a, centeredFeature g π s a ∂(π s) = 0 := by
  have hint : Integrable (fun a ↦ g (s, a)) (π s) :=
    Integrable.of_bound
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (.of_forall fun a ↦ hg_bdd s a)
  simp only [centeredFeature_def, integral_sub hint (integrable_const _), integral_const,
    probReal_univ, one_smul, meanFeature_def, sub_self]

/-- Pointwise norm of `meanFeature` is at most `1`. -/
theorem norm_meanFeature_le_one (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    ‖meanFeature g π s‖ ≤ 1 := by
  have hint : Integrable (fun a ↦ g (s, a)) (π s) :=
    Integrable.of_bound
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (.of_forall fun a ↦ hg_bdd s a)
  calc ‖meanFeature g π s‖ ≤ ∫ a, ‖g (s, a)‖ ∂(π s) := norm_integral_le_integral_norm _
    _ ≤ ∫ _a : A, (1 : ℝ) ∂(π s) :=
        integral_mono hint.norm (integrable_const _) fun a ↦ hg_bdd s a
    _ = 1 := by simp

/-- Fisher information matrix `G^π(s)` at state `s`. -/
def fimAt (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ a, centeredFeature g π s a i * centeredFeature g π s a j ∂(π s)

theorem fimAt_def (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S) :
    fimAt g π s =
      Matrix.of fun i j ↦ ∫ a, centeredFeature g π s a i * centeredFeature g π s a j ∂(π s) := by
  rfl

@[simp]
theorem fimAt_apply (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S)
    (i j : Fin p) :
    fimAt g π s i j = ∫ a, centeredFeature g π s a i * centeredFeature g π s a j ∂(π s) := by rfl

theorem isSymm_fimAt (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S) :
    (fimAt g π s).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fimAt_apply, mul_comm]

theorem isHermitian_fimAt (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S) :
    (fimAt g π s).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_fimAt g π s)

theorem fimAt_quadratic_eq (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S)
    (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ (fimAt g π s *ᵥ v.ofLp) = ∫ a, ⟪v, centeredFeature g π s a⟫_ℝ ^ 2 ∂(π s) := by
  have hint : ∀ i j, Integrable (fun a ↦ v.ofLp i *
      (centeredFeature g π s a i * centeredFeature g π s a j) * v.ofLp j) (π s) := by
    intro i j
    have hm : Measurable (fun a ↦ centeredFeature g π s a) :=
      (hg.comp (measurable_const.prodMk measurable_id)).sub measurable_const
    refine Integrable.of_bound
      ((Measurable.mul ((EuclideanSpace.proj i).continuous.measurable.comp hm)
        ((EuclideanSpace.proj j).continuous.measurable.comp hm)).const_mul (v.ofLp i) |>.mul_const
        (v.ofLp j)).aestronglyMeasurable (|v.ofLp i| * 4 * |v.ofLp j|) ?_
    refine .of_forall fun a ↦ ?_
    have hca : ‖centeredFeature g π s a‖ ≤ 2 := by
      calc ‖g (s, a) - meanFeature g π s‖
          ≤ ‖g (s, a)‖ + ‖meanFeature g π s‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hg_bdd s a) (norm_meanFeature_le_one g hg hg_bdd π s)
        _ = 2 := one_add_one_eq_two
    have hi : |centeredFeature g π s a i| ≤ 2 := by
      simpa only [Real.norm_eq_abs] using le_trans (PiLp.norm_apply_le _ _) hca
    have hj : |centeredFeature g π s a j| ≤ 2 := by
      simpa only [Real.norm_eq_abs] using le_trans (PiLp.norm_apply_le _ _) hca
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc |v.ofLp i| * (|centeredFeature g π s a i| * |centeredFeature g π s a j|) * |v.ofLp j|
        ≤ |v.ofLp i| * (2 * 2) * |v.ofLp j| := by gcongr
      _ = |v.ofLp i| * 4 * |v.ofLp j| := by norm_num
  have h1 : v.ofLp ⬝ᵥ (fimAt g π s *ᵥ v.ofLp) =
      ∑ i : Fin p, ∑ j : Fin p, ∫ a, v.ofLp i *
        (centeredFeature g π s a i * centeredFeature g π s a j) * v.ofLp j ∂(π s) := by
    simp only [dotProduct, Matrix.mulVec, fimAt_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    ring
  rw [h1]
  simp only [← integral_finsetSum _ (fun j _ ↦ hint _ j)]
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j)]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only
  have hinner : ⟪v, centeredFeature g π s a⟫_ℝ =
      ∑ i : Fin p, centeredFeature g π s a i * v.ofLp i :=
    PiLp.inner_apply v (centeredFeature g π s a)
  rw [hinner, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem posSemidef_fimAt (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    (fimAt g π s).PosSemidef := by
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨isHermitian_fimAt g π s, fun x ↦ ?_⟩
  have hq := fimAt_quadratic_eq g hg hg_bdd π s (WithLp.toLp 2 x)
  change 0 ≤ x ⬝ᵥ (fimAt g π s *ᵥ x)
  rw [show x = (WithLp.toLp 2 x).ofLp from rfl, hq]
  exact integral_nonneg fun a ↦ sq_nonneg _

/-- Uncentered feature second-moment matrix `∫ g(s, a) g(s, a)ᵀ ∂π(s)` at state `s`. -/
def featureCovAt (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ a, g (s, a) i * g (s, a) j ∂(π s)

theorem featureCovAt_def (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S) :
    featureCovAt g π s = Matrix.of fun i j ↦ ∫ a, g (s, a) i * g (s, a) j ∂(π s) := by rfl

@[simp]
theorem featureCovAt_apply (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S)
    (i j : Fin p) :
    featureCovAt g π s i j = ∫ a, g (s, a) i * g (s, a) j ∂(π s) := by rfl

theorem isSymm_featureCovAt (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S) :
    (featureCovAt g π s).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, featureCovAt_apply, mul_comm]

theorem isHermitian_featureCovAt (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) (s : S) :
    (featureCovAt g π s).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_featureCovAt g π s)

theorem featureCovAt_quadratic_eq (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S)
    (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ (featureCovAt g π s *ᵥ v.ofLp) = ∫ a, ⟪v, g (s, a)⟫_ℝ ^ 2 ∂(π s) := by
  have hint : ∀ i j, Integrable
      (fun a ↦ v.ofLp i * (g (s, a) i * g (s, a) j) * v.ofLp j) (π s) := by
    intro i j
    have hm : Measurable (fun a ↦ g (s, a)) := hg.comp (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound
      ((Measurable.mul ((EuclideanSpace.proj i).continuous.measurable.comp hm)
        ((EuclideanSpace.proj j).continuous.measurable.comp hm)).const_mul (v.ofLp i) |>.mul_const
        (v.ofLp j)).aestronglyMeasurable (|v.ofLp i| * 1 * |v.ofLp j|) ?_
    refine .of_forall fun a ↦ ?_
    have hi : |g (s, a) i| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using le_trans (PiLp.norm_apply_le _ _) (hg_bdd s a)
    have hj : |g (s, a) j| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using le_trans (PiLp.norm_apply_le _ _) (hg_bdd s a)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc |v.ofLp i| * (|g (s, a) i| * |g (s, a) j|) * |v.ofLp j|
        ≤ |v.ofLp i| * (1 * 1) * |v.ofLp j| := by gcongr
      _ = |v.ofLp i| * 1 * |v.ofLp j| := by norm_num
  have h1 : v.ofLp ⬝ᵥ featureCovAt g π s *ᵥ v.ofLp =
      ∑ i : Fin p, ∑ j : Fin p, ∫ a, v.ofLp i * (g (s, a) i * g (s, a) j) * v.ofLp j ∂(π s) := by
    simp only [dotProduct, Matrix.mulVec, featureCovAt_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    ring
  rw [h1]
  simp only [← integral_finsetSum _ (fun j _ ↦ hint _ j)]
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j)]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only
  have hinner : ⟪v, g (s, a)⟫_ℝ = ∑ i : Fin p, g (s, a) i * v.ofLp i :=
    PiLp.inner_apply v (g (s, a))
  rw [hinner, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem posSemidef_featureCovAt (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    (featureCovAt g π s).PosSemidef := by
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨isHermitian_featureCovAt g π s, fun x ↦ ?_⟩
  have hq := featureCovAt_quadratic_eq g hg hg_bdd π s (WithLp.toLp 2 x)
  change 0 ≤ x ⬝ᵥ (featureCovAt g π s *ᵥ x)
  rw [show x = (WithLp.toLp 2 x).ofLp from rfl, hq]
  exact integral_nonneg fun a ↦ sq_nonneg _

/-- Rank-1 decomposition `featureCovAt = fimAt + meanFeature ⊗ meanFeature`. -/
theorem featureCovAt_eq_fimAt_add_vecMulVec (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) :
    featureCovAt g π s =
      fimAt g π s + Matrix.vecMulVec (meanFeature g π s).ofLp (meanFeature g π s).ofLp := by
  ext i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, featureCovAt_apply, fimAt_apply]
  have hint_g : ∀ k : Fin p, Integrable (fun a ↦ g (s, a) k) (π s) := fun k ↦
    Integrable.of_bound
      ((EuclideanSpace.proj k).continuous.measurable.comp
        (hg.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      1 (.of_forall fun a ↦ le_trans (PiLp.norm_apply_le _ _) (hg_bdd s a))
  have hint_prod : Integrable (fun a ↦ g (s, a) i * g (s, a) j) (π s) :=
    Integrable.of_bound
      (((EuclideanSpace.proj i).continuous.measurable.comp
        (hg.comp (measurable_const.prodMk measurable_id))).mul
        ((EuclideanSpace.proj j).continuous.measurable.comp
        (hg.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
      1 (.of_forall fun a ↦ by
        have hi : |g (s, a) i| ≤ 1 := by
          simpa only [Real.norm_eq_abs] using le_trans (PiLp.norm_apply_le _ _) (hg_bdd s a)
        have hj : |g (s, a) j| ≤ 1 := by
          simpa only [Real.norm_eq_abs] using le_trans (PiLp.norm_apply_le _ _) (hg_bdd s a)
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (g (s, a) i), abs_nonneg (g (s, a) j)])
  have hint_vec : Integrable (fun a ↦ g (s, a)) (π s) :=
    Integrable.of_bound
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (.of_forall fun a ↦ hg_bdd s a)
  have hm : ∀ k : Fin p, meanFeature g π s k = ∫ a, g (s, a) k ∂(π s) := by
    intro k
    rw [meanFeature_def]
    exact (ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) hint_vec).symm
  have hexpand : (fun a ↦ centeredFeature g π s a i * centeredFeature g π s a j) =
      fun a ↦ g (s, a) i * g (s, a) j - g (s, a) i * meanFeature g π s j -
        meanFeature g π s i * g (s, a) j + meanFeature g π s i * meanFeature g π s j := by
    ext a
    simp only [centeredFeature_def, PiLp.sub_apply]
    ring
  rw [hexpand]
  have hint_im : Integrable (fun a ↦ g (s, a) i * meanFeature g π s j) (π s) :=
    (hint_g i).mul_const _
  have hint_mj : Integrable (fun a ↦ meanFeature g π s i * g (s, a) j) (π s) :=
    (hint_g j).const_mul _
  have hint0 : Integrable
      (fun a ↦ g (s, a) i * g (s, a) j - g (s, a) i * meanFeature g π s j) (π s) :=
    hint_prod.sub hint_im
  have hint1 : Integrable (fun a ↦ g (s, a) i * g (s, a) j - g (s, a) i * meanFeature g π s j -
      meanFeature g π s i * g (s, a) j) (π s) :=
    hint0.sub hint_mj
  rw [integral_add hint1 (integrable_const _), integral_sub hint0 hint_mj,
    integral_sub hint_prod hint_im, integral_mul_const, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul, ← hm i, ← hm j]
  ring

/-- Integrated Fisher information matrix `G^π(ρ) = ∫ G^π(s) d_ρ^π(ds)`. -/
def fimRho (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ) (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) [IsMarkovKernel π] :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ s, fimAt g π s i j ∂(occupancyMeasure P γ ρ π)

theorem fimRho_def (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ) (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) [IsMarkovKernel π] :
    fimRho P γ ρ g π =
      Matrix.of fun i j ↦ ∫ s, fimAt g π s i j ∂(occupancyMeasure P γ ρ π) := by rfl

@[simp]
theorem fimRho_apply (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ) (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) [IsMarkovKernel π] (i j : Fin p) :
    fimRho P γ ρ g π i j = ∫ s, fimAt g π s i j ∂(occupancyMeasure P γ ρ π) := by rfl

/-- Explicit policy gradient formula for `∇_θ V_τ^{π_θ}(ρ)`. -/
def objGrad (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (1 - γ)⁻¹ • ∫ s, ∫ a,
    (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
      τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)) •
      centeredFeature g (piTheta μ g hg hg_bdd θ) s a
    ∂(piTheta μ g hg hg_bdd θ s)
    ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ))

theorem objGrad_def (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ =
      (1 - γ)⁻¹ • ∫ s, ∫ a,
        (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
          τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)) •
          centeredFeature g (piTheta μ g hg hg_bdd θ) s a
        ∂(piTheta μ g hg hg_bdd θ s)
        ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ)) := by rfl

/-- Assumption 1 (`Q^π_τ`-realizability): for every `π ∈ Π_μ`, there exists a unique parameter
`θ(π)` such that `⟨θ(π), g(s,a)⟩ = -τ⁻¹ Q^π_τ(s,a)` everywhere on `S × A`. -/
def QRealizability (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ f : BoundedBorelMap (S × A) ℝ, ∃! θ : EuclideanSpace ℝ (Fin p),
    ∀ s a, ⟪θ, g (s, a)⟫_ℝ = -τ⁻¹ * qValueFun P c γ τ hγ₀ hγ₁ μ f (s, a)

theorem qRealizability_def (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) :
    QRealizability P c γ τ hγ₀ hγ₁ μ g =
      (∀ f : BoundedBorelMap (S × A) ℝ, ∃! θ : EuclideanSpace ℝ (Fin p),
        ∀ s a, ⟪θ, g (s, a)⟫_ℝ = -τ⁻¹ * qValueFun P c γ τ hγ₀ hγ₁ μ f (s, a)) := by rfl

end FisherAndRealizability

end Papers.arxiv_2605_24939

end
