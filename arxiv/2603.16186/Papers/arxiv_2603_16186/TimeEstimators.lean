module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Qing He, Wei Cai, "Weak Adversarial
   Neural Pushforward Method for the McKean-Vlasov / Mean-Field Fokker-Planck Equation",
   arXiv:2603.16186, https://arxiv.org/abs/2603.16186. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2603_16186.Basic
public import Papers.arxiv_2603_16186.TimeDependent
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monte Carlo Estimators and Variance Reduction for McKean-Vlasov WANPM

This module formalizes the Monte Carlo estimators and variance-reduction identities for the
time-dependent Weak Adversarial Neural Pushforward Method (WANPM) of He and Cai
(`arXiv:2603.16186`), including unbiased Monte Carlo estimators for the nonlocal interaction term,
variance reduction via batch-mean replacement for quadratic kernels, odd-kernel antisymmetrization
and `O(ε²)` mollification bias bounds for singular kernels, and tensor-product time sampling.

## Main declarations

* `timeEnergyW_eq_prod`, `timeEnergyW_eq_nested`, `interactionEstimator`,
  `interactionEstimator_unbiased`, `interactionEstimator_unbiased_condProd`: nested representation
  and unbiased Monte Carlo estimators for the nonlocal interaction integral.
* `quadratic_batchMean_expectation_preserved`, `quadratic_batchMean_secondMoment_eq`,
  `quadratic_batchMean_variance_le`, `quadratic_batchMean_scalarVariance_le`: expectation
  preservation and `L²` variance reduction for batch-mean replacement on quadratic kernels.
* `mollifiedNorm`, `mollifiedLogGrad`, `gradient_mollifiedLogKernel`, `gradient_logKernel`,
  `mollifiedLogGrad_odd`, `oddKernel_doubleIntegral_antisymmetrize`,
  `mollifiedLogGrad_sub_singular_norm`, `mollifiedLogGrad_antisym_error_le`,
  `mollifiedLogGrad_doubleIntegral_bias_le`: mollified and singular logarithmic kernel gradients,
  odd-kernel antisymmetrization, and `O(ε²)` pointwise and integrated mollification error bounds.
* `tensorBatchMean`, `tensorBatchMean_unbiased`, `naiveTimeSampleMean_expectation`,
  `tensorInteriorEstimator`, `tensorInteriorEstimator_unbiased`,
  `tensorInteriorEstimator_expectation_fixedNodes`, `tensorQuadInteractionEstimator_expectation`:
  tensor-product time-node estimators, naive time-averaging bias, fixed-node expectation, and the
  `(Mper - 1) / Mper` in-batch sample-mean expectation identity.

## Source correspondence

* Section 4.3 (`eq:EW_rep`, `eq:EW_est`, Remarks 2–3): `timeEnergyW_eq_nested`,
  `interactionEstimator`, `interactionEstimator_unbiased`, `interactionEstimator_unbiased_condProd`,
  `quadratic_batchMean_expectation_preserved`, `quadratic_batchMean_variance_le`,
  `mollifiedNorm`, `mollifiedLogGrad`, `gradient_mollifiedLogKernel`, `gradient_logKernel`,
  `mollifiedLogGrad_odd`, `oddKernel_doubleIntegral_antisymmetrize`,
  `mollifiedLogGrad_sub_singular_norm`, `mollifiedLogGrad_antisym_error_le`,
  `mollifiedLogGrad_doubleIntegral_bias_le`.
* Section 4.4 (`eq:mean_est`, `eq:interior_est`): `tensorBatchMean`, `tensorBatchMean_unbiased`,
  `naiveTimeSampleMean_expectation`, `tensorInteriorEstimator`,
  `tensorInteriorEstimator_unbiased`, `tensorInteriorEstimator_expectation_fixedNodes`,
  `tensorQuadInteractionEstimator_expectation`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2603_16186

/-! ### Monte Carlo Estimators and Variance Reduction (`sec:timedep`) -/

/-- Product-measure representation of the space-time interaction integral `E_W`. -/
theorem timeEnergyW_eq_prod {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) [∀ t, SFinite (μ t)] (T : ℝ)
    (h_prod : ∀ t ∈ Set.uIcc 0 T,
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ⟪gradient (ψ t) p.1, gradient W (p.1 - p.2)⟫_ℝ) ((μ t).prod (μ t))) :
    timeEnergyW W ψ μ T =
      ∫ t in (0 : ℝ)..T,
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ⟪gradient (ψ t) p.1, gradient W (p.1 - p.2)⟫_ℝ ∂((μ t).prod (μ t)) := by
  rw [timeEnergyW_def]
  refine intervalIntegral.integral_congr fun t ht => (integral_prod _ (h_prod t ht)).symm

/-- Nested expectation representation (`eq:EW_rep`) of the space-time interaction integral `E_W`. -/
theorem timeEnergyW_eq_nested {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) [∀ t, SFinite (μ t)] (T : ℝ)
    (hW_prod : ∀ t ∈ Set.uIcc 0 T,
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        gradient W (p.1 - p.2)) ((μ t).prod (μ t))) :
    timeEnergyW W ψ μ T =
      ∫ t in (0 : ℝ)..T,
        ∫ ξ, ⟪gradient (ψ t) ξ, ∫ η, gradient W (ξ - η) ∂(μ t)⟫_ℝ ∂(μ t) := by
  rw [timeEnergyW_def]
  refine intervalIntegral.integral_congr fun t ht => integral_congr_ae ?_
  filter_upwards [(hW_prod t ht).prod_right_ae] with ξ hξ
  exact (innerSL ℝ (gradient (ψ t) ξ)).integral_comp_comm hξ

/-- Monte Carlo estimator for the space-time interaction integral `E_W` (`eq:EW_est`). -/
def interactionEstimator {n MW : ℕ} (T : ℝ)
    (W : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : Fin MW → ℝ) (ξ η : Fin MW → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (T / (MW : ℝ)) * ∑ m : Fin MW,
    ⟪gradient (ψ (t m)) (ξ m), gradient W (ξ m - η m)⟫_ℝ

theorem interactionEstimator_def {n MW : ℕ} (T : ℝ)
    (W : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : Fin MW → ℝ) (ξ η : Fin MW → EuclideanSpace ℝ (Fin n)) :
    interactionEstimator T W ψ t ξ η =
      (T / (MW : ℝ)) * ∑ m : Fin MW,
        ⟪gradient (ψ (t m)) (ξ m), gradient W (ξ m - η m)⟫_ℝ := rfl

/-- Unbiasedness of `interactionEstimator` (`eq:EW_est`) for any batch size `MW ≥ 1`. -/
theorem interactionEstimator_unbiased {n MW : ℕ} [NeZero MW]
    (T : ℝ) (hT : 0 < T) (W : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (t : Fin MW → Ω → ℝ) (ξ η : Fin MW → Ω → EuclideanSpace ℝ (Fin n))
    (h_int : ∀ m : Fin MW,
      Integrable (fun ω => ⟪gradient (ψ (t m ω)) (ξ m ω), gradient W (ξ m ω - η m ω)⟫_ℝ) P)
    (h_exp : ∀ m : Fin MW,
      ∫ ω, ⟪gradient (ψ (t m ω)) (ξ m ω), gradient W (ξ m ω - η m ω)⟫_ℝ ∂P =
        (1 / T) * ∫ s in (0 : ℝ)..T,
          ∫ x, ∫ y, ⟪gradient (ψ s) x, gradient W (x - y)⟫_ℝ ∂(μ s) ∂(μ s)) :
    ∫ ω, interactionEstimator T W ψ (fun m => t m ω) (fun m => ξ m ω) (fun m => η m ω) ∂P =
      timeEnergyW W ψ μ T := by
  simp_rw [interactionEstimator_def, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun m _ => h_int m]
  simp_rw [h_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM : (MW : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne MW)
  have hT0 : T ≠ 0 := hT.ne'
  rw [timeEnergyW_def]; field_simp

/-- Conditional-product specialization of `interactionEstimator_unbiased`: when each triple
`(t m, (ξ m, η m))` is drawn from `(uniformMeasure 0 T) ⊗ₘ (κ ×ₖ κ)`, the estimator is
unbiased for `timeEnergyW W ψ (fun s => κ s) T`. -/
theorem interactionEstimator_unbiased_condProd {n MW : ℕ} [NeZero MW]
    (T : ℝ) (hT : 0 < T) (W : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (κ : Kernel ℝ (EuclideanSpace ℝ (Fin n))) [IsSFiniteKernel κ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (t : Fin MW → Ω → ℝ) (ξ η : Fin MW → Ω → EuclideanSpace ℝ (Fin n))
    (h_law : ∀ m : Fin MW, HasLaw (fun ω => (t m ω, (ξ m ω, η m ω)))
      ((TauCeti.Probability.uniformMeasure 0 T) ⊗ₘ (κ ×ₖ κ)) P)
    (h_int : Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
      ⟪gradient (ψ q.1) q.2.1, gradient W (q.2.1 - q.2.2)⟫_ℝ)
      ((TauCeti.Probability.uniformMeasure 0 T) ⊗ₘ (κ ×ₖ κ))) :
    ∫ ω, interactionEstimator T W ψ (fun m => t m ω) (fun m => ξ m ω) (fun m => η m ω) ∂P =
      timeEnergyW W ψ (fun s => κ s) T := by
  set F : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun q => ⟪gradient (ψ q.1) q.2.1, gradient W (q.2.1 - q.2.2)⟫_ℝ
  refine interactionEstimator_unbiased T hT W ψ (fun s => κ s) P t ξ η
    (fun m => (h_law m).integrable_comp h_int) (fun m => ?_)
  have h_comp : ∫ ω, F (t m ω, (ξ m ω, η m ω)) ∂P =
      ∫ q, F q ∂((TauCeti.Probability.uniformMeasure 0 T) ⊗ₘ (κ ×ₖ κ)) :=
    (h_law m).integral_comp h_int.aestronglyMeasurable
  rw [h_comp, Measure.integral_compProd h_int]
  have hae : ∀ᵐ s ∂(TauCeti.Probability.uniformMeasure 0 T),
      Integrable (fun p => F (s, p)) ((κ ×ₖ κ) s) :=
    ((Measure.integrable_compProd_iff h_int.aestronglyMeasurable).1 h_int).1
  have h_congr :
      ∫ s, (∫ p, F (s, p) ∂((κ ×ₖ κ) s)) ∂(TauCeti.Probability.uniformMeasure 0 T) =
      ∫ s, (∫ x, ∫ y, F (s, (x, y)) ∂(κ s) ∂(κ s)) ∂(TauCeti.Probability.uniformMeasure 0 T) := by
    refine integral_congr_ae ?_; filter_upwards [hae] with s hs
    have hs' : Integrable (fun p => F (s, p)) ((κ s).prod (κ s)) := by
      simpa [Kernel.prod_apply] using hs
    rw [Kernel.prod_apply, integral_prod _ hs']
  rw [h_congr, TauCeti.Probability.integral_uniformMeasure hT.le]; simp [F, smul_eq_mul, one_div]

private lemma quad_aemeasurable_fst {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : AEMeasurable g μ) :
    AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => g p.1)
      (μ.prod μ) :=
  ((MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ)).map_eq ▸ hg).comp_aemeasurable
    measurable_fst.aemeasurable

private lemma quad_prod_norm_sq_integrable {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : AEMeasurable g μ)
    (h_memLp : MemLp id 2 μ) (hg_sq : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (hgx_sq : Integrable (fun x => ‖g x‖ ^ 2 * ‖x - meanPosition μ‖ ^ 2) μ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ‖g p.1‖ ^ 2 * ‖p.1 - p.2‖ ^ 2) (μ.prod μ) := by
  let m : EuclideanSpace ℝ (Fin n) := meanPosition μ
  have hc_memLp : MemLp (fun y : EuclideanSpace ℝ (Fin n) => y - m) 2 μ :=
    h_memLp.sub (memLp_const m)
  have hc_sq : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y - m‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hc_memLp.aestronglyMeasurable).1 hc_memLp
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ‖g p.1‖ ^ 2 * ‖p.1 - p.2‖ ^ 2) (μ.prod μ) :=
    (((quad_aemeasurable_fst μ hg).norm.pow_const 2).mul
      ((measurable_fst.sub measurable_snd).norm.pow_const 2).aemeasurable).aestronglyMeasurable
  have hdom1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      2 * (‖g p.1‖ ^ 2 * ‖p.1 - m‖ ^ 2)) (μ.prod μ) := (hgx_sq.comp_fst μ).const_mul 2
  have hdom2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (2 * ‖g p.1‖ ^ 2) * ‖p.2 - m‖ ^ 2) (μ.prod μ) := (hg_sq.const_mul 2).mul_prod hc_sq
  refine (hdom1.add hdom2).mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
  have hnorm : ‖p.1 - p.2‖ ^ 2 ≤ 2 * ‖p.1 - m‖ ^ 2 + 2 * ‖p.2 - m‖ ^ 2 := by
    have htri : ‖p.1 - p.2‖ ≤ ‖p.1 - m‖ + ‖p.2 - m‖ := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        norm_sub_le (p.1 - m) (p.2 - m)
    nlinarith [norm_nonneg (p.1 - p.2), norm_nonneg (p.1 - m), norm_nonneg (p.2 - m),
      sq_nonneg (‖p.1 - m‖ - ‖p.2 - m‖)]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc
    ‖g p.1‖ ^ 2 * ‖p.1 - p.2‖ ^ 2
      ≤ ‖g p.1‖ ^ 2 * (2 * ‖p.1 - m‖ ^ 2 + 2 * ‖p.2 - m‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = 2 * (‖g p.1‖ ^ 2 * ‖p.1 - m‖ ^ 2) + (2 * ‖g p.1‖ ^ 2) * ‖p.2 - m‖ ^ 2 := by ring

private lemma quad_pair_inner_sq_integrable {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : AEMeasurable g μ)
    (h_memLp : MemLp id 2 μ) (hg_sq : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (hgx_sq : Integrable (fun x => ‖g x‖ ^ 2 * ‖x - meanPosition μ‖ ^ 2) μ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪g p.1, p.1 - p.2⟫_ℝ ^ 2) (μ.prod μ) := by
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ⟪g p.1, p.1 - p.2⟫_ℝ ^ 2) (μ.prod μ) :=
    ((continuous_inner.measurable.comp_aemeasurable
      ((quad_aemeasurable_fst μ hg).prodMk
        (measurable_fst.sub measurable_snd).aemeasurable)).pow_const 2).aestronglyMeasurable
  refine (quad_prod_norm_sq_integrable μ hg h_memLp hg_sq hgx_sq).mono' hmeas
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs ⟪g p.1, p.1 - p.2⟫_ℝ, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (g p.1) (p.1 - p.2)) 2

private lemma quad_pair_inner_integrable {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : AEMeasurable g μ)
    (h_memLp : MemLp id 2 μ) (hg_sq : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪g p.1, p.1 - p.2⟫_ℝ) (μ.prod μ) := by
  let m : EuclideanSpace ℝ (Fin n) := meanPosition μ
  have hc_memLp : MemLp (fun y : EuclideanSpace ℝ (Fin n) => y - m) 2 μ :=
    h_memLp.sub (memLp_const m)
  have hc_sq : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y - m‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hc_memLp.aestronglyMeasurable).1 hc_memLp
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ⟪g p.1, p.1 - p.2⟫_ℝ) (μ.prod μ) :=
    (continuous_inner.measurable.comp_aemeasurable
      ((quad_aemeasurable_fst μ hg).prodMk
        (measurable_fst.sub measurable_snd).aemeasurable)).aestronglyMeasurable
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (1 / 2 : ℝ) * ‖g p.1‖ ^ 2 + (‖p.1 - m‖ ^ 2 + ‖p.2 - m‖ ^ 2)) (μ.prod μ) :=
    ((hg_sq.comp_fst μ).const_mul (1 / 2 : ℝ)).add ((hc_sq.comp_fst μ).add (hc_sq.comp_snd μ))
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
  have hcs := abs_real_inner_le_norm (g p.1) (p.1 - p.2)
  have htri : ‖p.1 - p.2‖ ≤ ‖p.1 - m‖ + ‖p.2 - m‖ := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      norm_sub_le (p.1 - m) (p.2 - m)
  rw [Real.norm_eq_abs]
  nlinarith [norm_nonneg (g p.1), norm_nonneg (p.1 - p.2), norm_nonneg (p.1 - m),
    norm_nonneg (p.2 - m), sq_nonneg (‖g p.1‖ - ‖p.1 - p.2‖), sq_nonneg (‖p.1 - m‖ - ‖p.2 - m‖)]

private lemma quad_centered_inner_integral_zero {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hm_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) => y) μ)
    (hc_memLp : MemLp (fun y : EuclideanSpace ℝ (Fin n) => y - meanPosition μ) 2 μ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ⟪u, y - meanPosition μ⟫_ℝ ∂μ = 0 := by
  have hsub0 : ∫ y, (y - meanPosition μ) ∂μ = 0 := by
    rw [integral_sub hm_int (integrable_const _), integral_const, probReal_univ, one_smul,
      meanPosition_def]
    exact sub_self _
  have hcomm := (innerSL ℝ u).integral_comp_comm (hc_memLp.integrable one_le_two)
  change ∫ y, ⟪u, y - meanPosition μ⟫_ℝ ∂μ = ⟪u, ∫ y, y - meanPosition μ ∂μ⟫_ℝ at hcomm
  rw [hcomm, hsub0, inner_zero_right]

/-- Replacing an independent secondary sample `η` with `meanPosition μ` preserves the
expectation of the quadratic interaction pairing `⟪g ξ, ξ - η⟫_ℝ` (Remark 2). -/
theorem quadratic_batchMean_expectation_preserved {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : Ω → EuclideanSpace ℝ (Fin n))
    (hξ : HasLaw ξ μ P) (hη : HasLaw η μ P) (h_indep : IndepFun ξ η P)
    (hg : AEMeasurable g μ) (h_int_id : Integrable id μ)
    (h_int_pair : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪g p.1, p.1 - p.2⟫_ℝ) (μ.prod μ)) :
    ∫ ω, ⟪g (ξ ω), ξ ω - η ω⟫_ℝ ∂P = ∫ ω, ⟪g (ξ ω), ξ ω - meanPosition μ⟫_ℝ ∂P := by
  have hprod_law : HasLaw (fun ω => (ξ ω, η ω)) (μ.prod μ) P := h_indep.hasLaw_prod hξ hη
  have h1 : ∫ ω, ⟪g (ξ ω), ξ ω - η ω⟫_ℝ ∂P =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ⟪g p.1, p.1 - p.2⟫_ℝ ∂(μ.prod μ) :=
    hprod_law.integral_comp h_int_pair.aestronglyMeasurable
  have hm_int' : Integrable (fun y : EuclideanSpace ℝ (Fin n) => y) μ := h_int_id
  have h2 : ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ⟪g p.1, p.1 - p.2⟫_ℝ ∂(μ.prod μ) =
      ∫ x, ⟪g x, x - meanPosition μ⟫_ℝ ∂μ := by
    rw [integral_prod _ h_int_pair]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) => x - y) μ :=
      (integrable_const x).sub hm_int'
    have hcomm := (innerSL ℝ (g x)).integral_comp_comm hint_y
    change ∫ y, ⟪g x, x - y⟫_ℝ ∂μ = ⟪g x, ∫ y, x - y ∂μ⟫_ℝ at hcomm; dsimp only
    rw [hcomm, integral_sub (integrable_const x) hm_int', integral_const, probReal_univ,
      one_smul, meanPosition_def]
  have hmeas : AEStronglyMeasurable (fun x => ⟪g x, x - meanPosition μ⟫_ℝ) μ :=
    (continuous_inner.measurable.comp_aemeasurable
      (hg.prodMk (measurable_id.sub measurable_const).aemeasurable)).aestronglyMeasurable
  have h3 : ∫ ω, ⟪g (ξ ω), ξ ω - meanPosition μ⟫_ℝ ∂P =
      ∫ x, ⟪g x, x - meanPosition μ⟫_ℝ ∂μ := hξ.integral_comp hmeas
  rw [h1, h2, h3]

/-- Exact `L²` second-moment decomposition for replacing an independent secondary sample `η`
with `meanPosition μ` in the quadratic interaction pairing. -/
theorem quadratic_batchMean_secondMoment_eq {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : Ω → EuclideanSpace ℝ (Fin n))
    (hξ : HasLaw ξ μ P) (hη : HasLaw η μ P) (h_indep : IndepFun ξ η P)
    (hg : AEMeasurable g μ) (h_memLp : MemLp id 2 μ)
    (hg_sq : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (hgx_sq : Integrable (fun x => ‖g x‖ ^ 2 * ‖x - meanPosition μ‖ ^ 2) μ) :
    ∫ ω, ‖g (ξ ω)‖ ^ 2 * ‖ξ ω - η ω‖ ^ 2 ∂P =
      (∫ ω, ‖g (ξ ω)‖ ^ 2 * ‖ξ ω - meanPosition μ‖ ^ 2 ∂P) +
        (∫ ω, ‖g (ξ ω)‖ ^ 2 ∂P) * (∫ ω, ‖η ω - meanPosition μ‖ ^ 2 ∂P) := by
  let m : EuclideanSpace ℝ (Fin n) := meanPosition μ
  have hm_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) => y) μ :=
    h_memLp.integrable one_le_two
  have hc_memLp : MemLp (fun y : EuclideanSpace ℝ (Fin n) => y - m) 2 μ :=
    h_memLp.sub (memLp_const m)
  have hc_sq : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y - m‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hc_memLp.aestronglyMeasurable).1 hc_memLp
  have h_prod_int := quad_prod_norm_sq_integrable μ hg h_memLp hg_sq hgx_sq
  have hprod_law : HasLaw (fun ω => (ξ ω, η ω)) (μ.prod μ) P := h_indep.hasLaw_prod hξ hη
  have hLHS : ∫ ω, ‖g (ξ ω)‖ ^ 2 * ‖ξ ω - η ω‖ ^ 2 ∂P =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖g p.1‖ ^ 2 * ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ) :=
    hprod_law.integral_comp h_prod_int.aestronglyMeasurable
  have hinner_y : ∀ x : EuclideanSpace ℝ (Fin n),
      ∫ y, ‖x - y‖ ^ 2 ∂μ = ‖x - m‖ ^ 2 + ∫ y, ‖y - m‖ ^ 2 ∂μ := by
    intro x
    have hpt : (fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ 2) =
        fun y => (‖x - m‖ ^ 2 - (2 : ℝ) * ⟪x - m, y - m⟫_ℝ) + ‖y - m‖ ^ 2 := by
      ext y; have hsub : x - y = (x - m) - (y - m) := by abel
      rw [hsub, norm_sub_sq_real]
    have hlin : Integrable (fun y : EuclideanSpace ℝ (Fin n) => (2 : ℝ) * ⟪x - m, y - m⟫_ℝ) μ := by
      simpa [real_inner_comm] using
        ((hc_memLp.integrable one_le_two).inner_const (x - m)).const_mul (2 : ℝ)
    have hzero := quad_centered_inner_integral_zero μ hm_int hc_memLp (x - m)
    have hsub_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        ‖x - m‖ ^ 2 - (2 : ℝ) * ⟪x - m, y - m⟫_ℝ) μ := (integrable_const _).sub hlin
    rw [hpt, integral_add hsub_int hc_sq, integral_sub (integrable_const _) hlin, integral_const,
      probReal_univ, one_smul, integral_const_mul, hzero]; ring
  have hFub : ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖g p.1‖ ^ 2 * ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ) =
      (∫ x, ‖g x‖ ^ 2 * ‖x - m‖ ^ 2 ∂μ) + (∫ x, ‖g x‖ ^ 2 ∂μ) * (∫ y, ‖y - m‖ ^ 2 ∂μ) := by
    rw [integral_prod _ h_prod_int]
    have h_inner_eq : (fun x : EuclideanSpace ℝ (Fin n) => ∫ y, ‖g x‖ ^ 2 * ‖x - y‖ ^ 2 ∂μ) =
        fun x => ‖g x‖ ^ 2 * ‖x - m‖ ^ 2 + (∫ y, ‖y - m‖ ^ 2 ∂μ) * ‖g x‖ ^ 2 := by
      ext x; rw [integral_const_mul, hinner_y x]; ring
    rw [h_inner_eq, integral_add hgx_sq (hg_sq.const_mul _), integral_const_mul]; ring
  have h1 : ∫ ω, ‖g (ξ ω)‖ ^ 2 * ‖ξ ω - m‖ ^ 2 ∂P = ∫ x, ‖g x‖ ^ 2 * ‖x - m‖ ^ 2 ∂μ :=
    hξ.integral_comp hgx_sq.aestronglyMeasurable
  have h2 : ∫ ω, ‖g (ξ ω)‖ ^ 2 ∂P = ∫ x, ‖g x‖ ^ 2 ∂μ := hξ.integral_comp hg_sq.aestronglyMeasurable
  have h3 : ∫ ω, ‖η ω - m‖ ^ 2 ∂P = ∫ y, ‖y - m‖ ^ 2 ∂μ :=
    hη.integral_comp hc_sq.aestronglyMeasurable
  rw [hLHS, hFub, h1, h2, h3]

/-- `L²` variance reduction for replacing an independent secondary sample `η` with
`meanPosition μ` in the quadratic interaction kernel (Remark 2). -/
theorem quadratic_batchMean_variance_le {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : Ω → EuclideanSpace ℝ (Fin n))
    (hξ : HasLaw ξ μ P) (hη : HasLaw η μ P) (h_indep : IndepFun ξ η P)
    (hg : AEMeasurable g μ) (h_memLp : MemLp id 2 μ)
    (hg_sq : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (hgx_sq : Integrable (fun x => ‖g x‖ ^ 2 * ‖x - meanPosition μ‖ ^ 2) μ) :
    ∫ ω, ‖g (ξ ω)‖ ^ 2 * ‖ξ ω - meanPosition μ‖ ^ 2 ∂P ≤
      ∫ ω, ‖g (ξ ω)‖ ^ 2 * ‖ξ ω - η ω‖ ^ 2 ∂P := by
  rw [quadratic_batchMean_secondMoment_eq P μ g ξ η hξ hη h_indep hg h_memLp hg_sq hgx_sq]
  have hnonneg : 0 ≤ (∫ ω, ‖g (ξ ω)‖ ^ 2 ∂P) * (∫ ω, ‖η ω - meanPosition μ‖ ^ 2 ∂P) :=
    mul_nonneg (integral_nonneg fun ω => sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _)
  linarith

/-- Scalar estimator variance reduction: replacing an independent secondary sample `η` with
`meanPosition μ` does not increase `variance (fun ω => ⟪g (ξ ω), ξ ω - ·⟫_ℝ) P`. -/
theorem quadratic_batchMean_scalarVariance_le {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : Ω → EuclideanSpace ℝ (Fin n))
    (hξ : HasLaw ξ μ P) (hη : HasLaw η μ P) (h_indep : IndepFun ξ η P)
    (hg : AEMeasurable g μ) (h_memLp : MemLp id 2 μ)
    (hg_sq : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (hgx_sq : Integrable (fun x => ‖g x‖ ^ 2 * ‖x - meanPosition μ‖ ^ 2) μ) :
    variance (fun ω => ⟪g (ξ ω), ξ ω - meanPosition μ⟫_ℝ) P ≤
      variance (fun ω => ⟪g (ξ ω), ξ ω - η ω⟫_ℝ) P := by
  let m : EuclideanSpace ℝ (Fin n) := meanPosition μ
  have hm_int : Integrable id μ := h_memLp.integrable one_le_two
  have hm_int' : Integrable (fun y : EuclideanSpace ℝ (Fin n) => y) μ := hm_int
  have hc_memLp : MemLp (fun y : EuclideanSpace ℝ (Fin n) => y - m) 2 μ :=
    h_memLp.sub (memLp_const m)
  have hc_sq : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y - m‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hc_memLp.aestronglyMeasurable).1 hc_memLp
  have h_pair_int := quad_pair_inner_integrable μ hg h_memLp hg_sq
  have h_pair_sq_int := quad_pair_inner_sq_integrable μ hg h_memLp hg_sq hgx_sq
  have hx_sq_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ⟪g x, x - m⟫_ℝ ^ 2) μ := by
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ⟪g x, x - m⟫_ℝ ^ 2) μ :=
      ((continuous_inner.measurable.comp_aemeasurable
        (hg.prodMk (measurable_id.sub measurable_const).aemeasurable)).pow_const
          2).aestronglyMeasurable
    refine hgx_sq.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs ⟪g x, x - m⟫_ℝ]
    simpa [m, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (g x) (x - m)) 2
  have hprod_law : HasLaw (fun ω => (ξ ω, η ω)) (μ.prod μ) P := h_indep.hasLaw_prod hξ hη
  have hgξ : AEMeasurable (fun ω => g (ξ ω)) P :=
    (hξ.map_eq ▸ hg).comp_aemeasurable hξ.aemeasurable
  have haesm1 : AEStronglyMeasurable (fun ω => ⟪g (ξ ω), ξ ω - m⟫_ℝ) P :=
    (continuous_inner.measurable.comp_aemeasurable
      (hgξ.prodMk (hξ.aemeasurable.sub measurable_const.aemeasurable))).aestronglyMeasurable
  have haesm2 : AEStronglyMeasurable (fun ω => ⟪g (ξ ω), ξ ω - η ω⟫_ℝ) P :=
    (continuous_inner.measurable.comp_aemeasurable
      (hgξ.prodMk (hξ.aemeasurable.sub hη.aemeasurable))).aestronglyMeasurable
  have hX1_memLp : MemLp (fun ω => ⟪g (ξ ω), ξ ω - m⟫_ℝ) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm haesm1]
    simpa [Function.comp_def, Real.norm_eq_abs, sq_abs] using hξ.integrable_comp hx_sq_int
  have hX2_memLp : MemLp (fun ω => ⟪g (ξ ω), ξ ω - η ω⟫_ℝ) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm haesm2]
    simpa [Function.comp_def, Real.norm_eq_abs, sq_abs] using
      hprod_law.integrable_comp h_pair_sq_int
  rw [variance_eq_sub hX1_memLp, variance_eq_sub hX2_memLp]
  have hmean :=
    quadratic_batchMean_expectation_preserved P μ g ξ η hξ hη h_indep hg hm_int h_pair_int
  have h2nd : ∫ ω, ⟪g (ξ ω), ξ ω - m⟫_ℝ ^ 2 ∂P ≤ ∫ ω, ⟪g (ξ ω), ξ ω - η ω⟫_ℝ ^ 2 ∂P := by
    have hL : ∫ ω, ⟪g (ξ ω), ξ ω - m⟫_ℝ ^ 2 ∂P = ∫ x, ⟪g x, x - m⟫_ℝ ^ 2 ∂μ :=
      hξ.integral_comp hx_sq_int.aestronglyMeasurable
    have hR : ∫ ω, ⟪g (ξ ω), ξ ω - η ω⟫_ℝ ^ 2 ∂P =
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ⟪g p.1, p.1 - p.2⟫_ℝ ^ 2 ∂(μ.prod μ) :=
      hprod_law.integral_comp h_pair_sq_int.aestronglyMeasurable
    rw [hL, hR, integral_prod _ h_pair_sq_int]
    refine integral_mono_ae hx_sq_int h_pair_sq_int.integral_prod_left
      (Filter.Eventually.of_forall fun x => ?_)
    have hpt : (fun y : EuclideanSpace ℝ (Fin n) => ⟪g x, x - y⟫_ℝ ^ 2) =
        fun y => (⟪g x, x - m⟫_ℝ ^ 2 - (2 : ℝ) * ⟪g x, x - m⟫_ℝ * ⟪g x, y - m⟫_ℝ) +
          ⟪g x, y - m⟫_ℝ ^ 2 := by
      ext y; have hsub : x - y = (x - m) - (y - m) := by abel
      rw [hsub, inner_sub_right]; ring
    have hlin0 : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ⟪y - m, g x⟫_ℝ) μ :=
      (hc_memLp.integrable one_le_two).inner_const (g x)
    have hlin : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ⟪g x, y - m⟫_ℝ) μ := by
      simpa only [real_inner_comm] using hlin0
    have hsq_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ⟪g x, y - m⟫_ℝ ^ 2) μ := by
      refine (hc_sq.const_mul (‖g x‖ ^ 2)).mono'
        ((continuous_inner.measurable.comp_aemeasurable
          (aemeasurable_const.prodMk
            (measurable_id.sub measurable_const).aemeasurable)).pow_const
              2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs ⟪g x, y - m⟫_ℝ, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (g x) (y - m)) 2
    have hzero := quad_centered_inner_integral_zero μ hm_int' hc_memLp (g x)
    have hsub_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        ⟪g x, x - m⟫_ℝ ^ 2 - (2 : ℝ) * ⟪g x, x - m⟫_ℝ * ⟪g x, y - m⟫_ℝ) μ :=
      (integrable_const _).sub (hlin.const_mul _)
    dsimp only
    rw [hpt, integral_add hsub_y hsq_y, integral_sub (integrable_const _) (hlin.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hzero]
    have hnonneg : 0 ≤ ∫ y, ⟪g x, y - m⟫_ℝ ^ 2 ∂μ := integral_nonneg fun y => sq_nonneg _
    linarith
  simp only [Pi.pow_apply]; dsimp only [m] at h2nd ⊢; rw [hmean]; linarith [h2nd]

/-! ### Singular Kernel Oddness Cancellation and Mollified Bias (`Remark 3`) -/

/-- Mollified Euclidean norm `‖z‖_ε = √(‖z‖² + ε²)` (`Remark 3`). -/
def mollifiedNorm {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (‖z‖ ^ 2 + ε ^ 2)

theorem mollifiedNorm_def {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    mollifiedNorm ε z = Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := rfl

@[simp]
theorem mollifiedNorm_neg {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    mollifiedNorm ε (-z) = mollifiedNorm ε z := by simp [mollifiedNorm_def]

theorem norm_le_mollifiedNorm {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ≤ mollifiedNorm ε z := by
  rw [mollifiedNorm_def]
  calc
    ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

/-- Mollified gradient of the logarithmic Keller-Segel kernel `∇W_ε(z) = -z / (‖z‖² + ε²)`. -/
def mollifiedLogGrad {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (-(1 : ℝ) / (‖z‖ ^ 2 + ε ^ 2)) • z

theorem mollifiedLogGrad_def {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    mollifiedLogGrad ε z = (-(1 : ℝ) / (‖z‖ ^ 2 + ε ^ 2)) • z := rfl

@[simp]
theorem mollifiedLogGrad_zero {n : ℕ} (ε : ℝ) :
    mollifiedLogGrad ε (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [mollifiedLogGrad_def]

/-- Oddness of the mollified logarithmic gradient: `∇W_ε(-z) = -∇W_ε(z)`. -/
theorem mollifiedLogGrad_odd {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    mollifiedLogGrad ε (-z) = -mollifiedLogGrad ε z := by simp [mollifiedLogGrad_def]

/-- Gradient of the mollified logarithmic kernel `W_ε(z) = -log ‖z‖_ε`:
for `ε ≠ 0` or `z ≠ 0`, `∇ W_ε(z) = mollifiedLogGrad ε z = -z / (‖z‖² + ε²)`. -/
theorem gradient_mollifiedLogKernel {n : ℕ} (ε : ℝ) {z : EuclideanSpace ℝ (Fin n)}
    (hεz : ε ≠ 0 ∨ z ≠ 0) :
    gradient (fun y => -Real.log (mollifiedNorm ε y)) z = mollifiedLogGrad ε z := by
  have hpos : 0 < ‖z‖ ^ 2 + ε ^ 2 := by
    rcases hεz with hε | hz
    · positivity
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)) (sq_nonneg ε)
  have hs_ne : Real.sqrt (‖z‖ ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hr2 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 + ε ^ 2)
      ((2 : ℝ) • z) z := by
    simpa only [show ((2 : ℝ) / 2) = 1 from by norm_num, one_mul] using
      TauCeti.hasGradientAt_mul_norm_sq_add (2 : ℝ) (ε ^ 2) z
  have hsqrt : HasGradientAt (fun y => Real.sqrt (‖y‖ ^ 2 + ε ^ 2))
      ((1 / (2 * Real.sqrt (‖z‖ ^ 2 + ε ^ 2))) • ((2 : ℝ) • z)) z :=
    HasDerivAt.comp_hasGradientAt (g := fun y => ‖y‖ ^ 2 + ε ^ 2)
      (Real.hasDerivAt_sqrt hpos.ne') hr2
  have hlog : HasGradientAt (fun y => -Real.log (Real.sqrt (‖y‖ ^ 2 + ε ^ 2)))
      ((-(Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹) •
        ((1 / (2 * Real.sqrt (‖z‖ ^ 2 + ε ^ 2))) • ((2 : ℝ) • z))) z :=
    HasDerivAt.comp_hasGradientAt (g := fun y => Real.sqrt (‖y‖ ^ 2 + ε ^ 2))
      (Real.hasDerivAt_log hs_ne).neg hsqrt
  simp_rw [mollifiedNorm_def]
  rw [hlog.gradient, mollifiedLogGrad_def, smul_smul, smul_smul]
  congr 1
  field_simp; rw [Real.sq_sqrt hpos.le]

/-- Gradient of the singular logarithmic interaction kernel `W(z) = -log ‖z‖` away from the
origin (`z ≠ 0`): `∇ W(z) = -(1 / ‖z‖²) z`. -/
theorem gradient_logKernel {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    gradient (fun y => -Real.log ‖y‖) z = (-(1 : ℝ) / ‖z‖ ^ 2) • z := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin n) => -Real.log ‖y‖) =
      fun y => -Real.log (mollifiedNorm 0 y) := by
    ext y; simp [mollifiedNorm_def, Real.sqrt_sq (norm_nonneg y)]
  rw [hfn, gradient_mollifiedLogKernel 0 (Or.inr hz), mollifiedLogGrad_def]; simp

/-- Antisymmetrization of a double integral against any odd kernel `K (-z) = -K z` (`Remark 3`):
`∫ ∫ ⟨g(x), K(x - y)⟩ dμ(y) dμ(x) = (1 / 2) ∫ ∫ ⟨g(x) - g(y), K(x - y)⟩ dμ(y) dμ(x)`. -/
theorem oddKernel_doubleIntegral_antisymmetrize {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ]
    (g K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hK : ∀ z, K (-z) = -K z)
    (h_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪g p.1, K (p.1 - p.2)⟫_ℝ) (μ.prod μ)) :
    ∫ x, ∫ y, ⟪g x, K (x - y)⟫_ℝ ∂μ ∂μ =
      (1 / 2 : ℝ) * ∫ x, ∫ y, ⟪g x - g y, K (x - y)⟫_ℝ ∂μ ∂μ := by
  have hswap : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have h_int_swap : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪g p.2, K (p.2 - p.1)⟫_ℝ) (μ.prod μ) :=
    (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2 h_int
  have h_int_2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪g p.2, K (p.1 - p.2)⟫_ℝ) (μ.prod μ) := by
    refine h_int_swap.neg.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.neg_apply]; rw [← neg_sub p.1 p.2, hK (p.1 - p.2), inner_neg_right, neg_neg]
  have h_neg_int :
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ⟪g p.2, K (p.1 - p.2)⟫_ℝ
          ∂(μ.prod μ) =
        - ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ⟪g p.1, K (p.1 - p.2)⟫_ℝ
          ∂(μ.prod μ) := by
    have hs := hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => ⟪g p.1, K (p.1 - p.2)⟫_ℝ)
    have hneg : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ⟪g p.2, K (p.2 - p.1)⟫_ℝ) = fun p => -⟪g p.2, K (p.1 - p.2)⟫_ℝ := by
      ext p; rw [← neg_sub p.1 p.2, hK (p.1 - p.2), inner_neg_right]
    dsimp only [Prod.swap] at hs; rw [hneg, integral_neg] at hs; linarith
  have hLHS : ∫ x, ∫ y, ⟪g x, K (x - y)⟫_ℝ ∂μ ∂μ =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ⟪g p.1, K (p.1 - p.2)⟫_ℝ ∂(μ.prod μ) := (integral_prod _ h_int).symm
  have hRHS : ∫ x, ∫ y, ⟪g x - g y, K (x - y)⟫_ℝ ∂μ ∂μ =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ⟪g p.1, K (p.1 - p.2)⟫_ℝ - ⟪g p.2, K (p.1 - p.2)⟫_ℝ ∂(μ.prod μ) := by
    simp_rw [inner_sub_left]; exact (integral_prod _ (h_int.sub h_int_2)).symm
  rw [hLHS, hRHS, integral_sub h_int h_int_2, h_neg_int]; ring

/-- Pointwise norm of `∇W_ε(z) - ∇W(z)` for `z ≠ 0`: `ε² / (‖z‖ (‖z‖² + ε²))`. -/
theorem mollifiedLogGrad_sub_singular_norm {n : ℕ} (ε : ℝ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ‖mollifiedLogGrad ε z - (-(1 : ℝ) / ‖z‖ ^ 2) • z‖ =
      ε ^ 2 / (‖z‖ * (‖z‖ ^ 2 + ε ^ 2)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hden : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  rw [mollifiedLogGrad_def, ← sub_smul]
  have hcoeff : -(1 : ℝ) / (‖z‖ ^ 2 + ε ^ 2) - -(1 : ℝ) / ‖z‖ ^ 2 =
      ε ^ 2 / (‖z‖ ^ 2 * (‖z‖ ^ 2 + ε ^ 2)) := by field_simp; ring
  rw [hcoeff, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp

/-- `O(ε²)` antisymmetrized mollification error bound (`Remark 3`): for `L`-Lipschitz `g`
and `x ≠ y`,
`‖⟪g(x) - g(y), ∇W_ε(x - y) - ∇W(x - y)⟫‖ ≤ L ε² / (‖x - y‖² + ε²)`. -/
theorem mollifiedLogGrad_antisym_error_le {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L ε : ℝ} (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ‖⟪g x - g y,
      mollifiedLogGrad ε (x - y) - (-(1 : ℝ) / ‖x - y‖ ^ 2) • (x - y)⟫_ℝ‖ ≤
      L * ε ^ 2 / (‖x - y‖ ^ 2 + ε ^ 2) := by
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hzn : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
  have hden : 0 < ‖x - y‖ ^ 2 + ε ^ 2 := by positivity
  calc
    ‖⟪g x - g y,
        mollifiedLogGrad ε (x - y) - (-(1 : ℝ) / ‖x - y‖ ^ 2) • (x - y)⟫_ℝ‖
      ≤ ‖g x - g y‖ *
          ‖mollifiedLogGrad ε (x - y) - (-(1 : ℝ) / ‖x - y‖ ^ 2) • (x - y)‖ :=
        norm_inner_le_norm _ _
    _ ≤ (L * ‖x - y‖) * (ε ^ 2 / (‖x - y‖ * (‖x - y‖ ^ 2 + ε ^ 2))) := by
        rw [mollifiedLogGrad_sub_singular_norm ε hne]
        exact mul_le_mul_of_nonneg_right (hg x y) (by positivity)
    _ = L * ε ^ 2 / (‖x - y‖ ^ 2 + ε ^ 2) := by field_simp

/-- Global integrated `O(ε²)` bias bound from odd-kernel antisymmetrization (`Remark 3`):
for `L`-Lipschitz `g`,
`|∫ ∫ ⟨g(x), ∇W_ε(x - y)⟩ dμ(y) dμ(x) - ∫ ∫ ⟨g(x), ∇W(x - y)⟩ dμ(y) dμ(x)| ≤
(L / 2) * (∫ ∫ ‖x - y‖⁻² dμ(y) dμ(x)) * ε²`. -/
theorem mollifiedLogGrad_doubleIntegral_bias_le {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ]
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ} (ε : ℝ) (hL : 0 ≤ L) (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (h_int_moll : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪g p.1, mollifiedLogGrad ε (p.1 - p.2)⟫_ℝ) (μ.prod μ))
    (h_int_sing : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪g p.1, (-(1 : ℝ) / ‖p.1 - p.2‖ ^ 2) • (p.1 - p.2)⟫_ℝ) (μ.prod μ))
    (h_int_inv : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      1 / ‖p.1 - p.2‖ ^ 2) (μ.prod μ)) :
    |∫ x, ∫ y, ⟪g x, mollifiedLogGrad ε (x - y)⟫_ℝ ∂μ ∂μ -
      ∫ x, ∫ y, ⟪g x, (-(1 : ℝ) / ‖x - y‖ ^ 2) • (x - y)⟫_ℝ ∂μ ∂μ| ≤
      (L / 2) * (∫ x, ∫ y, 1 / ‖x - y‖ ^ 2 ∂μ ∂μ) * ε ^ 2 := by
  let K₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := mollifiedLogGrad ε
  let K₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z => (-(1 : ℝ) / ‖z‖ ^ 2) • z
  have hK₁ : ∀ z, K₁ (-z) = -K₁ z := mollifiedLogGrad_odd ε
  have hK₂ : ∀ z, K₂ (-z) = -K₂ z := fun z => by simp [K₂]
  have hint_anti : ∀ K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ z, K (-z) = -K z) →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ⟪g p.1, K (p.1 - p.2)⟫_ℝ) (μ.prod μ) →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ⟪g p.1 - g p.2, K (p.1 - p.2)⟫_ℝ) (μ.prod μ) := by
    intro K hK h_int
    have h_swap : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ⟪g p.2, K (p.2 - p.1)⟫_ℝ) (μ.prod μ) :=
      (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).2 h_int
    have h_2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ⟪g p.2, K (p.1 - p.2)⟫_ℝ) (μ.prod μ) := by
      refine h_swap.neg.congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [Pi.neg_apply]; rw [← neg_sub p.1 p.2, hK (p.1 - p.2), inner_neg_right, neg_neg]
    exact (h_int.sub h_2).congr (Filter.Eventually.of_forall fun p => by
      rw [Pi.sub_apply, ← inner_sub_left])
  have h_anti_1 := hint_anti K₁ hK₁ h_int_moll
  have h_anti_2 := hint_anti K₂ hK₂ h_int_sing
  have h_diff_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪g p.1 - g p.2, K₁ (p.1 - p.2) - K₂ (p.1 - p.2)⟫_ℝ) (μ.prod μ) :=
    (h_anti_1.sub h_anti_2).congr (Filter.Eventually.of_forall fun p => by
      rw [Pi.sub_apply, ← inner_sub_right])
  have h_eq :
      ∫ x, ∫ y, ⟪g x, K₁ (x - y)⟫_ℝ ∂μ ∂μ - ∫ x, ∫ y, ⟪g x, K₂ (x - y)⟫_ℝ ∂μ ∂μ =
        (1 / 2 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ⟪g p.1 - g p.2, K₁ (p.1 - p.2) - K₂ (p.1 - p.2)⟫_ℝ ∂(μ.prod μ) := by
    rw [oddKernel_doubleIntegral_antisymmetrize μ g K₁ hK₁ h_int_moll,
      oddKernel_doubleIntegral_antisymmetrize μ g K₂ hK₂ h_int_sing,
      ← integral_prod _ h_anti_1, ← integral_prod _ h_anti_2, ← mul_sub,
      ← integral_sub h_anti_1 h_anti_2]
    simp_rw [inner_sub_right]
  have h_pt : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖⟪g p.1 - g p.2, K₁ (p.1 - p.2) - K₂ (p.1 - p.2)⟫_ℝ‖ ≤
        (L * ε ^ 2) * (1 / ‖p.1 - p.2‖ ^ 2) := by
    intro p
    by_cases hp : p.1 = p.2
    · rw [hp, sub_self, inner_zero_left, norm_zero]
      exact mul_nonneg (mul_nonneg hL (sq_nonneg ε)) (by positivity)
    · have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
      have h_pos : 0 < ‖p.1 - p.2‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
      have h_err := mollifiedLogGrad_antisym_error_le g (ε := ε) hg hp
      have h_div : L * ε ^ 2 / (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ≤
          (L * ε ^ 2) * (1 / ‖p.1 - p.2‖ ^ 2) := by
        rw [← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_left (mul_nonneg hL (sq_nonneg ε)) h_pos
          (le_add_of_nonneg_right (sq_nonneg ε))
      exact h_err.trans h_div
  have h_int_bound :
      ‖∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ⟪g p.1 - g p.2, K₁ (p.1 - p.2) - K₂ (p.1 - p.2)⟫_ℝ ∂(μ.prod μ)‖ ≤
        (L * ε ^ 2) * ∫ x, ∫ y, 1 / ‖x - y‖ ^ 2 ∂μ ∂μ := by
    calc
      ‖∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ⟪g p.1 - g p.2, K₁ (p.1 - p.2) - K₂ (p.1 - p.2)⟫_ℝ ∂(μ.prod μ)‖
        ≤ ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            ‖⟪g p.1 - g p.2, K₁ (p.1 - p.2) - K₂ (p.1 - p.2)⟫_ℝ‖ ∂(μ.prod μ) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            (L * ε ^ 2) * (1 / ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ) :=
          integral_mono h_diff_int.norm (h_int_inv.const_mul (L * ε ^ 2)) h_pt
      _ = (L * ε ^ 2) * ∫ x, ∫ y, 1 / ‖x - y‖ ^ 2 ∂μ ∂μ := by
          rw [integral_const_mul, integral_prod _ h_int_inv]
  change |∫ x, ∫ y, ⟪g x, K₁ (x - y)⟫_ℝ ∂μ ∂μ -
    ∫ x, ∫ y, ⟪g x, K₂ (x - y)⟫_ℝ ∂μ ∂μ| ≤ _
  rw [h_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
  calc
    (1 / 2 : ℝ) * ‖∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ⟪g p.1 - g p.2, K₁ (p.1 - p.2) - K₂ (p.1 - p.2)⟫_ℝ ∂(μ.prod μ)‖
      ≤ (1 / 2 : ℝ) * ((L * ε ^ 2) * ∫ x, ∫ y, 1 / ‖x - y‖ ^ 2 ∂μ ∂μ) :=
        mul_le_mul_of_nonneg_left h_int_bound (by positivity)
    _ = (L / 2) * (∫ x, ∫ y, 1 / ‖x - y‖ ^ 2 ∂μ ∂μ) * ε ^ 2 := by ring

/-! ### Tensor-Product Time Sampling (`eq:mean_est`, `eq:interior_est`) -/

/-- Per-time-node batch mean estimator (`eq:mean_est`) at time node `i`:
`m̂(t_i) = (1 / Mper) ∑ j, F (t i) (x₀ i j) (r i j)`. -/
def tensorBatchMean {NT Mper : ℕ} {E F_sp : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → F_sp → E) (t : Fin NT → ℝ)
    (x₀ : Fin NT → Fin Mper → E) (r : Fin NT → Fin Mper → F_sp) (i : Fin NT) : E :=
  (1 / (Mper : ℝ)) • ∑ j : Fin Mper, F (t i) (x₀ i j) (r i j)

theorem tensorBatchMean_def {NT Mper : ℕ} {E F_sp : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → F_sp → E) (t : Fin NT → ℝ)
    (x₀ : Fin NT → Fin Mper → E) (r : Fin NT → Fin Mper → F_sp) (i : Fin NT) :
    tensorBatchMean F t x₀ r i =
      (1 / (Mper : ℝ)) • ∑ j : Fin Mper, F (t i) (x₀ i j) (r i j) := rfl

/-- Unbiasedness of `tensorBatchMean` at a fixed time node `t i` (`eq:mean_est`). -/
theorem tensorBatchMean_unbiased {NT Mper : ℕ} [NeZero Mper] {E F_sp : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [MeasurableSpace E] [MeasurableSpace F_sp] (ν : Measure (E × F_sp))
    (F : ℝ → E → F_sp → E) (t : Fin NT → ℝ)
    (x₀ : Fin NT → Fin Mper → Ω → E) (r : Fin NT → Fin Mper → Ω → F_sp) (i : Fin NT)
    (h_law : ∀ j : Fin Mper, HasLaw (fun ω => (x₀ i j ω, r i j ω)) ν P)
    (h_int : Integrable (fun p : E × F_sp => F (t i) p.1 p.2) ν) :
    ∫ ω, tensorBatchMean F t (fun i' j => x₀ i' j ω) (fun i' j => r i' j ω) i ∂P =
      ∫ p : E × F_sp, F (t i) p.1 p.2 ∂ν := by
  have hj_int : ∀ j : Fin Mper, Integrable (fun ω => F (t i) (x₀ i j ω) (r i j ω)) P :=
    fun j => (h_law j).integrable_comp h_int
  have hj_exp : ∀ j : Fin Mper,
      ∫ ω, F (t i) (x₀ i j ω) (r i j ω) ∂P = ∫ p : E × F_sp, F (t i) p.1 p.2 ∂ν :=
    fun j => (h_law j).integral_comp h_int.aestronglyMeasurable
  simp_rw [tensorBatchMean_def, integral_smul]
  rw [integral_finsetSum Finset.univ fun j _ => hj_int j]
  simp_rw [hj_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hM : (Mper : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mper)
  rw [← Nat.cast_smul_eq_nsmul ℝ Mper, smul_smul, one_div_mul_cancel hM, one_smul]

/-- Naive time-averaging bias: averaging `mMean (t m)` over `M` random times
`t m ~ uniformMeasure 0 T` (`0 < T`) yields the time-averaged mean `(1 / T) ∫_0^T mMean(s) ds`. -/
theorem naiveTimeSampleMean_expectation {M : ℕ} [NeZero M] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (hT : 0 < T) (t : Fin M → Ω → ℝ) (mMean : ℝ → E)
    (ht_law : ∀ m : Fin M, HasLaw (t m) (TauCeti.Probability.uniformMeasure 0 T) P)
    (hm_int : IntervalIntegrable mMean volume 0 T) :
    ∫ ω, (1 / (M : ℝ)) • ∑ m : Fin M, mMean (t m ω) ∂P =
      (1 / T) • ∫ s in (0 : ℝ)..T, mMean s := by
  have hunif_int : Integrable mMean (TauCeti.Probability.uniformMeasure 0 T) :=
    TauCeti.Probability.integrable_uniformMeasure
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hm_int)
  have hm_int_P : ∀ m : Fin M, Integrable (fun ω => mMean (t m ω)) P :=
    fun m => (ht_law m).integrable_comp hunif_int
  have hm : ∀ m : Fin M, ∫ ω, mMean (t m ω) ∂P = (1 / T) • ∫ s in (0 : ℝ)..T, mMean s := by
    intro m
    have hcomp : ∫ ω, mMean (t m ω) ∂P =
        ∫ s, mMean s ∂(TauCeti.Probability.uniformMeasure 0 T) :=
      (ht_law m).integral_comp hunif_int.aestronglyMeasurable
    rw [hcomp, TauCeti.Probability.integral_uniformMeasure hT.le, sub_zero, inv_eq_one_div]
  rw [integral_smul, integral_finsetSum Finset.univ fun m _ => hm_int_P m]
  simp_rw [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [← Nat.cast_smul_eq_nsmul ℝ M, smul_smul, one_div_mul_cancel hM, one_smul]

/-- Tensor-product interior Monte Carlo estimator (`eq:interior_est`):
`(T / NT) ∑ i, (1 / Mper) ∑ j, integrand (t i) (x₀ i j) (r i j)`. -/
def tensorInteriorEstimator {NT Mper : ℕ} {E F_sp : Type*}
    (T : ℝ) (integrand : ℝ → E → F_sp → ℝ)
    (t : Fin NT → ℝ) (x₀ : Fin NT → Fin Mper → E) (r : Fin NT → Fin Mper → F_sp) : ℝ :=
  (T / (NT : ℝ)) * ∑ i : Fin NT,
    (1 / (Mper : ℝ)) * ∑ j : Fin Mper, integrand (t i) (x₀ i j) (r i j)

theorem tensorInteriorEstimator_def {NT Mper : ℕ} {E F_sp : Type*}
    (T : ℝ) (integrand : ℝ → E → F_sp → ℝ)
    (t : Fin NT → ℝ) (x₀ : Fin NT → Fin Mper → E) (r : Fin NT → Fin Mper → F_sp) :
    tensorInteriorEstimator T integrand t x₀ r =
      (T / (NT : ℝ)) * ∑ i : Fin NT,
        (1 / (Mper : ℝ)) * ∑ j : Fin Mper, integrand (t i) (x₀ i j) (r i j) := rfl

/-- Exact unbiasedness of `tensorInteriorEstimator` (`eq:interior_est`) when
`t i ~ uniformMeasure 0 T` and `(x₀ i j, r i j) ~ ν` are independent for each `(i, j)`. -/
theorem tensorInteriorEstimator_unbiased {NT Mper : ℕ} [NeZero NT] [NeZero Mper]
    {E F_sp : Type*} [MeasurableSpace E] [MeasurableSpace F_sp]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure (E × F_sp)) [IsProbabilityMeasure ν]
    (T : ℝ) (hT : 0 < T) (integrand : ℝ → E → F_sp → ℝ)
    (t : Fin NT → Ω → ℝ) (x₀ : Fin NT → Fin Mper → Ω → E) (r : Fin NT → Fin Mper → Ω → F_sp)
    (ht : ∀ i : Fin NT, HasLaw (t i) (TauCeti.Probability.uniformMeasure 0 T) P)
    (hxr : ∀ i : Fin NT, ∀ j : Fin Mper, HasLaw (fun ω => (x₀ i j ω, r i j ω)) ν P)
    (h_indep : ∀ i : Fin NT, ∀ j : Fin Mper, IndepFun (t i) (fun ω => (x₀ i j ω, r i j ω)) P)
    (h_int : Integrable (fun q : ℝ × (E × F_sp) => integrand q.1 q.2.1 q.2.2)
      ((TauCeti.Probability.uniformMeasure 0 T).prod ν)) :
    ∫ ω, tensorInteriorEstimator T integrand
        (fun i => t i ω) (fun i j => x₀ i j ω) (fun i j => r i j ω) ∂P =
      ∫ s in (0 : ℝ)..T, ∫ p : E × F_sp, integrand s p.1 p.2 ∂ν := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 T) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hT
  have hij_law : ∀ i : Fin NT, ∀ j : Fin Mper,
      HasLaw (fun ω => (t i ω, (x₀ i j ω, r i j ω)))
        ((TauCeti.Probability.uniformMeasure 0 T).prod ν) P :=
    fun i j => (h_indep i j).hasLaw_prod (ht i) (hxr i j)
  have hij_int : ∀ i : Fin NT, ∀ j : Fin Mper,
      Integrable (fun ω => integrand (t i ω) (x₀ i j ω) (r i j ω)) P :=
    fun i j => (hij_law i j).integrable_comp h_int
  have hij_exp : ∀ i : Fin NT, ∀ j : Fin Mper,
      ∫ ω, integrand (t i ω) (x₀ i j ω) (r i j ω) ∂P =
        (1 / T) * ∫ s in (0 : ℝ)..T, ∫ p : E × F_sp, integrand s p.1 p.2 ∂ν := by
    intro i j
    have hcomp : ∫ ω, integrand (t i ω) (x₀ i j ω) (r i j ω) ∂P =
        ∫ q : ℝ × (E × F_sp), integrand q.1 q.2.1 q.2.2 ∂
          ((TauCeti.Probability.uniformMeasure 0 T).prod ν) := by
      simpa [Function.comp_def] using (hij_law i j).integral_comp h_int.aestronglyMeasurable
    rw [hcomp, integral_prod _ h_int,
      TauCeti.Probability.integral_uniformMeasure hT.le, sub_zero, inv_eq_one_div, smul_eq_mul]
  have hi_int : ∀ i : Fin NT, Integrable (fun ω => (1 / (Mper : ℝ)) *
      ∑ j : Fin Mper, integrand (t i ω) (x₀ i j ω) (r i j ω)) P :=
    fun i => (integrable_finsetSum Finset.univ fun j _ => hij_int i j).const_mul (1 / (Mper : ℝ))
  simp_rw [tensorInteriorEstimator_def, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ => hi_int i]
  have hi_exp : ∀ i : Fin NT,
      (∫ ω, (1 / (Mper : ℝ)) * ∑ j : Fin Mper, integrand (t i ω) (x₀ i j ω) (r i j ω) ∂P) =
        (1 / T) * ∫ s in (0 : ℝ)..T, ∫ p : E × F_sp, integrand s p.1 p.2 ∂ν := by
    intro i; rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hij_int i j]
    simp_rw [hij_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM : (Mper : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mper)
    field_simp
  simp_rw [hi_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (NT : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne NT)
  have hT0 : T ≠ 0 := hT.ne'
  field_simp

/-- Exact expectation of `tensorInteriorEstimator` (`eq:interior_est`) for fixed deterministic
quadrature nodes `t : Fin NT → ℝ` and identically distributed spatial draws
`(x₀ i j, r i j) ~ ν`. -/
theorem tensorInteriorEstimator_expectation_fixedNodes {NT Mper : ℕ} [NeZero Mper]
    {E F_sp : Type*} [MeasurableSpace E] [MeasurableSpace F_sp]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure (E × F_sp))
    (T : ℝ) (integrand : ℝ → E → F_sp → ℝ) (t : Fin NT → ℝ)
    (x₀ : Fin NT → Fin Mper → Ω → E) (r : Fin NT → Fin Mper → Ω → F_sp)
    (hxr : ∀ i : Fin NT, ∀ j : Fin Mper, HasLaw (fun ω => (x₀ i j ω, r i j ω)) ν P)
    (h_int : ∀ i : Fin NT, Integrable (fun p : E × F_sp => integrand (t i) p.1 p.2) ν) :
    ∫ ω, tensorInteriorEstimator T integrand t (fun i j => x₀ i j ω) (fun i j => r i j ω) ∂P =
      (T / (NT : ℝ)) * ∑ i : Fin NT, ∫ p : E × F_sp, integrand (t i) p.1 p.2 ∂ν := by
  have hij_int : ∀ i : Fin NT, ∀ j : Fin Mper,
      Integrable (fun ω => integrand (t i) (x₀ i j ω) (r i j ω)) P :=
    fun i j => (hxr i j).integrable_comp (h_int i)
  have hij_exp : ∀ i : Fin NT, ∀ j : Fin Mper,
      ∫ ω, integrand (t i) (x₀ i j ω) (r i j ω) ∂P =
        ∫ p : E × F_sp, integrand (t i) p.1 p.2 ∂ν :=
    fun i j => (hxr i j).integral_comp (h_int i).aestronglyMeasurable
  have hi_int : ∀ i : Fin NT, Integrable (fun ω => (1 / (Mper : ℝ)) *
      ∑ j : Fin Mper, integrand (t i) (x₀ i j ω) (r i j ω)) P :=
    fun i => (integrable_finsetSum Finset.univ fun j _ => hij_int i j).const_mul (1 / (Mper : ℝ))
  simp_rw [tensorInteriorEstimator_def, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ => hi_int i]
  refine congrArg ((T / (NT : ℝ)) * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hij_int i j]
  simp_rw [hij_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM : (Mper : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mper)
  field_simp

/-- Exact expectation of the in-batch quadratic interaction estimator at a fixed time node
for `Mper ≥ 2` i.i.d. samples `ξ j ~ μ`:
`𝔼[(1/Mper) ∑ j, ⟨g(ξ j), ξ j - (1/Mper) ∑ l, ξ l⟩] = ((Mper - 1)/Mper) ∫ ⟨g(x), x - m⟩ dμ`. -/
theorem tensorQuadInteractionEstimator_expectation {n Mper : ℕ} (hM : 2 ≤ Mper)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : Fin Mper → Ω → EuclideanSpace ℝ (Fin n))
    (hξ : ∀ j : Fin Mper, HasLaw (ξ j) μ P) (h_indep : iIndepFun ξ P)
    (h_int_id : Integrable id μ)
    (h_int_diag : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ⟪g x, x⟫_ℝ) μ)
    (h_int_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => ⟪g p.1, p.2⟫_ℝ)
      (μ.prod μ)) :
    ∫ ω, (1 / (Mper : ℝ)) * ∑ j : Fin Mper,
        ⟪g (ξ j ω), ξ j ω - ((1 / (Mper : ℝ)) • ∑ l : Fin Mper, ξ l ω)⟫_ℝ ∂P =
      ((Mper - 1 : ℝ) / (Mper : ℝ)) * ∫ x, ⟪g x, x - meanPosition μ⟫_ℝ ∂μ := by
  let m : EuclideanSpace ℝ (Fin n) := meanPosition μ
  let A : ℝ := ∫ x, ⟪g x, x⟫_ℝ ∂μ
  let B : ℝ := ∫ x, ⟪g x, m⟫_ℝ ∂μ
  have hcomm_y : ∀ x : EuclideanSpace ℝ (Fin n), ∫ y, ⟪g x, y⟫_ℝ ∂μ = ⟪g x, m⟫_ℝ := by
    intro x; have hcomm := (innerSL ℝ (g x)).integral_comp_comm h_int_id
    change ∫ y, ⟪g x, y⟫_ℝ ∂μ = ⟪g x, ∫ y, y ∂μ⟫_ℝ at hcomm
    rwa [← meanPosition_def] at hcomm
  have hB_eq : ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ⟪g p.1, p.2⟫_ℝ ∂(μ.prod μ) = B := by
    rw [integral_prod _ h_int_prod]; exact integral_congr_ae (Filter.Eventually.of_forall hcomm_y)
  have hB_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ⟪g x, m⟫_ℝ) μ := by
    have h1 := h_int_prod.integral_prod_left
    rwa [show (fun x : EuclideanSpace ℝ (Fin n) => ∫ y, ⟪g x, y⟫_ℝ ∂μ) = fun x => ⟪g x, m⟫_ℝ from
      funext hcomm_y] at h1
  have h_pair_int : ∀ j l : Fin Mper, Integrable (fun ω => ⟪g (ξ j ω), ξ l ω⟫_ℝ) P := by
    intro j l; by_cases hjl : j = l
    · subst hjl; exact (hξ j).integrable_comp h_int_diag
    · exact ((h_indep.indepFun hjl).hasLaw_prod (hξ j) (hξ l)).integrable_comp h_int_prod
  have h_pair_exp : ∀ j l : Fin Mper,
      ∫ ω, ⟪g (ξ j ω), ξ l ω⟫_ℝ ∂P = if l = j then A else B := by
    intro j l; split_ifs with hlj
    · subst hlj
      simpa [Function.comp_def] using (hξ l).integral_comp h_int_diag.aestronglyMeasurable
    · have hcomp := ((h_indep.indepFun (Ne.symm hlj)).hasLaw_prod (hξ j) (hξ l)).integral_comp
        h_int_prod.aestronglyMeasurable
      simpa [Function.comp_def, hB_eq] using hcomp
  have h_rewrite : ∀ ω, (1 / (Mper : ℝ)) *
      ∑ j : Fin Mper, ⟪g (ξ j ω), ξ j ω - ((1 / (Mper : ℝ)) • ∑ l : Fin Mper, ξ l ω)⟫_ℝ =
      (1 / (Mper : ℝ)) * ∑ j : Fin Mper,
        (⟪g (ξ j ω), ξ j ω⟫_ℝ - (1 / (Mper : ℝ)) * ∑ l : Fin Mper, ⟪g (ξ j ω), ξ l ω⟫_ℝ) := by
    intro ω; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sub_right, real_inner_smul_right, inner_sum]
  simp_rw [h_rewrite, integral_const_mul]
  have hj_int : ∀ j : Fin Mper, Integrable (fun ω =>
      ⟪g (ξ j ω), ξ j ω⟫_ℝ - (1 / (Mper : ℝ)) * ∑ l : Fin Mper, ⟪g (ξ j ω), ξ l ω⟫_ℝ) P :=
    fun j => (h_pair_int j j).sub
      ((integrable_finsetSum Finset.univ fun l _ => h_pair_int j l).const_mul (1 / (Mper : ℝ)))
  rw [integral_finsetSum Finset.univ fun j _ => hj_int j]
  have hM_ne : (Mper : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_exp : ∀ j : Fin Mper,
      ∫ ω, (⟪g (ξ j ω), ξ j ω⟫_ℝ - (1 / (Mper : ℝ)) * ∑ l : Fin Mper, ⟪g (ξ j ω), ξ l ω⟫_ℝ) ∂P =
        ((Mper - 1 : ℝ) / (Mper : ℝ)) * (A - B) := by
    intro j
    rw [integral_sub (h_pair_int j j)
      ((integrable_finsetSum Finset.univ fun l _ => h_pair_int j l).const_mul (1 / (Mper : ℝ))),
      integral_const_mul, integral_finsetSum Finset.univ fun l _ => h_pair_int j l,
      h_pair_exp j j]
    simp_rw [h_pair_exp j]
    have hsum_ite : (∑ l : Fin Mper, (if l = j then A else B)) =
        A + ((Mper : ℝ) - 1) * B := by
      rw [← Finset.add_sum_erase Finset.univ (fun l => if l = j then A else B) (Finset.mem_univ j)]
      have herase : ∑ l ∈ Finset.univ.erase j, (if l = j then A else B) =
          ∑ _l ∈ Finset.univ.erase j, B :=
        Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      simp
    rw [hsum_ite]; simp only [↓reduceIte]; field_simp; ring
  simp_rw [hj_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hAB : ∫ x, ⟪g x, x - m⟫_ℝ ∂μ = A - B := by
    simp_rw [inner_sub_right]; exact integral_sub h_int_diag hB_int
  rw [hAB]; field_simp

end Papers.arxiv_2603_16186
