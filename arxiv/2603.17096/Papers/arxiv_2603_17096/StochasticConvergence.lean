/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Toan Nguyen, César A. Uribe,
   "Intrinsic Decentralized Stochastic Riemannian Optimization on Manifolds with Bounded
   Sectional Curvature", arXiv:2603.17096, https://arxiv.org/abs/2603.17096v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17096.Deterministic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Stochastic Consensus and Ergodic Global Optimality Convergence Theorems

This module proves Theorem 1 (`thm:stochastic-consensus`) and Theorem 2 (`thm:function-error`) from
Duc Toan Nguyen and César A. Uribe, *Intrinsic Decentralized Stochastic Riemannian Optimization on
Manifolds with Bounded Sectional Curvature* (`arXiv:2603.17096v1`, Section 3), directly under
standard Lean axioms from the geometric, spectral, and deterministic results in
`Papers.arxiv_2603_17096.Defs` and `Papers.arxiv_2603_17096.Deterministic`.

All required Bochner integrability facts are derived internally from the boundedness of the domain
`X`, the `δ`-Lipschitz regularity of the local objectives, and the measurability fields of
`DRDStochasticRun`.

## Main declarations

* `Papers.arxiv_2603_17096.expected_dist_sq_gradientStep_le`: Equation (5)
  (`𝔼[d^2(x_i^t, y_i^{t+1})] ≤ 2 η_t^2 (σ^2 + δ^2)`).
* `Papers.arxiv_2603_17096.expected_dist_sq_frechetMean_gradientStep_le`: Equation (6)
  (`𝔼[d^2(\bar{x}^t, y_i^{t+1})] ≤ (1 + ξ) 𝔼[d^2(x_i^t, \bar{x}^t)] +`
  `η_t^2 (2 C₁(σ^2 + δ^2) + ξ⁻¹ δ^2)`).
* `stochastic_consensus_bound`: Theorem 1, establishing the `O(1 / t)` network consensus bound
  `∑_{i=1}^n 𝔼[d^2(x_i^t, \bar{x}^t)] ≤ η₀^2 C(ξ) n B / t` for every `t ≥ 1`.
* `Papers.arxiv_2603_17096.gradientStep_optimality_descent`: Equation (9), one-step expected
  suboptimality bound along the local Riemannian gradient update.
* `Papers.arxiv_2603_17096.consensusStep_lyapunov_nonincrease`: Equations (10)–(11), Lyapunov
  non-increase across the intrinsic consensus step.
* `Papers.arxiv_2603_17096.ergodic_iterate_optimality_gap_le`: Equation (12), ergodic optimality
  gap bound for the local iterate tuple `x^t`.
* `ergodic_global_optimality_gap_bound`: Theorem 2, establishing the `O((1 + log T) / √T)`
  ergodic global
  optimality gap bound for every horizon `T ≥ 1`.

## Source correspondence

* `main.tex`:
  * Theorem 1 (`\label{thm:stochastic-consensus}`, lines 308–319, proof lines 449–533):
    `expected_dist_sq_gradientStep_le`, `expected_dist_sq_frechetMean_gradientStep_le`,
    `stochastic_consensus_bound`.
  * Theorem 2 (`\label{thm:function-error}`, lines 326–342, proof lines 541–751):
    `gradientStep_optimality_descent`, `consensusStep_lyapunov_nonincrease`,
    `ergodic_iterate_optimality_gap_le`, `ergodic_global_optimality_gap_bound`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2603_17096

private theorem integrable_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω₀ ↦ ∑ i ∈ s, f i ω₀) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω₀ ↦ ∑ i ∈ insert a s, f i ω₀) = fun ω₀ ↦ f a ω₀ + ∑ i ∈ s, f i ω₀ := by
      ext ω₀; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω₀, ∑ i ∈ s, f i ω₀ ∂μ = ∑ i ∈ s, ∫ ω₀, f i ω₀ ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω₀ ↦ ∑ i ∈ insert a s, f i ω₀) = fun ω₀ ↦ f a ω₀ + ∑ i ∈ s, f i ω₀ := by
      ext ω₀; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem isConstrainedFrechetMean_mem {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {X : Set M} {xs : Fin n → M} {x_bar : M}
    (h : IsConstrainedFrechetMean M X xs x_bar) : x_bar ∈ X :=
  ((isConstrainedFrechetMean_iff (M := M)).mp h).1

private theorem isConstrainedFrechetMean_le {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {X : Set M} {xs : Fin n → M} {x_bar : M}
    (h : IsConstrainedFrechetMean M X xs x_bar) {x : M} (hx : x ∈ X) :
    frechetObjective M xs x_bar ≤ frechetObjective M xs x :=
  ((isConstrainedFrechetMean_iff (M := M)).mp h).2 x hx

section StochasticConvergenceProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem integrable_dist_sq_of_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {u v : Ω → M} (hu_m : StronglyMeasurable u) (hv_m : StronglyMeasurable v)
    (hu : ∀ ω₀ : Ω, u ω₀ ∈ X) (hv : ∀ ω₀ : Ω, v ω₀ ∈ X) :
    Integrable (fun ω₀ ↦ dist (u ω₀) (v ω₀) ^ 2) μ := by
  refine Integrable.of_bound
    ((continuous_dist.pow 2).comp_stronglyMeasurable (hu_m.prodMk hv_m)).aestronglyMeasurable
    (D ^ 2) (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg (hdom.dist_le_diam _ (hu ω₀) _ (hv ω₀)) 2

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem integrable_var_err {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G δ σ : ℝ}
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    Integrable
      (fun ω₀ ↦ ‖run.g_hat t i ω₀ - TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)‖ ^ 2) μ := by
  refine Integrable.of_bound (run.aestronglyMeasurable_var_err t ht i) ((G + δ) ^ 2) ?_
  filter_upwards [run.grad_norm_ae_le t ht i] with ω₀ hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsub :
      ‖run.g_hat t i ω₀ - TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)‖ ≤ G + δ :=
    (norm_sub_le _ _).trans (add_le_add hω (hf.grad_norm_le i _ (run.x_mem t ht i ω₀)))
  exact pow_le_pow_left₀ (norm_nonneg _) hsub 2

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem integrable_grad_sq {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G δ σ : ℝ}
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    Integrable (fun ω₀ ↦ ‖TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)‖ ^ 2) μ := by
  refine Integrable.of_bound (run.aestronglyMeasurable_grad_sq t ht i) (δ ^ 2)
    (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf.grad_norm_le i _ (run.x_mem t ht i ω₀)) 2

private theorem integrable_inner_hat {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G σ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) {z : Ω → M}
    (hz_m : StronglyMeasurable[ℱ t] z) (hz : ∀ ω₀ : Ω, z ω₀ ∈ X) :
    Integrable
      (fun ω₀ ↦ inner ℝ (logMap I M X D (run.x t i ω₀) (z ω₀)) (run.g_hat t i ω₀)) μ := by
  refine Integrable.of_bound (run.aestronglyMeasurable_inner_hat t ht i z hz_m hz) (D * G) ?_
  filter_upwards [run.grad_norm_ae_le t ht i] with ω₀ hω
  rw [Real.norm_eq_abs]
  calc
    |inner ℝ (logMap I M X D (run.x t i ω₀) (z ω₀)) (run.g_hat t i ω₀)|
      ≤ ‖logMap I M X D (run.x t i ω₀) (z ω₀)‖ * ‖run.g_hat t i ω₀‖ := abs_real_inner_le_norm _ _
    _ = dist (run.x t i ω₀) (z ω₀) * ‖run.g_hat t i ω₀‖ := by
        rw [norm_logMap_eq_dist I M hdom (run.x_mem t ht i ω₀) (hz ω₀)]
    _ ≤ D * G :=
        mul_le_mul (hdom.dist_le_diam _ (run.x_mem t ht i ω₀) _ (hz ω₀)) hω (norm_nonneg _)
          hdom.diam_pos.le

private theorem integrable_inner_true {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G δ σ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) {z : Ω → M}
    (hz_m : StronglyMeasurable[ℱ t] z) (hz : ∀ ω₀ : Ω, z ω₀ ∈ X) :
    Integrable
      (fun ω₀ ↦ inner ℝ (logMap I M X D (run.x t i ω₀) (z ω₀))
        (TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀))) μ := by
  refine Integrable.of_bound (run.aestronglyMeasurable_inner_true t ht i z hz_m hz) (D * δ)
    (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
  rw [Real.norm_eq_abs]
  calc
    |inner ℝ (logMap I M X D (run.x t i ω₀) (z ω₀))
        (TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀))|
      ≤ ‖logMap I M X D (run.x t i ω₀) (z ω₀)‖ *
          ‖TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)‖ := abs_real_inner_le_norm _ _
    _ = dist (run.x t i ω₀) (z ω₀) * ‖TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)‖ := by
        rw [norm_logMap_eq_dist I M hdom (run.x_mem t ht i ω₀) (hz ω₀)]
    _ ≤ D * δ :=
        mul_le_mul (hdom.dist_le_diam _ (run.x_mem t ht i ω₀) _ (hz ω₀))
          (hf.grad_norm_le i _ (run.x_mem t ht i ω₀)) (norm_nonneg _) hdom.diam_pos.le

private theorem integrable_obj_gap_of_mem {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Set M} {f : Fin n → M → ℝ} {K_min K_max D δ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (i : Fin n) {u : Ω → M} (hu_m : StronglyMeasurable u) (hu : ∀ ω₀ : Ω, u ω₀ ∈ X)
    {x_star : M} (hx_star : x_star ∈ X) :
    Integrable (fun ω₀ ↦ f i (u ω₀) - f i x_star) μ := by
  let g : X → ℝ := fun p ↦ f i p.1 - f i x_star
  have hg_cont : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨δ, hf.delta_pos.le⟩) fun p q ↦ ?_).continuous
    change |f i p.1 - f i x_star - (f i q.1 - f i x_star)| ≤ δ * dist p.1 q.1
    rw [sub_sub_sub_cancel_right]
    exact lipschitzOn_of_hasBoundedRiemannianGradient I M hdom hf i p.2 q.2
  have hu_sub : StronglyMeasurable (fun ω₀ ↦ (⟨u ω₀, hu ω₀⟩ : X)) :=
    (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp hu_m
  refine Integrable.of_bound (hg_cont.comp_stronglyMeasurable hu_sub).aestronglyMeasurable
    (δ * D) (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (lipschitzOn_of_hasBoundedRiemannianGradient I M hdom hf i (hu ω₀) hx_star).trans
    (mul_le_mul_of_nonneg_left (hdom.dist_le_diam _ (hu ω₀) _ hx_star) hf.delta_pos.le)

private theorem integrable_global_obj_gap_of_mem {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Set M} {f : Fin n → M → ℝ} {K_min K_max D δ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hf : HasBoundedRiemannianGradient I M X f δ)
    {u : Fin n → Ω → M} (hu_m : ∀ i : Fin n, StronglyMeasurable (u i))
    (hu : ∀ i : Fin n, ∀ ω₀ : Ω, u i ω₀ ∈ X)
    {x_star : M} (hx_star : x_star ∈ X) :
    Integrable
      (fun ω₀ ↦ globalObjective f (fun i ↦ u i ω₀) - globalObjective f (fun _ ↦ x_star)) μ := by
  have heq :
      (fun ω₀ ↦ globalObjective f (fun i ↦ u i ω₀) - globalObjective f (fun _ ↦ x_star)) =
        fun ω₀ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (f i (u i ω₀) - f i x_star) := by
    ext ω₀; rw [globalObjective_def, globalObjective_def, ← mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  exact (integrable_finset_sum _ fun i _ ↦
    integrable_obj_gap_of_mem I M μ hdom hf i (hu_m i) (hu i) hx_star).const_mul _

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem sum_stepSize_ge {η₀ : ℝ} (hη₀ : 0 < η₀) {T : ℕ} (hT : 1 ≤ T) :
    η₀ * Real.sqrt (T : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, stepSize η₀ t := by
  have hrew : ∑ t ∈ Finset.Icc 1 T, stepSize η₀ t =
      η₀ * ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (t : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [stepSize_def, div_eq_mul_inv]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sum_inv_sqrt_Icc hT) hη₀.le

/-- **Equation (5).** Expected squared gradient step length:
`𝔼[d^2(x_i^t, y_i^{t+1})] ≤ 2 η_t^2 (σ^2 + δ^2)`. -/
theorem expected_dist_sq_gradientStep_le {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G δ σ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    ∫ ω₀, dist (run.x t i ω₀) (run.y (t + 1) i ω₀) ^ 2 ∂μ ≤
      2 * stepSize (initialStepSize D G) t ^ 2 * (σ ^ 2 + δ ^ 2) := by
  set η₀ := initialStepSize D G
  set η := stepSize η₀ t
  have hη₀_pos : 0 < η₀ := initialStepSize_pos hdom.diam_pos run.g_pos
  have hη₀_le : η₀ ≤ D / G := initialStepSize_le_div D G
  have hη_pos : 0 < η := stepSize_pos hη₀_pos ht
  have hint_step := integrable_dist_sq_of_mem I M μ hdom ((run.x_measurable t ht i).mono (ℱ.le t))
    (run.y_measurable t ht i) (run.x_mem t ht i) (run.y_mem t ht i)
  have hint_var := integrable_var_err I M hf run ht i
  have hint_grad := integrable_grad_sq I M hf run ht i
  have hae :
      (fun ω₀ ↦ dist (run.x t i ω₀) (run.y (t + 1) i ω₀) ^ 2) ≤ᵐ[μ]
        fun ω₀ ↦ 2 * η ^ 2 *
          (‖run.g_hat t i ω₀ - TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)‖ ^ 2 +
            ‖TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)‖ ^ 2) := by
    filter_upwards [run.grad_norm_ae_le t ht i] with ω₀ hω
    have hlog := logMap_gradientStep I M hdom (run.x_mem t ht i ω₀) ht hη₀_pos hη₀_le
      run.g_pos hω
    have hdist_eq :
        dist (run.x t i ω₀) (run.y (t + 1) i ω₀) ^ 2 = η ^ 2 * ‖run.g_hat t i ω₀‖ ^ 2 := by
      rw [← norm_logMap_eq_dist I M hdom (run.x_mem t ht i ω₀) (run.y_mem t ht i ω₀),
        run.y_eq t ht i ω₀, hlog, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos,
        mul_pow]
    set a := run.g_hat t i ω₀
    set b := TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)
    have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
      simpa only [sub_add_cancel] using norm_add_le (a - b) b
    have hsq : ‖a‖ ^ 2 ≤ 2 * (‖a - b‖ ^ 2 + ‖b‖ ^ 2) := by
      have h1 : ‖a‖ ^ 2 ≤ (‖a - b‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖a - b‖ - ‖b‖)]
    rw [hdist_eq]
    nlinarith [sq_nonneg η]
  have hmono := integral_mono_ae hint_step ((hint_var.add hint_grad).const_mul _) hae
  dsimp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add hint_var hint_grad] at hmono
  have hvar_bound :
      ∫ ω₀, ‖run.g_hat t i ω₀ - TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)‖ ^ 2 ∂μ ≤
        σ ^ 2 := by
    rw [← integral_condExp (μ := μ) (ℱ.le t)]
    have hle := integral_mono_ae integrable_condExp (integrable_const _) (run.condExp_var_le t ht i)
    simpa using hle
  have hgrad_bound :
      ∫ ω₀, ‖TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)‖ ^ 2 ∂μ ≤ δ ^ 2 := by
    have hle := integral_mono hint_grad (integrable_const (δ ^ 2)) fun ω₀ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hf.grad_norm_le i _ (run.x_mem t ht i ω₀)) 2
    simpa using hle
  nlinarith [sq_nonneg η]

/-- **Equation (6).** Expected squared distance from `\bar{x}^t` to `y_i^{t+1}`:
`𝔼[d^2(\bar{x}^t, y_i^{t+1})] ≤`
`(1 + ξ) 𝔼[d^2(x_i^t, \bar{x}^t)] + η_t^2 (2 C₁(σ^2 + δ^2) + ξ⁻¹ δ^2)`. -/
theorem expected_dist_sq_frechetMean_gradientStep_le {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G δ σ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (hnet : IsConnectedDoublyStochasticNetwork W)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    ∫ ω₀, dist (run.y (t + 1) i ω₀) (run.x_bar t ω₀) ^ 2 ∂μ ≤
      (1 + xiParam (Riemannian.hingedCosineUpperConst K_min D)
            (Riemannian.hingedCosineLowerConst K_max D)
            (Riemannian.logDistortionUpperConst K_max D) D (W.singularValue 1)) *
          ∫ ω₀, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 ∂μ +
        stepSize (initialStepSize D G) t ^ 2 *
          (2 * Riemannian.hingedCosineUpperConst K_min D * (σ ^ 2 + δ ^ 2) +
            (xiParam (Riemannian.hingedCosineUpperConst K_min D)
              (Riemannian.hingedCosineLowerConst K_max D)
              (Riemannian.logDistortionUpperConst K_max D) D (W.singularValue 1))⁻¹ * δ ^ 2) := by
  set C₁ := Riemannian.hingedCosineUpperConst K_min D
  set C₂ := Riemannian.hingedCosineLowerConst K_max D
  set C₄ := Riemannian.logDistortionUpperConst K_max D
  set η₀ := initialStepSize D G
  set η := stepSize η₀ t
  set ξ := xiParam C₁ C₂ C₄ D (W.singularValue 1)
  have hC₁ : 1 ≤ C₁ := Riemannian.one_le_hingedCosineUpperConst K_min D
  have hC₂_pos : 0 < C₂ :=
    Riemannian.hingedCosineLowerConst_pos hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hC₄ : 0 ≤ C₄ :=
    Riemannian.logDistortionUpperConst_nonneg hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hη₀_pos : 0 < η₀ := initialStepSize_pos hdom.diam_pos run.g_pos
  have hη₀_le : η₀ ≤ D / G := initialStepSize_le_div D G
  have hη_pos : 0 < η := stepSize_pos hη₀_pos ht
  have hξ_pos : 0 < ξ := xiParam_pos hC₁ hC₂_pos hC₄ (singularValue_one_lt_one_of_network hnet)
  have hc1_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
  have hx_bar_mem_all : ∀ ω₀ : Ω, run.x_bar t ω₀ ∈ X := fun ω₀ ↦
    isConstrainedFrechetMean_mem (run.x_bar_mean t ht ω₀)
  have hint_step := integrable_dist_sq_of_mem I M μ hdom ((run.x_measurable t ht i).mono (ℱ.le t))
    (run.y_measurable t ht i) (run.x_mem t ht i) (run.y_mem t ht i)
  have hint_x_bar := integrable_dist_sq_of_mem I M μ hdom ((run.x_measurable t ht i).mono (ℱ.le t))
    ((run.x_bar_measurable t ht).mono (ℱ.le t)) (run.x_mem t ht i) hx_bar_mem_all
  have hint_y_x_bar := integrable_dist_sq_of_mem I M μ hdom (run.y_measurable t ht i)
    ((run.x_bar_measurable t ht).mono (ℱ.le t)) (run.y_mem t ht i) hx_bar_mem_all
  have hint_inner_hat := integrable_inner_hat I M hdom run ht i (run.x_bar_measurable t ht)
    hx_bar_mem_all
  have hint_inner_true := integrable_inner_true I M hdom hf run ht i (run.x_bar_measurable t ht)
    hx_bar_mem_all
  have hae_cos :
      (fun ω₀ ↦ dist (run.y (t + 1) i ω₀) (run.x_bar t ω₀) ^ 2) ≤ᵐ[μ]
        fun ω₀ ↦
          C₁ * dist (run.x t i ω₀) (run.y (t + 1) i ω₀) ^ 2 +
            dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 +
            2 * η * inner ℝ (logMap I M X D (run.x t i ω₀) (run.x_bar t ω₀))
              (run.g_hat t i ω₀) := by
    filter_upwards [run.grad_norm_ae_le t ht i] with ω₀ hω
    have hcos_ω := hinged_cosine_law_upper I M hdom (hx_bar_mem_all ω₀) (run.x_mem t ht i ω₀)
      (run.y_mem t ht i ω₀)
    have hlog := logMap_gradientStep I M hdom (run.x_mem t ht i ω₀) ht hη₀_pos hη₀_le
      run.g_pos hω
    have hinner_eq :
        inner ℝ (logMap I M X D (run.x t i ω₀) (run.x_bar t ω₀))
            (logMap I M X D (run.x t i ω₀) (run.y (t + 1) i ω₀)) =
          -(η * inner ℝ (logMap I M X D (run.x t i ω₀) (run.x_bar t ω₀))
              (run.g_hat t i ω₀)) := by
      rw [run.y_eq t ht i ω₀, hlog, neg_smul, inner_neg_right, inner_smul_right]
    rw [dist_comm (run.x_bar t ω₀) (run.y (t + 1) i ω₀),
      dist_comm (run.x_bar t ω₀) (run.x t i ω₀)] at hcos_ω
    linarith
  have h1 := integral_mono_ae hint_y_x_bar
    (((hint_step.const_mul C₁).add hint_x_bar).add (hint_inner_hat.const_mul (2 * η))) hae_cos
  have h1_rhs :
      ∫ ω₀, (C₁ * dist (run.x t i ω₀) (run.y (t + 1) i ω₀) ^ 2 +
          dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 +
          2 * η * inner ℝ (logMap I M X D (run.x t i ω₀) (run.x_bar t ω₀))
            (run.g_hat t i ω₀)) ∂μ =
        C₁ * ∫ ω₀, dist (run.x t i ω₀) (run.y (t + 1) i ω₀) ^ 2 ∂μ +
          ∫ ω₀, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 ∂μ +
          2 * η * ∫ ω₀, inner ℝ (logMap I M X D (run.x t i ω₀) (run.x_bar t ω₀))
            (run.g_hat t i ω₀) ∂μ := by
    have ha1 := integral_add ((hint_step.const_mul C₁).add hint_x_bar)
      (hint_inner_hat.const_mul (2 * η))
    have ha2 := integral_add (hint_step.const_mul C₁) hint_x_bar
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2, integral_const_mul, integral_const_mul]
  dsimp only [Pi.add_apply] at h1
  rw [h1_rhs] at h1
  have hunbiased :
      ∫ ω₀, inner ℝ (logMap I M X D (run.x t i ω₀) (run.x_bar t ω₀)) (run.g_hat t i ω₀) ∂μ =
        ∫ ω₀, inner ℝ (logMap I M X D (run.x t i ω₀) (run.x_bar t ω₀))
          (TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)) ∂μ := by
    rw [← integral_condExp (μ := μ) (ℱ.le t)]
    exact integral_congr_ae
      (run.condExp_inner_eq t ht i (run.x_bar t) (run.x_bar_measurable t ht) hx_bar_mem_all)
  have hyoung :
      2 * η * ∫ ω₀, inner ℝ (logMap I M X D (run.x t i ω₀) (run.x_bar t ω₀))
          (TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)) ∂μ ≤
        ξ * ∫ ω₀, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 ∂μ +
          η ^ 2 * ξ⁻¹ * δ ^ 2 := by
    have hpt :
        ∀ ω₀ : Ω,
          2 * η * inner ℝ (logMap I M X D (run.x t i ω₀) (run.x_bar t ω₀))
              (TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)) ≤
            ξ * dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 + η ^ 2 * ξ⁻¹ * δ ^ 2 := by
      intro ω₀
      have hcs :
          inner ℝ (logMap I M X D (run.x t i ω₀) (run.x_bar t ω₀))
              (TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)) ≤
            dist (run.x t i ω₀) (run.x_bar t ω₀) * δ := by
        refine (real_inner_le_norm _ _).trans ?_
        rw [norm_logMap_eq_dist I M hdom (run.x_mem t ht i ω₀) (hx_bar_mem_all ω₀)]
        exact mul_le_mul_of_nonneg_left
          (hf.grad_norm_le i (run.x t i ω₀) (run.x_mem t ht i ω₀)) dist_nonneg
      have hnum :
          ξ * (2 * η * (dist (run.x t i ω₀) (run.x_bar t ω₀) * δ)) ≤
            ξ ^ 2 * dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 + η ^ 2 * δ ^ 2 := by
        nlinarith [sq_nonneg (ξ * dist (run.x t i ω₀) (run.x_bar t ω₀) - η * δ)]
      have hyoung_sc :
          2 * η * (dist (run.x t i ω₀) (run.x_bar t ω₀) * δ) ≤
            ξ * dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 + η ^ 2 * ξ⁻¹ * δ ^ 2 := by
        calc
          2 * η * (dist (run.x t i ω₀) (run.x_bar t ω₀) * δ)
            ≤ (ξ ^ 2 * dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 + η ^ 2 * δ ^ 2) / ξ :=
              (le_div_iff₀' hξ_pos).mpr hnum
          _ = ξ * dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 + η ^ 2 * ξ⁻¹ * δ ^ 2 := by
              have hξne : ξ ≠ 0 := hξ_pos.ne'
              field_simp
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans hyoung_sc
    have hmono2 := integral_mono (hint_inner_true.const_mul (2 * η))
      ((hint_x_bar.const_mul ξ).add (integrable_const _)) hpt
    dsimp only [Pi.add_apply] at hmono2
    rw [integral_const_mul, integral_add (hint_x_bar.const_mul ξ) (integrable_const _),
      integral_const_mul] at hmono2
    simpa using hmono2
  have hstep5 := expected_dist_sq_gradientStep_le I M hdom hf run ht i
  rw [hunbiased] at h1
  nlinarith

/-- **Theorem 1.** Under Assumptions 1–4, with common initialization `x_i^1 = x^1 ∈ X`, diminishing
step size `η_t = η₀ / √t` (`η₀ = min {1, D / G}`), and consensus step size `s = C₂ / (2 C₁)`, for
every `t ≥ 1`:
`∑_{i=1}^n 𝔼[d^2(x_i^t, \bar{x}^t)] ≤ η₀^2 C(ξ) n B / t`. -/
theorem stochastic_consensus_bound {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G δ σ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (hnet : IsConnectedDoublyStochasticNetwork W)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ) :
    ∀ t : ℕ, 1 ≤ t →
      ∑ i : Fin n, ∫ ω₀, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 ∂μ ≤
        (initialStepSize D G ^ 2 *
          cXiParam (xiParam (Riemannian.hingedCosineUpperConst K_min D)
            (Riemannian.hingedCosineLowerConst K_max D)
            (Riemannian.logDistortionUpperConst K_max D) D (W.singularValue 1)) *
          (n : ℝ) *
          bParam (Riemannian.hingedCosineUpperConst K_min D)
            (xiParam (Riemannian.hingedCosineUpperConst K_min D)
              (Riemannian.hingedCosineLowerConst K_max D)
              (Riemannian.logDistortionUpperConst K_max D) D (W.singularValue 1)) σ δ) /
          (t : ℝ) := by
  set C₁ := Riemannian.hingedCosineUpperConst K_min D
  set C₂ := Riemannian.hingedCosineLowerConst K_max D
  set C₄ := Riemannian.logDistortionUpperConst K_max D
  set η₀ := initialStepSize D G
  set ξ := xiParam C₁ C₂ C₄ D (W.singularValue 1)
  set B := bParam C₁ ξ σ δ
  set A : ℕ → ℝ := fun t ↦ ∑ i : Fin n, ∫ ω₀, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 ∂μ
  have hC₁ : 1 ≤ C₁ := Riemannian.one_le_hingedCosineUpperConst K_min D
  have hC₂_pos : 0 < C₂ :=
    Riemannian.hingedCosineLowerConst_pos hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hC₂_le : C₂ ≤ 1 :=
    Riemannian.hingedCosineLowerConst_le_one hdom.diam_lt_pi_div_two_sqrt
  have hC₄ : 0 ≤ C₄ :=
    Riemannian.logDistortionUpperConst_nonneg hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hη₀_pos : 0 < η₀ := initialStepSize_pos hdom.diam_pos run.g_pos
  have hξ_pos : 0 < ξ := xiParam_pos hC₁ hC₂_pos hC₄ (singularValue_one_lt_one_of_network hnet)
  have hξ_lt : ξ < 1 :=
    xiParam_lt_one hC₁ hC₂_pos hC₂_le hC₄ (singularValue_one_nonneg_of_network W)
  have hB_nonneg : 0 ≤ B := bParam_nonneg hC₁ hξ_pos hξ_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnet.n_pos
  have hA1 : A 1 = 0 := by
    dsimp [A]
    have hzero : ∀ i : Fin n, ∀ ω₀ : Ω, dist (run.x 1 i ω₀) (run.x_bar 1 ω₀) ^ 2 = 0 := by
      intro i ω₀
      have hmin := isConstrainedFrechetMean_le (run.x_bar_mean 1 le_rfl ω₀) (run.x_init_mem ω₀)
      rw [frechetObjective_def, frechetObjective_def] at hmin
      have hrhs_zero :
          1 / (n : ℝ) * ∑ j : Fin n, dist (run.x 1 j ω₀) (run.x_init ω₀) ^ 2 = 0 := by
        simp [run.init_consensus]
      rw [hrhs_zero] at hmin
      have hsum_nonneg :
          0 ≤ ∑ j : Fin n, dist (run.x 1 j ω₀) (run.x_bar 1 ω₀) ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hsum_le : ∑ j : Fin n, dist (run.x 1 j ω₀) (run.x_bar 1 ω₀) ^ 2 ≤ 0 := by
        have hpos_inv : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
        nlinarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
        (le_antisymm hsum_le hsum_nonneg) i (Finset.mem_univ i)
    simp [hzero]
  have hrec : ∀ k : ℕ, 1 ≤ k →
      A (k + 1) ≤ rho2Param ξ * A k + (η₀ ^ 2 * (n : ℝ) * B) / (k : ℝ) := by
    intro k hk
    have hρ₁_pos : 0 < rho1Param ξ := rho1Param_pos hξ_lt
    have hpt : ∀ ω₀ : Ω,
        ∑ i : Fin n, dist (run.x (k + 1) i ω₀) (run.x_bar (k + 1) ω₀) ^ 2 ≤
          rho1Param ξ * ∑ i : Fin n, dist (run.y (k + 1) i ω₀) (run.x_bar k ω₀) ^ 2 := by
      intro ω₀
      have hx_next :
          (fun i ↦ run.x (k + 1) i ω₀) =
            consensusStep I M X D W (consensusStepSize C₁ C₂) (fun j ↦ run.y (k + 1) j ω₀) := by
        ext i; exact run.x_eq k hk i ω₀
      have hx_next_mem :
          ∀ i : Fin n,
            consensusStep I M X D W (consensusStepSize C₁ C₂) (fun j ↦ run.y (k + 1) j ω₀) i ∈
              X := by
        intro i; rw [← congrFun hx_next i]; exact run.x_mem (k + 1) (by omega) i ω₀
      have hprop5 := frechetVariance_consensusStep_le I M hdom hnet
        (fun j ↦ run.y_mem k hk j ω₀) hx_next_mem (run.y_bar_mean k hk ω₀)
        (by rw [← hx_next]; exact run.x_bar_mean (k + 1) (by omega) ω₀)
      rw [← hx_next, frechetVariance_def, frechetVariance_def] at hprop5
      have hy_min := isConstrainedFrechetMean_le (run.y_bar_mean k hk ω₀)
        (isConstrainedFrechetMean_mem (run.x_bar_mean k hk ω₀))
      rw [frechetObjective_def, frechetObjective_def] at hy_min
      have hcomb := hprop5.trans (mul_le_mul_of_nonneg_left hy_min hρ₁_pos.le)
      have hmul_n := mul_le_mul_of_nonneg_left hcomb hn_pos.le
      have hc1 :
          (n : ℝ) *
              (1 / (n : ℝ) * ∑ i : Fin n, dist (run.x (k + 1) i ω₀) (run.x_bar (k + 1) ω₀) ^ 2) =
            ∑ i : Fin n, dist (run.x (k + 1) i ω₀) (run.x_bar (k + 1) ω₀) ^ 2 := by field_simp
      have hc2 :
          (n : ℝ) *
              (rho1Param ξ *
                (1 / (n : ℝ) * ∑ i : Fin n, dist (run.y (k + 1) i ω₀) (run.x_bar k ω₀) ^ 2)) =
            rho1Param ξ * ∑ i : Fin n, dist (run.y (k + 1) i ω₀) (run.x_bar k ω₀) ^ 2 := by
        field_simp
      rwa [hc1, hc2] at hmul_n
    have hint_x_next : ∀ i : Fin n,
        Integrable (fun ω₀ ↦ dist (run.x (k + 1) i ω₀) (run.x_bar (k + 1) ω₀) ^ 2) μ := fun i ↦
      integrable_dist_sq_of_mem I M μ hdom
        ((run.x_measurable (k + 1) (by omega) i).mono (ℱ.le (k + 1)))
        ((run.x_bar_measurable (k + 1) (by omega)).mono (ℱ.le (k + 1)))
        (run.x_mem (k + 1) (by omega) i)
        (fun ω₀ ↦ isConstrainedFrechetMean_mem (run.x_bar_mean (k + 1) (by omega) ω₀))
    have hint_y_cur : ∀ i : Fin n,
        Integrable (fun ω₀ ↦ dist (run.y (k + 1) i ω₀) (run.x_bar k ω₀) ^ 2) μ := fun i ↦
      integrable_dist_sq_of_mem I M μ hdom (run.y_measurable k hk i)
        ((run.x_bar_measurable k hk).mono (ℱ.le k)) (run.y_mem k hk i)
        (fun ω₀ ↦ isConstrainedFrechetMean_mem (run.x_bar_mean k hk ω₀))
    have hmono := integral_mono (integrable_finset_sum _ fun i _ ↦ hint_x_next i)
      ((integrable_finset_sum _ fun i _ ↦ hint_y_cur i).const_mul _) hpt
    rw [integral_finset_sum _ fun i _ ↦ hint_x_next i, integral_const_mul,
      integral_finset_sum _ fun i _ ↦ hint_y_cur i] at hmono
    have heq6 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      expected_dist_sq_frechetMean_gradientStep_le I M hdom hf hnet run hk i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at heq6
    have hmul_ρ₁ := mul_le_mul_of_nonneg_left heq6 hρ₁_pos.le
    dsimp [A]
    have hstep_alg :
        rho1Param ξ * ((1 + ξ) * A k +
          (n : ℝ) * (stepSize η₀ k ^ 2 * (2 * C₁ * (σ ^ 2 + δ ^ 2) + ξ⁻¹ * δ ^ 2))) =
          rho2Param ξ * A k + (η₀ ^ 2 * (n : ℝ) * B) / (k : ℝ) := by
      have hid := rho1_mul_one_add_xi_eq_rho2 ξ
      rw [stepSize_sq η₀ k]
      dsimp [B]
      rw [bParam_def]
      calc
        rho1Param ξ * ((1 + ξ) * A k +
            (n : ℝ) * (η₀ ^ 2 / (k : ℝ) * (2 * C₁ * (σ ^ 2 + δ ^ 2) + ξ⁻¹ * δ ^ 2)))
          = (rho1Param ξ * (1 + ξ)) * A k +
              (η₀ ^ 2 * (n : ℝ) * (rho1Param ξ * (2 * C₁ * (σ ^ 2 + δ ^ 2) + ξ⁻¹ * δ ^ 2))) /
                (k : ℝ) := by ring
        _ = rho2Param ξ * A k +
              (η₀ ^ 2 * (n : ℝ) * ((1 - ξ) * (2 * C₁ * (σ ^ 2 + δ ^ 2) + ξ⁻¹ * δ ^ 2))) /
                (k : ℝ) := by rw [hid, rho1Param_def]
    exact (hmono.trans hmul_ρ₁).trans_eq hstep_alg
  have hc_nonneg : 0 ≤ η₀ ^ 2 * (n : ℝ) * B := by positivity
  have hunroll := unroll_consensus_recurrence hξ_pos hξ_lt hc_nonneg hA1 hrec
  intro t ht
  exact (hunroll t ht).trans_eq (by ring)

/-- **Equation (9).** One-step expected suboptimality bound along the local gradient update for
geodesically convex local objectives `f_i`. -/
theorem gradientStep_optimality_descent {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G δ σ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (hconv : ∀ i : Fin n, IsGeodesicallyConvexOn I M D X (f i))
    (hnet : IsConnectedDoublyStochasticNetwork W)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ)
    {x_star : M} (hx_star : x_star ∈ X)
    {t : ℕ} (ht : 1 ≤ t) :
    stepSize (initialStepSize D G) t *
        ∫ ω₀, (globalObjective f (fun i ↦ run.x t i ω₀) - globalObjective f (fun _ ↦ x_star)) ∂μ ≤
      (1 / (2 * (n : ℝ))) *
          ∑ i : Fin n,
            (∫ ω₀, dist (run.x t i ω₀) x_star ^ 2 ∂μ -
              ∫ ω₀, dist (run.y (t + 1) i ω₀) x_star ^ 2 ∂μ) +
        Riemannian.hingedCosineUpperConst K_min D * stepSize (initialStepSize D G) t ^ 2 *
          (σ ^ 2 + δ ^ 2) := by
  simp_rw [isGeodesicallyConvexOn_iff] at hconv
  set C₁ := Riemannian.hingedCosineUpperConst K_min D
  set η₀ := initialStepSize D G
  set η := stepSize η₀ t
  have hη₀_pos : 0 < η₀ := initialStepSize_pos hdom.diam_pos run.g_pos
  have hη₀_le : η₀ ≤ D / G := initialStepSize_le_div D G
  have hη_pos : 0 < η := stepSize_pos hη₀_pos ht
  have hc1_pos : 0 < C₁ :=
    lt_of_lt_of_le zero_lt_one (Riemannian.one_le_hingedCosineUpperConst K_min D)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnet.n_pos
  have hint_agent : ∀ i : Fin n, Integrable (fun ω₀ ↦ f i (run.x t i ω₀) - f i x_star) μ :=
    fun i ↦ integrable_obj_gap_of_mem I M μ hdom hf i ((run.x_measurable t ht i).mono (ℱ.le t))
      (run.x_mem t ht i) hx_star
  have hagent : ∀ i : Fin n,
      η * ∫ ω₀, (f i (run.x t i ω₀) - f i x_star) ∂μ ≤
        (1 / 2) *
            (∫ ω₀, dist (run.x t i ω₀) x_star ^ 2 ∂μ -
              ∫ ω₀, dist (run.y (t + 1) i ω₀) x_star ^ 2 ∂μ) +
          C₁ * η ^ 2 * (σ ^ 2 + δ ^ 2) := by
    intro i
    have hint_x := integrable_dist_sq_of_mem I M μ hdom ((run.x_measurable t ht i).mono (ℱ.le t))
      stronglyMeasurable_const (run.x_mem t ht i) (fun _ ↦ hx_star)
    have hint_y := integrable_dist_sq_of_mem I M μ hdom (run.y_measurable t ht i)
      stronglyMeasurable_const (run.y_mem t ht i) (fun _ ↦ hx_star)
    have hint_step := integrable_dist_sq_of_mem I M μ hdom ((run.x_measurable t ht i).mono (ℱ.le t))
      (run.y_measurable t ht i) (run.x_mem t ht i) (run.y_mem t ht i)
    have hint_inner_opt := integrable_inner_hat I M hdom run ht i stronglyMeasurable_const
      (fun _ ↦ hx_star)
    have hint_inner_true := integrable_inner_true I M hdom hf run ht i stronglyMeasurable_const
      (fun _ ↦ hx_star)
    have hae :
        (fun ω₀ ↦ -(η * inner ℝ (logMap I M X D (run.x t i ω₀) x_star) (run.g_hat t i ω₀))) ≤ᵐ[μ]
          fun ω₀ ↦
            (1 / 2) * (dist (run.x t i ω₀) x_star ^ 2 - dist (run.y (t + 1) i ω₀) x_star ^ 2) +
              (C₁ / 2) * dist (run.x t i ω₀) (run.y (t + 1) i ω₀) ^ 2 := by
      filter_upwards [run.grad_norm_ae_le t ht i] with ω₀ hω
      have hcos_ω := hinged_cosine_law_upper I M hdom hx_star (run.x_mem t ht i ω₀)
        (run.y_mem t ht i ω₀)
      have hlog := logMap_gradientStep I M hdom (run.x_mem t ht i ω₀) ht hη₀_pos hη₀_le
        run.g_pos hω
      have hinner :
          inner ℝ (logMap I M X D (run.x t i ω₀) (run.y (t + 1) i ω₀))
              (logMap I M X D (run.x t i ω₀) x_star) =
            -(η * inner ℝ (logMap I M X D (run.x t i ω₀) x_star) (run.g_hat t i ω₀)) := by
        rw [run.y_eq t ht i ω₀, hlog, neg_smul, inner_neg_left, inner_smul_left,
          RCLike.conj_to_real, real_inner_comm]
      rw [dist_comm x_star (run.y (t + 1) i ω₀), dist_comm x_star (run.x t i ω₀),
        real_inner_comm] at hcos_ω
      linarith
    have hmono := integral_mono_ae ((hint_inner_opt.const_mul η).neg)
      (((hint_x.sub hint_y).const_mul (1 / 2)).add (hint_step.const_mul (C₁ / 2))) hae
    have hr_eq :
        ∫ ω₀, ((1 / 2) * (dist (run.x t i ω₀) x_star ^ 2 - dist (run.y (t + 1) i ω₀) x_star ^ 2) +
          (C₁ / 2) * dist (run.x t i ω₀) (run.y (t + 1) i ω₀) ^ 2) ∂μ =
        (1 / 2) * (∫ ω₀, dist (run.x t i ω₀) x_star ^ 2 ∂μ -
            ∫ ω₀, dist (run.y (t + 1) i ω₀) x_star ^ 2 ∂μ) +
          (C₁ / 2) * ∫ ω₀, dist (run.x t i ω₀) (run.y (t + 1) i ω₀) ^ 2 ∂μ := by
      have ha1 := integral_add ((hint_x.sub hint_y).const_mul (1 / 2))
        (hint_step.const_mul (C₁ / 2))
      have ha2 := integral_sub hint_x hint_y
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2
      rw [ha1, integral_const_mul, ha2, integral_const_mul]
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hmono
    rw [integral_neg, integral_const_mul, hr_eq] at hmono
    have hunb :
        ∫ ω₀, inner ℝ (logMap I M X D (run.x t i ω₀) x_star) (run.g_hat t i ω₀) ∂μ =
          ∫ ω₀, inner ℝ (logMap I M X D (run.x t i ω₀) x_star)
            (TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)) ∂μ := by
      rw [← integral_condExp (μ := μ) (ℱ.le t)]
      exact integral_congr_ae
        (run.condExp_inner_eq t ht i (fun _ ↦ x_star) stronglyMeasurable_const (fun _ ↦ hx_star))
    have hgconv_int :
        η * ∫ ω₀, (f i (run.x t i ω₀) - f i x_star) ∂μ ≤
          -(η * ∫ ω₀, inner ℝ (logMap I M X D (run.x t i ω₀) x_star)
            (TauCeti.Manifold.mgradient I (f i) (run.x t i ω₀)) ∂μ) := by
      have hmono2 := integral_mono ((hint_agent i).const_mul η)
        ((hint_inner_true.const_mul η).neg) fun ω₀ ↦ by
          have hc := hconv i (run.x t i ω₀) (run.x_mem t ht i ω₀) x_star hx_star
          rw [real_inner_comm] at hc
          dsimp only [Pi.neg_apply]
          nlinarith
      dsimp only [Pi.neg_apply] at hmono2
      rw [integral_const_mul, integral_neg, integral_const_mul] at hmono2
      exact hmono2
    have hstep5 := expected_dist_sq_gradientStep_le I M hdom hf run ht i
    rw [hunb] at hmono
    nlinarith
  have hsum_agents := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hagent i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_agents
  have hobj_eq :
      (1 / (n : ℝ)) * ∑ i : Fin n, ∫ ω₀, (f i (run.x t i ω₀) - f i x_star) ∂μ =
        ∫ ω₀,
          (globalObjective f (fun i ↦ run.x t i ω₀) - globalObjective f (fun _ ↦ x_star)) ∂μ := by
    rw [← integral_finset_sum _ fun i _ ↦ hint_agent i, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
    dsimp only
    rw [globalObjective_def, globalObjective_def, ← mul_sub, Finset.sum_sub_distrib]
  have hmul_inv := mul_le_mul_of_nonneg_left hsum_agents (one_div_nonneg.mpr hn_pos.le)
  have hlhs_eq :
      (1 / (n : ℝ)) * (η * ∑ i : Fin n, ∫ ω₀, (f i (run.x t i ω₀) - f i x_star) ∂μ) =
        η * ∫ ω₀,
          (globalObjective f (fun i ↦ run.x t i ω₀) - globalObjective f (fun _ ↦ x_star)) ∂μ := by
    rw [← hobj_eq]; ring
  have hrhs_eq :
      (1 / (n : ℝ)) *
          ((1 / 2) *
              ∑ i : Fin n,
                (∫ ω₀, dist (run.x t i ω₀) x_star ^ 2 ∂μ -
                  ∫ ω₀, dist (run.y (t + 1) i ω₀) x_star ^ 2 ∂μ) +
            (n : ℝ) * (C₁ * η ^ 2 * (σ ^ 2 + δ ^ 2))) =
        (1 / (2 * (n : ℝ))) *
            ∑ i : Fin n,
              (∫ ω₀, dist (run.x t i ω₀) x_star ^ 2 ∂μ -
                ∫ ω₀, dist (run.y (t + 1) i ω₀) x_star ^ 2 ∂μ) +
          C₁ * η ^ 2 * (σ ^ 2 + δ ^ 2) := by field_simp
  rwa [hlhs_eq, hrhs_eq] at hmul_inv

/-- **Equations (10)–(11).** Non-increase of the expected squared distance to `x_*` across the
intrinsic consensus step `x_i^{t+1}`. -/
theorem consensusStep_lyapunov_nonincrease {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G σ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hnet : IsConnectedDoublyStochasticNetwork W)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ)
    {x_star : M} (hx_star : x_star ∈ X)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ i : Fin n, ∫ ω₀, dist (run.x (t + 1) i ω₀) x_star ^ 2 ∂μ ≤
      ∑ i : Fin n, ∫ ω₀, dist (run.y (t + 1) i ω₀) x_star ^ 2 ∂μ := by
  set C₁ := Riemannian.hingedCosineUpperConst K_min D
  set C₂ := Riemannian.hingedCosineLowerConst K_max D
  set s := consensusStepSize C₁ C₂
  have hc1_pos : 0 < C₁ :=
    lt_of_lt_of_le zero_lt_one (Riemannian.one_le_hingedCosineUpperConst K_min D)
  have hquad_nonneg : 0 ≤ C₂ * s - C₁ * s ^ 2 := by
    rw [consensus_quadratic_eq hc1_pos.ne']
    exact div_nonneg (sq_nonneg C₂) (by positivity)
  have hpt : ∀ ω₀ : Ω,
      ∑ i : Fin n, dist (run.x (t + 1) i ω₀) x_star ^ 2 ≤
        ∑ i : Fin n, dist (run.y (t + 1) i ω₀) x_star ^ 2 := by
    intro ω₀
    have hx_next :
        (fun i ↦ run.x (t + 1) i ω₀) = consensusStep I M X D W s (fun j ↦ run.y (t + 1) j ω₀) := by
      ext i; exact run.x_eq t ht i ω₀
    have hx_next_mem :
        ∀ i : Fin n, consensusStep I M X D W s (fun j ↦ run.y (t + 1) j ω₀) i ∈ X := by
      intro i; rw [← congrFun hx_next i]; exact run.x_mem (t + 1) (by omega) i ω₀
    have hdesc := sum_dist_sq_consensusStep_le I M hdom hnet.doublyStochastic
      (fun j ↦ run.y_mem t ht j ω₀) hx_next_mem hx_star
    have hsum_eq :
        ∑ i : Fin n, dist (run.x (t + 1) i ω₀) x_star ^ 2 =
          ∑ i : Fin n,
            dist (consensusStep I M X D W s (fun j ↦ run.y (t + 1) j ω₀) i) x_star ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hx_next i]
    have hdist_nonneg :
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, W i j * dist (run.y (t + 1) i ω₀) (run.y (t + 1) j ω₀) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (nonneg_of_mem_doublyStochastic hnet.doublyStochastic) (sq_nonneg _)
    rw [hsum_eq]
    nlinarith
  have hint_x : ∀ i : Fin n, Integrable (fun ω₀ ↦ dist (run.x (t + 1) i ω₀) x_star ^ 2) μ :=
    fun i ↦ integrable_dist_sq_of_mem I M μ hdom
      ((run.x_measurable (t + 1) (by omega) i).mono (ℱ.le (t + 1))) stronglyMeasurable_const
      (run.x_mem (t + 1) (by omega) i) (fun _ ↦ hx_star)
  have hint_y : ∀ i : Fin n, Integrable (fun ω₀ ↦ dist (run.y (t + 1) i ω₀) x_star ^ 2) μ :=
    fun i ↦ integrable_dist_sq_of_mem I M μ hdom (run.y_measurable t ht i) stronglyMeasurable_const
      (run.y_mem t ht i) (fun _ ↦ hx_star)
  have hmono := integral_mono (integrable_finset_sum _ fun i _ ↦ hint_x i)
    (integrable_finset_sum _ fun i _ ↦ hint_y i) hpt
  rwa [integral_finset_sum _ fun i _ ↦ hint_x i, integral_finset_sum _ fun i _ ↦ hint_y i] at hmono

/-- **Equation (12).** Ergodic optimality gap bound for the local iterate tuple `x^t` over horizon
`T ≥ 1`. -/
theorem ergodic_iterate_optimality_gap_le {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G δ σ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (hconv : ∀ i : Fin n, IsGeodesicallyConvexOn I M D X (f i))
    (hnet : IsConnectedDoublyStochasticNetwork W)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ)
    {x_star : M} (hx_star : x_star ∈ X)
    {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T,
        stepSize (initialStepSize D G) t *
          ∫ ω₀,
            (globalObjective f (fun i ↦ run.x t i ω₀) - globalObjective f (fun _ ↦ x_star)) ∂μ) /
      (∑ t ∈ Finset.Icc 1 T, stepSize (initialStepSize D G) t) ≤
      (1 / (2 * (n : ℝ) * initialStepSize D G * Real.sqrt (T : ℝ))) *
          ∑ i : Fin n, ∫ ω₀, dist (run.x 1 i ω₀) x_star ^ 2 ∂μ +
        initialStepSize D G * Riemannian.hingedCosineUpperConst K_min D * (σ ^ 2 + δ ^ 2) *
          ((1 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) := by
  set C₁ := Riemannian.hingedCosineUpperConst K_min D
  set η₀ := initialStepSize D G
  have hη₀_pos : 0 < η₀ := initialStepSize_pos hdom.diam_pos run.g_pos
  have hc1_pos : 0 < C₁ :=
    lt_of_lt_of_le zero_lt_one (Riemannian.one_le_hingedCosineUpperConst K_min D)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnet.n_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT)
  let Φ : ℕ → ℝ := fun t ↦ ∑ i : Fin n, ∫ ω₀, dist (run.x t i ω₀) x_star ^ 2 ∂μ
  have hstep : ∀ t : ℕ, 1 ≤ t →
      stepSize η₀ t *
          ∫ ω₀,
            (globalObjective f (fun i ↦ run.x t i ω₀) - globalObjective f (fun _ ↦ x_star)) ∂μ ≤
        (1 / (2 * (n : ℝ))) * (Φ t - Φ (t + 1)) +
          C₁ * stepSize η₀ t ^ 2 * (σ ^ 2 + δ ^ 2) := by
    intro t ht
    have hd := gradientStep_optimality_descent I M hdom hf hconv hnet run hx_star ht
    have hc := consensusStep_lyapunov_nonincrease I M hdom hnet run hx_star ht
    rw [Finset.sum_sub_distrib] at hd
    have hpos_inv : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    dsimp [Φ]
    nlinarith
  have htelescoping : ∀ K : ℕ, 1 ≤ K →
      ∑ t ∈ Finset.Icc 1 K, (Φ t - Φ (t + 1)) = Φ 1 - Φ (K + 1) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]; ring
  have hsum_step := Finset.sum_le_sum fun t (ht : t ∈ Finset.Icc 1 T) ↦
    hstep t (Finset.mem_Icc.mp ht).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htelescoping T hT] at hsum_step
  have hΦ_nonneg : 0 ≤ Φ (T + 1) :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hharm :
      ∑ t ∈ Finset.Icc 1 T, C₁ * stepSize η₀ t ^ 2 * (σ ^ 2 + δ ^ 2) ≤
        η₀ ^ 2 * C₁ * (σ ^ 2 + δ ^ 2) * (1 + Real.log (T : ℝ)) := by
    have hrew :
        ∑ t ∈ Finset.Icc 1 T, C₁ * stepSize η₀ t ^ 2 * (σ ^ 2 + δ ^ 2) =
          (η₀ ^ 2 * C₁ * (σ ^ 2 + δ ^ 2)) * ∑ t ∈ Finset.Icc 1 T, ((t : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [stepSize_sq η₀ t]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hT) (by positivity)
  have hnum_bound :
      ∑ t ∈ Finset.Icc 1 T,
          stepSize η₀ t *
            ∫ ω₀,
              (globalObjective f (fun i ↦ run.x t i ω₀) - globalObjective f (fun _ ↦ x_star)) ∂μ ≤
        (1 / (2 * (n : ℝ))) * Φ 1 +
          η₀ ^ 2 * C₁ * (σ ^ 2 + δ ^ 2) * (1 + Real.log (T : ℝ)) := by
    have hpos_inv : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    nlinarith
  have hden_lower := sum_stepSize_ge hη₀_pos hT
  have hden_pos : 0 < η₀ * Real.sqrt (T : ℝ) := mul_pos hη₀_pos (Real.sqrt_pos.mpr hT_pos)
  have hnum_nonneg :
      0 ≤ (1 / (2 * (n : ℝ))) * Φ 1 +
        η₀ ^ 2 * C₁ * (σ ^ 2 + δ ^ 2) * (1 + Real.log (T : ℝ)) := by
    have hΦ1_nonneg : 0 ≤ Φ 1 :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hlog_nonneg : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hT)
    positivity
  calc
    (∑ t ∈ Finset.Icc 1 T,
        stepSize η₀ t *
          ∫ ω₀,
            (globalObjective f (fun i ↦ run.x t i ω₀) - globalObjective f (fun _ ↦ x_star)) ∂μ) /
      (∑ t ∈ Finset.Icc 1 T, stepSize η₀ t)
      ≤ ((1 / (2 * (n : ℝ))) * Φ 1 +
          η₀ ^ 2 * C₁ * (σ ^ 2 + δ ^ 2) * (1 + Real.log (T : ℝ))) /
        (∑ t ∈ Finset.Icc 1 T, stepSize η₀ t) :=
        div_le_div_of_nonneg_right hnum_bound (le_trans hden_pos.le hden_lower)
    _ ≤ ((1 / (2 * (n : ℝ))) * Φ 1 +
          η₀ ^ 2 * C₁ * (σ ^ 2 + δ ^ 2) * (1 + Real.log (T : ℝ))) /
        (η₀ * Real.sqrt (T : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_lower
    _ = (1 / (2 * (n : ℝ) * η₀ * Real.sqrt (T : ℝ))) * Φ 1 +
          η₀ * C₁ * (σ ^ 2 + δ ^ 2) * ((1 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) := by
        have hη₀_ne : η₀ ≠ 0 := hη₀_pos.ne'
        have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
        field_simp

/-- **Theorem 2.** Under Assumptions 1–4 and geodesic convexity of each `f_i` on `X`, for every
horizon `T ≥ 1`:
`(∑_{t=1}^T η_t 𝔼[f(\bar{x}^t) - f(x_*)]) / (∑_{t=1}^T η_t) ≤`
`  (1 / (2 n η₀ √T)) ∑_{i=1}^n 𝔼[d^2(x_i^1, x_*)] +`
`  η₀ (δ √(C(ξ) B) + C₁ (σ^2 + δ^2)) ((1 + log T) / √T)`. -/
theorem ergodic_global_optimality_gap_bound {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : Set M} {f : Fin n → M → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {K_min K_max D G δ σ : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (hconv : ∀ i : Fin n, IsGeodesicallyConvexOn I M D X (f i))
    (hnet : IsConnectedDoublyStochasticNetwork W)
    (run : DRDStochasticRun I M μ ℱ X f W K_min K_max D G σ)
    {x_star : M} (hx_star : x_star ∈ X)
    {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T,
        stepSize (initialStepSize D G) t *
          ∫ ω₀, (globalObjective f (fun _ ↦ run.x_bar t ω₀) -
            globalObjective f (fun _ ↦ x_star)) ∂μ) /
      (∑ t ∈ Finset.Icc 1 T, stepSize (initialStepSize D G) t) ≤
      (1 / (2 * (n : ℝ) * initialStepSize D G * Real.sqrt (T : ℝ))) *
          ∑ i : Fin n, ∫ ω₀, dist (run.x 1 i ω₀) x_star ^ 2 ∂μ +
        initialStepSize D G *
          (δ * Real.sqrt (cXiParam (xiParam (Riemannian.hingedCosineUpperConst K_min D)
                (Riemannian.hingedCosineLowerConst K_max D)
                (Riemannian.logDistortionUpperConst K_max D) D (W.singularValue 1)) *
              bParam (Riemannian.hingedCosineUpperConst K_min D)
                (xiParam (Riemannian.hingedCosineUpperConst K_min D)
                  (Riemannian.hingedCosineLowerConst K_max D)
                  (Riemannian.logDistortionUpperConst K_max D) D (W.singularValue 1)) σ δ) +
            Riemannian.hingedCosineUpperConst K_min D * (σ ^ 2 + δ ^ 2)) *
          ((1 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) := by
  set C₁ := Riemannian.hingedCosineUpperConst K_min D
  set C₂ := Riemannian.hingedCosineLowerConst K_max D
  set C₄ := Riemannian.logDistortionUpperConst K_max D
  set η₀ := initialStepSize D G
  set ξ := xiParam C₁ C₂ C₄ D (W.singularValue 1)
  set B := bParam C₁ ξ σ δ
  have hC₁ : 1 ≤ C₁ := Riemannian.one_le_hingedCosineUpperConst K_min D
  have hC₂_pos : 0 < C₂ :=
    Riemannian.hingedCosineLowerConst_pos hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hC₂_le : C₂ ≤ 1 :=
    Riemannian.hingedCosineLowerConst_le_one hdom.diam_lt_pi_div_two_sqrt
  have hC₄ : 0 ≤ C₄ :=
    Riemannian.logDistortionUpperConst_nonneg hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hη₀_pos : 0 < η₀ := initialStepSize_pos hdom.diam_pos run.g_pos
  have hδ_nn : 0 ≤ δ := hf.delta_pos.le
  have hξ_pos : 0 < ξ := xiParam_pos hC₁ hC₂_pos hC₄ (singularValue_one_lt_one_of_network hnet)
  have hξ_lt : ξ < 1 :=
    xiParam_lt_one hC₁ hC₂_pos hC₂_le hC₄ (singularValue_one_nonneg_of_network W)
  have hB_nonneg : 0 ≤ B := bParam_nonneg hC₁ hξ_pos hξ_lt
  have hCξ_pos : 0 < cXiParam ξ := cXiParam_pos hξ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnet.n_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT)
  -- Equation (13): relate `𝔼[f(\bar{x}^t) - f(x_*)]` to `𝔼[f(x^t) - f(x_*)]`.
  have hmean_step : ∀ t : ℕ, 1 ≤ t →
      ∫ ω₀, (globalObjective f (fun _ ↦ run.x_bar t ω₀) -
        globalObjective f (fun _ ↦ x_star)) ∂μ ≤
        η₀ * δ * Real.sqrt (cXiParam ξ * B) * (Real.sqrt (t : ℝ))⁻¹ +
          ∫ ω₀, (globalObjective f (fun i ↦ run.x t i ω₀) -
            globalObjective f (fun _ ↦ x_star)) ∂μ := by
    intro t ht
    have hx_bar_mem : ∀ ω₀ : Ω, run.x_bar t ω₀ ∈ X := fun ω₀ ↦
      isConstrainedFrechetMean_mem (run.x_bar_mean t ht ω₀)
    have hpt : ∀ ω₀ : Ω,
        globalObjective f (fun _ ↦ run.x_bar t ω₀) - globalObjective f (fun _ ↦ x_star) ≤
          (δ / Real.sqrt (n : ℝ)) *
              Real.sqrt (∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2) +
            (globalObjective f (fun i ↦ run.x t i ω₀) - globalObjective f (fun _ ↦ x_star)) := by
      intro ω₀
      have hlip :
          globalObjective f (fun _ ↦ run.x_bar t ω₀) - globalObjective f (fun i ↦ run.x t i ω₀) ≤
            (δ / (n : ℝ)) * ∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) := by
        rw [globalObjective_def, globalObjective_def, ← mul_sub, ← Finset.sum_sub_distrib]
        calc
          1 / (n : ℝ) * ∑ i : Fin n, (f i (run.x_bar t ω₀) - f i (run.x t i ω₀))
            ≤ 1 / (n : ℝ) * ∑ i : Fin n, (δ * dist (run.x t i ω₀) (run.x_bar t ω₀)) := by
                apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr hn_pos.le)
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hli := lipschitzOn_of_hasBoundedRiemannianGradient I M hdom hf i
                  (hx_bar_mem ω₀) (run.x_mem t ht i ω₀)
                rw [dist_comm] at hli
                exact (le_abs_self _).trans hli
          _ = (δ / (n : ℝ)) * ∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) := by
                rw [← Finset.mul_sum]; ring
      have hcs_sq :
          (∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀)) ^ 2 ≤
            (n : ℝ) * ∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : Fin n ↦ dist (run.x t i ω₀) (run.x_bar t ω₀))
      have hcs :
          ∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ≤
            Real.sqrt (n : ℝ) *
              Real.sqrt (∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2) := by
        rw [← Real.sqrt_mul hn_pos.le]
        exact Real.le_sqrt_of_sq_le hcs_sq
      have hscale :
          (δ / (n : ℝ)) * ∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ≤
            (δ / Real.sqrt (n : ℝ)) *
              Real.sqrt (∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hcs (div_nonneg hf.delta_pos.le hn_pos.le)
        have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hcancel :
            (δ / (n : ℝ)) * (Real.sqrt (n : ℝ) *
                Real.sqrt (∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2)) =
              (δ / Real.sqrt (n : ℝ)) *
                Real.sqrt (∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2) := by
          nth_rw 1 [← Real.sq_sqrt hn_pos.le]; field_simp
        rwa [hcancel] at hmul
      linarith
    have hint_x_bar : ∀ i : Fin n,
        Integrable (fun ω₀ ↦ dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2) μ := fun i ↦
      integrable_dist_sq_of_mem I M μ hdom ((run.x_measurable t ht i).mono (ℱ.le t))
        ((run.x_bar_measurable t ht).mono (ℱ.le t)) (run.x_mem t ht i) hx_bar_mem
    have hint_sum_dist :
        Integrable (fun ω₀ ↦ ∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2) μ :=
      integrable_finset_sum _ fun i _ ↦ hint_x_bar i
    have hint_sqrt :
        Integrable (fun ω₀ ↦
          Real.sqrt (∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2)) μ := by
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint_sum_dist)
        (Real.continuous_sqrt.comp_aestronglyMeasurable hint_sum_dist.1)
        (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hnonneg : 0 ≤ ∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hsq :
          Real.sqrt (∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2) ^ 2 ≤
            (1 + ∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hnonneg]; nlinarith
      dsimp only [Pi.add_apply]
      exact le_of_sq_le_sq hsq (by linarith)
    have hint_obj := integrable_global_obj_gap_of_mem I M μ hdom hf
      (u := fun i ↦ run.x t i) (fun i ↦ (run.x_measurable t ht i).mono (ℱ.le t))
      (run.x_mem t ht) hx_star
    have hint_mean_obj := integrable_global_obj_gap_of_mem I M μ hdom hf
      (u := fun _ ↦ run.x_bar t) (fun _ ↦ (run.x_bar_measurable t ht).mono (ℱ.le t))
      (fun _ ↦ hx_bar_mem) hx_star
    have hmono' := (integral_mono hint_mean_obj
      ((hint_sqrt.const_mul (δ / Real.sqrt (n : ℝ))).add hint_obj) hpt).trans_eq
      ((integral_add (hint_sqrt.const_mul (δ / Real.sqrt (n : ℝ))) hint_obj).trans
        (by rw [integral_const_mul]))
    have hjensen_sqrt :
        ∫ ω₀, Real.sqrt (∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2) ∂μ ≤
          Real.sqrt (∫ ω₀, ∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 ∂μ) :=
      Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
        Real.continuous_sqrt.continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun ω₀ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        hint_sum_dist hint_sqrt
    rw [integral_finset_sum _ fun i _ ↦ hint_x_bar i] at hjensen_sqrt
    have hsqrt_thm1 :
        Real.sqrt (∑ i : Fin n, ∫ ω₀, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2 ∂μ) ≤
          η₀ * Real.sqrt (cXiParam ξ * B) * Real.sqrt (n : ℝ) * (Real.sqrt (t : ℝ))⁻¹ := by
      have h1 := Real.sqrt_le_sqrt (stochastic_consensus_bound I M hdom hf hnet run t ht)
      have hrew_prod :
          (η₀ ^ 2 * cXiParam ξ * (n : ℝ) * B) / (t : ℝ) =
            (η₀ ^ 2 * (cXiParam ξ * B) * (n : ℝ)) * ((t : ℝ)⁻¹) := by
        rw [div_eq_mul_inv]; ring
      rw [hrew_prod, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (sq_nonneg η₀), Real.sqrt_sq hη₀_pos.le, Real.sqrt_inv] at h1
      exact h1
    have hcomb_sqrt :
        (δ / Real.sqrt (n : ℝ)) *
            ∫ ω₀, Real.sqrt (∑ i : Fin n, dist (run.x t i ω₀) (run.x_bar t ω₀) ^ 2) ∂μ ≤
          η₀ * δ * Real.sqrt (cXiParam ξ * B) * (Real.sqrt (t : ℝ))⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left (hjensen_sqrt.trans hsqrt_thm1)
        (div_nonneg hf.delta_pos.le (Real.sqrt_nonneg (n : ℝ)))
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      exact hmul.trans_eq (by field_simp)
    linarith
  -- Multiply Equation (13) by `η_t`, sum over `t ∈ Icc 1 T`, and divide by `∑_{t=1}^T η_t`.
  have hweighted := Finset.sum_le_sum fun t (ht : t ∈ Finset.Icc 1 T) ↦
    mul_le_mul_of_nonneg_left (hmean_step t (Finset.mem_Icc.mp ht).1)
      (stepSize_pos hη₀_pos (Finset.mem_Icc.mp ht).1).le
  simp_rw [mul_add, Finset.sum_add_distrib] at hweighted
  have hfirst_sum :
      ∑ t ∈ Finset.Icc 1 T,
          stepSize η₀ t * (η₀ * δ * Real.sqrt (cXiParam ξ * B) * (Real.sqrt (t : ℝ))⁻¹) ≤
        η₀ ^ 2 * δ * Real.sqrt (cXiParam ξ * B) * (1 + Real.log (T : ℝ)) := by
    have hrew :
        ∑ t ∈ Finset.Icc 1 T,
            stepSize η₀ t * (η₀ * δ * Real.sqrt (cXiParam ξ * B) * (Real.sqrt (t : ℝ))⁻¹) =
          (η₀ ^ 2 * δ * Real.sqrt (cXiParam ξ * B)) * ∑ t ∈ Finset.Icc 1 T, ((t : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_pos : (0 : ℝ) < (t : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp ht).1)
      rw [stepSize_def, div_eq_mul_inv]
      have hsq_inv : (Real.sqrt (t : ℝ))⁻¹ * (Real.sqrt (t : ℝ))⁻¹ = (t : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt ht_pos.le]
      calc
        η₀ * (Real.sqrt (t : ℝ))⁻¹ * (η₀ * δ * Real.sqrt (cXiParam ξ * B) * (Real.sqrt (t : ℝ))⁻¹)
          = η₀ ^ 2 * δ * Real.sqrt (cXiParam ξ * B) *
              ((Real.sqrt (t : ℝ))⁻¹ * (Real.sqrt (t : ℝ))⁻¹) := by ring
        _ = η₀ ^ 2 * δ * Real.sqrt (cXiParam ξ * B) * (t : ℝ)⁻¹ := by rw [hsq_inv]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hT) (by positivity)
  have hden_lower := sum_stepSize_ge hη₀_pos hT
  have hden_pos : 0 < η₀ * Real.sqrt (T : ℝ) := mul_pos hη₀_pos (Real.sqrt_pos.mpr hT_pos)
  have hden_sum_pos : 0 < ∑ t ∈ Finset.Icc 1 T, stepSize η₀ t := lt_of_lt_of_le hden_pos hden_lower
  have hfirst_nn :
      0 ≤ η₀ ^ 2 * δ * Real.sqrt (cXiParam ξ * B) * (1 + Real.log (T : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hT)
    positivity
  have hfirst_div :
      (∑ t ∈ Finset.Icc 1 T,
          stepSize η₀ t * (η₀ * δ * Real.sqrt (cXiParam ξ * B) * (Real.sqrt (t : ℝ))⁻¹)) /
        (∑ t ∈ Finset.Icc 1 T, stepSize η₀ t) ≤
        η₀ * δ * Real.sqrt (cXiParam ξ * B) * ((1 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) := by
    calc
      (∑ t ∈ Finset.Icc 1 T,
          stepSize η₀ t * (η₀ * δ * Real.sqrt (cXiParam ξ * B) * (Real.sqrt (t : ℝ))⁻¹)) /
        (∑ t ∈ Finset.Icc 1 T, stepSize η₀ t)
        ≤ (η₀ ^ 2 * δ * Real.sqrt (cXiParam ξ * B) * (1 + Real.log (T : ℝ))) /
            (∑ t ∈ Finset.Icc 1 T, stepSize η₀ t) :=
          div_le_div_of_nonneg_right hfirst_sum hden_sum_pos.le
      _ ≤ (η₀ ^ 2 * δ * Real.sqrt (cXiParam ξ * B) * (1 + Real.log (T : ℝ))) /
            (η₀ * Real.sqrt (T : ℝ)) :=
          div_le_div_of_nonneg_left hfirst_nn hden_pos hden_lower
      _ = η₀ * δ * Real.sqrt (cXiParam ξ * B) * ((1 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) := by
          have hη₀_ne : η₀ ≠ 0 := hη₀_pos.ne'
          field_simp
  have heq12 := ergodic_iterate_optimality_gap_le I M hdom hf hconv hnet run hx_star hT
  have hdiv_all := div_le_div_of_nonneg_right hweighted hden_sum_pos.le
  rw [add_div] at hdiv_all
  exact (hdiv_all.trans (add_le_add hfirst_div heq12)).trans_eq (by ring)

end StochasticConvergenceProofs

end Papers.arxiv_2603_17096

end
