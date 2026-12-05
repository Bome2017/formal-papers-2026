module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaichen Shen, Peng Chen, "Sequential
   Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
   Reinforcement Learning", arXiv:2601.05868 (v1), https://arxiv.org/abs/2601.05868.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05868.PolicyGradientTheorem

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Monte Carlo Policy Gradient Estimator, Unbiasedness, MSE Bounds, and Updates

This module completes Section 3.1 (`\label{subsection: Derivation of the policy gradient}`, lines
321–349) and supports Algorithm 1 (`\label{alg: pgrl}`, lines 608–613) of Kaichen Shen and Peng
Chen, *Sequential Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
Reinforcement Learning* (`arXiv:2601.05868v1`), under standard Lean axioms. The two-stage Gaussian
benchmark `benchmark_two_stage_gaussian_dpg` is formalized downstream in
`Papers.arxiv_2601_05868.PolicyGradientBenchmark`.

## Main declarations

- **Coordinate & stage-split DPG theorems**: `coordGrad_mdpDensityObjective_unified`,
  `coordGrad_mdpDensityObjective_stage`.
- **Trajectory law & Monte Carlo estimator (`\eqref{eq: MC policy gradient}`)**: `trajMeasure`,
  `isProbabilityMeasure_trajMeasure`, `integral_trajMeasure`, `integrable_trajMeasure_iff`,
  `trajPolicyGradWithCritic`, `trajPolicyGradSample`, `mcPolicyGradWithCritic`,
  `mcPolicyGradEstimator`, `integral_mcPolicyGradEstimator_eq_coordGrad`.
- **$O(1/M)$ Monte Carlo MSE & critic approximation bounds**: `integral_norm_sq_mcAvg_sub_eq`,
  `integral_norm_sq_mcAvg_sub_le`, `integral_norm_sq_mcPolicyGradEstimator_sub_le`,
  `norm_toLp_trajPolicyGradSample_sub_le`, `norm_toLp_mcPolicyGradEstimator_sub_le`,
  `norm_toLp_mcPolicyGradEstimator_sub_le_of_fderiv`.
- **Incremental vs. terminal gradient equivalence & Algorithm 1 updates**:
  `mdpDensityObjective_incremental_eq_terminal`,
  `coordGrad_mdpDensityObjective_incremental_eq_terminal`,
  `trajPolicyGradSample_incremental_eq_terminal`, `mcPolicyGradEstimator_incremental_eq_terminal`,
  `actorGradientAscentStep`, `criticGradientDescentStep`,
  `strict_ascent_actorGradientAscentStep_of_dotProduct_pos`,
  `strict_ascent_actorGradientAscentStep`.

## Source correspondence

From `main-r1.tex`, Section 3.1 (lines 321–349) and Section 5.5
(lines 608–613):
- `\eqref{eq: policy gradient}` (lines 328–331): `coordGrad_mdpDensityObjective_unified`,
  `coordGrad_mdpDensityObjective_stage`.
- `\eqref{eq: MC policy gradient}` (lines 344–348): `trajMeasure`, `trajPolicyGradSample`,
  `mcPolicyGradEstimator`, `integral_mcPolicyGradEstimator_eq_coordGrad`,
  `integral_norm_sq_mcPolicyGradEstimator_sub_le`, `norm_toLp_mcPolicyGradEstimator_sub_le`.
- Algorithm 1 Steps 16–20 (lines 607–613): `actorGradientAscentStep`, `criticGradientDescentStep`,
  `strict_ascent_actorGradientAscentStep`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2601_05868

/-! ### 1. Euclidean Coordinate and Stage-Split Deterministic Policy Gradient Theorems -/

section CoordinateAndStageDPG

private lemma clm_comp_single_eq_jac_mulVec {d_w d_d : ℕ}
    (L : (Fin d_d → ℝ) →L[ℝ] ℝ) (g : (Fin d_w → ℝ) → (Fin d_d → ℝ)) (w : Fin d_w → ℝ)
    (j : Fin d_w) :
    (L.comp (fderiv ℝ g w)) (Pi.single j 1) =
      ((jacobianMatrix g w)ᵀ *ᵥ fun i : Fin d_d ↦ L (Pi.single i 1)) j := by
  rw [ContinuousLinearMap.comp_apply]
  have hv : fderiv ℝ g w (Pi.single j 1) =
      ∑ i : Fin d_d, fderiv ℝ g w (Pi.single j 1) i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [Matrix.mulVec, dotProduct, jacobianMatrix_apply]

/-- **Unified Euclidean coordinate Deterministic Policy Gradient theorem (`\eqref{eq: policy
gradient}`)**: for Euclidean parameter space $\mathbb{R}^{d_w}$ and design space
$\mathbb{R}^{d_d}$, the coordinate gradient $\nabla_{\mathbf{w}} U(\mathbf{w}_0)$ equals the
expectation over `Measure.pi (fun _ : Fin N ↦ ν)` of `trajDensity` times
$\sum_{n} J_{\pi_n}(\mathbf{w}_0, \mathbf{x}_n)^\top \nabla_{\mathbf{d}_n}
Q_n^{\pi_{\mathbf{w}_0}}(\mathbf{x}_n, \mathbf{d}_n)$. -/
theorem coordGrad_mdpDensityObjective_unified {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {N d_w d_d : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    (hp_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) ↦ p k u.1 u.2 y))
    (hp'_meas : ∀ k (u : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k ×
        (Fin d_d → ℝ) ↦ p k z.1 z.2 y) u) ν)
    (hp_loc : ∀ k (u₀ : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      ∃ δ > 0, ∃ Φ : Y → ℝ, Integrable Φ ν ∧ ∀ u ∈ Metric.ball u₀ δ, ∀ y,
        ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
          p k z.1 z.2 y) u‖ ≤ Φ y)
    {M_p : ℝ} (hp_score_bdd : ∀ k x d,
      ∫ y, ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
        p k z.1 z.2 y) (x, d)‖ ∂ν ≤ M_p)
    {g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hg_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) × Y ↦ g k q.1 q.2.1 q.2.2)
    (hg_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) ↦ g k u.1 u.2 y))
    (hg'_meas : ∀ k (u : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k ×
        (Fin d_d → ℝ) ↦ g k z.1 z.2 y) u) ν)
    {gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ} (hgTerm_cd : ContDiff ℝ 1 gTerm)
    {B B_g L_π : ℝ} (hg_bdd : ∀ k x d y, |g k x d y| ≤ B) (hgTerm_bdd : ∀ xN, |gTerm xN| ≤ B)
    (hg'_bdd : ∀ k u y,
      ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
        g k z.1 z.2 y) u‖ ≤ B_g)
    (hgTerm'_bdd : ∀ xN, ‖fderiv ℝ gTerm xN‖ ≤ B_g)
    {π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val}
    (hπ_cd : ∀ k : Fin N, ContDiff ℝ 1 (fun q : (Fin d_w → ℝ) ×
      ExperimentHistory (Fin d_d → ℝ) Y k.val ↦ π_param k q.1 q.2))
    (w₀ : Fin d_w → ℝ) (hπ'_bdd : ∀ (k : Fin N), ∀ w ∈ Metric.ball w₀ 1, ∀ x,
      ‖fderiv ℝ (fun q : (Fin d_w → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val ↦
        π_param k q.1 q.2) (w, x)‖ ≤ L_π) :
    let π₀ := unifiedParamPolicySeq π_param w₀
    DifferentiableAt ℝ (fun w ↦ mdpDensityObjective ν p g gTerm (unifiedParamPolicySeq π_param w))
      w₀ ∧
    Integrable (fun y_seq : Fin N → Y ↦ trajDensity p π₀ y_seq •
      (∑ n : Fin N,
        let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
        (jacobianMatrix (fun w ↦ π_param n w x_n) w₀)ᵀ *ᵥ
          coordGrad (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)))
      (Measure.pi fun _ : Fin N ↦ ν) ∧
    coordGrad (fun w ↦ mdpDensityObjective ν p g gTerm (unifiedParamPolicySeq π_param w)) w₀ =
      ∫ y_seq, trajDensity p π₀ y_seq •
        (∑ n : Fin N,
          let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
          (jacobianMatrix (fun w ↦ π_param n w x_n) w₀)ᵀ *ᵥ
            coordGrad (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n))
        ∂(Measure.pi fun _ : Fin N ↦ ν) := by
  intro π₀
  obtain ⟨hdiff, hint_clm, hfd_eq⟩ := fderiv_mdpDensityObjective_unified ν hp_meas hp_nn hp_int
    hp_norm hp_cd hp'_meas hp_loc hp_score_bdd hg_meas hg_cd hg'_meas hgTerm_cd hg_bdd hgTerm_bdd
    hg'_bdd hgTerm'_bdd hπ_cd w₀ hπ'_bdd
  let L_integrand : (Fin N → Y) → (Fin d_w → ℝ) →L[ℝ] ℝ := fun y_seq ↦
    trajDensity p π₀ y_seq • ∑ n : Fin N,
      let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
      (fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)).comp
        (fderiv ℝ (fun w ↦ π_param n w x_n) w₀)
  let V_integrand : (Fin N → Y) → (Fin d_w → ℝ) := fun y_seq ↦
    trajDensity p π₀ y_seq • ∑ n : Fin N,
      let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
      (jacobianMatrix (fun w ↦ π_param n w x_n) w₀)ᵀ *ᵥ
        coordGrad (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)
  have hcoord_pt : ∀ y_seq (j : Fin d_w),
      L_integrand y_seq (Pi.single j 1) = V_integrand y_seq j := fun y_seq j ↦ by
    dsimp only [L_integrand, V_integrand]
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [clm_comp_single_eq_jac_mulVec _ (fun w ↦ π_param n w _) w₀ j]
    congr 2; ext i; exact (coordGrad_apply _ _ i).symm
  have hcoord_int : ∀ j : Fin d_w,
      Integrable (fun y_seq ↦ V_integrand y_seq j) (Measure.pi fun _ : Fin N ↦ ν) := by
    intro j
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).integrable_comp hint_clm
    exact hcomp.congr (ae_of_all _ fun y_seq ↦ hcoord_pt y_seq j)
  have hV_int : Integrable V_integrand (Measure.pi fun _ : Fin N ↦ ν) := by
    let ev : Fin d_w → ((Fin d_w → ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin d_w → ℝ) := fun j ↦
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).smulRight (Pi.single j (1 : ℝ))
    have hsum_eq : V_integrand = fun y_seq ↦ ∑ j : Fin d_w, ev j (L_integrand y_seq) := by
      ext y_seq k
      simp only [Finset.sum_apply, ev, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.apply_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero, hcoord_pt]
      simp [Finset.sum_ite_eq]
    rw [hsum_eq]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (ev j).integrable_comp hint_clm
  refine ⟨hdiff, hV_int, ?_⟩
  ext j
  rw [coordGrad_apply, hfd_eq, ContinuousLinearMap.integral_apply hint_clm (Pi.single j 1),
    MeasureTheory.eval_integral (fun k ↦ hcoord_int k) j]
  exact integral_congr_ae (ae_of_all _ fun y_seq ↦ hcoord_pt y_seq j)

private def liftStagePolicy {D Y : Type*} {N : ℕ} {d_w : Fin N → ℕ}
    (π_stage : ∀ n : Fin N, (Fin (d_w n) → ℝ) → StagePolicy D Y n.val)
    (w₀ : ∀ n : Fin N, Fin (d_w n) → ℝ) (m k : Fin N) (wn : Fin (d_w m) → ℝ) :
    StagePolicy D Y k.val :=
  if hk : k = m then by subst hk; exact π_stage k wn else π_stage k (w₀ k)

private lemma liftStagePolicy_self {D Y : Type*} {N : ℕ} {d_w : Fin N → ℕ}
    (π_stage : ∀ n : Fin N, (Fin (d_w n) → ℝ) → StagePolicy D Y n.val)
    (w₀ : ∀ n : Fin N, Fin (d_w n) → ℝ) (m : Fin N) (wn : Fin (d_w m) → ℝ) :
    liftStagePolicy π_stage w₀ m m wn = π_stage m wn := by
  simp [liftStagePolicy]

private lemma liftStagePolicy_of_ne {D Y : Type*} {N : ℕ} {d_w : Fin N → ℕ}
    (π_stage : ∀ n : Fin N, (Fin (d_w n) → ℝ) → StagePolicy D Y n.val)
    (w₀ : ∀ n : Fin N, Fin (d_w n) → ℝ) {m k : Fin N} (hk : k ≠ m) (wn : Fin (d_w m) → ℝ) :
    liftStagePolicy π_stage w₀ m k wn = π_stage k (w₀ k) := by
  simp [liftStagePolicy, hk]

/-- **Stage-split Deterministic Policy Gradient theorem (`\eqref{eq: policy gradient}`,
stagewise)**: when each stage $n$ has its own parameter vector $\mathbf{w}_n \in
\mathbb{R}^{d_w(n)}$ under `stageParamPolicySeq`, differentiating $U(\mathbf{w})$ with respect
to $\mathbf{w}_m$ eliminates all $k \neq m$ policy Jacobians and leaves only the stage-$m$ Jacobian
term. -/
theorem coordGrad_mdpDensityObjective_stage {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {N d_d : ℕ} {d_w : Fin N → ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    (hp_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) ↦ p k u.1 u.2 y))
    (hp'_meas : ∀ k (u : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k ×
        (Fin d_d → ℝ) ↦ p k z.1 z.2 y) u) ν)
    (hp_loc : ∀ k (u₀ : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      ∃ δ > 0, ∃ Φ : Y → ℝ, Integrable Φ ν ∧ ∀ u ∈ Metric.ball u₀ δ, ∀ y,
        ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
          p k z.1 z.2 y) u‖ ≤ Φ y)
    {M_p : ℝ} (hp_score_bdd : ∀ k x d,
      ∫ y, ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
        p k z.1 z.2 y) (x, d)‖ ∂ν ≤ M_p)
    {g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hg_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) × Y ↦ g k q.1 q.2.1 q.2.2)
    (hg_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) ↦ g k u.1 u.2 y))
    (hg'_meas : ∀ k (u : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k ×
        (Fin d_d → ℝ) ↦ g k z.1 z.2 y) u) ν)
    {gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ} (hgTerm_cd : ContDiff ℝ 1 gTerm)
    {B B_g L_π : ℝ} (hg_bdd : ∀ k x d y, |g k x d y| ≤ B) (hgTerm_bdd : ∀ xN, |gTerm xN| ≤ B)
    (hg'_bdd : ∀ k u y,
      ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
        g k z.1 z.2 y) u‖ ≤ B_g)
    (hgTerm'_bdd : ∀ xN, ‖fderiv ℝ gTerm xN‖ ≤ B_g)
    {π_stage : ∀ n : Fin N, (Fin (d_w n) → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val}
    (hπ_cd : ∀ k : Fin N, ContDiff ℝ 1 (fun q : (Fin (d_w k) → ℝ) ×
      ExperimentHistory (Fin d_d → ℝ) Y k.val ↦ π_stage k q.1 q.2))
    (w₀ : ∀ n : Fin N, Fin (d_w n) → ℝ)
    (hπ'_bdd : ∀ (k : Fin N), ∀ w ∈ Metric.ball (w₀ k) 1, ∀ x,
      ‖fderiv ℝ (fun q : (Fin (d_w k) → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val ↦
        π_stage k q.1 q.2) (w, x)‖ ≤ L_π)
    (m : Fin N) :
    let π₀ := stageParamPolicySeq π_stage w₀
    DifferentiableAt ℝ (fun wn ↦ mdpDensityObjective ν p g gTerm
      (stageParamPolicySeq π_stage (Function.update w₀ m wn))) (w₀ m) ∧
    coordGrad (fun wn ↦ mdpDensityObjective ν p g gTerm
      (stageParamPolicySeq π_stage (Function.update w₀ m wn))) (w₀ m) =
      ∫ y_seq, trajDensity p π₀ y_seq •
        (let x_m := rolloutHistory π₀ y_seq m.val (Nat.le_of_lt m.isLt)
         (jacobianMatrix (fun wn ↦ π_stage m wn x_m) (w₀ m))ᵀ *ᵥ
           coordGrad (mdpQFunction ν p g gTerm π₀ m x_m) (π_stage m (w₀ m) x_m))
        ∂(Measure.pi fun _ : Fin N ↦ ν) := by
  classical
  intro π₀
  let π_lift : ∀ k : Fin N, (Fin (d_w m) → ℝ) → StagePolicy (Fin d_d → ℝ) Y k.val :=
    liftStagePolicy π_stage w₀ m
  have hobj_eq : (fun wn ↦ mdpDensityObjective ν p g gTerm
      (stageParamPolicySeq π_stage (Function.update w₀ m wn))) =
      fun wn ↦ mdpDensityObjective ν p g gTerm (unifiedParamPolicySeq π_lift wn) := by
    ext wn; congr 1; ext k x
    rw [stageParamPolicySeq_apply, unifiedParamPolicySeq_apply]
    by_cases hk : k = m
    · subst hk; simp [π_lift, liftStagePolicy_self]
    · simp [π_lift, liftStagePolicy_of_ne, hk]
  have hπ₀_eq : unifiedParamPolicySeq π_lift (w₀ m) = π₀ := by
    funext k x; dsimp only [π₀]
    rw [unifiedParamPolicySeq_apply, stageParamPolicySeq_apply]
    by_cases hk : k = m
    · subst hk; simp [π_lift, liftStagePolicy_self]
    · simp [π_lift, liftStagePolicy_of_ne, hk]
  have hlift_cd : ∀ k : Fin N, ContDiff ℝ 1 (fun q : (Fin (d_w m) → ℝ) ×
      ExperimentHistory (Fin d_d → ℝ) Y k.val ↦ π_lift k q.1 q.2) := fun k ↦ by
    by_cases hk : k = m
    · subst hk
      simpa only [π_lift, liftStagePolicy_self] using hπ_cd k
    · have hfn : (fun q : (Fin (d_w m) → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val ↦
          π_lift k q.1 q.2) = fun q ↦ π_stage k (w₀ k) q.2 := funext fun q ↦ by
        simp [π_lift, liftStagePolicy_of_ne, hk]
      rw [hfn]
      exact (hπ_cd k).comp (contDiff_const.prodMk contDiff_snd)
  have hlift'_bdd : ∀ (k : Fin N), ∀ w ∈ Metric.ball (w₀ m) 1, ∀ x,
      ‖fderiv ℝ (fun q : (Fin (d_w m) → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val ↦
        π_lift k q.1 q.2) (w, x)‖ ≤ max L_π 0 := fun k w hw x ↦ by
    by_cases hk : k = m
    · subst hk
      simpa only [π_lift, liftStagePolicy_self] using (hπ'_bdd k w hw x).trans (le_max_left _ 0)
    · have hfn : (fun q : (Fin (d_w m) → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val ↦
          π_lift k q.1 q.2) =
          (fun q : (Fin (d_w k) → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val ↦
            π_stage k q.1 q.2) ∘ fun q ↦ (w₀ k, q.2) := funext fun q ↦ by
        simp [π_lift, liftStagePolicy_of_ne, hk]
      rw [hfn]
      let L_emb : ((Fin (d_w m) → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val) →L[ℝ]
          ((Fin (d_w k) → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val) :=
        (0 : ((Fin (d_w m) → ℝ) × _) →L[ℝ] (Fin (d_w k) → ℝ)).prod
          (ContinuousLinearMap.snd ℝ (Fin (d_w m) → ℝ) _)
      have hL_fn : (fun q : (Fin (d_w m) → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val ↦
          (w₀ k, q.2)) = fun q ↦ (w₀ k, 0) + L_emb q := funext fun q ↦ by simp [L_emb]
      have hfd_emb : HasFDerivAt (fun q : (Fin (d_w m) → ℝ) ×
          ExperimentHistory (Fin d_d → ℝ) Y k.val ↦ (w₀ k, q.2)) L_emb (w, x) := by
        rw [hL_fn]; exact L_emb.hasFDerivAt.const_add _
      have hfd := ((hπ_cd k).differentiable_one (w₀ k, x)).hasFDerivAt.comp (w, x) hfd_emb
      have hL_norm : ‖L_emb‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul]
        simp [L_emb, Prod.norm_def]
      rw [hfd.fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
        ((hπ'_bdd k (w₀ k) (Metric.mem_ball_self zero_lt_one) x).trans (le_max_left _ 0))
        hL_norm (norm_nonneg _) (le_max_right _ 0)).trans_eq (mul_one _))
  obtain ⟨hdiff, _, hgrad⟩ := coordGrad_mdpDensityObjective_unified ν hp_meas hp_nn hp_int
    hp_norm hp_cd hp'_meas hp_loc hp_score_bdd hg_meas hg_cd hg'_meas hgTerm_cd hg_bdd hgTerm_bdd
    hg'_bdd hgTerm'_bdd hlift_cd (w₀ m) hlift'_bdd
  rw [hobj_eq]
  refine ⟨hdiff, hgrad.trans (integral_congr_ae (ae_of_all _ fun y_seq ↦ ?_))⟩
  dsimp only
  rw [hπ₀_eq]
  congr 1
  rw [Finset.sum_eq_single m]
  · have hm_fn : (fun wn ↦ π_lift m wn (rolloutHistory π₀ y_seq m.val (Nat.le_of_lt m.isLt))) =
        fun wn ↦ π_stage m wn (rolloutHistory π₀ y_seq m.val (Nat.le_of_lt m.isLt)) :=
      funext fun wn ↦ by simp [π_lift, liftStagePolicy_self]
    have hm_val : π_lift m (w₀ m) (rolloutHistory π₀ y_seq m.val (Nat.le_of_lt m.isLt)) =
        π_stage m (w₀ m) (rolloutHistory π₀ y_seq m.val (Nat.le_of_lt m.isLt)) := by
      simp [π_lift, liftStagePolicy_self]
    rw [hm_fn, hm_val]
  · intro k _ hk
    have hconst : (fun wn ↦ π_lift k wn (rolloutHistory π₀ y_seq k.val (Nat.le_of_lt k.isLt))) =
        fun _ ↦ π_stage k (w₀ k) (rolloutHistory π₀ y_seq k.val (Nat.le_of_lt k.isLt)) :=
      funext fun wn ↦ by simp [π_lift, liftStagePolicy_of_ne _ _ hk]
    rw [hconst]
    have hJ0 : jacobianMatrix (fun _ : Fin (d_w m) → ℝ ↦
        π_stage k (w₀ k) (rolloutHistory π₀ y_seq k.val (Nat.le_of_lt k.isLt))) (w₀ m) = 0 := by
      ext i j; simp [jacobianMatrix_apply]
    rw [hJ0, Matrix.transpose_zero, Matrix.zero_mulVec]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

end CoordinateAndStageDPG

/-! ### 2. Trajectory Probability Law and Monte Carlo Policy Gradient Estimator -/

section TrajectoryLawAndMonteCarlo

/-- Normalized Markov trajectory probability measure $p^\pi(\mathbf{y}_{1:N})\,d\nu^{\otimes N}$
over `(Fin N → Y)` induced by stage transition densities `p` and policy sequence `π`. -/
def trajMeasure {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (π : PolicySeq D Y N) :
    Measure (Fin N → Y) :=
  (Measure.pi fun _ : Fin N ↦ ν).withDensity fun y_seq ↦ ENNReal.ofReal (trajDensity p π y_seq)

/-- Definitional unfolding of `trajMeasure`. -/
theorem trajMeasure_def {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (π : PolicySeq D Y N) :
    trajMeasure ν p π = (Measure.pi fun _ : Fin N ↦ ν).withDensity fun y_seq ↦
      ENNReal.ofReal (trajDensity p π y_seq) := by rfl

/-- `trajMeasure ν p π` is a probability measure whenever all stage transition densities integrate
to `1` against `ν` and `π` is measurable. -/
theorem isProbabilityMeasure_trajMeasure {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    {N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) :
    IsProbabilityMeasure (trajMeasure ν p π) := by
  rw [isProbabilityMeasure_iff, trajMeasure_def, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  have hint := integrable_trajDensity ν hp_meas hp_nn hp_int hp_norm hπ_meas
  have h1 := integral_trajDensity_eq_one ν hp_meas hp_nn hp_int hp_norm hπ_meas
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (trajDensity_nonneg hp_nn π)), h1,
    ENNReal.ofReal_one]

/-- Expectation under `trajMeasure ν p π` reduces to a density-weighted integral over
`Measure.pi (fun _ : Fin N ↦ ν)`. -/
theorem integral_trajMeasure {D Y E : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} (ν : Measure Y)
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) (f : (Fin N → Y) → E) :
    ∫ y_seq, f y_seq ∂trajMeasure ν p π =
      ∫ y_seq, trajDensity p π y_seq • f y_seq ∂(Measure.pi fun _ : Fin N ↦ ν) := by
  rw [trajMeasure_def, integral_withDensity_eq_integral_toReal_smul
    ((measurable_trajDensity hp_meas hπ_meas).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y_seq ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (trajDensity_nonneg hp_nn π y_seq)]

/-- Integrability under `trajMeasure ν p π` is equivalent to integrability of the `trajDensity`-
weighted function under `Measure.pi (fun _ : Fin N ↦ ν)`. -/
theorem integrable_trajMeasure_iff {D Y E : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} (ν : Measure Y)
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) (f : (Fin N → Y) → E) :
    Integrable f (trajMeasure ν p π) ↔
      Integrable (fun y_seq ↦ trajDensity p π y_seq • f y_seq) (Measure.pi fun _ : Fin N ↦ ν) := by
  rw [trajMeasure_def, integrable_withDensity_iff_integrable_smul'
    ((measurable_trajDensity hp_meas hπ_meas).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun y_seq ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (trajDensity_nonneg hp_nn π y_seq)]

/-- Single-trajectory deterministic policy gradient vector computed with an arbitrary stagewise
action-gradient map `qGrad` (representing e.g. a learned critic $\nabla_{\mathbf{d}_n}
\mathcal{Q}_{\boldsymbol{\eta}}$). -/
def trajPolicyGradWithCritic {N d_w d_d : ℕ} {Y : Type*}
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w : Fin d_w → ℝ)
    (qGrad : ∀ n : Fin N, ExperimentHistory (Fin d_d → ℝ) Y n.val → (Fin d_d → ℝ) →
      (Fin d_d → ℝ))
    (y_seq : Fin N → Y) : Fin d_w → ℝ :=
  let π := unifiedParamPolicySeq π_param w
  ∑ n : Fin N,
    let x_n := rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt)
    (jacobianMatrix (fun w' ↦ π_param n w' x_n) w)ᵀ *ᵥ qGrad n x_n (π_param n w x_n)

/-- Definitional unfolding of `trajPolicyGradWithCritic`. -/
theorem trajPolicyGradWithCritic_def {N d_w d_d : ℕ} {Y : Type*}
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w : Fin d_w → ℝ)
    (qGrad : ∀ n : Fin N, ExperimentHistory (Fin d_d → ℝ) Y n.val → (Fin d_d → ℝ) →
      (Fin d_d → ℝ))
    (y_seq : Fin N → Y) :
    trajPolicyGradWithCritic π_param w qGrad y_seq =
      ∑ n : Fin N,
        let π := unifiedParamPolicySeq π_param w
        let x_n := rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt)
        (jacobianMatrix (fun w' ↦ π_param n w' x_n) w)ᵀ *ᵥ qGrad n x_n (π_param n w x_n) := by
  rfl

/-- Single-trajectory exact deterministic policy gradient summand
$\sum_{n} J_{\pi_n}(\mathbf{w}, \mathbf{x}_n)^\top \nabla_{\mathbf{d}_n}
Q_n^{\pi_{\mathbf{w}}}(\mathbf{x}_n, \mathbf{d}_n)$ appearing in `\eqref{eq: MC policy gradient}`.
-/
def trajPolicyGradSample {N d_w d_d : ℕ} {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (p g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ)
    (gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w : Fin d_w → ℝ) (y_seq : Fin N → Y) : Fin d_w → ℝ :=
  trajPolicyGradWithCritic π_param w
    (fun n x d ↦ coordGrad (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w) n x) d)
    y_seq

/-- Definitional unfolding of `trajPolicyGradSample`. -/
theorem trajPolicyGradSample_def {N d_w d_d : ℕ} {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (p g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ)
    (gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w : Fin d_w → ℝ) (y_seq : Fin N → Y) :
    trajPolicyGradSample ν p g gTerm π_param w y_seq =
      ∑ n : Fin N,
        let π := unifiedParamPolicySeq π_param w
        let x_n := rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt)
        (jacobianMatrix (fun w' ↦ π_param n w' x_n) w)ᵀ *ᵥ
          coordGrad (mdpQFunction ν p g gTerm π n x_n) (π_param n w x_n) := by rfl

/-- $M$-trajectory Monte Carlo actor-critic gradient estimator using an arbitrary critic gradient
`qGrad` (`\eqref{eq: MC policy gradient}`). -/
def mcPolicyGradWithCritic {M N d_w d_d : ℕ} {Y : Type*}
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w : Fin d_w → ℝ)
    (qGrad : ∀ n : Fin N, ExperimentHistory (Fin d_d → ℝ) Y n.val → (Fin d_d → ℝ) →
      (Fin d_d → ℝ))
    (y_batch : Fin M → Fin N → Y) : Fin d_w → ℝ :=
  (1 / (M : ℝ)) • ∑ i : Fin M, trajPolicyGradWithCritic π_param w qGrad (y_batch i)

/-- Definitional unfolding of `mcPolicyGradWithCritic`. -/
theorem mcPolicyGradWithCritic_def {M N d_w d_d : ℕ} {Y : Type*}
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w : Fin d_w → ℝ)
    (qGrad : ∀ n : Fin N, ExperimentHistory (Fin d_d → ℝ) Y n.val → (Fin d_d → ℝ) →
      (Fin d_d → ℝ))
    (y_batch : Fin M → Fin N → Y) :
    mcPolicyGradWithCritic π_param w qGrad y_batch =
      (1 / (M : ℝ)) • ∑ i : Fin M, trajPolicyGradWithCritic π_param w qGrad (y_batch i) := by rfl

/-- $M$-trajectory Monte Carlo policy gradient estimator (`\eqref{eq: MC policy gradient}`, line
347) evaluated with the exact action-value Q-function gradients. -/
def mcPolicyGradEstimator {M N d_w d_d : ℕ} {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (p g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ)
    (gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w : Fin d_w → ℝ) (y_batch : Fin M → Fin N → Y) : Fin d_w → ℝ :=
  (1 / (M : ℝ)) • ∑ i : Fin M, trajPolicyGradSample ν p g gTerm π_param w (y_batch i)

/-- Definitional unfolding of `mcPolicyGradEstimator`. -/
theorem mcPolicyGradEstimator_def {M N d_w d_d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y)
    (p g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ)
    (gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w : Fin d_w → ℝ) (y_batch : Fin M → Fin N → Y) :
    mcPolicyGradEstimator ν p g gTerm π_param w y_batch =
      (1 / (M : ℝ)) • ∑ i : Fin M, trajPolicyGradSample ν p g gTerm π_param w (y_batch i) := by rfl

/-- Relationship between `mcPolicyGradEstimator` and `mcPolicyGradWithCritic`. -/
theorem mcPolicyGradEstimator_eq_withCritic {M N d_w d_d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y)
    (p g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ)
    (gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w : Fin d_w → ℝ) (y_batch : Fin M → Fin N → Y) :
    mcPolicyGradEstimator ν p g gTerm π_param w y_batch =
      mcPolicyGradWithCritic π_param w
        (fun n x d ↦ coordGrad (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w) n x)
          d)
        y_batch := by rfl

private lemma measurePreserving_integral_comp {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α}
    {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → G}
    (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← MeasureTheory.integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg), hf.map_eq]

/-- **Unbiasedness of the Monte Carlo policy gradient estimator
(`\eqref{eq: MC policy gradient}`)**:
for any sample size `0 < M`, the expectation of `mcPolicyGradEstimator` over `M` i.i.d.
trajectories drawn from `trajMeasure ν p π₀` equals the exact coordinate gradient
`coordGrad U w₀`. -/
theorem integral_mcPolicyGradEstimator_eq_coordGrad {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {M N d_w d_d : ℕ} (hM : 0 < M) (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    (hp_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) ↦ p k u.1 u.2 y))
    (hp'_meas : ∀ k (u : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k ×
        (Fin d_d → ℝ) ↦ p k z.1 z.2 y) u) ν)
    (hp_loc : ∀ k (u₀ : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      ∃ δ > 0, ∃ Φ : Y → ℝ, Integrable Φ ν ∧ ∀ u ∈ Metric.ball u₀ δ, ∀ y,
        ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
          p k z.1 z.2 y) u‖ ≤ Φ y)
    {M_p : ℝ} (hp_score_bdd : ∀ k x d,
      ∫ y, ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
        p k z.1 z.2 y) (x, d)‖ ∂ν ≤ M_p)
    {g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hg_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) × Y ↦ g k q.1 q.2.1 q.2.2)
    (hg_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) ↦ g k u.1 u.2 y))
    (hg'_meas : ∀ k (u : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k ×
        (Fin d_d → ℝ) ↦ g k z.1 z.2 y) u) ν)
    {gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ} (hgTerm_cd : ContDiff ℝ 1 gTerm)
    {B B_g L_π : ℝ} (hg_bdd : ∀ k x d y, |g k x d y| ≤ B) (hgTerm_bdd : ∀ xN, |gTerm xN| ≤ B)
    (hg'_bdd : ∀ k u y,
      ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
        g k z.1 z.2 y) u‖ ≤ B_g)
    (hgTerm'_bdd : ∀ xN, ‖fderiv ℝ gTerm xN‖ ≤ B_g)
    {π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val}
    (hπ_cd : ∀ k : Fin N, ContDiff ℝ 1 (fun q : (Fin d_w → ℝ) ×
      ExperimentHistory (Fin d_d → ℝ) Y k.val ↦ π_param k q.1 q.2))
    (w₀ : Fin d_w → ℝ) (hπ'_bdd : ∀ (k : Fin N), ∀ w ∈ Metric.ball w₀ 1, ∀ x,
      ‖fderiv ℝ (fun q : (Fin d_w → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val ↦
        π_param k q.1 q.2) (w, x)‖ ≤ L_π) :
    let π₀ := unifiedParamPolicySeq π_param w₀
    let P_batch := Measure.pi fun _ : Fin M ↦ trajMeasure ν p π₀
    ∫ y_batch, mcPolicyGradEstimator ν p g gTerm π_param w₀ y_batch ∂P_batch =
      coordGrad (fun w ↦ mdpDensityObjective ν p g gTerm (unifiedParamPolicySeq π_param w)) w₀ := by
  intro π₀ P_batch
  have hπ₀_m : ∀ k : Fin N, Measurable (π₀ k) := fun k ↦ by
    have hk : π₀ k = fun x ↦ π_param k w₀ x := funext (unifiedParamPolicySeq_apply π_param w₀ k)
    rw [hk]
    exact ((hπ_cd k).continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have : IsProbabilityMeasure (trajMeasure ν p π₀) :=
    isProbabilityMeasure_trajMeasure ν hp_meas hp_nn hp_int hp_norm hπ₀_m
  obtain ⟨_, hV_int, hgrad⟩ := coordGrad_mdpDensityObjective_unified ν hp_meas hp_nn hp_int
    hp_norm hp_cd hp'_meas hp_loc hp_score_bdd hg_meas hg_cd hg'_meas hgTerm_cd hg_bdd hgTerm_bdd
    hg'_bdd hgTerm'_bdd hπ_cd w₀ hπ'_bdd
  have hsamp_int : Integrable (trajPolicyGradSample ν p g gTerm π_param w₀)
      (trajMeasure ν p π₀) := by
    rw [integrable_trajMeasure_iff ν hp_meas hp_nn hπ₀_m]
    simpa only [trajPolicyGradSample_def] using hV_int
  have hterm_int : ∀ i : Fin M,
      Integrable (fun y_batch ↦ trajPolicyGradSample ν p g gTerm π_param w₀ (y_batch i))
        P_batch := fun i ↦
    (measurePreserving_eval (fun _ : Fin M ↦ trajMeasure ν p π₀) i).integrable_comp_of_integrable
      hsamp_int
  have hterm_val : ∀ i : Fin M,
      (∫ y_batch, trajPolicyGradSample ν p g gTerm π_param w₀ (y_batch i) ∂P_batch) =
        coordGrad (fun w ↦ mdpDensityObjective ν p g gTerm (unifiedParamPolicySeq π_param w))
          w₀ := fun i ↦ by
    rw [measurePreserving_integral_comp
      (measurePreserving_eval (fun _ : Fin M ↦ trajMeasure ν p π₀) i)
      hsamp_int.aestronglyMeasurable,
      integral_trajMeasure ν hp_meas hp_nn hπ₀_m]
    simp_rw [trajPolicyGradSample_def]
    exact hgrad.symm
  simp_rw [mcPolicyGradEstimator_def, integral_smul]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hterm_int i]
  simp_rw [hterm_val, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [one_div, inv_mul_cancel₀ hM0, one_smul]

end TrajectoryLawAndMonteCarlo

/-! ### 3. $O(1/M)$ Monte Carlo MSE Bound and Critic Gradient Error Bound -/

section MseAndCriticError

private lemma norm_sq_toLp_eq_sum_sq {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : Fin d, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- Exact $1 / M$ mean-squared-error identity for i.i.d. empirical averages in
`EuclideanSpace ℝ (Fin d_w)`. -/
theorem integral_norm_sq_mcAvg_sub_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M d_w : ℕ} (hM : 0 < M)
    {X : Ω → (Fin d_w → ℝ)} (hX_int : ∀ j : Fin d_w, Integrable (fun ξ ↦ X ξ j) μ)
    (hX_l2 : ∀ j : Fin d_w, MemLp (fun ξ ↦ X ξ j) 2 μ) :
    let mean : Fin d_w → ℝ := fun j ↦ ∫ ξ, X ξ j ∂μ
    let P := Measure.pi fun _ : Fin M ↦ μ
    (∫ ξs, ‖WithLp.toLp 2 ((1 / (M : ℝ)) • ∑ i : Fin M, X (ξs i) - mean)‖ ^ 2 ∂P) =
      (1 / (M : ℝ)) * ∫ ξ, ‖WithLp.toLp 2 (X ξ - mean)‖ ^ 2 ∂μ := by
  intro mean P
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hm : ∀ i : Fin M, MeasurePreserving (Function.eval i) P μ :=
    fun i ↦ measurePreserving_eval (fun _ : Fin M ↦ μ) i
  let Y : Fin M → Fin d_w → (Fin M → Ω) → ℝ := fun i j ξs ↦ X (ξs i) j - mean j
  have hY_l2 : ∀ i j, MemLp (Y i j) 2 P := fun i j ↦
    ((hX_l2 j).comp_measurePreserving (hm i)).sub (memLp_const (mean j))
  have hY_mean : ∀ i j, ∫ ξs, Y i j ξs ∂P = 0 := fun i j ↦ by
    have hcomp : ∫ ξs, X (ξs i) j ∂P = mean j :=
      measurePreserving_integral_comp (hm i) (hX_int j).aestronglyMeasurable
    have hXi_int : Integrable (fun ξs ↦ X (ξs i) j) P :=
      (hm i).integrable_comp_of_integrable (hX_int j)
    dsimp only [Y]
    rw [integral_sub hXi_int (integrable_const _), hcomp,
      integral_const, probReal_univ, one_smul, sub_self]
  have hY_ind : ∀ {i₁ i₂ : Fin M} (_ : i₁ ≠ i₂) (j : Fin d_w),
      IndepFun (Y i₁ j) (Y i₂ j) P := fun {i₁ i₂} hi j ↦ by
    have hind_j : iIndepFun (fun i ξs ↦ Y i j ξs) P :=
      iIndepFun_pi fun _ ↦ (hX_l2 j).aestronglyMeasurable.aemeasurable.sub_const (mean j)
    exact hind_j.indepFun hi
  have hcoord_sq : ∀ (j : Fin d_w),
      (∫ ξs, ((1 / (M : ℝ)) * ∑ i : Fin M, Y i j ξs) ^ 2 ∂P) =
        (1 / (M : ℝ)) * ∫ ξ, (X ξ j - mean j) ^ 2 ∂μ := fun j ↦ by
    have hprod_int : ∀ i₁ i₂ : Fin M, Integrable (fun ξs ↦ Y i₁ j ξs * Y i₂ j ξs) P :=
      fun i₁ i₂ ↦ (hY_l2 i₁ j).integrable_mul (hY_l2 i₂ j)
    have hpow_eq : (fun ξs ↦ ((1 / (M : ℝ)) * ∑ i : Fin M, Y i j ξs) ^ 2) =
        fun ξs ↦ (1 / (M : ℝ) ^ 2) * ∑ i₁ : Fin M, ∑ i₂ : Fin M, Y i₁ j ξs * Y i₂ j ξs := by
      ext ξs
      rw [mul_pow, sq (∑ i : Fin M, Y i j ξs), Finset.sum_mul_sum, one_div_pow]
    rw [hpow_eq, integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i₁ _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun i₂ _ ↦ hprod_int i₁ i₂]
    have hsum_term : (∑ i₁ : Fin M, ∫ ξs, (∑ i₂ : Fin M, Y i₁ j ξs * Y i₂ j ξs) ∂P) =
        (M : ℝ) * ∫ ξ, (X ξ j - mean j) ^ 2 ∂μ := by
      have hdiag : ∀ i₁ : Fin M,
          (∫ ξs, (∑ i₂ : Fin M, Y i₁ j ξs * Y i₂ j ξs) ∂P) =
            ∫ ξ, (X ξ j - mean j) ^ 2 ∂μ := fun i₁ ↦ by
        rw [MeasureTheory.integral_finsetSum _ fun i₂ _ ↦ hprod_int i₁ i₂,
          Finset.sum_eq_single i₁]
        · have hR_aesm : AEStronglyMeasurable (fun ξ ↦ (X ξ j - mean j) ^ 2) μ :=
            (((hX_l2 j).sub (memLp_const _)).integrable_sq).aestronglyMeasurable
          have hcomp := measurePreserving_integral_comp (hm i₁) hR_aesm
          simpa [Y, sq] using hcomp
        · intro i₂ _ hi₂
          have hmul : (∫ ξs, Y i₁ j ξs * Y i₂ j ξs ∂P) =
              (∫ ξs, Y i₁ j ξs ∂P) * (∫ ξs, Y i₂ j ξs ∂P) :=
            (hY_ind hi₂.symm j).integral_mul_eq_mul_integral
              (hY_l2 i₁ j).aestronglyMeasurable (hY_l2 i₂ j).aestronglyMeasurable
          rw [hmul, hY_mean i₁ j, zero_mul]
        · intro hi₁; exact (hi₁ (Finset.mem_univ i₁)).elim
      simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum_term]; field_simp [hM0]
  have havg_eq : ∀ ξs (j : Fin d_w),
      ((1 / (M : ℝ)) • ∑ i : Fin M, X (ξs i) - mean) j =
        (1 / (M : ℝ)) * ∑ i : Fin M, Y i j ξs := fun ξs j ↦ by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Y,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
    have hMm : (1 / (M : ℝ)) * ((M : ℝ) * mean j) = mean j := by field_simp [hM0]
    rw [hMm]
  have hL_int : ∀ j : Fin d_w,
      Integrable (fun ξs ↦ ((1 / (M : ℝ)) * ∑ i : Fin M, Y i j ξs) ^ 2) P := fun j ↦ by
    have hmem : MemLp (fun ξs ↦ (1 / (M : ℝ)) * ∑ i : Fin M, Y i j ξs) 2 P :=
      (MeasureTheory.memLp_finsetSum Finset.univ fun i _ ↦ hY_l2 i j).const_mul _
    exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hR_int : ∀ j : Fin d_w, Integrable (fun ξ ↦ (X ξ j - mean j) ^ 2) μ := fun j ↦
    ((hX_l2 j).sub (memLp_const _)).integrable_sq
  have hLHS : (∫ ξs, ‖WithLp.toLp 2 ((1 / (M : ℝ)) • ∑ i : Fin M, X (ξs i) - mean)‖ ^ 2 ∂P) =
      ∑ j : Fin d_w, ∫ ξs, ((1 / (M : ℝ)) * ∑ i : Fin M, Y i j ξs) ^ 2 ∂P := by
    simp_rw [norm_sq_toLp_eq_sum_sq, havg_eq]
    exact MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hL_int j
  have hRHS : (∫ ξ, ‖WithLp.toLp 2 (X ξ - mean)‖ ^ 2 ∂μ) =
      ∑ j : Fin d_w, ∫ ξ, (X ξ j - mean j) ^ 2 ∂μ := by
    simp_rw [norm_sq_toLp_eq_sum_sq, Pi.sub_apply]
    exact MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hR_int j
  rw [hLHS, hRHS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hcoord_sq j

/-- **$O(1/M)$ Monte Carlo MSE upper bound**: if each i.i.d. vector sample satisfies
`‖WithLp.toLp 2 (X ξ)‖ ≤ C`, then the mean-squared error of the $M$-sample average is at most
`C ^ 2 / M`. -/
theorem integral_norm_sq_mcAvg_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M d_w : ℕ} (hM : 0 < M)
    {X : Ω → (Fin d_w → ℝ)} (hX_int : ∀ j : Fin d_w, Integrable (fun ξ ↦ X ξ j) μ)
    (hX_l2 : ∀ j : Fin d_w, MemLp (fun ξ ↦ X ξ j) 2 μ)
    {C : ℝ} (hX_bdd : ∀ ξ, ‖WithLp.toLp 2 (X ξ)‖ ≤ C) :
    let mean : Fin d_w → ℝ := fun j ↦ ∫ ξ, X ξ j ∂μ
    let P := Measure.pi fun _ : Fin M ↦ μ
    (∫ ξs, ‖WithLp.toLp 2 ((1 / (M : ℝ)) • ∑ i : Fin M, X (ξs i) - mean)‖ ^ 2 ∂P) ≤
      C ^ 2 / (M : ℝ) := by
  intro mean P
  rw [integral_norm_sq_mcAvg_sub_eq μ hM hX_int hX_l2, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  have hvar_j : ∀ j : Fin d_w,
      (∫ ξ, (X ξ j - mean j) ^ 2 ∂μ) ≤ ∫ ξ, (X ξ j) ^ 2 ∂μ := fun j ↦ by
    have h2 : Integrable (fun ξ ↦ (X ξ j) ^ 2) μ := (hX_l2 j).integrable_sq
    have hsub : Integrable (fun ξ ↦ (X ξ j) ^ 2 - (2 * mean j) * X ξ j) μ :=
      h2.sub ((hX_int j).const_mul _)
    have hsplit : (fun ξ ↦ (X ξ j - mean j) ^ 2) =
        fun ξ ↦ ((X ξ j) ^ 2 - (2 * mean j) * X ξ j) + (mean j) ^ 2 := by
      ext ξ; ring
    rw [hsplit, integral_add hsub (integrable_const _),
      integral_sub h2 ((hX_int j).const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ξ, (X ξ j) ^ 2 ∂μ) - (2 * mean j) * mean j + (mean j) ^ 2 ≤ _
    nlinarith [sq_nonneg (mean j)]
  have h2_int : ∀ j : Fin d_w, Integrable (fun ξ ↦ (X ξ j) ^ 2) μ := fun j ↦
    (hX_l2 j).integrable_sq
  have hdiff_int : ∀ j : Fin d_w, Integrable (fun ξ ↦ (X ξ j - mean j) ^ 2) μ := fun j ↦
    ((hX_l2 j).sub (memLp_const _)).integrable_sq
  have hnorm2_int : Integrable (fun ξ ↦ ‖WithLp.toLp 2 (X ξ)‖ ^ 2) μ := by
    simp_rw [norm_sq_toLp_eq_sum_sq]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ h2_int j
  calc ∫ ξ, ‖WithLp.toLp 2 (X ξ - mean)‖ ^ 2 ∂μ
      = ∑ j : Fin d_w, ∫ ξ, (X ξ j - mean j) ^ 2 ∂μ := by
        simp_rw [norm_sq_toLp_eq_sum_sq, Pi.sub_apply]
        exact MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hdiff_int j
    _ ≤ ∑ j : Fin d_w, ∫ ξ, (X ξ j) ^ 2 ∂μ := Finset.sum_le_sum fun j _ ↦ hvar_j j
    _ = ∫ ξ, ‖WithLp.toLp 2 (X ξ)‖ ^ 2 ∂μ := by
        simp_rw [norm_sq_toLp_eq_sum_sq]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ h2_int j).symm
    _ ≤ ∫ _ : Ω, C ^ 2 ∂μ :=
        integral_mono hnorm2_int (integrable_const (C ^ 2)) fun ξ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hX_bdd ξ) 2
    _ = C ^ 2 := by rw [integral_const, probReal_univ, one_smul]

/-- **$O(1/M)$ Monte Carlo MSE convergence bound for `mcPolicyGradEstimator`**: under the DPG
regularity assumptions, the $M$-sample estimator satisfies
$\mathbb{E}[\|\widehat{\nabla U}_M - \nabla U\|_2^2] \le d_w (N C_Q \max(L_\pi, 0))^2 / M$. -/
theorem integral_norm_sq_mcPolicyGradEstimator_sub_le {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {M N d_w d_d : ℕ} (hM : 0 < M) (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    (hp_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) ↦ p k u.1 u.2 y))
    (hp'_meas : ∀ k (u : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k ×
        (Fin d_d → ℝ) ↦ p k z.1 z.2 y) u) ν)
    (hp_loc : ∀ k (u₀ : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      ∃ δ > 0, ∃ Φ : Y → ℝ, Integrable Φ ν ∧ ∀ u ∈ Metric.ball u₀ δ, ∀ y,
        ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
          p k z.1 z.2 y) u‖ ≤ Φ y)
    {M_p : ℝ} (hp_score_bdd : ∀ k x d,
      ∫ y, ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
        p k z.1 z.2 y) (x, d)‖ ∂ν ≤ M_p)
    {g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hg_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) × Y ↦ g k q.1 q.2.1 q.2.2)
    (hg_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory (Fin d_d → ℝ) Y k ×
      (Fin d_d → ℝ) ↦ g k u.1 u.2 y))
    (hg'_meas : ∀ k (u : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ)),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k ×
        (Fin d_d → ℝ) ↦ g k z.1 z.2 y) u) ν)
    {gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ} (hgTerm_cd : ContDiff ℝ 1 gTerm)
    {B B_g L_π : ℝ} (hg_bdd : ∀ k x d y, |g k x d y| ≤ B) (hgTerm_bdd : ∀ xN, |gTerm xN| ≤ B)
    (hg'_bdd : ∀ k u y,
      ‖fderiv ℝ (fun z : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) ↦
        g k z.1 z.2 y) u‖ ≤ B_g)
    (hgTerm'_bdd : ∀ xN, ‖fderiv ℝ gTerm xN‖ ≤ B_g)
    {π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val}
    (hπ_cd : ∀ k : Fin N, ContDiff ℝ 1 (fun q : (Fin d_w → ℝ) ×
      ExperimentHistory (Fin d_d → ℝ) Y k.val ↦ π_param k q.1 q.2))
    (w₀ : Fin d_w → ℝ) (hπ'_bdd : ∀ (k : Fin N), ∀ w ∈ Metric.ball w₀ 1, ∀ x,
      ‖fderiv ℝ (fun q : (Fin d_w → ℝ) × ExperimentHistory (Fin d_d → ℝ) Y k.val ↦
        π_param k q.1 q.2) (w, x)‖ ≤ L_π) :
    let π₀ := unifiedParamPolicySeq π_param w₀
    let P_batch := Measure.pi fun _ : Fin M ↦ trajMeasure ν p π₀
    let gradU := coordGrad (fun w ↦ mdpDensityObjective ν p g gTerm
      (unifiedParamPolicySeq π_param w)) w₀
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧
      (∫ y_batch, ‖WithLp.toLp 2 (mcPolicyGradEstimator ν p g gTerm π_param w₀ y_batch - gradU)‖
          ^ 2 ∂P_batch) ≤
        (d_w : ℝ) * ((N : ℝ) * C_Q * max L_π 0) ^ 2 / (M : ℝ) := by
  intro π₀ P_batch gradU
  have hπ₀_m : ∀ k : Fin N, Measurable (π₀ k) := fun k ↦ by
    have hk : π₀ k = fun x ↦ π_param k w₀ x := funext (unifiedParamPolicySeq_apply π_param w₀ k)
    rw [hk]
    exact ((hπ_cd k).continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have : IsProbabilityMeasure (trajMeasure ν p π₀) :=
    isProbabilityMeasure_trajMeasure ν hp_meas hp_nn hp_int hp_norm hπ₀_m
  obtain ⟨_, hV_int, hgrad⟩ := coordGrad_mdpDensityObjective_unified ν hp_meas hp_nn hp_int
    hp_norm hp_cd hp'_meas hp_loc hp_score_bdd hg_meas hg_cd hg'_meas hgTerm_cd hg_bdd hgTerm_bdd
    hg'_bdd hgTerm'_bdd hπ_cd w₀ hπ'_bdd
  by_cases hN : 0 < N
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hQ_ex := differentiableAt_mdpQFunction_design ν hp_meas hp_nn hp_int hp_norm hp_cd hp'_meas
      hp_loc hp_score_bdd hg_meas hg_cd hg'_meas hgTerm_cd hg_bdd hgTerm_bdd hg'_bdd hgTerm'_bdd
      hπ_cd w₀ hπ'_bdd
    choose C_fn hC_nn hQ_prop using hQ_ex
    let C_Q : ℝ := Finset.univ.sup' Finset.univ_nonempty C_fn
    have hCQ_nn : 0 ≤ C_Q := (hC_nn ⟨0, hN⟩).trans (Finset.le_sup' C_fn (Finset.mem_univ ⟨0, hN⟩))
    have hcoord_bdd : ∀ y_seq (j : Fin d_w),
        |trajPolicyGradSample ν p g gTerm π_param w₀ y_seq j| ≤ (N : ℝ) * C_Q * max L_π 0 :=
      fun y_seq j ↦ by
        rw [trajPolicyGradSample_def, Finset.sum_apply, ← Real.norm_eq_abs]
        calc ‖∑ n : Fin N,
              let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
              ((jacobianMatrix (fun w' ↦ π_param n w' x_n) w₀)ᵀ *ᵥ
                coordGrad (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)) j‖
            ≤ ∑ n : Fin N,
              ‖let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
               ((jacobianMatrix (fun w' ↦ π_param n w' x_n) w₀)ᵀ *ᵥ
                 coordGrad (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)) j‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n : Fin N, C_Q * max L_π 0 := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
              have hclm := clm_comp_single_eq_jac_mulVec
                (fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n))
                (fun w' ↦ π_param n w' x_n) w₀ j
              have heq_cg : coordGrad (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n) =
                  fun i : Fin d_d ↦ fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n)
                    (π_param n w₀ x_n) (Pi.single i 1) :=
                funext fun i ↦ coordGrad_apply _ _ i
              rw [← heq_cg] at hclm
              rw [← hclm, ContinuousLinearMap.comp_apply]
              have hπ_n : ‖fderiv ℝ (fun w' ↦ π_param n w' x_n) w₀‖ ≤ max L_π 0 := by
                have hfd := (((hπ_cd n).differentiable_one (w₀, x_n)).hasFDerivAt.comp
                  (E := Fin d_w → ℝ) w₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) w₀ x_n)).fderiv
                change fderiv ℝ (fun w' ↦ π_param n w' x_n) w₀ = _ at hfd; rw [hfd]
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
                  ((hπ'_bdd n w₀ (Metric.mem_ball_self zero_lt_one) x_n).trans (le_max_left _ 0))
                  (ContinuousLinearMap.norm_inl_le_one ℝ (Fin d_w → ℝ) _)
                  (norm_nonneg _) (le_max_right _ 0)).trans_eq (mul_one _))
              have hQ_n := ((hQ_prop n x_n (π_param n w₀ x_n)).2.2).trans
                (Finset.le_sup' C_fn (Finset.mem_univ n))
              calc ‖fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)
                      (fderiv ℝ (fun w' ↦ π_param n w' x_n) w₀ (Pi.single j 1))‖
                  ≤ ‖fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)‖ *
                      ‖fderiv ℝ (fun w' ↦ π_param n w' x_n) w₀ (Pi.single j 1)‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ C_Q * (max L_π 0 * ‖(Pi.single j (1 : ℝ) : Fin d_w → ℝ)‖) :=
                    mul_le_mul hQ_n (ContinuousLinearMap.le_opNorm _ _ |>.trans
                      (mul_le_mul_of_nonneg_right hπ_n (norm_nonneg _)))
                      (norm_nonneg _) hCQ_nn
                _ ≤ C_Q * (max L_π 0 * 1) := by
                    have hnorm1 : ‖(Pi.single j (1 : ℝ) : Fin d_w → ℝ)‖ ≤ 1 := by
                      rw [pi_norm_le_iff_of_nonneg zero_le_one]
                      intro k; by_cases hk : k = j <;> simp [hk]
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hnorm1 (le_max_right L_π 0)) hCQ_nn
                _ = C_Q * max L_π 0 := by ring
          _ = (N : ℝ) * C_Q * max L_π 0 := by simp [mul_assoc]
    let B_samp : ℝ := Real.sqrt (d_w : ℝ) * ((N : ℝ) * C_Q * max L_π 0)
    have hBsamp_nn : 0 ≤ B_samp := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    have hsamp_bdd : ∀ y_seq,
        ‖WithLp.toLp 2 (trajPolicyGradSample ν p g gTerm π_param w₀ y_seq)‖ ≤ B_samp :=
      fun y_seq ↦ by
        have hsq : ‖WithLp.toLp 2 (trajPolicyGradSample ν p g gTerm π_param w₀ y_seq)‖ ^ 2 ≤
            B_samp ^ 2 := by
          rw [norm_sq_toLp_eq_sum_sq]
          calc ∑ j : Fin d_w, (trajPolicyGradSample ν p g gTerm π_param w₀ y_seq j) ^ 2
              ≤ ∑ _j : Fin d_w, ((N : ℝ) * C_Q * max L_π 0) ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord_bdd y_seq j) 2
            _ = (d_w : ℝ) * ((N : ℝ) * C_Q * max L_π 0) ^ 2 := by simp
            _ = B_samp ^ 2 := by
                dsimp only [B_samp]
                conv_rhs => rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d_w)]
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hBsamp_nn] using
          Real.sqrt_le_sqrt hsq
    have hsamp_int : Integrable (trajPolicyGradSample ν p g gTerm π_param w₀)
        (trajMeasure ν p π₀) := by
      rw [integrable_trajMeasure_iff ν hp_meas hp_nn hπ₀_m]
      simpa only [trajPolicyGradSample_def] using hV_int
    have hX_int : ∀ j : Fin d_w,
        Integrable (fun y_seq ↦ trajPolicyGradSample ν p g gTerm π_param w₀ y_seq j)
          (trajMeasure ν p π₀) := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_w ↦ ℝ) j).integrable_comp hsamp_int
    have hX_l2 : ∀ j : Fin d_w,
        MemLp (fun y_seq ↦ trajPolicyGradSample ν p g gTerm π_param w₀ y_seq j) 2
          (trajMeasure ν p π₀) := fun j ↦
      MemLp.of_bound (hX_int j).aestronglyMeasurable ((N : ℝ) * C_Q * max L_π 0)
        (ae_of_all _ fun y_seq ↦ by simpa [Real.norm_eq_abs] using hcoord_bdd y_seq j)
    have hmean_eq : (fun j : Fin d_w ↦
        ∫ y_seq, trajPolicyGradSample ν p g gTerm π_param w₀ y_seq j
          ∂trajMeasure ν p π₀) = gradU := by
      ext j
      rw [← MeasureTheory.eval_integral hX_int j, integral_trajMeasure ν hp_meas hp_nn hπ₀_m]
      simp_rw [trajPolicyGradSample_def]
      rw [← hgrad]
    have hmse := integral_norm_sq_mcAvg_sub_le (trajMeasure ν p π₀) hM hX_int hX_l2 hsamp_bdd
    dsimp only at hmse
    rw [hmean_eq] at hmse
    refine ⟨C_Q, hCQ_nn, hmse.trans_eq ?_⟩
    dsimp only [B_samp]
    conv_lhs => rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d_w)]
  · have hN0 : N = 0 := by omega
    subst hN0
    refine ⟨0, le_rfl, ?_⟩
    have hzero_est : ∀ y_batch : Fin M → Fin 0 → Y,
        mcPolicyGradEstimator ν p g gTerm π_param w₀ y_batch = 0 :=
      fun y_batch ↦ by simp [mcPolicyGradEstimator_def, trajPolicyGradSample_def]
    have hzero_grad : gradU = 0 := by
      dsimp only [gradU]; rw [hgrad]; simp
    simp [hzero_est, hzero_grad]

/-- **Critic-approximation error bound on a single trajectory** in the Euclidean operator norm of
the transposed policy Jacobians: if `‖(jacobianMatrix ... )ᵀ *ᵥ v‖₂ ≤ L_π * ‖v‖₂` and the
learned critic gradient approximates `coordGrad Q` within `ε_Q` in $L^2$, then
`‖trajPolicyGradWithCritic - trajPolicyGradSample‖₂ ≤ N * L_π * ε_Q`. -/
theorem norm_toLp_trajPolicyGradSample_sub_le {N d_w d_d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (p g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ)
    (gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w₀ : Fin d_w → ℝ)
    (qGrad : ∀ n : Fin N, ExperimentHistory (Fin d_d → ℝ) Y n.val → (Fin d_d → ℝ) →
      (Fin d_d → ℝ))
    {L_π ε_Q : ℝ} (hL : 0 ≤ L_π)
    (hJ_op : ∀ (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) Y n.val) (v : Fin d_d → ℝ),
      ‖WithLp.toLp 2 ((jacobianMatrix (fun w ↦ π_param n w x) w₀)ᵀ *ᵥ v)‖ ≤
        L_π * ‖WithLp.toLp 2 v‖)
    (hq_err : ∀ (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) Y n.val) (d : Fin d_d → ℝ),
      ‖WithLp.toLp 2 (qGrad n x d -
        coordGrad (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x) d)‖ ≤ ε_Q)
    (y_seq : Fin N → Y) :
    ‖WithLp.toLp 2 (trajPolicyGradWithCritic π_param w₀ qGrad y_seq -
        trajPolicyGradSample ν p g gTerm π_param w₀ y_seq)‖ ≤ (N : ℝ) * L_π * ε_Q := by
  let π₀ := unifiedParamPolicySeq π_param w₀
  have hdiff : trajPolicyGradWithCritic π_param w₀ qGrad y_seq -
      trajPolicyGradSample ν p g gTerm π_param w₀ y_seq =
      ∑ n : Fin N,
        let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
        (jacobianMatrix (fun w ↦ π_param n w x_n) w₀)ᵀ *ᵥ
          (qGrad n x_n (π_param n w₀ x_n) -
            coordGrad (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)) := by
    rw [trajPolicyGradWithCritic_def, trajPolicyGradSample_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ (Matrix.mulVec_sub _ _ _).symm
  rw [hdiff, WithLp.toLp_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n : Fin N, ‖WithLp.toLp 2
        ((jacobianMatrix (fun w ↦ π_param n w
          (rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt))) w₀)ᵀ *ᵥ
          (qGrad n (rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt))
            (π_param n w₀ (rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt))) -
            coordGrad (mdpQFunction ν p g gTerm π₀ n
              (rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)))
              (π_param n w₀ (rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)))))‖
      ≤ ∑ _n : Fin N, L_π * ε_Q := Finset.sum_le_sum fun n _ ↦ by
        let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
        exact (hJ_op n x_n _).trans
          (mul_le_mul_of_nonneg_left (hq_err n x_n (π_param n w₀ x_n)) hL)
    _ = (N : ℝ) * L_π * ε_Q := by simp [mul_assoc]

/-- **Critic-approximation error bound on the $M$-trajectory Monte Carlo estimator** in the
Euclidean operator norm of the policy Jacobians: `‖mcPolicyGradWithCritic -
mcPolicyGradEstimator‖₂ ≤ N * L_π * ε_Q`. -/
theorem norm_toLp_mcPolicyGradEstimator_sub_le {M N d_w d_d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (p g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ)
    (gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w₀ : Fin d_w → ℝ)
    (qGrad : ∀ n : Fin N, ExperimentHistory (Fin d_d → ℝ) Y n.val → (Fin d_d → ℝ) →
      (Fin d_d → ℝ))
    {L_π ε_Q : ℝ} (hL : 0 ≤ L_π)
    (hJ_op : ∀ (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) Y n.val) (v : Fin d_d → ℝ),
      ‖WithLp.toLp 2 ((jacobianMatrix (fun w ↦ π_param n w x) w₀)ᵀ *ᵥ v)‖ ≤
        L_π * ‖WithLp.toLp 2 v‖)
    (hq_err : ∀ (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) Y n.val) (d : Fin d_d → ℝ),
      ‖WithLp.toLp 2 (qGrad n x d -
        coordGrad (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x) d)‖ ≤ ε_Q)
    (y_batch : Fin M → Fin N → Y) :
    ‖WithLp.toLp 2 (mcPolicyGradWithCritic π_param w₀ qGrad y_batch -
        mcPolicyGradEstimator ν p g gTerm π_param w₀ y_batch)‖ ≤ (N : ℝ) * L_π * ε_Q := by
  by_cases hM : M = 0
  · subst hM
    simp only [mcPolicyGradWithCritic_def, mcPolicyGradEstimator_def, Nat.cast_zero, div_zero,
      zero_smul, sub_self]
    rw [WithLp.toLp_zero, norm_zero]
    by_cases hN : N = 0
    · subst hN; simp
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      have hε : 0 ≤ ε_Q := (norm_nonneg _).trans (hq_err ⟨0, hNpos⟩ (emptyHistory _ _) 0)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hL) hε
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have hdiff : mcPolicyGradWithCritic π_param w₀ qGrad y_batch -
        mcPolicyGradEstimator ν p g gTerm π_param w₀ y_batch =
        (1 / (M : ℝ)) • ∑ i : Fin M, (trajPolicyGradWithCritic π_param w₀ qGrad (y_batch i) -
          trajPolicyGradSample ν p g gTerm π_param w₀ (y_batch i)) := by
      rw [mcPolicyGradWithCritic_def, mcPolicyGradEstimator_def, ← smul_sub,
        ← Finset.sum_sub_distrib]
    rw [hdiff, WithLp.toLp_smul, WithLp.toLp_sum, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 / (M : ℝ)) *
          ‖∑ i : Fin M, WithLp.toLp 2 (trajPolicyGradWithCritic π_param w₀ qGrad (y_batch i) -
            trajPolicyGradSample ν p g gTerm π_param w₀ (y_batch i))‖
        ≤ (1 / (M : ℝ)) * ∑ i : Fin M,
            ‖WithLp.toLp 2 (trajPolicyGradWithCritic π_param w₀ qGrad (y_batch i) -
              trajPolicyGradSample ν p g gTerm π_param w₀ (y_batch i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (M : ℝ)) * ∑ _i : Fin M, (N : ℝ) * L_π * ε_Q :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            norm_toLp_trajPolicyGradSample_sub_le ν p g gTerm π_param w₀ qGrad hL hJ_op hq_err
              (y_batch i)) (by positivity)
      _ = (N : ℝ) * L_π * ε_Q := by
          have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
          simp; field_simp [hM0]

/-- **Critic-approximation error bound from Fréchet-derivative Lipschitz bounds**: if
`‖fderiv ℝ (fun w ↦ π_param n w x) w₀‖ ≤ L_π` (in sup operator norm), then the $M$-sample
actor-critic error satisfies
`‖mcPolicyGradWithCritic - mcPolicyGradEstimator‖₂ ≤ N * (√d_w * √d_d * L_π) * ε_Q`. -/
theorem norm_toLp_mcPolicyGradEstimator_sub_le_of_fderiv {M N d_w d_d : ℕ} {Y : Type*}
    [MeasurableSpace Y] (ν : Measure Y)
    (p g : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ)
    (gTerm : ExperimentHistory (Fin d_d → ℝ) Y N → ℝ)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w₀ : Fin d_w → ℝ)
    (qGrad : ∀ n : Fin N, ExperimentHistory (Fin d_d → ℝ) Y n.val → (Fin d_d → ℝ) →
      (Fin d_d → ℝ))
    {L_π ε_Q : ℝ} (hL : 0 ≤ L_π)
    (hπ'_bdd : ∀ (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) Y n.val),
      ‖fderiv ℝ (fun w ↦ π_param n w x) w₀‖ ≤ L_π)
    (hq_err : ∀ (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) Y n.val) (d : Fin d_d → ℝ),
      ‖WithLp.toLp 2 (qGrad n x d -
        coordGrad (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x) d)‖ ≤ ε_Q)
    (y_batch : Fin M → Fin N → Y) :
    ‖WithLp.toLp 2 (mcPolicyGradWithCritic π_param w₀ qGrad y_batch -
        mcPolicyGradEstimator ν p g gTerm π_param w₀ y_batch)‖ ≤
      (N : ℝ) * (Real.sqrt d_w * Real.sqrt d_d * L_π) * ε_Q := by
  let L_op : ℝ := Real.sqrt d_w * Real.sqrt d_d * L_π
  have hLop_nn : 0 ≤ L_op := by positivity
  refine norm_toLp_mcPolicyGradEstimator_sub_le ν p g gTerm π_param w₀ qGrad hLop_nn
    (fun n x v ↦ ?_) hq_err y_batch
  have hsq : ‖WithLp.toLp 2 ((jacobianMatrix (fun w ↦ π_param n w x) w₀)ᵀ *ᵥ v)‖ ^ 2 ≤
      (L_op * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rw [norm_sq_toLp_eq_sum_sq]
    have hcoord : ∀ j : Fin d_w,
        (((jacobianMatrix (fun w ↦ π_param n w x) w₀)ᵀ *ᵥ v) j) ^ 2 ≤
          (d_d : ℝ) * L_π ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := fun j ↦ by
      have hsum : ((jacobianMatrix (fun w ↦ π_param n w x) w₀)ᵀ *ᵥ v) j =
          ∑ i : Fin d_d, fderiv ℝ (fun w ↦ π_param n w x) w₀ (Pi.single j 1) i * v i := by
        simp [Matrix.mulVec, dotProduct, jacobianMatrix_apply]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin d_d ↦ fderiv ℝ (fun w ↦ π_param n w x) w₀ (Pi.single j 1) i) v
      rw [← hsum] at hcs
      have hnorm1 : ‖(Pi.single j (1 : ℝ) : Fin d_w → ℝ)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro k; by_cases hk : k = j <;> simp [hk]
      have hcol_le : ∀ i : Fin d_d,
          (fderiv ℝ (fun w ↦ π_param n w x) w₀ (Pi.single j 1) i) ^ 2 ≤ L_π ^ 2 := fun i ↦ by
        have hab : |fderiv ℝ (fun w ↦ π_param n w x) w₀ (Pi.single j 1) i| ≤ L_π := by
          calc |fderiv ℝ (fun w ↦ π_param n w x) w₀ (Pi.single j 1) i|
              ≤ ‖fderiv ℝ (fun w ↦ π_param n w x) w₀ (Pi.single j 1)‖ := by
                rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ i
            _ ≤ ‖fderiv ℝ (fun w ↦ π_param n w x) w₀‖ *
                  ‖(Pi.single j (1 : ℝ) : Fin d_w → ℝ)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ L_π * 1 := mul_le_mul (hπ'_bdd n x) hnorm1 (norm_nonneg _) hL
            _ = L_π := mul_one _
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
      have hcol_sum : (∑ i : Fin d_d,
          (fderiv ℝ (fun w ↦ π_param n w x) w₀ (Pi.single j 1) i) ^ 2) ≤ (d_d : ℝ) * L_π ^ 2 := by
        calc (∑ i : Fin d_d, (fderiv ℝ (fun w ↦ π_param n w x) w₀ (Pi.single j 1) i) ^ 2)
            ≤ ∑ _i : Fin d_d, L_π ^ 2 := Finset.sum_le_sum fun i _ ↦ hcol_le i
          _ = (d_d : ℝ) * L_π ^ 2 := by simp
      calc (((jacobianMatrix (fun w ↦ π_param n w x) w₀)ᵀ *ᵥ v) j) ^ 2
          ≤ (∑ i : Fin d_d, (fderiv ℝ (fun w ↦ π_param n w x) w₀ (Pi.single j 1) i) ^ 2) *
              ∑ i : Fin d_d, v i ^ 2 := hcs
        _ = (∑ i : Fin d_d, (fderiv ℝ (fun w ↦ π_param n w x) w₀ (Pi.single j 1) i) ^ 2) *
              ‖WithLp.toLp 2 v‖ ^ 2 := by rw [norm_sq_toLp_eq_sum_sq]
        _ ≤ (d_d : ℝ) * L_π ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcol_sum (sq_nonneg _)
    calc ∑ j : Fin d_w, (((jacobianMatrix (fun w ↦ π_param n w x) w₀)ᵀ *ᵥ v) j) ^ 2
        ≤ ∑ _j : Fin d_w, (d_d : ℝ) * L_π ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (d_w : ℝ) * ((d_d : ℝ) * L_π ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) := by simp
      _ = (L_op * ‖WithLp.toLp 2 v‖) ^ 2 := by
          dsimp only [L_op]
          conv_rhs =>
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d_w),
              Real.sq_sqrt (Nat.cast_nonneg d_d)]
          ring
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hLop_nn (norm_nonneg _))]
    using Real.sqrt_le_sqrt hsq

end MseAndCriticError

/-! ### 4. Incremental vs. Terminal Gradient Equivalence and Algorithm 1 Updates -/

section IncrementalVsTerminalAndAlgUpdates

/-- **Exact equivalence of expected trajectory objectives** under `mdpDensityObjective` between
incremental and terminal D-optimality formulations. -/
theorem mdpDensityObjective_incremental_eq_terminal {D Y : Type*} {d_m N : ℕ}
    [MeasurableSpace Y] (ν : Measure Y)
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (covFn : ∀ k, ExperimentHistory D Y k → Matrix (Fin d_m) (Fin d_m) ℝ)
    (hPD : ∀ k (x : ExperimentHistory D Y k), (covFn k x).PosDef)
    (π : PolicySeq D Y N) :
    mdpDensityObjective ν p
        (fun k x d y ↦ logDetDOpt (covFn (k + 1) (mdpTransition x d y)) (covFn k x))
        (incrementalTerminalReward N) π =
      mdpDensityObjective ν p (terminalStageReward (D := D) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))) π := by
  simp only [mdpDensityObjective_def]
  exact integral_congr_ae (ae_of_all _ fun y_seq ↦ by
    dsimp only; rw [episodeReturn_incremental_eq_terminal covFn hPD π y_seq])

/-- **Exact equality of policy-gradient vectors** $\nabla_{\mathbf{w}} U_{\mathrm{inc}} =
\nabla_{\mathbf{w}} U_{\mathrm{term}}$ between incremental and terminal D-optimality rewards. -/
theorem coordGrad_mdpDensityObjective_incremental_eq_terminal {D Y : Type*} {d_w d_m N : ℕ}
    [MeasurableSpace Y] (ν : Measure Y)
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (covFn : ∀ k, ExperimentHistory D Y k → Matrix (Fin d_m) (Fin d_m) ℝ)
    (hPD : ∀ k (x : ExperimentHistory D Y k), (covFn k x).PosDef)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy D Y n.val) (w₀ : Fin d_w → ℝ) :
    coordGrad (fun w ↦ mdpDensityObjective ν p
        (fun k x d y ↦ logDetDOpt (covFn (k + 1) (mdpTransition x d y)) (covFn k x))
        (incrementalTerminalReward N) (unifiedParamPolicySeq π_param w)) w₀ =
      coordGrad (fun w ↦ mdpDensityObjective ν p (terminalStageReward (D := D) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y)))
        (unifiedParamPolicySeq π_param w)) w₀ := by
  have hfn : (fun w ↦ mdpDensityObjective ν p
      (fun k x d y ↦ logDetDOpt (covFn (k + 1) (mdpTransition x d y)) (covFn k x))
      (incrementalTerminalReward N) (unifiedParamPolicySeq π_param w)) =
      fun w ↦ mdpDensityObjective ν p (terminalStageReward (D := D) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y)))
        (unifiedParamPolicySeq π_param w) := funext fun w ↦
    mdpDensityObjective_incremental_eq_terminal ν covFn hPD (unifiedParamPolicySeq π_param w)
  rw [hfn]

/-- **Pathwise equality of single-trajectory DPG estimators** between incremental and terminal
D-optimality rewards. -/
theorem trajPolicyGradSample_incremental_eq_terminal {Y : Type*} [MeasurableSpace Y]
    {d_w d_d d_m N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) × Y ↦
      p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {covFn : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → Matrix (Fin d_m) (Fin d_m) ℝ}
    (hPD : ∀ k (x : ExperimentHistory (Fin d_d → ℝ) Y k), (covFn k x).PosDef)
    (hcov_meas : Measurable fun xN : ExperimentHistory (Fin d_d → ℝ) Y N ↦
      logDetDOpt (covFn N xN) (covFn 0 (emptyHistory (Fin d_d → ℝ) Y)))
    {B : ℝ} (hcov_bdd : ∀ xN : ExperimentHistory (Fin d_d → ℝ) Y N,
      |logDetDOpt (covFn N xN) (covFn 0 (emptyHistory (Fin d_d → ℝ) Y))| ≤ B)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w₀ : Fin d_w → ℝ)
    (hπ₀_m : ∀ k : Fin N, Measurable (unifiedParamPolicySeq π_param w₀ k))
    (y_seq : Fin N → Y) :
    trajPolicyGradSample ν p
        (fun k x d y ↦ logDetDOpt (covFn (k + 1) (mdpTransition x d y)) (covFn k x))
        (incrementalTerminalReward N) π_param w₀ y_seq =
      trajPolicyGradSample ν p (terminalStageReward (D := Fin d_d → ℝ) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory (Fin d_d → ℝ) Y)))
        π_param w₀ y_seq := by
  simp_rw [trajPolicyGradSample_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coordGrad_mdpQFunction_incremental_eq_terminal ν hp_meas hp_nn hp_int hp_norm hPD
    hcov_meas hcov_bdd hπ₀_m n _ (π_param n w₀ _)]

/-- **Batch equality of $M$-trajectory Monte Carlo policy gradient estimators** between incremental
and terminal D-optimality rewards. -/
theorem mcPolicyGradEstimator_incremental_eq_terminal {Y : Type*} [MeasurableSpace Y]
    {M d_w d_d d_m N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) × Y ↦
      p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {covFn : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → Matrix (Fin d_m) (Fin d_m) ℝ}
    (hPD : ∀ k (x : ExperimentHistory (Fin d_d → ℝ) Y k), (covFn k x).PosDef)
    (hcov_meas : Measurable fun xN : ExperimentHistory (Fin d_d → ℝ) Y N ↦
      logDetDOpt (covFn N xN) (covFn 0 (emptyHistory (Fin d_d → ℝ) Y)))
    {B : ℝ} (hcov_bdd : ∀ xN : ExperimentHistory (Fin d_d → ℝ) Y N,
      |logDetDOpt (covFn N xN) (covFn 0 (emptyHistory (Fin d_d → ℝ) Y))| ≤ B)
    (π_param : ∀ n : Fin N, (Fin d_w → ℝ) → StagePolicy (Fin d_d → ℝ) Y n.val)
    (w₀ : Fin d_w → ℝ)
    (hπ₀_m : ∀ k : Fin N, Measurable (unifiedParamPolicySeq π_param w₀ k))
    (y_batch : Fin M → Fin N → Y) :
    mcPolicyGradEstimator ν p
        (fun k x d y ↦ logDetDOpt (covFn (k + 1) (mdpTransition x d y)) (covFn k x))
        (incrementalTerminalReward N) π_param w₀ y_batch =
      mcPolicyGradEstimator ν p (terminalStageReward (D := Fin d_d → ℝ) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory (Fin d_d → ℝ) Y)))
        π_param w₀ y_batch := by
  simp_rw [mcPolicyGradEstimator_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    trajPolicyGradSample_incremental_eq_terminal ν hp_meas hp_nn hp_int hp_norm hPD hcov_meas
      hcov_bdd π_param w₀ hπ₀_m (y_batch i)

/-- Actor gradient-ascent parameter update $\mathbf{w} \leftarrow \mathbf{w} + \alpha\,
\widehat{\nabla U}$ (Algorithm 1, Step 20). -/
def actorGradientAscentStep {d_w : ℕ} (w gradEst : Fin d_w → ℝ) (lr : ℝ) : Fin d_w → ℝ :=
  w + lr • gradEst

/-- Definitional unfolding of `actorGradientAscentStep`. -/
theorem actorGradientAscentStep_def {d_w : ℕ} (w gradEst : Fin d_w → ℝ) (lr : ℝ) :
    actorGradientAscentStep w gradEst lr = w + lr • gradEst := by rfl

/-- Critic gradient-descent parameter update $\boldsymbol{\eta} \leftarrow \boldsymbol{\eta} -
\alpha\, \widehat{\nabla \mathcal{L}}$ (Algorithm 1, Step 17). -/
def criticGradientDescentStep {d_η : ℕ} (η gradLoss : Fin d_η → ℝ) (lr : ℝ) : Fin d_η → ℝ :=
  η - lr • gradLoss

/-- Definitional unfolding of `criticGradientDescentStep`. -/
theorem criticGradientDescentStep_def {d_η : ℕ} (η gradLoss : Fin d_η → ℝ) (lr : ℝ) :
    criticGradientDescentStep η gradLoss lr = η - lr • gradLoss := by rfl

/-- **Local strict ascent along any positive-inner-product update direction** for `U`: if
`0 < dotProduct (coordGrad U w₀) dir`, then sufficiently small positive steps `lr` strictly
increase `U`. -/
theorem strict_ascent_actorGradientAscentStep_of_dotProduct_pos {d_w : ℕ} {U : (Fin d_w → ℝ) → ℝ}
    {w₀ dir : Fin d_w → ℝ} (hU : DifferentiableAt ℝ U w₀)
    (hpos : 0 < dotProduct (coordGrad U w₀) dir) :
    ∃ lr₀ > 0, ∀ lr ∈ Set.Ioo 0 lr₀, U w₀ < U (actorGradientAscentStep w₀ dir lr) := by
  have hline : HasDerivAt (fun t : ℝ ↦ w₀ + t • dir) dir 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t • dir) ((1 : ℝ) • dir) 0 :=
      (hasDerivAt_id 0).smul_const dir
    simpa [one_smul] using h0.const_add w₀
  have hU' : HasFDerivAt U (fderiv ℝ U w₀) (w₀ + (0 : ℝ) • dir) := by
    simpa using hU.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ U (w₀ + t • dir)) (fderiv ℝ U w₀ dir) 0 :=
    hU'.comp_hasDerivAt 0 hline
  have hdir_eq : fderiv ℝ U w₀ dir = dotProduct (coordGrad U w₀) dir := by
    have hde : dir = ∑ j : Fin d_w, dir j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hde, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordGrad_apply, mul_comm]
  rw [hdir_eq] at hcomp
  have htend := hcomp.tendsto_slope_zero_right
  have hev := htend.eventually (eventually_gt_nhds hpos)
  obtain ⟨lr₀, hlr₀_pos, hlr₀⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  refine ⟨lr₀, hlr₀_pos, fun lr hlr ↦ ?_⟩
  have hslope_pos : (0 : ℝ) < lr⁻¹ • (U (w₀ + (0 + lr) • dir) - U (w₀ + (0 : ℝ) • dir)) :=
    hlr₀ hlr
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hslope_pos
  have hdiff_pos : 0 < U (w₀ + lr • dir) - U w₀ :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hlr.1)).mp hslope_pos
  rw [actorGradientAscentStep_def]
  linarith

/-- **Local strict ascent of exact policy gradient ascent**: if `U` is differentiable at `w₀` and
`coordGrad U w₀ ≠ 0`, then for all sufficiently small `lr > 0`, `actorGradientAscentStep` strictly
improves `U`. -/
theorem strict_ascent_actorGradientAscentStep {d_w : ℕ} {U : (Fin d_w → ℝ) → ℝ}
    {w₀ : Fin d_w → ℝ} (hU : DifferentiableAt ℝ U w₀) (hgrad : coordGrad U w₀ ≠ 0) :
    ∃ lr₀ > 0, ∀ lr ∈ Set.Ioo 0 lr₀,
      U w₀ < U (actorGradientAscentStep w₀ (coordGrad U w₀) lr) := by
  have hne : ∃ j : Fin d_w, coordGrad U w₀ j ≠ 0 := by
    by_contra hall; push Not at hall; exact hgrad (funext hall)
  obtain ⟨j₀, hj₀⟩ := hne
  have hpos : 0 < dotProduct (coordGrad U w₀) (coordGrad U w₀) := by
    rw [dotProduct]
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
  exact strict_ascent_actorGradientAscentStep_of_dotProduct_pos hU hpos

end IncrementalVsTerminalAndAlgUpdates

end Papers.arxiv_2601_05868
