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

public import Papers.arxiv_2601_05868.PolicyGradient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Finite-Horizon Deterministic Policy Gradient Theorem

This module formalizes the Finite-Horizon Deterministic Policy Gradient (DPG) theorem
(`\eqref{eq: policy gradient}`, Section 3.1, lines 328–331) for Kaichen Shen and Peng Chen,
*Sequential Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
Reinforcement Learning* (`arXiv:2601.05868v1`), under standard Lean axioms.

The Euclidean coordinate and stage-split forms of `\eqref{eq: policy gradient}`, Monte Carlo
policy gradient estimator (`\eqref{eq: MC policy gradient}`), unbiasedness and $O(1/M)$ MSE bounds,
critic-approximation error bound, incremental-vs.-terminal gradient identity, and Algorithm 1
update steps are formalized downstream in `Papers.arxiv_2601_05868.PolicyGradientEstimator`, with
the concrete two-stage Gaussian benchmark in `Papers.arxiv_2601_05868.PolicyGradientBenchmark`.

## Main declarations

- **Transition calculus & parametric integrals**: `mdpTransitionLinear`,
  `mdpTransitionLinear_apply`, `norm_mdpTransitionLinear_le`, `hasFDerivAt_mdpTransition`,
  `contDiff_mdpTransition`.
- **Trajectory density regularity**: `measurable_trajDensity`, `trajDensity_nonneg`,
  `integrable_trajDensity`, `integral_trajDensity_eq_one`.
- **Deterministic policy gradient theorem**: `differentiableAt_mdpQFunction_design`,
  `fderiv_mdpDensityObjective_unified`.

## Source correspondence

From `main-r1.tex`:
- Section 3.1 (`\label{subsection: Derivation of the policy gradient}`, lines 328–342):
  `\eqref{eq: policy gradient}` (`fderiv_mdpDensityObjective_unified`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2601_05868

/-! ### 1. Continuous Linear Embedding of `mdpTransition` and Parametric Integral Regularity -/

section TransitionAndParametricIntegral

/-- Continuous linear part of the one-step history transition `(x, d) ↦ Fin.snoc x (d, 0)`. -/
def mdpTransitionLinear {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) :
    ExperimentHistory D Y n × D →L[ℝ] ExperimentHistory D Y (n + 1) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ Fin.snoc (α := fun _ ↦ D × Y) u.1 (u.2, (0 : Y))
      map_add' := fun u v ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
      map_smul' := fun c u ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i }
    1 fun u ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
      refine fun i ↦ Fin.lastCases
        (motive := fun i ↦ ‖Fin.snoc (α := fun _ ↦ D × Y) u.1 (u.2, (0 : Y)) i‖ ≤ ‖u‖)
        ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last, Prod.norm_def, norm_zero]
        exact max_le (le_max_right _ _) (norm_nonneg u)
      · simp only [Fin.snoc_castSucc]
        exact (norm_le_pi_norm u.1 j).trans (le_max_left _ _)

/-- Evaluation of `mdpTransitionLinear`. -/
@[simp, grind =] theorem mdpTransitionLinear_apply {D Y : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ)
    (u : ExperimentHistory D Y n × D) :
    mdpTransitionLinear (D := D) (Y := Y) n u =
      Fin.snoc (α := fun _ ↦ D × Y) u.1 (u.2, (0 : Y)) := by rfl

/-- Operator norm bound `‖mdpTransitionLinear n‖ ≤ 1`. -/
theorem norm_mdpTransitionLinear_le {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) :
    ‖mdpTransitionLinear (D := D) (Y := Y) n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Affine Fréchet derivative of `(x, d) ↦ mdpTransition x d y` for fixed observation `y`. -/
theorem hasFDerivAt_mdpTransition {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (y : Y)
    (u₀ : ExperimentHistory D Y n × D) :
    HasFDerivAt (fun u : ExperimentHistory D Y n × D ↦ mdpTransition u.1 u.2 y)
      (mdpTransitionLinear (D := D) (Y := Y) n) u₀ := by
  have haff : (fun u : ExperimentHistory D Y n × D ↦ mdpTransition u.1 u.2 y) =
      fun u ↦ mdpTransitionLinear (D := D) (Y := Y) n u +
        Fin.snoc (α := fun _ ↦ D × Y) (0 : ExperimentHistory D Y n) ((0 : D), y) :=
    funext fun u ↦ funext fun i ↦ Fin.lastCases
      (motive := fun i ↦ mdpTransition u.1 u.2 y i =
        (mdpTransitionLinear (D := D) (Y := Y) n u +
          Fin.snoc (α := fun _ ↦ D × Y) (0 : ExperimentHistory D Y n) ((0 : D), y)) i)
      (by simp [mdpTransition_last, mdpTransitionLinear_apply])
      (fun j ↦ by simp [mdpTransition_castSucc, mdpTransitionLinear_apply]) i
  rw [haff]
  exact (mdpTransitionLinear (D := D) (Y := Y) n).hasFDerivAt.add_const _

/-- Smoothness (`ContDiff ℝ 1`) of `(x, d) ↦ mdpTransition x d y` for fixed `y`. -/
theorem contDiff_mdpTransition {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (y : Y) :
    ContDiff ℝ 1 (fun u : ExperimentHistory D Y n × D ↦ mdpTransition u.1 u.2 y) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨fun _ ↦ mdpTransitionLinear n, continuous_const,
    hasFDerivAt_mdpTransition y⟩

private lemma parametric_integral_hasFDerivAt_continuousAt {H Y : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace Y] {ν : Measure Y}
    {s : Set H} {F : H → Y → ℝ} {F' : H → Y → H →L[ℝ] ℝ}
    (hreg : ∀ z₀ ∈ s, ∃ δ > 0, ∃ Φ : Y → ℝ, Integrable Φ ν ∧ Metric.ball z₀ δ ⊆ s ∧
      (∀ z ∈ Metric.ball z₀ δ, AEStronglyMeasurable (F z) ν) ∧ Integrable (F z₀) ν ∧
      (∀ z ∈ Metric.ball z₀ δ, AEStronglyMeasurable (F' z) ν) ∧
      (∀ z ∈ Metric.ball z₀ δ, ∀ y, ‖F' z y‖ ≤ Φ y) ∧
      (∀ z ∈ Metric.ball z₀ δ, ∀ y, HasFDerivAt (F · y) (F' z y) z) ∧
      (∀ y, ContinuousAt (fun z ↦ F' z y) z₀)) :
    ∀ z₀ ∈ s, HasFDerivAt (fun z ↦ ∫ y, F z y ∂ν) (∫ y, F' z₀ y ∂ν) z₀ ∧
      ContinuousAt (fderiv ℝ (fun z ↦ ∫ y, F z y ∂ν)) z₀ := by
  intro z₀ hz₀
  obtain ⟨δ, hδ_pos, Φ, hΦ_int, _, hF_meas, hF₀_int, hF'_meas, hbound, hdiff, hcont⟩ :=
    hreg z₀ hz₀
  have hF_int : ∀ z ∈ Metric.ball z₀ δ, Integrable (F z) ν := fun z hz ↦ by
    refine (hF₀_int.norm.add (hΦ_int.const_mul δ)).mono' (hF_meas z hz) (ae_of_all _ fun y ↦ ?_)
    have hlip := (convex_ball z₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx ↦ (hdiff x hx y).hasFDerivWithinAt) (fun x hx ↦ hbound x hx y)
      (Metric.mem_ball_self hδ_pos) hz
    have hΦ_nn : 0 ≤ Φ y := (norm_nonneg _).trans (hbound z₀ (Metric.mem_ball_self hδ_pos) y)
    have hsub := hlip.trans (mul_le_mul_of_nonneg_left
      (dist_eq_norm z z₀ ▸ Metric.mem_ball.mp hz).le hΦ_nn)
    have htri : ‖F z y‖ ≤ ‖F z₀ y‖ + ‖F z y - F z₀ y‖ := by
      simpa using norm_add_le (F z₀ y) (F z y - F z₀ y)
    simp only [Pi.add_apply]; linarith
  have hderiv : ∀ z ∈ Metric.ball z₀ δ,
      HasFDerivAt (fun x ↦ ∫ y, F x y ∂ν) (∫ y, F' z y ∂ν) z := fun z hz ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.isOpen_ball.mem_nhds hz)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hF_meas) (hF_int z hz)
      (hF'_meas z hz) (ae_of_all _ fun y x hx ↦ hbound x hx y) hΦ_int
      (ae_of_all _ fun y x hx ↦ hdiff x hx y)
  refine ⟨hderiv z₀ (Metric.mem_ball_self hδ_pos), ?_⟩
  have hlim : Tendsto (fun z ↦ ∫ y, F' z y ∂ν) (𝓝 z₀) (𝓝 (∫ y, F' z₀ y ∂ν)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence Φ
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ_pos) hF'_meas)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ_pos) fun z hz ↦
        ae_of_all _ fun y ↦ hbound z hz y)
      hΦ_int (ae_of_all _ fun y ↦ (hcont y).tendsto)
  have hev : (fderiv ℝ (fun z ↦ ∫ y, F z y ∂ν)) =ᶠ[𝓝 z₀] fun z ↦ ∫ y, F' z y ∂ν :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ_pos) fun z hz ↦ (hderiv z hz).fderiv
  rw [ContinuousAt, hev.self_of_nhds]
  exact hlim.congr' hev.symm

end TransitionAndParametricIntegral

/-! ### 2. Finite-Horizon Deterministic Policy Gradient Theorem -/

section DeterministicPolicyGradient

private def castHistory {D Y : Type*} {m k : ℕ} (h : m = k) (x : ExperimentHistory D Y m) :
    ExperimentHistory D Y k :=
  fun i ↦ x (Fin.cast h.symm i)

private def castHistoryLin {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n N : ℕ} (h : n = N) :
    ExperimentHistory D Y n →L[ℝ] ExperimentHistory D Y N :=
  LinearMap.mkContinuous
    { toFun := castHistory h, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      exact fun i ↦ norm_le_pi_norm x (Fin.cast h.symm i)

private lemma norm_castHistoryLin_le {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n N : ℕ} (h : n = N) :
    ‖castHistoryLin (D := D) (Y := Y) h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

section DpgPrivate

private def suffixHistory {D Y : Type*} {N : ℕ} (π : PolicySeq D Y N) :
    ∀ (rem n : ℕ), n + rem ≤ N → ExperimentHistory D Y n → (Fin rem → Y) →
      ∀ (k : ℕ), k ≤ rem → ExperimentHistory D Y (n + k)
  | _, _, _, x, _, 0, _ => x
  | rem + 1, n, hn, x, y_rem, k + 1, hk =>
      castHistory (by omega) (suffixHistory π rem (n + 1) (by omega)
        (mdpTransition x (π ⟨n, by omega⟩ x) (y_rem 0)) (Fin.tail y_rem) k (by omega))

private lemma suffixHistory_zero {D Y : Type*} {N rem n : ℕ} (π : PolicySeq D Y N)
    (hn : n + rem ≤ N) (x : ExperimentHistory D Y n) (y_rem : Fin rem → Y) :
    suffixHistory π rem n hn x y_rem 0 (Nat.zero_le rem) = x := by cases rem <;> rfl

private lemma suffixHistory_succ {D Y : Type*} {N rem n k : ℕ} (π : PolicySeq D Y N)
    (hn : n + (rem + 1) ≤ N) (x : ExperimentHistory D Y n) (y_rem : Fin (rem + 1) → Y)
    (hk : k + 1 ≤ rem + 1) :
    suffixHistory π (rem + 1) n hn x y_rem (k + 1) hk =
      castHistory (by omega) (suffixHistory π rem (n + 1) (by omega)
        (mdpTransition x (π ⟨n, by omega⟩ x) (y_rem 0)) (Fin.tail y_rem) k (by omega)) := rfl

private lemma suffixHistory_eq_rolloutHistory {D Y : Type*} {N : ℕ} (π : PolicySeq D Y N)
    (y_seq : Fin N → Y) :
    ∀ (rem n : ℕ) (hn : n + rem = N) (k : ℕ) (hk : k ≤ rem),
      suffixHistory π rem n (le_of_eq hn) (rolloutHistory π y_seq n (by omega))
        (fun j : Fin rem ↦ y_seq ⟨n + j.val, by omega⟩) k hk =
        rolloutHistory π y_seq (n + k) (by omega)
  | _, _, _, 0, _ => by simp [suffixHistory_zero]
  | rem + 1, n, hn, k + 1, _ => by
      rw [suffixHistory_succ]
      have hy0 : y_seq ⟨n + (0 : Fin (rem + 1)).val, by omega⟩ = y_seq ⟨n, by omega⟩ :=
        congrArg y_seq (Fin.ext (by simp))
      have htrans : mdpTransition (rolloutHistory π y_seq n (by omega))
          (π ⟨n, by omega⟩ (rolloutHistory π y_seq n (by omega))) (y_seq ⟨n, by omega⟩) =
          rolloutHistory π y_seq (n + 1) (by omega) := (rolloutHistory_succ π y_seq (by omega)).symm
      have htail : Fin.tail (fun j : Fin (rem + 1) ↦ y_seq ⟨n + j.val, by omega⟩) =
          fun j : Fin rem ↦ y_seq ⟨(n + 1) + j.val, by omega⟩ :=
        funext fun j ↦ congrArg y_seq (Fin.ext (by simp; omega))
      rw [hy0, htrans, htail,
        suffixHistory_eq_rolloutHistory π y_seq rem (n + 1) (by omega) k (by omega)]
      have hcast : ∀ m (hm : m ≤ N) (h : n + 1 + k = m),
          castHistory h (rolloutHistory π y_seq (n + 1 + k) (by omega)) =
            rolloutHistory π y_seq m hm := fun _ _ h ↦ by subst h; rfl
      exact hcast (n + (k + 1)) (by omega) (by omega)

private lemma measurable_suffixHistory {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    {N : ℕ} {π : PolicySeq D Y N} (hπ : ∀ k : Fin N, Measurable (π k)) :
    ∀ (rem n : ℕ) (hn : n + rem ≤ N) (k : ℕ) (hk : k ≤ rem),
      Measurable fun q : ExperimentHistory D Y n × (Fin rem → Y) ↦
        suffixHistory π rem n hn q.1 q.2 k hk
  | rem, n, hn, 0, hk => by
      have h0 : (fun q : ExperimentHistory D Y n × (Fin rem → Y) ↦
          suffixHistory π rem n hn q.1 q.2 0 hk) = Prod.fst :=
        funext fun q ↦ suffixHistory_zero π hn q.1 q.2
      rw [h0]; exact measurable_fst
  | rem + 1, n, hn, k + 1, hk => by
      have hsucc : (fun q : ExperimentHistory D Y n × (Fin (rem + 1) → Y) ↦
          suffixHistory π (rem + 1) n hn q.1 q.2 (k + 1) hk) =
          fun q ↦ castHistory (by omega) (suffixHistory π rem (n + 1) (by omega)
            (mdpTransition q.1 (π ⟨n, by omega⟩ q.1) (q.2 0)) (Fin.tail q.2) k (by omega)) :=
        funext fun q ↦ suffixHistory_succ π hn q.1 q.2 hk
      rw [hsucc]
      have hd : Measurable fun q : ExperimentHistory D Y n × (Fin (rem + 1) → Y) ↦
          π ⟨n, by omega⟩ q.1 := (hπ ⟨n, by omega⟩).comp measurable_fst
      have hy0 : Measurable fun q : ExperimentHistory D Y n × (Fin (rem + 1) → Y) ↦ q.2 0 :=
        (measurable_pi_apply (0 : Fin (rem + 1))).comp measurable_snd
      have htail : Measurable fun q : ExperimentHistory D Y n × (Fin (rem + 1) → Y) ↦
          Fin.tail q.2 :=
        Measurable.of_eval fun j : Fin rem ↦ (measurable_pi_apply j.succ).comp measurable_snd
      have hcast : Measurable (castHistory (D := D) (Y := Y) (show n + 1 + k = n + (k + 1) by
          omega)) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      exact hcast.comp ((measurable_suffixHistory hπ rem (n + 1) (by omega) k (by omega)).comp
        ((measurable_mdpTransition.comp (measurable_fst.prodMk (hd.prodMk hy0))).prodMk htail))

private lemma continuous_fderiv_comp_snd {H D : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {V : H × D → ℝ} (hV : ∀ q : H × D, DifferentiableAt ℝ V q ∧ ContinuousAt (fderiv ℝ V) q) :
    Continuous (fun q : H × D ↦ fderiv ℝ (fun d ↦ V (q.1, d)) q.2) := by
  have hcomp : (fun q : H × D ↦ fderiv ℝ (fun d ↦ V (q.1, d)) q.2) =
      fun q ↦ (fderiv ℝ V q).comp (ContinuousLinearMap.inr ℝ H D) :=
    funext fun q ↦ ((hV q).1.hasFDerivAt.comp (E := D) q.2
      (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  rw [hcomp]
  exact ((ContinuousLinearMap.compL ℝ D (H × D) ℝ).flip
    (ContinuousLinearMap.inr ℝ H D)).continuous.comp
    (continuous_iff_continuousAt.mpr fun q ↦ (hV q).2)

private structure DpgReg {W D Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (N : ℕ) (ν : Measure Y)
    (p g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (gTerm : ExperimentHistory D Y N → ℝ) (π_param : ∀ n : Fin N, W → StagePolicy D Y n.val)
    (w₀ : W) : Type _ where
  M_p : ℝ
  B : ℝ
  B_g : ℝ
  L_π : ℝ
  hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2
  hp_nn : ∀ k x d y, 0 ≤ p k x d y
  hp_int : ∀ k x d, Integrable (p k x d) ν
  hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1
  hp_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory D Y k × D ↦ p k u.1 u.2 y)
  hp'_meas : ∀ k (u : ExperimentHistory D Y k × D),
    AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦
      p k z.1 z.2 y) u) ν
  hp_loc : ∀ k (u₀ : ExperimentHistory D Y k × D), ∃ δ > 0, ∃ Φ : Y → ℝ,
    Integrable Φ ν ∧ ∀ u ∈ Metric.ball u₀ δ, ∀ y,
      ‖fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦ p k z.1 z.2 y) u‖ ≤ Φ y
  hp_score_bdd : ∀ k x d,
    ∫ y, ‖fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦ p k z.1 z.2 y) (x, d)‖ ∂ν ≤ M_p
  hg_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ g k q.1 q.2.1 q.2.2
  hg_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory D Y k × D ↦ g k u.1 u.2 y)
  hg'_meas : ∀ k (u : ExperimentHistory D Y k × D),
    AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦
      g k z.1 z.2 y) u) ν
  hgTerm_cd : ContDiff ℝ 1 gTerm
  hg_bdd : ∀ k x d y, |g k x d y| ≤ B
  hgTerm_bdd : ∀ xN, |gTerm xN| ≤ B
  hg'_bdd : ∀ k u y,
    ‖fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦ g k z.1 z.2 y) u‖ ≤ B_g
  hgTerm'_bdd : ∀ xN, ‖fderiv ℝ gTerm xN‖ ≤ B_g
  hπ_cd : ∀ k : Fin N,
    ContDiff ℝ 1 (fun q : W × ExperimentHistory D Y k.val ↦ π_param k q.1 q.2)
  hπ'_bdd : ∀ (k : Fin N), ∀ w ∈ Metric.ball w₀ 1, ∀ x,
    ‖fderiv ℝ (fun q : W × ExperimentHistory D Y k.val ↦ π_param k q.1 q.2) (w, x)‖ ≤ L_π

private lemma bellman_step_parametric_reg {W D Y H : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {ν : Measure Y}
    {p g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    {gTerm : ExperimentHistory D Y N → ℝ} {π_param : ∀ n : Fin N, W → StagePolicy D Y n.val}
    {w₀ : W} (hr : DpgReg N ν p g gTerm π_param w₀) (n : ℕ)
    {V_next : W × ExperimentHistory D Y (n + 1) → ℝ} {M_V C_next : ℝ}
    (hMV_nn : 0 ≤ M_V) (hV_bdd : ∀ q, |V_next q| ≤ M_V) (hC_next_nn : 0 ≤ C_next)
    (hV_reg : ∀ q ∈ Metric.ball w₀ 1 ×ˢ (Set.univ : Set (ExperimentHistory D Y (n + 1))),
      DifferentiableAt ℝ V_next q ∧ ContinuousAt (fderiv ℝ V_next) q ∧ ‖fderiv ℝ V_next q‖ ≤ C_next)
    {s : Set H} (hs : IsOpen s) {w_fn : H → W} {K_w : ℝ} (hKw_nn : 0 ≤ K_w)
    (hw_cd : ContDiff ℝ 1 w_fn) (hw_ball : ∀ h ∈ s, w_fn h ∈ Metric.ball w₀ 1)
    (hw'_bdd : ∀ h ∈ s, ‖fderiv ℝ w_fn h‖ ≤ K_w)
    {u_fn : H → ExperimentHistory D Y n × D} {K_u : ℝ} (hKu_nn : 0 ≤ K_u)
    (hu_cd : ContDiff ℝ 1 u_fn) (hu'_bdd : ∀ h ∈ s, ‖fderiv ℝ u_fn h‖ ≤ K_u) :
    let R : H → Y → ℝ := fun h y ↦
      g n (u_fn h).1 (u_fn h).2 y + V_next (w_fn h, mdpTransition (u_fn h).1 (u_fn h).2 y)
    let P : H → Y → ℝ := fun h y ↦ p n (u_fn h).1 (u_fn h).2 y
    let F : H → Y → ℝ := fun h y ↦ R h y * P h y
    let L_u : H → H →L[ℝ] ExperimentHistory D Y n × D := fun h ↦ fderiv ℝ u_fn h
    let L_T : H → H →L[ℝ] W × ExperimentHistory D Y (n + 1) :=
      fun h ↦ (fderiv ℝ w_fn h).prod ((mdpTransitionLinear (D := D) (Y := Y) n).comp (L_u h))
    let R' : H → Y → H →L[ℝ] ℝ := fun h y ↦
      (fderiv ℝ (fun z : ExperimentHistory D Y n × D ↦ g n z.1 z.2 y) (u_fn h)).comp (L_u h) +
      (fderiv ℝ V_next (w_fn h, mdpTransition (u_fn h).1 (u_fn h).2 y)).comp (L_T h)
    let P' : H → Y → H →L[ℝ] ℝ := fun h y ↦
      (fderiv ℝ (fun z : ExperimentHistory D Y n × D ↦ p n z.1 z.2 y) (u_fn h)).comp (L_u h)
    let F' : H → Y → H →L[ℝ] ℝ := fun h y ↦ R h y • P' h y + P h y • R' h y
    (∀ h, |∫ y, F h y ∂ν| ≤ max hr.B 0 + M_V) ∧
    ∀ h ∈ s, HasFDerivAt (fun z ↦ ∫ y, F z y ∂ν) (∫ y, F' h y ∂ν) h ∧
      ContinuousAt (fderiv ℝ (fun z ↦ ∫ y, F z y ∂ν)) h ∧ Integrable (F' h) ν ∧
      ‖∫ y, F' h y ∂ν‖ ≤
        (max hr.B 0 + M_V) * K_u * max hr.M_p 0 + (max hr.B_g 0 * K_u + C_next * max K_w K_u) := by
  intro R P F L_u L_T R' P' F'
  let R_max := max hr.B 0 + M_V; let C_R := max hr.B_g 0 * K_u + C_next * max K_w K_u
  have hR_max_nn : 0 ≤ R_max := add_nonneg (le_max_right _ _) hMV_nn
  have hCR_nn : 0 ≤ C_R := by positivity
  have hR_bdd : ∀ h y, |R h y| ≤ R_max := fun h y ↦
    (abs_add_le _ _).trans (add_le_add ((hr.hg_bdd _ _ _ _).trans (le_max_left _ 0)) (hV_bdd _))
  have hLT_eq : ∀ h y,
      HasFDerivAt (fun z ↦ (w_fn z, mdpTransition (u_fn z).1 (u_fn z).2 y)) (L_T h) h :=
    fun h y ↦ (hw_cd.differentiable_one h).hasFDerivAt.prodMk
      ((hasFDerivAt_mdpTransition y (u_fn h)).comp h (hu_cd.differentiable_one h).hasFDerivAt)
  have hLT_cont : Continuous L_T :=
    ((hw_cd.prodMk ((contDiff_mdpTransition 0).comp hu_cd)).continuous_fderiv
      one_ne_zero).congr fun h ↦ (hLT_eq h 0).fderiv
  have hLT_bdd : ∀ h ∈ s, ‖L_T h‖ ≤ max K_w K_u := fun h hh ↦ by
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le ((hw'_bdd h hh).trans (le_max_left _ _))
      (((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_mdpTransitionLinear_le n)
        (hu'_bdd h hh) (norm_nonneg _) zero_le_one)).trans
        ((one_mul K_u).le.trans (le_max_right _ _)))
  have hR'_bdd : ∀ h ∈ s, ∀ y, ‖R' h y‖ ≤ C_R := fun h hh y ↦
    (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        ((hr.hg'_bdd n _ y).trans (le_max_left _ _)) (hu'_bdd h hh) (norm_nonneg _)
        (le_max_right _ _)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        (hV_reg _ ⟨hw_ball h hh, trivial⟩).2.2 (hLT_bdd h hh) (norm_nonneg _) hC_next_nn)))
  have hT_c : ∀ h, Continuous (fun y ↦ (w_fn h, mdpTransition (u_fn h).1 (u_fn h).2 y)) :=
    fun h ↦ continuous_const.prodMk (continuous_pi fun i ↦ Fin.lastCases
      (motive := fun i ↦ Continuous fun y ↦ mdpTransition (u_fn h).1 (u_fn h).2 y i)
      (by simp only [mdpTransition_last]; exact continuous_const.prodMk continuous_id)
      (fun j ↦ by simp only [mdpTransition_castSucc]; exact continuous_const) i)
  have hg_m : ∀ h, AEStronglyMeasurable (fun y ↦ g n (u_fn h).1 (u_fn h).2 y) ν := fun h ↦
    ((hr.hg_meas n).comp (measurable_const.prodMk (measurable_const.prodMk
      measurable_id))).aestronglyMeasurable
  have hp_m : ∀ h, AEStronglyMeasurable (P h) ν := fun h ↦
    ((hr.hp_meas n).comp (measurable_const.prodMk (measurable_const.prodMk
      measurable_id))).aestronglyMeasurable
  have hVn_c : ∀ h ∈ s, Continuous
      (fun y ↦ V_next (w_fn h, mdpTransition (u_fn h).1 (u_fn h).2 y)) := fun h hh ↦
    continuous_iff_continuousAt.mpr fun y ↦
      (hV_reg _ ⟨hw_ball h hh, trivial⟩).1.continuousAt.comp (hT_c h).continuousAt
  have hF_meas : ∀ h ∈ s, AEStronglyMeasurable (F h) ν := fun h hh ↦
    ((hg_m h).add (hVn_c h hh).aestronglyMeasurable).mul (hp_m h)
  have hF'_meas : ∀ h ∈ s, AEStronglyMeasurable (F' h) ν := fun h hh ↦ by
    have hfVn_c : Continuous
        (fun y ↦ fderiv ℝ V_next (w_fn h, mdpTransition (u_fn h).1 (u_fn h).2 y)) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (hV_reg _ ⟨hw_ball h hh, trivial⟩).2.1.comp (hT_c h).continuousAt
    let pre_u := (ContinuousLinearMap.compL ℝ H (ExperimentHistory D Y n × D) ℝ).flip (L_u h)
    let pre_T := (ContinuousLinearMap.compL ℝ H (W × ExperimentHistory D Y (n + 1)) ℝ).flip (L_T h)
    exact (((hg_m h).add (hVn_c h hh).aestronglyMeasurable).smul
      (pre_u.continuous.comp_aestronglyMeasurable (hr.hp'_meas n (u_fn h)))).add
      ((hp_m h).smul ((pre_u.continuous.comp_aestronglyMeasurable (hr.hg'_meas n (u_fn h))).add
        (pre_T.continuous.comp_aestronglyMeasurable hfVn_c.aestronglyMeasurable)))
  have hF_int : ∀ h ∈ s, Integrable (F h) ν := fun h hh ↦
    ((hr.hp_int n (u_fn h).1 (u_fn h).2).const_mul R_max).mono' (hF_meas h hh)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr.hp_nn n _ _ y), mul_comm]
        exact (mul_le_mul_of_nonneg_left (hR_bdd h y) (hr.hp_nn n _ _ _)).trans_eq (mul_comm _ _))
  have hparam := parametric_integral_hasFDerivAt_continuousAt (F := F) (F' := F') fun h₀ hh₀ ↦ by
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hh₀)
    obtain ⟨δ_u, hδu_pos, Φ_p, hΦp_int, hΦp_bdd⟩ := hr.hp_loc n (u_fn h₀)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hu_cd.continuous.continuousAt
      δ_u hδu_pos
    let δ := min δ₁ δ₂
    have hsub : Metric.ball h₀ δ ⊆ s :=
      fun z hz ↦ hδ₂ ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
    have hball_u : ∀ z ∈ Metric.ball h₀ δ, u_fn z ∈ Metric.ball (u_fn h₀) δ_u :=
      fun z hz ↦ hδ₁ ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
    let Φ : Y → ℝ := fun y ↦ R_max * K_u * Φ_p y + C_R * (P h₀ y + δ_u * Φ_p y)
    refine ⟨δ, lt_min hδ₁_pos hδ₂_pos, Φ, (hΦp_int.const_mul _).add
      (((hr.hp_int n _ _).add (hΦp_int.const_mul _)).const_mul _),
      hsub, fun z hz ↦ hF_meas z (hsub hz), hF_int h₀ hh₀,
      fun z hz ↦ hF'_meas z (hsub hz), fun z hz y ↦ ?_, fun z hz y ↦ ?_, fun y ↦ ?_⟩
    · have hzu := hball_u z hz
      have hP'_b : ‖P' z y‖ ≤ K_u * Φ_p y :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hΦp_bdd _ hzu y)
          (hu'_bdd z (hsub hz)) (norm_nonneg _)
          ((norm_nonneg _).trans (hΦp_bdd _ hzu y)))).trans_eq (mul_comm _ _)
      have hΦp_nn : 0 ≤ Φ_p y := (norm_nonneg _).trans (hΦp_bdd _ (Metric.mem_ball_self hδu_pos) y)
      have hlip := (convex_ball (u_fn h₀) δ_u).norm_image_sub_le_of_norm_fderiv_le
        (fun u _ ↦ (hr.hp_cd n y).differentiable_one u) (fun u hu ↦ hΦp_bdd u hu y)
        (Metric.mem_ball_self hδu_pos) hzu
      have hP_le : P z y ≤ P h₀ y + δ_u * Φ_p y := by
        have hP_sub : |P z y - P h₀ y| ≤ Φ_p y * δ_u := by
          simpa [P, Real.norm_eq_abs] using hlip.trans (mul_le_mul_of_nonneg_left
            (dist_eq_norm (u_fn z) (u_fn h₀) ▸ Metric.mem_ball.mp hzu).le hΦp_nn)
        linarith [(abs_le.mp hP_sub).2]
      calc ‖F' z y‖ ≤ ‖R z y • P' z y‖ + ‖P z y • R' z y‖ := norm_add_le _ _
        _ = |R z y| * ‖P' z y‖ + P z y * ‖R' z y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (hr.hp_nn n _ _ y)]
        _ ≤ R_max * (K_u * Φ_p y) + (P h₀ y + δ_u * Φ_p y) * C_R := add_le_add
            (mul_le_mul (hR_bdd z y) hP'_b (norm_nonneg _) hR_max_nn)
            (mul_le_mul hP_le (hR'_bdd z (hsub hz) y) (norm_nonneg _)
              (by linarith [hr.hp_nn n (u_fn z).1 (u_fn z).2 y, hP_le]))
        _ = Φ y := by ring
    · exact ((((hr.hg_cd n y).differentiable_one (u_fn z)).hasFDerivAt.comp z
        (hu_cd.differentiable_one z).hasFDerivAt).add ((hV_reg _ ⟨hw_ball z (hsub hz),
        trivial⟩).1.hasFDerivAt.comp z (hLT_eq z y))).mul
        (((hr.hp_cd n y).differentiable_one (u_fn z)).hasFDerivAt.comp z
          (hu_cd.differentiable_one z).hasFDerivAt)
    · have hu_c : ContinuousAt u_fn h₀ := hu_cd.continuous.continuousAt
      have hT_c : ContinuousAt (fun z ↦ (w_fn z, mdpTransition (u_fn z).1 (u_fn z).2 y)) h₀ :=
        hw_cd.continuous.continuousAt.prodMk
          ((hasFDerivAt_mdpTransition y (u_fn h₀)).continuousAt.comp hu_c)
      exact ((((hr.hg_cd n y).continuous.continuousAt.comp hu_c).add
        ((hV_reg _ ⟨hw_ball h₀ hh₀, trivial⟩).1.continuousAt.comp hT_c)).smul
        ((((hr.hp_cd n y).continuous_fderiv one_ne_zero).continuousAt.comp hu_c).clm_comp
          (hu_cd.continuous_fderiv one_ne_zero).continuousAt)).add
        (((hr.hp_cd n y).continuous.continuousAt.comp hu_c).smul
          (((((hr.hg_cd n y).continuous_fderiv one_ne_zero).continuousAt.comp hu_c).clm_comp
            (hu_cd.continuous_fderiv one_ne_zero).continuousAt).add
            (((hV_reg _ ⟨hw_ball h₀ hh₀, trivial⟩).2.1.comp hT_c).clm_comp
              hLT_cont.continuousAt)))
  refine ⟨fun h ↦ ?_, fun h hh ↦ ?_⟩
  · by_cases hFh : Integrable (F h) ν
    · rw [← Real.norm_eq_abs]
      calc ‖∫ y, F h y ∂ν‖ ≤ ∫ y, ‖F h y‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ y, R_max * P h y ∂ν := integral_mono hFh.norm ((hr.hp_int n _ _).const_mul R_max)
            fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr.hp_nn n _ _ y), mul_comm]
              exact (mul_le_mul_of_nonneg_left (hR_bdd h y) (hr.hp_nn n _ _ _)).trans_eq
                (mul_comm _ _)
        _ = R_max := by rw [integral_const_mul, hr.hp_norm n, mul_one]
    · rw [integral_undef hFh, abs_zero]; exact hR_max_nn
  · obtain ⟨hfd, hcont⟩ := hparam h hh
    obtain ⟨_, hδu_pos, Φ_p, hΦp_int, hΦp_bdd⟩ := hr.hp_loc n (u_fn h)
    let np : Y → ℝ := fun y ↦ ‖fderiv ℝ (fun z : ExperimentHistory D Y n × D ↦ p n z.1 z.2 y)
      (u_fn h)‖
    have hnorm_p_int : Integrable np ν :=
      hΦp_int.mono' (hr.hp'_meas n (u_fn h)).norm (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hΦp_bdd _ (Metric.mem_ball_self hδu_pos) y)
    have hdom_int : Integrable (fun y ↦ R_max * K_u * np y + C_R * P h y) ν :=
      (hnorm_p_int.const_mul _).add ((hr.hp_int n _ _).const_mul _)
    have hpt_le : ∀ y, ‖F' h y‖ ≤ R_max * K_u * np y + C_R * P h y := fun y ↦ by
      have hP'_b : ‖P' h y‖ ≤ K_u * np y :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (hu'_bdd h hh) (norm_nonneg _))).trans_eq (mul_comm _ _)
      calc ‖F' h y‖ ≤ ‖R h y • P' h y‖ + ‖P h y • R' h y‖ := norm_add_le _ _
        _ = |R h y| * ‖P' h y‖ + P h y * ‖R' h y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (hr.hp_nn n _ _ y)]
        _ ≤ R_max * (K_u * np y) + P h y * C_R :=
            add_le_add (mul_le_mul (hR_bdd h y) hP'_b (norm_nonneg _) hR_max_nn)
              (mul_le_mul_of_nonneg_left (hR'_bdd h hh y) (hr.hp_nn n _ _ y))
        _ = _ := by ring
    have hF'h_int : Integrable (F' h) ν := hdom_int.mono' (hF'_meas h hh) (ae_of_all _ hpt_le)
    refine ⟨hfd, hcont, hF'h_int, ?_⟩
    calc ‖∫ y, F' h y ∂ν‖ ≤ ∫ y, ‖F' h y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (R_max * K_u * np y + C_R * P h y) ∂ν :=
          integral_mono hF'h_int.norm hdom_int hpt_le
      _ = R_max * K_u * (∫ y, np y ∂ν) + C_R * (∫ y, P h y ∂ν) := by
          rw [integral_add (hnorm_p_int.const_mul _) ((hr.hp_int n _ _).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ R_max * K_u * max hr.M_p 0 + C_R * 1 := by
          rw [hr.hp_norm n]
          exact add_le_add (mul_le_mul_of_nonneg_left
            ((hr.hp_score_bdd n _ _).trans (le_max_left _ _)) (mul_nonneg hR_max_nn hKu_nn)) le_rfl
      _ = (max hr.B 0 + M_V) * K_u * max hr.M_p 0 + (max hr.B_g 0 * K_u + C_next * max K_w K_u) :=
          by ring

private lemma mdpValueAux_unified_reg {W D Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    {N : ℕ} {ν : Measure Y} [SigmaFinite ν]
    {p g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    {gTerm : ExperimentHistory D Y N → ℝ} {π_param : ∀ n : Fin N, W → StagePolicy D Y n.val}
    {w₀ : W} (hr : DpgReg N ν p g gTerm π_param w₀) :
    ∀ (rem n : ℕ) (hn : n + rem = N),
      let V : W × ExperimentHistory D Y n → ℝ := fun q ↦
        mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param q.1) rem n hn q.2
      (∀ q, |V q| ≤ ((rem : ℝ) + 1) * max hr.B 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ q ∈ (Metric.ball w₀ 1 ×ˢ (Set.univ : Set (ExperimentHistory D Y n))),
          DifferentiableAt ℝ V q ∧ ContinuousAt (fderiv ℝ V) q ∧ ‖fderiv ℝ V q‖ ≤ C
  | 0, n, hn => by
      intro V
      let Lc : W × ExperimentHistory D Y n →L[ℝ] ExperimentHistory D Y N :=
        (castHistoryLin (D := D) (Y := Y) (by omega)).comp
          (ContinuousLinearMap.snd ℝ W (ExperimentHistory D Y n))
      have hV_eq : V = gTerm ∘ Lc := funext fun q ↦ by
        simp only [V, Function.comp_apply, mdpValueAux_zero]; rfl
      have hLc_norm : ‖Lc‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (norm_castHistoryLin_le _) (ContinuousLinearMap.norm_snd_le ℝ W _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      have hcd : ContDiff ℝ 1 V := hV_eq ▸ hr.hgTerm_cd.comp Lc.contDiff
      refine ⟨fun q ↦ ?_, max hr.B_g 0, le_max_right _ _, fun q _ ↦ ⟨hcd.differentiable_one q,
        (hcd.continuous_fderiv one_ne_zero).continuousAt, ?_⟩⟩
      · simpa [V, mdpValueAux_zero] using (hr.hgTerm_bdd _).trans (le_max_left hr.B 0)
      · have hfd : fderiv ℝ V q = (fderiv ℝ gTerm (Lc q)).comp Lc :=
          hV_eq ▸ ((hr.hgTerm_cd.differentiable_one (Lc q)).hasFDerivAt.comp q
            Lc.hasFDerivAt).fderiv
        rw [hfd]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
          ((hr.hgTerm'_bdd _).trans (le_max_left _ _)) hLc_norm (norm_nonneg _)
          (le_max_right _ _)).trans_eq (mul_one _))
  | rem + 1, n, hn => by
      intro V
      let kIdx : Fin N := ⟨n, by omega⟩
      let V_next : W × ExperimentHistory D Y (n + 1) → ℝ := fun q ↦
        mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param q.1) rem (n + 1) (by omega) q.2
      obtain ⟨hV_bdd, C_next, hC_next_nn, hV_reg⟩ := mdpValueAux_unified_reg hr rem (n + 1)
        (by omega)
      let K_L := max (1 : ℝ) (max hr.L_π 0)
      let u_fn : W × ExperimentHistory D Y n → ExperimentHistory D Y n × D :=
        fun q ↦ (q.2, π_param kIdx q.1 q.2)
      have hu_cd : ContDiff ℝ 1 u_fn :=
        (ContinuousLinearMap.snd ℝ W (ExperimentHistory D Y n)).contDiff.prodMk (hr.hπ_cd kIdx)
      have hu'_bdd : ∀ q ∈ Metric.ball w₀ 1 ×ˢ (Set.univ : Set (ExperimentHistory D Y n)),
          ‖fderiv ℝ u_fn q‖ ≤ K_L := fun q hq ↦ by
        have hfd : fderiv ℝ u_fn q = (ContinuousLinearMap.snd ℝ W _).prod
            (fderiv ℝ (fun q : W × ExperimentHistory D Y n ↦ π_param kIdx q.1 q.2) q) :=
          (hasFDerivAt_snd.prodMk ((hr.hπ_cd kIdx).differentiable_one q).hasFDerivAt).fderiv
        rw [hfd, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
        exact max_le ((ContinuousLinearMap.norm_snd_le ℝ W _).trans (le_max_left _ _))
          (((hr.hπ'_bdd kIdx q.1 hq.1 q.2).trans (le_max_left hr.L_π 0)).trans (le_max_right _ _))
      have hstep := bellman_step_parametric_reg hr n
        (mul_nonneg (by positivity) (le_max_right hr.B 0)) hV_bdd hC_next_nn
        hV_reg (Metric.isOpen_ball.prod isOpen_univ)
        (w_fn := ContinuousLinearMap.fst ℝ W (ExperimentHistory D Y n))
        zero_le_one (ContinuousLinearMap.fst ℝ W (ExperimentHistory D Y n)).contDiff
        (fun _ (hq : _ ∈ Metric.ball w₀ 1 ×ˢ Set.univ) ↦ hq.1)
        (fun q _ ↦ by
          rw [(ContinuousLinearMap.fst ℝ W (ExperimentHistory D Y n)).hasFDerivAt.fderiv]
          exact ContinuousLinearMap.norm_fst_le ℝ W _)
        (le_trans zero_le_one (le_max_left _ _)) hu_cd hu'_bdd
      have hV_eq : V = fun q ↦ ∫ y, (g n q.2 (π_param kIdx q.1 q.2) y +
          V_next (q.1, mdpTransition q.2 (π_param kIdx q.1 q.2) y)) *
          p n q.2 (π_param kIdx q.1 q.2) y ∂ν := funext fun q ↦ by
        dsimp only [V, V_next, kIdx]; rw [mdpValueAux_succ]; simp only [unifiedParamPolicySeq_apply]
      rw [hV_eq]
      refine ⟨fun q ↦ (hstep.1 q).trans (by push_cast; ring_nf; rfl),
        (max hr.B 0 + ((rem : ℝ) + 1) * max hr.B 0) * K_L * max hr.M_p 0 +
          (max hr.B_g 0 * K_L + C_next * K_L),
        by positivity, fun q hq ↦ ?_⟩
      obtain ⟨hfd, hcont, _, hnorm⟩ := hstep.2 q hq
      rw [max_eq_right (le_max_left (1 : ℝ) (max hr.L_π 0))] at hnorm
      exact ⟨hfd.differentiableAt, hcont, hfd.fderiv.symm ▸ hnorm⟩

private lemma mdpValueAux_unified_chain {W D Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    {N : ℕ} {ν : Measure Y} [SigmaFinite ν]
    {p g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    {gTerm : ExperimentHistory D Y N → ℝ} {π_param : ∀ n : Fin N, W → StagePolicy D Y n.val}
    {w₀ : W} (hr : DpgReg N ν p g gTerm π_param w₀)
    (n : Fin N) (x : ExperimentHistory D Y n.val) :
    let π₀ := unifiedParamPolicySeq π_param w₀
    fderiv ℝ (fun w ↦ mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w) n x
        (π_param n w x)) w₀ =
      (fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x) (π_param n w₀ x)).comp
          (fderiv ℝ (fun w ↦ π_param n w x) w₀) +
        ∫ y, p n.val x (π_param n w₀ x) y •
          (fderiv ℝ (fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w)
              (N - (n.val + 1)) (n.val + 1) (by omega)
              (mdpTransition x (π_param n w₀ x) y)) w₀) ∂ν := by
  intro π₀
  let V_next : W × ExperimentHistory D Y (n.val + 1) → ℝ := fun q ↦
    mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param q.1) (N - (n.val + 1)) (n.val + 1)
      (by omega) q.2
  obtain ⟨hV_bdd, C_next, hC_next_nn, hV_reg⟩ := mdpValueAux_unified_reg hr (N - (n.val + 1))
    (n.val + 1) (by omega)
  have hMV_nn : 0 ≤ (((N - (n.val + 1) : ℕ) : ℝ) + 1) * max hr.B 0 :=
    mul_nonneg (by positivity) (le_max_right hr.B 0)
  have hstep_d := bellman_step_parametric_reg hr n.val hMV_nn hV_bdd hC_next_nn hV_reg
    (s := Set.univ) isOpen_univ (w_fn := fun _ : D ↦ w₀) (K_w := 0) le_rfl contDiff_const
    (fun _ _ ↦ Metric.mem_ball_self zero_lt_one)
    (fun d _ ↦ by rw [(hasFDerivAt_const w₀ d).fderiv]; simp only [norm_zero, le_rfl])
    (u_fn := fun d : D ↦ (x, d)) (K_u := 1) zero_le_one (contDiff_const.prodMk contDiff_id)
    (fun d _ ↦ by rw [(hasFDerivAt_prodMk_right x d).fderiv]
                  exact ContinuousLinearMap.norm_inr_le_one ℝ _ D)
  let π_n_x : W → D := fun w ↦ π_param n w x
  have hπ_nx_cd : ContDiff ℝ 1 π_n_x := (hr.hπ_cd n).comp (contDiff_id.prodMk contDiff_const)
  have hπ'_nx_bdd : ∀ w ∈ Metric.ball w₀ 1, ‖fderiv ℝ π_n_x w‖ ≤ max hr.L_π 0 := fun w hw ↦ by
    have hcomp := (((hr.hπ_cd n).differentiable_one (w, x)).hasFDerivAt.comp (E := W) w
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) w x)).fderiv
    change fderiv ℝ π_n_x w = _ at hcomp; rw [hcomp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
      ((hr.hπ'_bdd n w hw x).trans (le_max_left _ _)) (ContinuousLinearMap.norm_inl_le_one ℝ W _)
      (norm_nonneg _) (le_max_right _ _)).trans_eq (mul_one _))
  have hstep_w := bellman_step_parametric_reg hr n.val hMV_nn hV_bdd hC_next_nn hV_reg
    (s := Metric.ball w₀ 1) Metric.isOpen_ball (w_fn := id) (K_w := 1) zero_le_one contDiff_id
    (fun _ hw ↦ hw)
    (fun w _ ↦ by rw [(hasFDerivAt_id w).fderiv]; exact ContinuousLinearMap.norm_id_le)
    (u_fn := fun w : W ↦ (x, π_n_x w)) (K_u := max hr.L_π 0) (le_max_right _ _)
    (contDiff_const.prodMk hπ_nx_cd)
    (fun w hw ↦ by
      have hfd : fderiv ℝ (fun z : W ↦ (x, π_n_x z)) w =
          (ContinuousLinearMap.inr ℝ _ D).comp (fderiv ℝ π_n_x w) :=
        ((hasFDerivAt_prodMk_right x (π_n_x w)).comp w
          (hπ_nx_cd.differentiable_one w).hasFDerivAt).fderiv
      rw [hfd]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
        (ContinuousLinearMap.norm_inr_le_one ℝ _ D) (hπ'_nx_bdd w hw) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)))
  obtain ⟨hfd_d, _, hF'd_int, _⟩ := hstep_d.2 (π_n_x w₀) trivial
  obtain ⟨hfd_w, _, _, _⟩ := hstep_w.2 w₀ (Metric.mem_ball_self zero_lt_one)
  have hQ_d_eq : mdpQFunction ν p g gTerm π₀ n x = fun d ↦ ∫ y,
      (g n.val x d y + V_next (w₀, mdpTransition x d y)) * p n.val x d y ∂ν :=
    funext fun d ↦ by rw [mdpQFunction_def]
  have hQ_w_eq : (fun w ↦ mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w) n x
      (π_param n w x)) = fun w ↦ ∫ y,
      (g n.val x (π_n_x w) y + V_next (w, mdpTransition x (π_n_x w) y)) *
        p n.val x (π_n_x w) y ∂ν := funext fun w ↦ by rw [mdpQFunction_def]
  let L_π0 := fderiv ℝ π_n_x w₀
  have hLu_w : fderiv ℝ (fun z : W ↦ (x, π_n_x z)) w₀ =
      (ContinuousLinearMap.inr ℝ (ExperimentHistory D Y n.val) D).comp L_π0 :=
    ((hasFDerivAt_prodMk_right x (π_n_x w₀)).comp w₀
      (hπ_nx_cd.differentiable_one w₀).hasFDerivAt).fderiv
  have hLu_d : fderiv ℝ (fun d : D ↦ (x, d)) (π_n_x w₀) =
      ContinuousLinearMap.inr ℝ (ExperimentHistory D Y n.val) D :=
    (hasFDerivAt_prodMk_right x (π_n_x w₀)).fderiv
  have hLT_d : (0 : D →L[ℝ] W).prod ((mdpTransitionLinear (D := D) (Y := Y) n.val).comp
      (ContinuousLinearMap.inr ℝ (ExperimentHistory D Y n.val) D)) =
      (ContinuousLinearMap.inr ℝ W (ExperimentHistory D Y (n.val + 1))).comp
        ((mdpTransitionLinear n.val).comp (ContinuousLinearMap.inr ℝ _ D)) := by
    ext v <;> simp [ContinuousLinearMap.inr_apply]
  have hLT_w : (fderiv ℝ (id : W → W) w₀).prod ((mdpTransitionLinear (D := D) (Y := Y) n.val).comp
      (fderiv ℝ (fun z : W ↦ (x, π_n_x z)) w₀)) =
      (ContinuousLinearMap.inl ℝ W (ExperimentHistory D Y (n.val + 1))) +
      ((ContinuousLinearMap.inr ℝ W (ExperimentHistory D Y (n.val + 1))).comp
        ((mdpTransitionLinear n.val).comp
          ((ContinuousLinearMap.inr ℝ (ExperimentHistory D Y n.val) D).comp L_π0))) := by
    rw [(hasFDerivAt_id w₀).fderiv, hLu_w]
    ext v <;> simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  let G_d : Y → D →L[ℝ] ℝ := fun y ↦
    (g n.val x (π_n_x w₀) y + V_next (w₀, mdpTransition x (π_n_x w₀) y)) •
      ((fderiv ℝ (fun z : ExperimentHistory D Y n.val × D ↦ p n.val z.1 z.2 y)
        (x, π_n_x w₀)).comp (ContinuousLinearMap.inr ℝ _ D)) +
    p n.val x (π_n_x w₀) y •
      ((fderiv ℝ (fun z : ExperimentHistory D Y n.val × D ↦ g n.val z.1 z.2 y)
          (x, π_n_x w₀)).comp (ContinuousLinearMap.inr ℝ _ D) +
        (fderiv ℝ V_next (w₀, mdpTransition x (π_n_x w₀) y)).comp
          ((ContinuousLinearMap.inr ℝ W _).comp
            ((mdpTransitionLinear n.val).comp (ContinuousLinearMap.inr ℝ _ D))))
  let G_V : Y → W →L[ℝ] ℝ := fun y ↦ p n.val x (π_n_x w₀) y •
    ((fderiv ℝ V_next (w₀, mdpTransition x (π_n_x w₀) y)).comp (ContinuousLinearMap.inl ℝ W _))
  have hG_d_int : Integrable G_d ν := by
    convert hF'd_int using 2; ext y; dsimp only [G_d, V_next]
    rw [hLu_d, (hasFDerivAt_const w₀ (π_n_x w₀)).fderiv, hLT_d]
  have hG_V_eq : ∀ y, G_V y = p n.val x (π_n_x w₀) y •
      (fderiv ℝ (fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w)
        (N - (n.val + 1)) (n.val + 1) (by omega) (mdpTransition x (π_param n w₀ x) y)) w₀) :=
    fun y ↦ by
      dsimp only [G_V]
      rw [(((hV_reg _ ⟨Metric.mem_ball_self zero_lt_one, trivial⟩).1.hasFDerivAt.comp (E := W) w₀
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) w₀ _)).fderiv).symm]; rfl
  have hG_V_int : Integrable G_V ν := by
    have hT_c : Continuous (fun y ↦ (w₀, mdpTransition x (π_n_x w₀) y)) :=
      continuous_const.prodMk (continuous_pi fun i ↦ Fin.lastCases
        (motive := fun i ↦ Continuous fun y ↦ mdpTransition x (π_n_x w₀) y i)
        (by simp only [mdpTransition_last]; exact continuous_const.prodMk continuous_id)
        (fun j ↦ by simp only [mdpTransition_castSucc]; exact continuous_const) i)
    have hfV_c : Continuous (fun y ↦ (fderiv ℝ V_next (w₀, mdpTransition x (π_n_x w₀) y)).comp
        (ContinuousLinearMap.inl ℝ W (ExperimentHistory D Y (n.val + 1)))) :=
      ((ContinuousLinearMap.compL ℝ W (W × ExperimentHistory D Y (n.val + 1)) ℝ).flip
        (ContinuousLinearMap.inl ℝ W _)).continuous.comp (continuous_iff_continuousAt.mpr fun y ↦
          (hV_reg _ ⟨Metric.mem_ball_self zero_lt_one, trivial⟩).2.1.comp hT_c.continuousAt)
    refine ((hr.hp_int n.val x (π_n_x w₀)).const_mul C_next).mono'
      (((hr.hp_meas n.val).comp (measurable_const.prodMk (measurable_const.prodMk
        measurable_id))).aestronglyMeasurable.smul hfV_c.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr.hp_nn n.val _ _ y)]
        exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (hV_reg _ ⟨Metric.mem_ball_self zero_lt_one, trivial⟩).2.2
            (ContinuousLinearMap.norm_inl_le_one ℝ W _) (norm_nonneg _) hC_next_nn).trans_eq
            (mul_one _))) (hr.hp_nn n.val _ _ y)).trans_eq (mul_comm _ _))
  have hcomp_int : Integrable (fun y ↦ (G_d y).comp L_π0) ν :=
    ((ContinuousLinearMap.compL ℝ W D ℝ).flip L_π0).integrable_comp hG_d_int
  have h_comm : ∫ y, (G_d y).comp L_π0 ∂ν = (∫ y, G_d y ∂ν).comp L_π0 := by
    ext v
    rw [ContinuousLinearMap.integral_apply hcomp_int v, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.integral_apply hG_d_int (L_π0 v)]; rfl
  have h_lhs : fderiv ℝ (fun w ↦ mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w) n x
      (π_param n w x)) w₀ = ∫ y, (G_d y).comp L_π0 + G_V y ∂ν := by
    have hfd_w' : fderiv ℝ _ w₀ = _ := hQ_w_eq ▸ hfd_w.fderiv
    rw [hfd_w']; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [V_next]; rw [hLT_w, hLu_w]; ext v
    simp [G_d, G_V, ContinuousLinearMap.comp_assoc]; ring
  have h_rhs : fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x) (π_param n w₀ x) = ∫ y, G_d y ∂ν := by
    have hfd_d' : fderiv ℝ _ (π_param n w₀ x) = _ := hQ_d_eq ▸ hfd_d.fderiv
    rw [hfd_d']; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [G_d, V_next]; rw [hLu_d, (hasFDerivAt_const w₀ (π_n_x w₀)).fderiv, hLT_d]
  rw [h_lhs, h_rhs, integral_add hcomp_int hG_V_int, h_comm]; simp_rw [hG_V_eq]; rfl

private lemma fderiv_mdpQFunction_joint_reg {W D Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    {N : ℕ} {ν : Measure Y} [SigmaFinite ν]
    {p g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    {gTerm : ExperimentHistory D Y N → ℝ} {π_param : ∀ n : Fin N, W → StagePolicy D Y n.val}
    {w₀ : W} (hr : DpgReg N ν p g gTerm π_param w₀) (n : Fin N) :
    Continuous (fun q : ExperimentHistory D Y n.val × D ↦
      fderiv ℝ (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n q.1) q.2) ∧
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ (x : ExperimentHistory D Y n.val) (d : D),
      DifferentiableAt ℝ
        (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x) d ∧
      ContinuousAt (fderiv ℝ
        (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x)) d ∧
      ‖fderiv ℝ (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x) d‖ ≤ C_Q := by
  obtain ⟨hV_bdd, C_next, hC_next_nn, hV_reg⟩ := mdpValueAux_unified_reg hr (N - (n.val + 1))
    (n.val + 1) (by omega)
  let V_next : W × ExperimentHistory D Y (n.val + 1) → ℝ := fun q ↦
    mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param q.1) (N - (n.val + 1)) (n.val + 1)
      (by omega) q.2
  let Qjoint : ExperimentHistory D Y n.val × D → ℝ := fun q ↦
    ∫ y, (g n.val q.1 q.2 y + V_next (w₀, mdpTransition q.1 q.2 y)) * p n.val q.1 q.2 y ∂ν
  have hMV_nn : 0 ≤ (((N - (n.val + 1) : ℕ) : ℝ) + 1) * max hr.B 0 :=
    mul_nonneg (by positivity) (le_max_right hr.B 0)
  have hstep := bellman_step_parametric_reg hr n.val hMV_nn hV_bdd hC_next_nn hV_reg
    (s := Set.univ) isOpen_univ
    (w_fn := fun _ : ExperimentHistory D Y n.val × D ↦ w₀) (K_w := 0) le_rfl contDiff_const
    (fun _ _ ↦ Metric.mem_ball_self zero_lt_one)
    (fun q _ ↦ by rw [(hasFDerivAt_const w₀ q).fderiv]; simp only [norm_zero, le_rfl])
    (u_fn := id) (K_u := 1) zero_le_one contDiff_id
    (fun q _ ↦ by rw [(hasFDerivAt_id q).fderiv]; exact ContinuousLinearMap.norm_id_le)
  have hQ_eq : ∀ x d, mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x d =
      Qjoint (x, d) := fun x d ↦ by rw [mdpQFunction_def]
  have hfd_eq : (fun q : ExperimentHistory D Y n.val × D ↦
      fderiv ℝ (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n q.1) q.2) =
      fun q ↦ fderiv ℝ (fun d ↦ Qjoint (q.1, d)) q.2 :=
    funext fun q ↦ by simp_rw [funext (hQ_eq q.1)]
  have hcont_joint : Continuous (fun q : ExperimentHistory D Y n.val × D ↦
      fderiv ℝ (fun d ↦ Qjoint (q.1, d)) q.2) :=
    continuous_fderiv_comp_snd fun q ↦
      ⟨(hstep.2 q trivial).1.differentiableAt, (hstep.2 q trivial).2.1⟩
  let C_Q := (max hr.B 0 + (((N - (n.val + 1) : ℕ) : ℝ) + 1) * max hr.B 0) * 1 * max hr.M_p 0 +
    (max hr.B_g 0 * 1 + C_next * 1)
  refine ⟨hfd_eq ▸ hcont_joint, C_Q, by positivity, fun x d ↦ ?_⟩
  have hQ_x : mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x =
      fun d' ↦ Qjoint (x, d') := funext (hQ_eq x)
  have hfd_at : HasFDerivAt (fun d' ↦ Qjoint (x, d'))
      ((fderiv ℝ Qjoint (x, d)).comp (ContinuousLinearMap.inr ℝ _ D)) d :=
    (hstep.2 (x, d) trivial).1.differentiableAt.hasFDerivAt.comp (E := D) d
      (hasFDerivAt_prodMk_right x d)
  have hcont_at : ContinuousAt (fderiv ℝ (fun d' ↦ Qjoint (x, d'))) d :=
    (hcont_joint.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hnorm_at : ‖fderiv ℝ (fun d' ↦ Qjoint (x, d')) d‖ ≤ C_Q := by
    rw [hfd_at.fderiv]
    have hnb : ‖fderiv ℝ Qjoint (x, d)‖ ≤ C_Q := by
      have hnb0 := (hstep.2 (x, d) trivial).2.2.2
      rw [max_eq_right zero_le_one] at hnb0
      exact (hstep.2 (x, d) trivial).1.fderiv ▸ hnb0
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hnb
      (ContinuousLinearMap.norm_inr_le_one ℝ (ExperimentHistory D Y n.val) D) (norm_nonneg _)
      (by positivity)).trans_eq (mul_one _))
  rw [hQ_x]; exact ⟨hfd_at.differentiableAt, hcont_at, hnorm_at⟩

private lemma fderiv_mdpValueAux_unroll {W D Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    {N : ℕ} {ν : Measure Y} [SigmaFinite ν]
    {p g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    {gTerm : ExperimentHistory D Y N → ℝ} {π_param : ∀ n : Fin N, W → StagePolicy D Y n.val}
    {w₀ : W} (hr : DpgReg N ν p g gTerm π_param w₀) :
    ∀ (rem n : ℕ) (hn : n + rem = N),
      let π₀ := unifiedParamPolicySeq π_param w₀
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ (x : ExperimentHistory D Y n) (y_rem : Fin rem → Y),
          ‖∑ j : Fin rem,
              let x_j := suffixHistory π₀ rem n (le_of_eq hn) x y_rem j.val j.isLt.le
              let idx : Fin N := ⟨n + j.val, by omega⟩
              (fderiv ℝ (mdpQFunction ν p g gTerm π₀ idx x_j) (π_param idx w₀ x_j)).comp
                (fderiv ℝ (fun w ↦ π_param idx w x_j) w₀)‖ ≤ C) ∧
        (∀ (x : ExperimentHistory D Y n),
          StronglyMeasurable (fun y_rem : Fin rem → Y ↦
            ∑ j : Fin rem,
              let x_j := suffixHistory π₀ rem n (le_of_eq hn) x y_rem j.val j.isLt.le
              let idx : Fin N := ⟨n + j.val, by omega⟩
              (fderiv ℝ (mdpQFunction ν p g gTerm π₀ idx x_j) (π_param idx w₀ x_j)).comp
                (fderiv ℝ (fun w ↦ π_param idx w x_j) w₀))) ∧
        (∀ (x : ExperimentHistory D Y n),
          fderiv ℝ (fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w)
              rem n hn x) w₀ =
            ∫ y_rem, suffixDensityAux p π₀ rem n hn x y_rem •
              (∑ j : Fin rem,
                let x_j := suffixHistory π₀ rem n (le_of_eq hn) x y_rem j.val j.isLt.le
                let idx : Fin N := ⟨n + j.val, by omega⟩
                (fderiv ℝ (mdpQFunction ν p g gTerm π₀ idx x_j) (π_param idx w₀ x_j)).comp
                  (fderiv ℝ (fun w ↦ π_param idx w x_j) w₀))
              ∂(Measure.pi fun _ : Fin rem ↦ ν))
  | 0, n, hn => by
      intro π₀
      refine ⟨0, le_rfl, fun _ _ ↦ by simp, fun _ ↦ stronglyMeasurable_const, fun x ↦ ?_⟩
      have hconst : (fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w) 0 n hn x) =
          Function.const W (gTerm fun i ↦ x (Fin.cast (by omega) i)) := funext fun w ↦ by
        rw [mdpValueAux_zero]; rfl
      rw [hconst, fderiv_const]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, integral_zero]; rfl
  | rem + 1, n, hn => by
      intro π₀
      let idx₀ : Fin N := ⟨n, by omega⟩
      obtain ⟨C_ih, _, hih_bdd, hih_sm, hih_eq⟩ := fderiv_mdpValueAux_unroll hr rem (n + 1)
        (by omega)
      obtain ⟨_, C_V, hCV_nn, hV_reg⟩ := mdpValueAux_unified_reg hr rem (n + 1) (by omega)
      obtain ⟨_, C_Q, hCQ_nn, hQ0_bdd⟩ := fderiv_mdpQFunction_joint_reg hr idx₀
      have hπ_meas : ∀ k : Fin N, Measurable (π₀ k) := fun k ↦ by
        have hk : π₀ k = fun x ↦ π_param k w₀ x :=
          funext fun x ↦ unifiedParamPolicySeq_apply _ _ _ _
        rw [hk]
        exact ((hr.hπ_cd k).continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hsd_props := fun x y₀ ↦ suffixDensityAux_props ν hr.hp_meas hr.hp_nn hr.hp_int
        hr.hp_norm hπ_meas rem (n + 1) (by omega) (mdpTransition x (π₀ idx₀ x) y₀)
      let term0 : ExperimentHistory D Y n → W →L[ℝ] ℝ := fun x ↦
        (fderiv ℝ (mdpQFunction ν p g gTerm π₀ idx₀ x) (π_param idx₀ w₀ x)).comp
          (fderiv ℝ (fun w ↦ π_param idx₀ w x) w₀)
      let tailSum : ExperimentHistory D Y (n + 1) → (Fin rem → Y) → W →L[ℝ] ℝ := fun x' y_tail ↦
        ∑ j : Fin rem,
          let x_j := suffixHistory π₀ rem (n + 1) (by omega) x' y_tail j.val j.isLt.le
          let idx : Fin N := ⟨(n + 1) + j.val, by omega⟩
          (fderiv ℝ (mdpQFunction ν p g gTerm π₀ idx x_j) (π_param idx w₀ x_j)).comp
            (fderiv ℝ (fun w ↦ π_param idx w x_j) w₀)
      let fullSum : ExperimentHistory D Y n → (Fin (rem + 1) → Y) → W →L[ℝ] ℝ := fun x y_rem ↦
        ∑ j : Fin (rem + 1),
          let x_j := suffixHistory π₀ (rem + 1) n (le_of_eq hn) x y_rem j.val j.isLt.le
          let idx : Fin N := ⟨n + j.val, by omega⟩
          (fderiv ℝ (mdpQFunction ν p g gTerm π₀ idx x_j) (π_param idx w₀ x_j)).comp
            (fderiv ℝ (fun w ↦ π_param idx w x_j) w₀)
      have hsplit : ∀ (x : ExperimentHistory D Y n) (y_rem : Fin (rem + 1) → Y),
          fullSum x y_rem =
            term0 x + tailSum (mdpTransition x (π₀ idx₀ x) (y_rem 0)) (Fin.tail y_rem) := by
        intro x y_rem; dsimp only [fullSum]; rw [Fin.sum_univ_succ]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hgen : ∀ (m : ℕ) (hm : m < N) (hm' : m = n + 1 + j.val)
            (z : ExperimentHistory D Y (n + 1 + j.val)),
            (fderiv ℝ (mdpQFunction ν p g gTerm π₀ ⟨m, hm⟩ (castHistory hm'.symm z))
                (π_param ⟨m, hm⟩ w₀ (castHistory hm'.symm z))).comp
              (fderiv ℝ (fun w ↦ π_param ⟨m, hm⟩ w (castHistory hm'.symm z)) w₀) =
            (fderiv ℝ (mdpQFunction ν p g gTerm π₀ ⟨(n + 1) + j.val, by omega⟩ z)
                (π_param ⟨(n + 1) + j.val, by omega⟩ w₀ z)).comp
              (fderiv ℝ (fun w ↦ π_param ⟨(n + 1) + j.val, by omega⟩ w z) w₀) :=
          fun _ _ hm' _ ↦ by subst hm'; rfl
        dsimp only [tailSum]; simp only [Fin.val_succ, suffixHistory_succ]
        exact hgen (n + (j.val + 1)) (by omega) (by omega) _
      let L_π0_bdd := max hr.L_π 0
      have hterm0_bdd : ∀ x, ‖term0 x‖ ≤ C_Q * L_π0_bdd := fun x ↦ by
        have hπ_norm : ‖fderiv ℝ (fun w ↦ π_param idx₀ w x) w₀‖ ≤ L_π0_bdd := by
          have hcomp := (((hr.hπ_cd idx₀).differentiable_one (w₀, x)).hasFDerivAt.comp (E := W)
            w₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) w₀ x)).fderiv
          change fderiv ℝ (fun w ↦ π_param idx₀ w x) w₀ = _ at hcomp; rw [hcomp]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
            ((hr.hπ'_bdd idx₀ w₀ (Metric.mem_ball_self zero_lt_one) x).trans (le_max_left _ _))
            (ContinuousLinearMap.norm_inl_le_one ℝ W _) (norm_nonneg _)
            (le_max_right _ _)).trans_eq (mul_one _))
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hQ0_bdd x _).2.2 hπ_norm (norm_nonneg _) hCQ_nn)
      have hfull_bdd : ∀ x y_rem, ‖fullSum x y_rem‖ ≤ C_Q * L_π0_bdd + C_ih := fun x y_rem ↦ by
        rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (hterm0_bdd x) (hih_bdd _ _))
      have htail_joint_sm : StronglyMeasurable
          (fun q : ExperimentHistory D Y (n + 1) × (Fin rem → Y) ↦ tailSum q.1 q.2) := by
        have hsum_fn : (fun q : ExperimentHistory D Y (n + 1) × (Fin rem → Y) ↦ tailSum q.1 q.2) =
            ∑ j : Fin rem, fun q : ExperimentHistory D Y (n + 1) × (Fin rem → Y) ↦
              let x_j := suffixHistory π₀ rem (n + 1) (by omega) q.1 q.2 j.val j.isLt.le
              let idx : Fin N := ⟨(n + 1) + j.val, by omega⟩
              (fderiv ℝ (mdpQFunction ν p g gTerm π₀ idx x_j) (π_param idx w₀ x_j)).comp
                (fderiv ℝ (fun w ↦ π_param idx w x_j) w₀) :=
          funext fun q ↦ by simp only [tailSum, Finset.sum_apply]
        rw [hsum_fn]; refine Finset.stronglyMeasurable_sum _ fun j _ ↦ ?_
        let idx : Fin N := ⟨(n + 1) + j.val, by omega⟩
        have hQ_cont := (fderiv_mdpQFunction_joint_reg hr idx).1
        have hπ_cont : Continuous (fun x' : ExperimentHistory D Y idx.val ↦
            (fderiv ℝ (fun q : W × ExperimentHistory D Y idx.val ↦ π_param idx q.1 q.2)
              (w₀, x')).comp (ContinuousLinearMap.inl ℝ W (ExperimentHistory D Y idx.val))) :=
          ((ContinuousLinearMap.compL ℝ W (W × ExperimentHistory D Y idx.val) D).flip
            (ContinuousLinearMap.inl ℝ W _)).continuous.comp
            (((hr.hπ_cd idx).continuous_fderiv one_ne_zero).comp
              (continuous_const.prodMk continuous_id))
        have hπ_eq : ∀ x', fderiv ℝ (fun w ↦ π_param idx w x') w₀ =
            (fderiv ℝ (fun q : W × ExperimentHistory D Y idx.val ↦ π_param idx q.1 q.2)
              (w₀, x')).comp (ContinuousLinearMap.inl ℝ W (ExperimentHistory D Y idx.val)) :=
          fun x' ↦ by
            have hd := ((hr.hπ_cd idx).differentiable_one (w₀, x')).hasFDerivAt.comp (E := W) w₀
              (hasFDerivAt_prodMk_left (𝕜 := ℝ) w₀ x')
            exact hd.fderiv
        have hcomp_cont : Continuous (fun x' : ExperimentHistory D Y idx.val ↦
            (fderiv ℝ (mdpQFunction ν p g gTerm π₀ idx x') (π_param idx w₀ x')).comp
              (fderiv ℝ (fun w ↦ π_param idx w x') w₀)) := by
          simp_rw [hπ_eq]
          exact (ContinuousLinearMap.compL ℝ W D ℝ).continuous₂.comp
            ((hQ_cont.comp (continuous_id.prodMk
              ((hr.hπ_cd idx).continuous.comp (continuous_const.prodMk continuous_id)))).prodMk
              hπ_cont)
        exact hcomp_cont.stronglyMeasurable.comp_measurable
          (measurable_suffixHistory hπ_meas rem (n + 1) (by omega) j.val j.isLt.le)
      refine ⟨C_Q * L_π0_bdd + C_ih, by positivity, hfull_bdd, fun x ↦ ?_, fun x ↦ ?_⟩
      · have hx_m : Measurable (fun y_rem : Fin (rem + 1) → Y ↦
            (mdpTransition x (π₀ idx₀ x) (y_rem 0), Fin.tail y_rem)) :=
          (measurable_mdpTransition.comp (measurable_const.prodMk (measurable_const.prodMk
            (measurable_pi_apply 0)))).prodMk
            (Measurable.of_eval fun j : Fin rem ↦ measurable_pi_apply j.succ)
        have heq_f : (fun y_rem : Fin (rem + 1) → Y ↦
            ∑ j : Fin (rem + 1),
              let x_j := suffixHistory π₀ (rem + 1) n (le_of_eq hn) x y_rem j.val j.isLt.le
              let idx : Fin N := ⟨n + j.val, by omega⟩
              (fderiv ℝ (mdpQFunction ν p g gTerm π₀ idx x_j) (π_param idx w₀ x_j)).comp
                (fderiv ℝ (fun w ↦ π_param idx w x_j) w₀)) = fun y_rem ↦
            term0 x + tailSum (mdpTransition x (π₀ idx₀ x) (y_rem 0)) (Fin.tail y_rem) :=
          funext (hsplit x)
        rw [heq_f]; exact stronglyMeasurable_const.add (htail_joint_sm.comp_measurable hx_m)
      · have hV_eq : (fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w)
            (rem + 1) n hn x) = fun w ↦ mdpQFunction ν p g gTerm
            (unifiedParamPolicySeq π_param w) idx₀ x (π_param idx₀ w x) := funext fun w ↦ by
          rw [mdpValueAux_succ_eq_mdpQFunction]; simp [idx₀]
        rw [hV_eq, mdpValueAux_unified_chain hr idx₀ x]
        have hx_m : Measurable (fun q : Y × (Fin rem → Y) ↦
            (mdpTransition x (π₀ idx₀ x) q.1, q.2)) :=
          (measurable_mdpTransition.comp (measurable_const.prodMk (measurable_const.prodMk
            measurable_fst))).prodMk measurable_snd
        have hfub := integral_pi_succ_mul_density ν (p₀ := p n x (π₀ idx₀ x))
          ((hr.hp_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (hr.hp_nn n x (π₀ idx₀ x)) (hr.hp_int n x (π₀ idx₀ x))
          (P := fun y₀ w ↦
            suffixDensityAux p π₀ rem (n + 1) (by omega) (mdpTransition x (π₀ idx₀ x) y₀) w)
          ((measurable_suffixDensityAux hr.hp_meas hπ_meas rem (n + 1) (by omega)).comp hx_m)
          (fun y₀ w ↦ (hsd_props x y₀).1 w) (fun y₀ ↦ (hsd_props x y₀).2.1)
          (fun y₀ ↦ (hsd_props x y₀).2.2)
          (R := fun y₀ w ↦ term0 x + tailSum (mdpTransition x (π₀ idx₀ x) y₀) w)
          (stronglyMeasurable_const.add (htail_joint_sm.comp_measurable hx_m))
          (C := C_Q * L_π0_bdd + C_ih) (fun y₀ w ↦ by
            have hcons := hfull_bdd x (Fin.cons y₀ w)
            rw [hsplit] at hcons; simpa only [Fin.cons_zero, Fin.tail_cons] using hcons)
        have hcomm : (fun y_rem : Fin (rem + 1) → Y ↦
            suffixDensityAux p π₀ (rem + 1) n hn x y_rem • fullSum x y_rem) =
            fun y_rem ↦ (p n x (π₀ idx₀ x) (y_rem 0) * suffixDensityAux p π₀ rem (n + 1) (by omega)
              (mdpTransition x (π₀ idx₀ x) (y_rem 0)) (Fin.tail y_rem)) •
              (term0 x + tailSum (mdpTransition x (π₀ idx₀ x) (y_rem 0)) (Fin.tail y_rem)) :=
          funext fun y_rem ↦ by rw [suffixDensityAux_succ, ← hsplit x y_rem]
        dsimp only at hfub
        change _ = ∫ y_rem, suffixDensityAux p π₀ (rem + 1) n hn x y_rem • fullSum x y_rem ∂_
        rw [hcomm, hfub.2]
        have hinner : ∀ y₀ : Y,
            (∫ w, suffixDensityAux p π₀ rem (n + 1) (by omega) (mdpTransition x (π₀ idx₀ x) y₀) w •
                (term0 x + tailSum (mdpTransition x (π₀ idx₀ x) y₀) w)
                ∂(Measure.pi fun _ : Fin rem ↦ ν)) =
              term0 x + fderiv ℝ (fun w ↦ mdpValueAux ν p g gTerm
                (unifiedParamPolicySeq π_param w) rem (n + 1) (by omega)
                (mdpTransition x (π₀ idx₀ x) y₀)) w₀ := fun y₀ ↦ by
          have hP_sm : StronglyMeasurable (fun w : Fin rem → Y ↦
              suffixDensityAux p π₀ rem (n + 1) (by omega) (mdpTransition x (π₀ idx₀ x) y₀) w) :=
            ((measurable_suffixDensityAux hr.hp_meas hπ_meas rem (n + 1) (by omega)).comp
              (measurable_const.prodMk measurable_id)).stronglyMeasurable
          have h1 := (hsd_props x y₀).2.1.smul_const (term0 x)
          have h2 : Integrable (fun w ↦ suffixDensityAux p π₀ rem (n + 1) (by omega)
              (mdpTransition x (π₀ idx₀ x) y₀) w • tailSum (mdpTransition x (π₀ idx₀ x) y₀) w)
              (Measure.pi fun _ : Fin rem ↦ ν) := by
            refine ((hsd_props x y₀).2.1.const_mul C_ih).mono'
              (hP_sm.smul (hih_sm (mdpTransition x (π₀ idx₀ x) y₀))).aestronglyMeasurable
              (ae_of_all _ fun w ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((hsd_props x y₀).1 w), mul_comm]
            exact mul_le_mul_of_nonneg_right (hih_bdd _ w) ((hsd_props x y₀).1 w)
          have hpt : (fun w ↦ suffixDensityAux p π₀ rem (n + 1) (by omega)
              (mdpTransition x (π₀ idx₀ x) y₀) w • (term0 x +
                tailSum (mdpTransition x (π₀ idx₀ x) y₀) w)) = fun w ↦
              suffixDensityAux p π₀ rem (n + 1) (by omega) (mdpTransition x (π₀ idx₀ x) y₀) w •
                term0 x + suffixDensityAux p π₀ rem (n + 1) (by omega)
                (mdpTransition x (π₀ idx₀ x) y₀) w • tailSum (mdpTransition x (π₀ idx₀ x) y₀) w :=
            funext fun w ↦ smul_add _ _ _
          rw [hpt, integral_add h1 h2, integral_smul_const, (hsd_props x y₀).2.2, one_smul,
            ← hih_eq]
        simp_rw [hinner]
        have hp_sm0 : StronglyMeasurable (p n x (π₀ idx₀ x)) :=
          ((hr.hp_meas n).comp (measurable_const.prodMk (measurable_const.prodMk
            measurable_id))).stronglyMeasurable
        have hp_int0 := (hr.hp_int n x (π₀ idx₀ x)).smul_const (term0 x)
        have hp_intV : Integrable (fun y₀ ↦ p n x (π₀ idx₀ x) y₀ •
            fderiv ℝ (fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w)
              rem (n + 1) (by omega) (mdpTransition x (π₀ idx₀ x) y₀)) w₀) ν := by
          have hV_eq_deriv : ∀ y₀, fderiv ℝ (fun w ↦ mdpValueAux ν p g gTerm
              (unifiedParamPolicySeq π_param w) rem (n + 1) (by omega)
              (mdpTransition x (π₀ idx₀ x) y₀)) w₀ =
              (fderiv ℝ (fun q : W × ExperimentHistory D Y (n + 1) ↦
                mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param q.1) rem (n + 1) (by omega)
                  q.2) (w₀, mdpTransition x (π₀ idx₀ x) y₀)).comp
                (ContinuousLinearMap.inl ℝ W _) := fun y₀ ↦
            ((hV_reg _ ⟨Metric.mem_ball_self zero_lt_one, trivial⟩).1.hasFDerivAt.comp (E := W) w₀
              (hasFDerivAt_prodMk_left (𝕜 := ℝ) w₀ _)).fderiv
          have hT_c : Continuous (fun y₀ ↦ (w₀, mdpTransition x (π₀ idx₀ x) y₀)) :=
            continuous_const.prodMk (continuous_pi fun i ↦ Fin.lastCases
              (motive := fun i ↦ Continuous fun y ↦ mdpTransition x (π₀ idx₀ x) y i)
              (by simp only [mdpTransition_last]; exact continuous_const.prodMk continuous_id)
              (fun j ↦ by simp only [mdpTransition_castSucc]; exact continuous_const) i)
          have hfV_c : Continuous (fun y₀ ↦ fderiv ℝ (fun w ↦ mdpValueAux ν p g gTerm
              (unifiedParamPolicySeq π_param w) rem (n + 1) (by omega)
              (mdpTransition x (π₀ idx₀ x) y₀)) w₀) := by
            simp_rw [hV_eq_deriv]
            exact ((ContinuousLinearMap.compL ℝ W (W × ExperimentHistory D Y (n + 1)) ℝ).flip
              (ContinuousLinearMap.inl ℝ W _)).continuous.comp
              (continuous_iff_continuousAt.mpr fun y₀ ↦
                (hV_reg _ ⟨Metric.mem_ball_self zero_lt_one, trivial⟩).2.1.comp hT_c.continuousAt)
          refine ((hr.hp_int n x (π₀ idx₀ x)).const_mul C_V).mono'
            (hp_sm0.smul hfV_c.stronglyMeasurable).aestronglyMeasurable (ae_of_all _ fun y₀ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr.hp_nn n _ _ y₀), hV_eq_deriv,
            mul_comm]
          exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul (hV_reg _ ⟨Metric.mem_ball_self zero_lt_one, trivial⟩).2.2
              (ContinuousLinearMap.norm_inl_le_one ℝ W _) (norm_nonneg _) hCV_nn).trans_eq
              (mul_one _))) (hr.hp_nn n _ _ y₀)
        have hpt2 : (fun y₀ ↦ p n x (π₀ idx₀ x) y₀ • (term0 x +
            fderiv ℝ (fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w)
              rem (n + 1) (by omega) (mdpTransition x (π₀ idx₀ x) y₀)) w₀)) =
            fun y₀ ↦ p n x (π₀ idx₀ x) y₀ • term0 x + p n x (π₀ idx₀ x) y₀ •
              fderiv ℝ (fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w)
                rem (n + 1) (by omega) (mdpTransition x (π₀ idx₀ x) y₀)) w₀ :=
          funext fun y₀ ↦ smul_add _ _ _
        simp_rw [hpt2]
        rw [integral_add hp_int0 hp_intV, integral_smul_const, hr.hp_norm n, one_smul]
        simp only [term0, idx₀]
        have hπ₀_pt : π₀ ⟨n, by omega⟩ x = π_param ⟨n, by omega⟩ w₀ x :=
          unifiedParamPolicySeq_apply _ _ _ _
        have hV_congr : ∀ y₀ : Y,
            (fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w) (N - (n + 1))
              (n + 1) (by omega) (mdpTransition x (π_param ⟨n, by omega⟩ w₀ x) y₀)) =
            fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w) rem (n + 1)
              (by omega) (mdpTransition x (π₀ ⟨n, by omega⟩ x) y₀) := fun y₀ ↦ funext fun w ↦ by
          rw [hπ₀_pt, mdpValueAux_congr_rem (rem₁ := N - (n + 1)) (rem₂ := rem) ν p g gTerm
            (unifiedParamPolicySeq π_param w) (by omega) (by omega)]
        simp_rw [hV_congr]
        change (fderiv ℝ (mdpQFunction ν p g gTerm π₀ ⟨n, by omega⟩ x)
            (π_param ⟨n, by omega⟩ w₀ x)).comp (fderiv ℝ (fun w ↦ π_param ⟨n, by omega⟩ w x) w₀) +
          ∫ y₀, p n x (π_param ⟨n, by omega⟩ w₀ x) y₀ •
            fderiv ℝ (fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w)
              rem (n + 1) (by omega) (mdpTransition x (π₀ ⟨n, by omega⟩ x) y₀)) w₀ ∂ν = _
        simp_rw [← hπ₀_pt]

end DpgPrivate

/-- **Differentiability and bounded derivative of `mdpQFunction` in design vector `d`**: under
smoothness of `p`, `g`, `gTerm`, and `π_param`, the stage-`n` action-value Q-function
$d \mapsto Q_n^{\pi_{\mathbf{w}_0}}(\mathbf{x}_n, d)$ is Fréchet differentiable everywhere on $D$
with uniformly bounded derivative norm. -/
theorem differentiableAt_mdpQFunction_design {W D Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    {N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    (hp_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory D Y k × D ↦ p k u.1 u.2 y))
    (hp'_meas : ∀ k (u : ExperimentHistory D Y k × D),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦
        p k z.1 z.2 y) u) ν)
    (hp_loc : ∀ k (u₀ : ExperimentHistory D Y k × D), ∃ δ > 0, ∃ Φ : Y → ℝ,
      Integrable Φ ν ∧ ∀ u ∈ Metric.ball u₀ δ, ∀ y,
        ‖fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦ p k z.1 z.2 y) u‖ ≤ Φ y)
    {M_p : ℝ} (hp_score_bdd : ∀ k x d,
      ∫ y, ‖fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦ p k z.1 z.2 y) (x, d)‖ ∂ν ≤ M_p)
    {g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hg_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ g k q.1 q.2.1 q.2.2)
    (hg_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory D Y k × D ↦ g k u.1 u.2 y))
    (hg'_meas : ∀ k (u : ExperimentHistory D Y k × D),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦
        g k z.1 z.2 y) u) ν)
    {gTerm : ExperimentHistory D Y N → ℝ} (hgTerm_cd : ContDiff ℝ 1 gTerm)
    {B B_g L_π : ℝ} (hg_bdd : ∀ k x d y, |g k x d y| ≤ B)
    (hgTerm_bdd : ∀ xN, |gTerm xN| ≤ B)
    (hg'_bdd : ∀ k u y,
      ‖fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦ g k z.1 z.2 y) u‖ ≤ B_g)
    (hgTerm'_bdd : ∀ xN, ‖fderiv ℝ gTerm xN‖ ≤ B_g)
    {π_param : ∀ n : Fin N, W → StagePolicy D Y n.val}
    (hπ_cd : ∀ k : Fin N,
      ContDiff ℝ 1 (fun q : W × ExperimentHistory D Y k.val ↦ π_param k q.1 q.2))
    (w₀ : W) (hπ'_bdd : ∀ (k : Fin N), ∀ w ∈ Metric.ball w₀ 1, ∀ x,
      ‖fderiv ℝ (fun q : W × ExperimentHistory D Y k.val ↦ π_param k q.1 q.2) (w, x)‖ ≤ L_π) :
    ∀ n : Fin N, ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ (x : ExperimentHistory D Y n.val) (d : D),
      DifferentiableAt ℝ
        (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x) d ∧
      ContinuousAt (fderiv ℝ
        (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x)) d ∧
      ‖fderiv ℝ (mdpQFunction ν p g gTerm (unifiedParamPolicySeq π_param w₀) n x) d‖ ≤ C_Q :=
  fun n ↦ (fderiv_mdpQFunction_joint_reg ⟨M_p, B, B_g, L_π, hp_meas, hp_nn, hp_int, hp_norm,
    hp_cd, hp'_meas, hp_loc, hp_score_bdd, hg_meas, hg_cd, hg'_meas, hgTerm_cd, hg_bdd,
    hgTerm_bdd, hg'_bdd, hgTerm'_bdd, hπ_cd, hπ'_bdd⟩ n).2

private lemma trajDensity_eq_suffixDensityAux {D Y : Type*} {N : ℕ}
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (π : PolicySeq D Y N) :
    trajDensity p π = suffixDensityAux p π N 0 (Nat.zero_add N) (emptyHistory D Y) := by
  ext y_seq
  have h := (suffixAux_eq_rollout p (fun _ _ _ _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) π y_seq N 0
    (Nat.zero_add N)).2
  have hfilt : Finset.univ.filter (fun k : Fin N ↦ 0 ≤ k.val) = Finset.univ := by ext k; simp
  have hy : (fun j : Fin N ↦ y_seq ⟨0 + j.val, by omega⟩) = y_seq := by ext j; simp
  rw [rolloutHistory_zero, hy, hfilt] at h
  rw [trajDensity_def, h]

/-- Nonnegativity of `trajDensity p π y_seq` whenever all stage transition densities are
nonnegative. -/
theorem trajDensity_nonneg {D Y : Type*} {N : ℕ}
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (π : PolicySeq D Y N) (y_seq : Fin N → Y) :
    0 ≤ trajDensity p π y_seq := by
  rw [trajDensity_def]
  exact Finset.prod_nonneg fun n _ ↦ hp_nn _ _ _ _

/-- Measurability of `trajDensity p π` over `Fin N → Y`. -/
theorem measurable_trajDensity {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y] {N : ℕ}
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) :
    Measurable (trajDensity p π) := by
  rw [trajDensity_eq_suffixDensityAux]
  exact (measurable_suffixDensityAux hp_meas hπ_meas N 0 (Nat.zero_add N)).comp
    (measurable_const.prodMk measurable_id)

/-- Integrability of `trajDensity p π` over `Measure.pi (fun _ : Fin N ↦ ν)`. -/
theorem integrable_trajDensity {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y] {N : ℕ}
    (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) :
    Integrable (trajDensity p π) (Measure.pi fun _ : Fin N ↦ ν) := by
  rw [trajDensity_eq_suffixDensityAux]
  exact (suffixDensityAux_props ν hp_meas hp_nn hp_int hp_norm hπ_meas N 0 (Nat.zero_add N)
    (emptyHistory D Y)).2.1

/-- Unit normalization of `trajDensity p π` over `Measure.pi (fun _ : Fin N ↦ ν)`. -/
theorem integral_trajDensity_eq_one {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y] {N : ℕ}
    (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) :
    ∫ y_seq, trajDensity p π y_seq ∂(Measure.pi fun _ : Fin N ↦ ν) = 1 := by
  rw [trajDensity_eq_suffixDensityAux]
  exact (suffixDensityAux_props ν hp_meas hp_nn hp_int hp_norm hπ_meas N 0 (Nat.zero_add N)
    (emptyHistory D Y)).2.2

private lemma castHistory_rolloutHistory {D Y : Type*} {N m k : ℕ} (π : PolicySeq D Y N)
    (y_seq : Fin N → Y) (hmk : m = k) (hm : m ≤ N) (hk : k ≤ N) :
    castHistory hmk (rolloutHistory π y_seq m hm) = rolloutHistory π y_seq k hk := by
  subst hmk; rfl

private lemma dpg_term_cast {W D Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasurableSpace Y]
    {N : ℕ} (ν : Measure Y)
    (p g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (gTerm : ExperimentHistory D Y N → ℝ) (π_param : ∀ n : Fin N, W → StagePolicy D Y n.val)
    (w₀ : W) {m k : ℕ} (hmk : m = k) (hm : m < N) (hk : k < N)
    (z_m : ExperimentHistory D Y m) (z_k : ExperimentHistory D Y k)
    (hz : castHistory hmk z_m = z_k) :
    let π₀ := unifiedParamPolicySeq π_param w₀
    (fderiv ℝ (mdpQFunction ν p g gTerm π₀ ⟨m, hm⟩ z_m) (π_param ⟨m, hm⟩ w₀ z_m)).comp
      (fderiv ℝ (fun w ↦ π_param ⟨m, hm⟩ w z_m) w₀) =
    (fderiv ℝ (mdpQFunction ν p g gTerm π₀ ⟨k, hk⟩ z_k) (π_param ⟨k, hk⟩ w₀ z_k)).comp
      (fderiv ℝ (fun w ↦ π_param ⟨k, hk⟩ w z_k) w₀) := by
  subst hmk
  have hz' : z_m = z_k := funext fun i ↦ by simpa [castHistory] using congrFun hz i
  subst hz'
  rfl

/-- **Finite-Horizon Deterministic Policy Gradient Theorem (`\eqref{eq: policy gradient}`, Banach
Fréchet form)**: for a unified parameterized policy family $\pi_{\mathbf{w}}$ satisfying $C^1$
smoothness, local score domination, and bounded stage/terminal rewards and derivatives, the
trajectory objective $U(\mathbf{w}) = \int p^{\pi_{\mathbf{w}}}(\mathbf{y}_{1:N})
R(\mathbf{y}_{1:N})\,d\nu^{\otimes N}$ is Fréchet differentiable at $\mathbf{w}_0$ with
$$D_{\mathbf{w}} U(\mathbf{w}_0) = \int p^{\pi_{\mathbf{w}_0}}(\mathbf{y}_{1:N})
\sum_{n=0}^{N-1} D_{\mathbf{d}_n} Q_n^{\pi_{\mathbf{w}_0}}(\mathbf{x}_n, \mathbf{d}_n)
\circ D_{\mathbf{w}} \pi_n(\mathbf{w}_0, \mathbf{x}_n) \, d\nu^{\otimes N}.$$ -/
theorem fderiv_mdpDensityObjective_unified {W D Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    {N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    (hp_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory D Y k × D ↦ p k u.1 u.2 y))
    (hp'_meas : ∀ k (u : ExperimentHistory D Y k × D),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦
        p k z.1 z.2 y) u) ν)
    (hp_loc : ∀ k (u₀ : ExperimentHistory D Y k × D), ∃ δ > 0, ∃ Φ : Y → ℝ,
      Integrable Φ ν ∧ ∀ u ∈ Metric.ball u₀ δ, ∀ y,
        ‖fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦ p k z.1 z.2 y) u‖ ≤ Φ y)
    {M_p : ℝ} (hp_score_bdd : ∀ k x d,
      ∫ y, ‖fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦ p k z.1 z.2 y) (x, d)‖ ∂ν ≤ M_p)
    {g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hg_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ g k q.1 q.2.1 q.2.2)
    (hg_cd : ∀ k y, ContDiff ℝ 1 (fun u : ExperimentHistory D Y k × D ↦ g k u.1 u.2 y))
    (hg'_meas : ∀ k (u : ExperimentHistory D Y k × D),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦
        g k z.1 z.2 y) u) ν)
    {gTerm : ExperimentHistory D Y N → ℝ} (hgTerm_cd : ContDiff ℝ 1 gTerm)
    {B B_g L_π : ℝ} (hg_bdd : ∀ k x d y, |g k x d y| ≤ B)
    (hgTerm_bdd : ∀ xN, |gTerm xN| ≤ B)
    (hg'_bdd : ∀ k u y,
      ‖fderiv ℝ (fun z : ExperimentHistory D Y k × D ↦ g k z.1 z.2 y) u‖ ≤ B_g)
    (hgTerm'_bdd : ∀ xN, ‖fderiv ℝ gTerm xN‖ ≤ B_g)
    {π_param : ∀ n : Fin N, W → StagePolicy D Y n.val}
    (hπ_cd : ∀ k : Fin N,
      ContDiff ℝ 1 (fun q : W × ExperimentHistory D Y k.val ↦ π_param k q.1 q.2))
    (w₀ : W) (hπ'_bdd : ∀ (k : Fin N), ∀ w ∈ Metric.ball w₀ 1, ∀ x,
      ‖fderiv ℝ (fun q : W × ExperimentHistory D Y k.val ↦ π_param k q.1 q.2) (w, x)‖ ≤ L_π) :
    let π₀ := unifiedParamPolicySeq π_param w₀
    DifferentiableAt ℝ (fun w ↦ mdpDensityObjective ν p g gTerm (unifiedParamPolicySeq π_param w))
        w₀ ∧
    Integrable (fun y_seq : Fin N → Y ↦ trajDensity p π₀ y_seq •
      (∑ n : Fin N,
        let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
        (fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)).comp
          (fderiv ℝ (fun w ↦ π_param n w x_n) w₀)))
      (Measure.pi fun _ : Fin N ↦ ν) ∧
    fderiv ℝ (fun w ↦ mdpDensityObjective ν p g gTerm (unifiedParamPolicySeq π_param w)) w₀ =
      ∫ y_seq, trajDensity p π₀ y_seq •
        (∑ n : Fin N,
          let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
          (fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)).comp
            (fderiv ℝ (fun w ↦ π_param n w x_n) w₀))
        ∂(Measure.pi fun _ : Fin N ↦ ν) := by
  intro π₀
  by_cases hN : 0 < N
  · let hr : DpgReg N ν p g gTerm π_param w₀ :=
      ⟨M_p, B, B_g, L_π, hp_meas, hp_nn, hp_int, hp_norm, hp_cd, hp'_meas, hp_loc,
        hp_score_bdd, hg_meas, hg_cd, hg'_meas, hgTerm_cd, hg_bdd, hgTerm_bdd, hg'_bdd,
        hgTerm'_bdd, hπ_cd, hπ'_bdd⟩
    have heq : (fun w ↦ mdpDensityObjective ν p g gTerm (unifiedParamPolicySeq π_param w)) =
        fun w ↦ mdpValueAux ν p g gTerm (unifiedParamPolicySeq π_param w) N 0 (Nat.zero_add N)
          (emptyHistory D Y) := funext fun w ↦ by
      have hπw_m : ∀ k : Fin N, Measurable (unifiedParamPolicySeq π_param w k) := fun k ↦ by
        have hk : unifiedParamPolicySeq π_param w k = fun x ↦ π_param k w x :=
          funext (unifiedParamPolicySeq_apply π_param w k)
        rw [hk]
        exact ((hπ_cd k).continuous.comp (continuous_const.prodMk continuous_id)).measurable
      rw [mdpDensityObjective_eq_mdpValueZero hN ν hp_meas hp_nn hp_int hp_norm hg_meas
        hgTerm_cd.continuous.measurable hg_bdd hgTerm_bdd hπw_m]
      have hN_succ : 0 + ((N - 1) + 1) = N := by omega
      rw [mdpValueAux_congr_rem ν p g gTerm _ (Nat.zero_add N) hN_succ,
        mdpValueAux_succ_eq_mdpQFunction ν p g gTerm _ hN_succ]
    obtain ⟨_, _, _, hV_reg0⟩ := mdpValueAux_unified_reg hr N 0 (Nat.zero_add N)
    have hV_diff := (hV_reg0 (w₀, emptyHistory D Y) ⟨Metric.mem_ball_self zero_lt_one, trivial⟩).1
    have hdiff : DifferentiableAt ℝ
        (fun w ↦ mdpDensityObjective ν p g gTerm (unifiedParamPolicySeq π_param w)) w₀ := by
      rw [heq]
      exact hV_diff.comp (E := W) w₀
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) w₀ (emptyHistory D Y)).differentiableAt
    obtain ⟨C, hC_nn, hbdd, hsm, hfd⟩ := fderiv_mdpValueAux_unroll hr N 0 (Nat.zero_add N)
    have hπ₀_m : ∀ k : Fin N, Measurable (π₀ k) := fun k ↦ by
      have hk : π₀ k = fun x ↦ π_param k w₀ x := funext (unifiedParamPolicySeq_apply π_param w₀ k)
      rw [hk]
      exact ((hπ_cd k).continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have hdens : ∀ y_seq : Fin N → Y,
        suffixDensityAux p π₀ N 0 (Nat.zero_add N) (emptyHistory D Y) y_seq =
          trajDensity p π₀ y_seq := fun y_seq ↦ by
      rw [trajDensity_eq_suffixDensityAux]
    have hsum_eq : ∀ y_seq : Fin N → Y,
        (∑ j : Fin N,
          let x_j := suffixHistory π₀ N 0 (le_of_eq (Nat.zero_add N)) (emptyHistory D Y) y_seq
            j.val j.isLt.le
          let idx : Fin N := ⟨0 + j.val, by omega⟩
          (fderiv ℝ (mdpQFunction ν p g gTerm π₀ idx x_j) (π_param idx w₀ x_j)).comp
            (fderiv ℝ (fun w ↦ π_param idx w x_j) w₀)) =
        ∑ n : Fin N,
          let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
          (fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)).comp
            (fderiv ℝ (fun w ↦ π_param n w x_n) w₀) := fun y_seq ↦ by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsuf := suffixHistory_eq_rolloutHistory π₀ y_seq N 0 (Nat.zero_add N) j.val j.isLt.le
      have hy : (fun i : Fin N ↦ y_seq ⟨0 + i.val, by omega⟩) = y_seq := by ext i; simp
      rw [rolloutHistory_zero, hy] at hsuf
      exact dpg_term_cast ν p g gTerm π_param w₀ (Nat.zero_add j.val)
        (by omega) j.isLt _ _ (by
          rw [hsuf]
          exact castHistory_rolloutHistory π₀ y_seq (Nat.zero_add j.val) (by omega) j.isLt.le)
    have hint : Integrable (fun y_seq : Fin N → Y ↦ trajDensity p π₀ y_seq •
        (∑ n : Fin N,
          let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
          (fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)).comp
            (fderiv ℝ (fun w ↦ π_param n w x_n) w₀))) (Measure.pi fun _ : Fin N ↦ ν) := by
      have hsm' : StronglyMeasurable (fun y_seq : Fin N → Y ↦
          ∑ n : Fin N,
            let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
            (fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)).comp
              (fderiv ℝ (fun w ↦ π_param n w x_n) w₀)) := by
        simpa only [← hsum_eq] using hsm (emptyHistory D Y)
      refine ((integrable_trajDensity ν hp_meas hp_nn hp_int hp_norm hπ₀_m).const_mul C).mono'
        ((measurable_trajDensity hp_meas hπ₀_m).stronglyMeasurable.smul hsm').aestronglyMeasurable
        (ae_of_all _ fun y_seq ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (trajDensity_nonneg hp_nn π₀ y_seq), mul_comm]
      have hnb := hbdd (emptyHistory D Y) y_seq
      rw [hsum_eq y_seq] at hnb
      exact mul_le_mul_of_nonneg_right hnb (trajDensity_nonneg hp_nn π₀ y_seq)
    refine ⟨hdiff, hint, ?_⟩
    rw [heq, hfd (emptyHistory D Y)]
    exact integral_congr_ae (ae_of_all _ fun y_seq ↦ by dsimp only; rw [hdens y_seq, hsum_eq y_seq])
  · have hN0 : N = 0 := by omega
    subst hN0
    have hconst : (fun w ↦ mdpDensityObjective ν p g gTerm (unifiedParamPolicySeq π_param w)) =
        fun _ ↦ ∫ _ : Fin 0 → Y, gTerm (emptyHistory D Y) * 1 ∂(Measure.pi fun _ : Fin 0 ↦ ν) :=
      funext fun w ↦ by
        rw [mdpDensityObjective_def]
        refine integral_congr_ae (ae_of_all _ fun y_seq ↦ ?_)
        dsimp only
        rw [episodeReturn_def, trajDensity_def, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
          Finset.prod_empty, rolloutHistory_zero]
    rw [hconst]
    have hsum0 : (fun y_seq : Fin 0 → Y ↦ trajDensity p π₀ y_seq •
        ∑ n : Fin 0,
          let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
          (fderiv ℝ (mdpQFunction ν p g gTerm π₀ n x_n) (π_param n w₀ x_n)).comp
            (fderiv ℝ (fun w ↦ π_param n w x_n) w₀)) = 0 := funext fun y_seq ↦ by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, Pi.zero_apply]
    rw [hsum0]
    refine ⟨differentiableAt_const _, integrable_zero _ _ _, ?_⟩
    rw [(hasFDerivAt_const (𝕜 := ℝ) _ w₀).fderiv]; simp

end DeterministicPolicyGradient

end Papers.arxiv_2601_05868
