module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14297.Trajectory

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Discounted Value Functions, Post-Discrete Advantages, and Epoch Conditioning

Infinite-horizon discounted value functions $V_\pi$, action-value functions $Q_\pi$, post-discrete
action-value and advantage functions $\tilde{Q}_\pi$ and $\tilde{A}_\pi$, epoch-level noise and
discrete-action conditioning identities, and zero-mean score baseline orthogonality under
`hybridTrajMeasure`.

## Main declarations

- `Papers.«arxiv-2605.14297».HybridMDP.HasBoundedCost`: uniform cost bound $|c(s, a, \xi)| \le B_c$.
- `Papers.«arxiv-2605.14297».stageExpectedCost`, `Papers.«arxiv-2605.14297».valueFn`,
  `Papers.«arxiv-2605.14297».objectiveJ`, `Papers.«arxiv-2605.14297».expectedValueFn`:
  per-stage expected cost, discounted state-value function $V_\pi(s_0)$, policy objective
  $J(\theta)$, and initial-distribution expected value $\mathbb{E}_{s_0 \sim \rho}[V_\pi(s_0)]$.
- `Papers.«arxiv-2605.14297».actionValueFn`, `Papers.«arxiv-2605.14297».postDiscreteQ`,
  `Papers.«arxiv-2605.14297».postDiscreteAdv`: action-value function $Q_\pi(s, a)$, post-discrete
  action-value $\tilde{Q}_\pi(s, x)$, and post-discrete advantage $\tilde{A}_\pi(s, x)$.
- `Papers.«arxiv-2605.14297».integral_hybridTrajMeasure_cond_lastNoise`,
  `Papers.«arxiv-2605.14297».integral_hybridTrajMeasure_cond_lastAction`,
  `Papers.«arxiv-2605.14297».integral_zero_of_sum_prob_smul_eq_zero`: epoch conditioning and
  zero-mean baseline orthogonality identities.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
`\label{sec:policy-and-gradient}` (lines 366--386),
`\label{sec:cross-term-vanishes}` (lines 569--582),
`\label{appendix:notation-and-assumptions}` (lines 965--995), and
`\label{appendix:hybrid-gradient-proof}` (lines 1038--1050).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

/-! ### 1. Bounded Costs and Discounted Trajectory Return -/

/-- Uniform cost boundedness $|c(s, a, \xi)| \le B_c$
(Assumption 3(4), `\label{ass:policy-regularity}`). -/
def HybridMDP.HasBoundedCost {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (B_c : ℝ) : Prop :=
  0 ≤ B_c ∧ ∀ s xb ξ, |M.cost s xb ξ| ≤ B_c

lemma HybridMDP.hasBoundedCost_def {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (B_c : ℝ) :
    M.HasBoundedCost B_c = (0 ≤ B_c ∧ ∀ s xb ξ, |M.cost s xb ξ| ≤ B_c) := by rfl

@[simp]
lemma HybridMDP.hasBoundedCost_iff {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c : ℝ} :
    M.HasBoundedCost B_c ↔ 0 ≤ B_c ∧ ∀ s xb ξ, |M.cost s xb ξ| ≤ B_c := by rfl

lemma HybridMDP.HasBoundedCost.nonneg {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c : ℝ} (h : M.HasBoundedCost B_c) : 0 ≤ B_c := h.1

lemma HybridMDP.HasBoundedCost.abs_cost_le {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c : ℝ} (h : M.HasBoundedCost B_c)
    (s : EuclideanSpace ℝ (Fin dS)) (xb : X × EuclideanSpace ℝ (Fin p)) (ξ : Ξ) :
    |M.cost s xb ξ| ≤ B_c := h.2 s xb ξ

lemma abs_trajStepCost_le {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c : ℝ} (hCost : M.HasBoundedCost B_c)
    (πB : ContPolicy dS p X) (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) :
    |trajStepCost M πB s₀ ω t| ≤ B_c := by
  rw [trajStepCost_apply]; exact hCost.2 _ _ _

private lemma summable_norm_discountedStepCost {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) :
    Summable (fun t : ℕ ↦ ‖γ ^ t * trajStepCost M πB s₀ ω t‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
      exact mul_le_mul_of_nonneg_left (abs_trajStepCost_le hCost πB s₀ ω t) (pow_nonneg hγ0 t))
    ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B_c)

/-- Pointwise summability of discounted trajectory costs
$\sum_{t=0}^\infty \gamma^t c_t(\omega)$. -/
lemma summable_discountedStepCost {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) :
    Summable (fun t : ℕ ↦ γ ^ t * trajStepCost M πB s₀ ω t) :=
  (summable_norm_discountedStepCost hCost hγ0 hγ1 πB s₀ ω).of_norm

/-- Uniform bound
$\left|\sum_{t=0}^\infty \gamma^t c_t(\omega)\right| \le \frac{B_c}{1 - \gamma}$. -/
lemma abs_tsum_discountedStepCost_le {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) :
    |∑' t : ℕ, γ ^ t * trajStepCost M πB s₀ ω t| ≤ B_c / (1 - γ) := by
  have hsum := summable_norm_discountedStepCost hCost hγ0 hγ1 πB s₀ ω
  have hgeom := (summable_geometric_of_lt_one hγ0 hγ1).mul_right B_c
  calc
    |∑' t : ℕ, γ ^ t * trajStepCost M πB s₀ ω t|
      = ‖∑' t : ℕ, γ ^ t * trajStepCost M πB s₀ ω t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' t : ℕ, ‖γ ^ t * trajStepCost M πB s₀ ω t‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' t : ℕ, γ ^ t * B_c :=
        hsum.tsum_le_tsum
          (fun t ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
            exact mul_le_mul_of_nonneg_left (abs_trajStepCost_le hCost πB s₀ ω t)
              (pow_nonneg hγ0 t))
          hgeom
    _ = B_c / (1 - γ) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv, mul_comm]

/-- Joint Borel measurability of $(s_0, \omega) \mapsto \sum_{t=0}^\infty \gamma^t c_t(\omega)$. -/
lemma measurable_tsum_discountedStepCost {dS p : ℕ} {X Ξ : Type*}
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πB : ContPolicy dS p X) :
    Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
      ∑' t : ℕ, γ ^ t * trajStepCost M πB z.1 z.2 t) :=
  measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun t _ ↦
      measurable_const.mul (measurable_trajStepCost M πB t))
    (tendsto_pi_nhds.2 fun z ↦
      (summable_discountedStepCost hCost hγ0 hγ1 πB z.1 z.2).hasSum.tendsto_sum_nat)

lemma integrable_tsum_discountedStepCost {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    Integrable (fun ω : ℕ → X × Ξ ↦ ∑' t : ℕ, γ ^ t * trajStepCost M πB s₀ ω t)
      (hybridTrajMeasure M πX πB s₀) := by
  refine Integrable.of_bound
    (((measurable_tsum_discountedStepCost hCost hγ0 hγ1 πB).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (B_c / (1 - γ)) ?_
  exact Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact abs_tsum_discountedStepCost_le hCost hγ0 hγ1 πB s₀ ω

/-! ### 2. Stage Expected Cost, Value Function $V_\pi$, and Policy Objective $J(\theta)$ -/

/-- Undiscounted expected cost $\mathbb{E}_\pi[c_t \mid s_0]$ at period $t$. -/
def stageExpectedCost {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) : ℝ :=
  ∫ ω, trajStepCost M πB s₀ ω t ∂(hybridTrajMeasure M πX πB s₀)

lemma stageExpectedCost_def {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) :
    stageExpectedCost M πX πB s₀ t =
      ∫ ω, trajStepCost M πB s₀ ω t ∂(hybridTrajMeasure M πX πB s₀) := by rfl

private lemma integrable_weighted_prefix_of_bound {dS p : ℕ} {X Ξ E : Type*}
    [Fintype X] [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ} (x : Fin t → X) {g : (Fin t → Ξ) → E} {C : ℝ}
    (hg_sm : StronglyMeasurable g) (hg_bound : ∀ ξ, ‖g ξ‖ ≤ C) :
    Integrable (fun ξ : Fin t → Ξ ↦
      (∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) • g ξ)
      (Measure.pi (fun _ : Fin t ↦ M.noiseLaw)) := by
  have hw_meas : Measurable (fun ξ : Fin t → Ξ ↦
      ∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) :=
    Finset.measurable_prod Finset.univ fun u _ ↦
      (πX.measurable_prob (x u)).comp
        ((measurable_prefixState M πB x u.1 (Nat.le_of_lt u.2)).comp
          (measurable_const.prodMk measurable_id))
  refine Integrable.of_bound
    ((hw_meas.stronglyMeasurable.smul hg_sm).aestronglyMeasurable) (max C 0)
    (Eventually.of_forall fun ξ ↦ ?_)
  have hw0 : 0 ≤ ∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u) :=
    Finset.prod_nonneg fun u _ ↦ πX.prob_nonneg _ _
  have hw1 : ∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u) ≤ 1 :=
    Finset.prod_le_one₀ (fun u _ ↦ πX.prob_nonneg _ _) (fun u _ ↦ πX.prob_le_one _ _)
  rw [norm_smul, Real.norm_of_nonneg hw0]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw1).trans ((hg_bound ξ).trans (le_max_left C 0))

/-- Finite-prefix expansion of `stageExpectedCost` over $(x_{0:t}, \xi_{0:t})$
(used in Eq. `eq:single-cost-grad`, lines 1041--1050). -/
theorem stageExpectedCost_eq_prefix {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c : ℝ} (hCost : M.HasBoundedCost B_c)
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) :
    stageExpectedCost M πX πB s₀ t =
      ∑ x : Fin (t + 1) → X, ∫ ξ : Fin (t + 1) → Ξ,
        (∏ u : Fin (t + 1),
          πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) *
          M.cost (prefixState M πB s₀ x ξ t (Nat.le_succ t))
            (x (Fin.last t),
              πB.act (prefixState M πB s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
            (ξ (Fin.last t))
        ∂(Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) := by
  let g : (Fin (t + 1) → X) → (Fin (t + 1) → Ξ) → ℝ := fun x ξ ↦
    M.cost (prefixState M πB s₀ x ξ t (Nat.le_succ t))
      (x (Fin.last t), πB.act (prefixState M πB s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
      (ξ (Fin.last t))
  have hg_meas : ∀ x : Fin (t + 1) → X, Measurable (g x) := fun x ↦ by
    have hst : Measurable (fun ξ : Fin (t + 1) → Ξ ↦
        prefixState M πB s₀ x ξ t (Nat.le_succ t)) :=
      (measurable_prefixState M πB x t (Nat.le_succ t)).comp
        (measurable_const.prodMk measurable_id)
    exact (M.measurable_cost (x (Fin.last t))).comp
      ((hst.prodMk ((πB.measurable_act (x (Fin.last t))).comp hst)).prodMk
        (measurable_pi_apply (Fin.last t)))
  have hg_slice : ∀ x : Fin (t + 1) → X, Integrable (fun ξ : Fin (t + 1) → Ξ ↦
      (∏ u : Fin (t + 1),
        πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) • g x ξ)
      (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) := fun x ↦
    integrable_weighted_prefix_of_bound M πX πB s₀ x (hg_meas x).stronglyMeasurable
      (fun ξ ↦ by rw [Real.norm_eq_abs]; exact hCost.2 _ _ _)
  have hcongr : ∀ ω : ℕ → X × Ξ,
      trajStepCost M πB s₀ ω t =
        g (fun k : Fin (t + 1) ↦ (ω k.1).1) (fun k : Fin (t + 1) ↦ (ω k.1).2) := fun ω ↦ by
    simp only [g, trajStepCost_apply, prefixState_eq_trajState M πB s₀ ω t (Nat.le_succ t),
      Fin.val_last]
  rw [stageExpectedCost_def]
  simp_rw [hcongr]
  simpa only [smul_eq_mul] using integral_hybridTrajMeasure_prefix M πX πB s₀ (t + 1) hg_slice

lemma abs_stageExpectedCost_le {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c : ℝ} (hCost : M.HasBoundedCost B_c)
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) :
    |stageExpectedCost M πX πB s₀ t| ≤ B_c := by
  rw [stageExpectedCost_def, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := B_c)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_trajStepCost_le hCost πB s₀ ω t)).trans (by simp)

lemma measurable_stageExpectedCost {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) (t : ℕ) :
    Measurable (fun s₀ ↦ stageExpectedCost M πX πB s₀ t) := by
  have hsm := (measurable_trajStepCost M πB t).stronglyMeasurable
  simpa [stageExpectedCost_def, hybridTrajMeasure_def] using
    (hsm.integral_kernel_prod_right' (κ := hybridTrajKernel M πX πB)).measurable

/-- Infinite-horizon discounted state-value function
$V_\pi(s_0) = \mathbb{E}_\pi\!\left[\sum_{t=0}^\infty \gamma^t c_t \,\middle|\, s_0\right]$. -/
def valueFn {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) : ℝ :=
  ∫ ω, (∑' t : ℕ, γ ^ t * trajStepCost M πB s₀ ω t) ∂(hybridTrajMeasure M πX πB s₀)

lemma valueFn_def {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    valueFn M γ πX πB s₀ =
      ∫ ω, (∑' t : ℕ, γ ^ t * trajStepCost M πB s₀ ω t) ∂(hybridTrajMeasure M πX πB s₀) := by rfl

/-- Infinite-horizon discounted policy objective $J(\pi^{\mathcal{X}}, \pi^{\mathcal{B}})$ from a
fixed initial state $s_0$ (`\label{sec:policy-and-gradient}`, Eq. 967). -/
def objectiveJ {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (s₀ : EuclideanSpace ℝ (Fin dS))
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) : ℝ := valueFn M γ πX πB s₀

lemma objectiveJ_def {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (s₀ : EuclideanSpace ℝ (Fin dS))
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    objectiveJ M γ s₀ πX πB = valueFn M γ πX πB s₀ := by rfl

/-- Parameterized policy objective $J(\theta) = J(\phi, \kappa)$ for an independently
parameterized hybrid policy `P` (`\label{thm:mixed-gradient}`). -/
def ParamHybridPolicy.objectiveJ {Φ K : Type*} {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (P : ParamHybridPolicy Φ K dS p X) (M : HybridMDP dS p X Ξ) (γ : ℝ)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (θ : Φ × K) : ℝ := valueFn M γ (P.disc θ.1) (P.cont θ.2) s₀

lemma ParamHybridPolicy.objectiveJ_def {Φ K : Type*} {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (P : ParamHybridPolicy Φ K dS p X) (M : HybridMDP dS p X Ξ) (γ : ℝ)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (θ : Φ × K) :
    P.objectiveJ M γ s₀ θ = valueFn M γ (P.disc θ.1) (P.cont θ.2) s₀ := by rfl

@[simp] lemma ParamHybridPolicy.objectiveJ_apply {Φ K : Type*} {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (P : ParamHybridPolicy Φ K dS p X) (M : HybridMDP dS p X Ξ) (γ : ℝ)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (θ : Φ × K) :
    P.objectiveJ M γ s₀ θ = valueFn M γ (P.disc θ.1) (P.cont θ.2) s₀ := by rfl

/-- Expected discounted value $\mathbb{E}_{s_0 \sim \rho}[V_\pi(s_0)]$ under an initial state
distribution $\rho$ (`\label{sec:cross-term-vanishes}`, line 570). -/
def expectedValueFn {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin dS)))
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) : ℝ := ∫ s₀, valueFn M γ πX πB s₀ ∂ρ

lemma expectedValueFn_def {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin dS)))
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    expectedValueFn M γ ρ πX πB = ∫ s₀, valueFn M γ πX πB s₀ ∂ρ := by rfl

/-- Dominated-convergence stagewise expansion
$V_\pi(s_0) = \sum_{t=0}^\infty \gamma^t \mathbb{E}_\pi[c_t \mid s_0]$. -/
theorem valueFn_eq_tsum_stageExpectedCost {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    valueFn M γ πX πB s₀ = ∑' t : ℕ, γ ^ t * stageExpectedCost M πX πB s₀ t := by
  have hF_int : ∀ t : ℕ, Integrable (fun ω : ℕ → X × Ξ ↦ γ ^ t * trajStepCost M πB s₀ ω t)
      (hybridTrajMeasure M πX πB s₀) := fun t ↦ by
    refine Integrable.of_bound
      ((measurable_const.mul ((measurable_trajStepCost M πB t).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable) (γ ^ t * B_c)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left (abs_trajStepCost_le hCost πB s₀ ω t) (pow_nonneg hγ0 t)
  have hF_sum : Summable (fun t : ℕ ↦
      ∫ ω, ‖γ ^ t * trajStepCost M πB s₀ ω t‖ ∂(hybridTrajMeasure M πX πB s₀)) := by
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B_c)
    have hb : ∀ ω : ℕ → X × Ξ, ‖γ ^ t * trajStepCost M πB s₀ ω t‖ ≤ γ ^ t * B_c := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
      exact mul_le_mul_of_nonneg_left (abs_trajStepCost_le hCost πB s₀ ω t) (pow_nonneg hγ0 t)
    simpa using integral_mono (hF_int t).norm (integrable_const (γ ^ t * B_c)) hb
  rw [valueFn_def, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun t ↦ ?_
  rw [integral_const_mul, ← stageExpectedCost_def]

lemma abs_valueFn_le {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    |valueFn M γ πX πB s₀| ≤ B_c / (1 - γ) := by
  rw [valueFn_def, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := B_c / (1 - γ))
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_tsum_discountedStepCost_le hCost hγ0 hγ1 πB s₀ ω)).trans (by simp)

lemma measurable_valueFn {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    Measurable (valueFn M γ πX πB) := by
  have hsm := (measurable_tsum_discountedStepCost hCost hγ0 hγ1 πB).stronglyMeasurable
  have hm := (hsm.integral_kernel_prod_right' (κ := hybridTrajKernel M πX πB)).measurable
  convert hm using 1
  ext1 s₀
  rw [valueFn_def, hybridTrajMeasure_def]

lemma integrable_valueFn {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (ρ : Measure (EuclideanSpace ℝ (Fin dS))) [IsFiniteMeasure ρ] :
    Integrable (valueFn M γ πX πB) ρ :=
  Integrable.of_bound (measurable_valueFn hCost hγ0 hγ1 πX πB).aestronglyMeasurable
    (B_c / (1 - γ)) (Eventually.of_forall fun s₀ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_valueFn_le hCost hγ0 hγ1 πX πB s₀)

/-! ### 3. Action-Value $Q_\pi$, Post-Discrete $\tilde{Q}_\pi$, and Advantage $\tilde{A}_\pi$ -/

/-- Action-value function
$Q_\pi(s, a) = \int_\Xi \bigl(c(s, a, \xi) + \gamma V_\pi(f(s, a, \xi))\bigr) \, d\mu_\xi(\xi)$. -/
def actionValueFn {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (a : X × EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ ξ, (M.cost s a ξ + γ * valueFn M γ πX πB (M.step s a ξ)) ∂M.noiseLaw

lemma actionValueFn_def {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (a : X × EuclideanSpace ℝ (Fin p)) :
    actionValueFn M γ πX πB s a =
      ∫ ξ, (M.cost s a ξ + γ * valueFn M γ πX πB (M.step s a ξ)) ∂M.noiseLaw := by rfl

lemma abs_actionValueFn_le {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (a : X × EuclideanSpace ℝ (Fin p)) :
    |actionValueFn M γ πX πB s a| ≤ B_c / (1 - γ) := by
  rw [actionValueFn_def, ← Real.norm_eq_abs]
  have h1m : 0 < 1 - γ := sub_pos.2 hγ1
  have hbound : ∀ ξ : Ξ,
      ‖M.cost s a ξ + γ * valueFn M γ πX πB (M.step s a ξ)‖ ≤ B_c / (1 - γ) := fun ξ ↦ by
    have hc : |M.cost s a ξ| ≤ B_c := hCost.2 s a ξ
    have hv : |valueFn M γ πX πB (M.step s a ξ)| ≤ B_c / (1 - γ) :=
      abs_valueFn_le hCost hγ0 hγ1 πX πB _
    calc
      ‖M.cost s a ξ + γ * valueFn M γ πX πB (M.step s a ξ)‖
        ≤ ‖M.cost s a ξ‖ + ‖γ * valueFn M γ πX πB (M.step s a ξ)‖ := norm_add_le _ _
      _ = |M.cost s a ξ| + γ * |valueFn M γ πX πB (M.step s a ξ)| := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ0]
      _ ≤ B_c + γ * (B_c / (1 - γ)) :=
          add_le_add hc (mul_le_mul_of_nonneg_left hv hγ0)
      _ = B_c / (1 - γ) := by
          field_simp [h1m.ne']
          ring
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hbound)).trans (by simp)

lemma measurable_actionValueFn {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) (x : X) :
    Measurable (fun sb : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) ↦
      actionValueFn M γ πX πB sb.1 (x, sb.2)) := by
  have hmeas : Measurable (fun q : (EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      M.cost q.1.1 (x, q.1.2) q.2 +
        γ * valueFn M γ πX πB (M.step q.1.1 (x, q.1.2) q.2)) :=
    (M.measurable_cost x).add
      (measurable_const.mul ((measurable_valueFn hCost hγ0 hγ1 πX πB).comp (M.measurable_step x)))
  let Kx : Kernel (EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p)) Ξ :=
    Kernel.const _ M.noiseLaw
  simpa [actionValueFn_def, Kx] using
    (hmeas.stronglyMeasurable.integral_kernel_prod_right' (κ := Kx)).measurable

/-- Post-discrete action-value function
$\tilde{Q}_\pi(s, x) := Q_\pi(s, (x, \pi^{\mathcal{B}}(s, x)))$
(`\label{sec:proof-of-vanishing-cross-term}`, line 1181). -/
def postDiscreteQ {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (x : X) : ℝ :=
  actionValueFn M γ πX πB s (x, πB.act s x)

lemma postDiscreteQ_def {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (x : X) :
    postDiscreteQ M γ πX πB s x = actionValueFn M γ πX πB s (x, πB.act s x) := by rfl

@[simp]
lemma postDiscreteQ_apply {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (x : X) :
    postDiscreteQ M γ πX πB s x = actionValueFn M γ πX πB s (x, πB.act s x) := by rfl

/-- Post-discrete advantage function
$\tilde{A}_\pi(s, x) := \tilde{Q}_\pi(s, x) - V_\pi(s)$
(`\label{sec:proof-of-vanishing-cross-term}`, line 1189). -/
def postDiscreteAdv {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (x : X) : ℝ :=
  postDiscreteQ M γ πX πB s x - valueFn M γ πX πB s

lemma postDiscreteAdv_def {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (x : X) :
    postDiscreteAdv M γ πX πB s x = postDiscreteQ M γ πX πB s x - valueFn M γ πX πB s := by rfl

@[simp]
lemma postDiscreteAdv_apply {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (x : X) :
    postDiscreteAdv M γ πX πB s x =
      actionValueFn M γ πX πB s (x, πB.act s x) - valueFn M γ πX πB s := by rfl

/-! ### 4. Epoch Conditioning and Zero-Mean Baseline Orthogonality -/

private lemma prefixProbProd_snoc {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {v : ℕ}
    (x₀ : Fin v → X) (xLast : X) (ξ₀ : Fin v → Ξ) (ξLast : Ξ) :
    ∏ u : Fin (v + 1),
        πX.prob (prefixState M πB s₀ (Fin.snoc (α := fun _ ↦ X) x₀ xLast)
          (Fin.snoc (α := fun _ ↦ Ξ) ξ₀ ξLast) u.1 (Nat.le_of_lt u.2))
          (Fin.snoc (α := fun _ ↦ X) x₀ xLast u) =
      (∏ u : Fin v, πX.prob (prefixState M πB s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2)) (x₀ u)) *
        πX.prob (prefixState M πB s₀ x₀ ξ₀ v le_rfl) xLast := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hps := prefixState_snoc_le M πB s₀ x₀ xLast ξ₀ ξLast u.1 (Nat.le_of_lt u.2)
    simp only [Fin.val_castSucc] at hps ⊢
    rw [hps, Fin.snoc_castSucc]
  · have hps := prefixState_snoc_le M πB s₀ x₀ xLast ξ₀ ξLast v le_rfl
    simp only [Fin.val_last] at hps ⊢
    rw [hps, Fin.snoc_last]

/-- Conditioning out the epoch-$v$ exogenous disturbance $\xi_v \sim \mu_\xi$ while holding
$(x_{0:v}, \xi_{0:v-1})$ fixed under `hybridTrajMeasure`. -/
theorem integral_hybridTrajMeasure_cond_lastNoise {dS p : ℕ} {X Ξ E : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (v : ℕ)
    {H : (Fin v → X) → (Fin v → Ξ) → X → Ξ → E} {B : ℝ}
    (hH_sm : ∀ x₀ xLast, StronglyMeasurable (fun q : (Fin v → Ξ) × Ξ ↦ H x₀ q.1 xLast q.2))
    (hH_bound : ∀ x₀ ξ₀ xLast ξLast, ‖H x₀ ξ₀ xLast ξLast‖ ≤ B) :
    ∫ ω, H (fun k : Fin v ↦ (ω k.1).1) (fun k : Fin v ↦ (ω k.1).2) (ω v).1 (ω v).2
        ∂(hybridTrajMeasure M πX πB s₀) =
      ∫ ω, (∫ ξLast, H (fun k : Fin v ↦ (ω k.1).1) (fun k : Fin v ↦ (ω k.1).2) (ω v).1 ξLast
          ∂M.noiseLaw)
        ∂(hybridTrajMeasure M πX πB s₀) := by
  let B' := max B 0
  let g₁ : (Fin (v + 1) → X) → (Fin (v + 1) → Ξ) → E := fun x ξ ↦
    H (Fin.init x) (Fin.init ξ) (x (Fin.last v)) (ξ (Fin.last v))
  let g₂ : (Fin (v + 1) → X) → (Fin (v + 1) → Ξ) → E := fun x ξ ↦
    ∫ ξLast, H (Fin.init x) (Fin.init ξ) (x (Fin.last v)) ξLast ∂M.noiseLaw
  have hinit_meas : Measurable (Fin.init : (Fin (v + 1) → Ξ) → (Fin v → Ξ)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.castSucc
  have hg₁_sm : ∀ x : Fin (v + 1) → X, StronglyMeasurable (g₁ x) := fun x ↦
    (hH_sm (Fin.init x) (x (Fin.last v))).comp_measurable
      (hinit_meas.prodMk (measurable_pi_apply (Fin.last v)))
  have hg₂_sm : ∀ x : Fin (v + 1) → X, StronglyMeasurable (g₂ x) := fun x ↦ by
    let Kξ : Kernel (Fin v → Ξ) Ξ := Kernel.const _ M.noiseLaw
    exact ((hH_sm (Fin.init x) (x (Fin.last v))).integral_kernel_prod_right'
      (κ := Kξ)).comp_measurable hinit_meas
  have hg₁_slice : ∀ x : Fin (v + 1) → X, Integrable (fun ξ : Fin (v + 1) → Ξ ↦
      (∏ u : Fin (v + 1), πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) •
        g₁ x ξ) (Measure.pi (fun _ : Fin (v + 1) ↦ M.noiseLaw)) := fun x ↦
    integrable_weighted_prefix_of_bound M πX πB s₀ x (hg₁_sm x)
      (fun ξ ↦ (hH_bound _ _ _ _).trans (le_max_left B 0))
  have hg₂_slice : ∀ x : Fin (v + 1) → X, Integrable (fun ξ : Fin (v + 1) → Ξ ↦
      (∏ u : Fin (v + 1), πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) •
        g₂ x ξ) (Measure.pi (fun _ : Fin (v + 1) ↦ M.noiseLaw)) := fun x ↦
    integrable_weighted_prefix_of_bound (C := B') M πX πB s₀ x (hg₂_sm x) (fun ξ ↦ by
      dsimp only [g₂]
      exact (norm_integral_le_of_norm_le_const (C := B')
        (Eventually.of_forall fun ξLast ↦ (hH_bound _ _ _ _).trans (le_max_left B 0))).trans
        (by simp))
  have hLHS : (fun ω : ℕ → X × Ξ ↦
      H (fun k : Fin v ↦ (ω k.1).1) (fun k : Fin v ↦ (ω k.1).2) (ω v).1 (ω v).2) =
      fun ω ↦ g₁ (fun k : Fin (v + 1) ↦ (ω k.1).1) (fun k : Fin (v + 1) ↦ (ω k.1).2) := by
    ext1 ω; rfl
  have hRHS : (fun ω : ℕ → X × Ξ ↦
      ∫ ξLast, H (fun k : Fin v ↦ (ω k.1).1) (fun k : Fin v ↦ (ω k.1).2) (ω v).1 ξLast
        ∂M.noiseLaw) =
      fun ω ↦ g₂ (fun k : Fin (v + 1) ↦ (ω k.1).1) (fun k : Fin (v + 1) ↦ (ω k.1).2) := by
    ext1 ω; rfl
  rw [hLHS, hRHS, integral_hybridTrajMeasure_prefix M πX πB s₀ (v + 1) hg₁_slice,
    integral_hybridTrajMeasure_prefix M πX πB s₀ (v + 1) hg₂_slice]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (v + 1) ↦ Ξ) (Fin.last v)).symm
  have hmp : MeasurePreserving e
      (M.noiseLaw.prod (Measure.pi (fun _ : Fin v ↦ M.noiseLaw)))
      (Measure.pi (fun _ : Fin (v + 1) ↦ M.noiseLaw)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (v + 1) ↦ M.noiseLaw) (Fin.last v)).symm
  have he_eq : ∀ (ξ₀ : Fin v → Ξ) (ξLast : Ξ), e (ξLast, ξ₀) = Fin.snoc ξ₀ ξLast := by
    intro ξ₀ ξLast; ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;>
      simp [e, MeasurableEquiv.piFinSuccAbove]
  have hx_snoc : Fin.snoc (α := fun _ ↦ X) (Fin.init x) (x (Fin.last v)) = x :=
    Fin.snoc_init_self x
  have hprod_indep : ∀ (ξ₀ : Fin v → Ξ) (ξLast : Ξ),
      ∏ u : Fin (v + 1),
        πX.prob (prefixState M πB s₀ x (Fin.snoc ξ₀ ξLast) u.1 (Nat.le_of_lt u.2)) (x u) =
      (∏ u : Fin v,
        πX.prob (prefixState M πB s₀ (Fin.init x) ξ₀ u.1 (Nat.le_of_lt u.2)) (Fin.init x u)) *
        πX.prob (prefixState M πB s₀ (Fin.init x) ξ₀ v le_rfl) (x (Fin.last v)) := by
    intro ξ₀ ξLast
    simpa only [hx_snoc] using
      prefixProbProd_snoc M πX πB s₀ (Fin.init x) (x (Fin.last v)) ξ₀ ξLast
  have hm₁ := hg₁_slice x
  have hm₂ := hg₂_slice x
  rw [← hmp.map_eq] at hm₁ hm₂ ⊢
  have hint₁ : Integrable (fun z : Ξ × (Fin v → Ξ) ↦
      (∏ u : Fin (v + 1),
        πX.prob (prefixState M πB s₀ x (e z) u.1 (Nat.le_of_lt u.2)) (x u)) • g₁ x (e z))
      (M.noiseLaw.prod (Measure.pi (fun _ : Fin v ↦ M.noiseLaw))) :=
    (integrable_map_measure hm₁.aestronglyMeasurable e.measurable.aemeasurable).1 hm₁
  have hint₂ : Integrable (fun z : Ξ × (Fin v → Ξ) ↦
      (∏ u : Fin (v + 1),
        πX.prob (prefixState M πB s₀ x (e z) u.1 (Nat.le_of_lt u.2)) (x u)) • g₂ x (e z))
      (M.noiseLaw.prod (Measure.pi (fun _ : Fin v ↦ M.noiseLaw))) :=
    (integrable_map_measure hm₂.aestronglyMeasurable e.measurable.aemeasurable).1 hm₂
  rw [integral_map e.measurable.aemeasurable hm₁.aestronglyMeasurable,
    integral_map e.measurable.aemeasurable hm₂.aestronglyMeasurable,
    MeasureTheory.integral_prod_symm _ hint₁, MeasureTheory.integral_prod_symm _ hint₂]
  refine integral_congr_ae (Eventually.of_forall fun ξ₀ ↦ ?_)
  dsimp only
  have hinit_snoc : ∀ ξLast : Ξ, Fin.init (Fin.snoc (α := fun _ ↦ Ξ) ξ₀ ξLast) = ξ₀ :=
    fun ξLast ↦ by simp
  simp_rw [he_eq, hprod_indep]
  have hl : (fun ξLast : Ξ ↦
      ((∏ u : Fin v,
        πX.prob (prefixState M πB s₀ (Fin.init x) ξ₀ u.1 (Nat.le_of_lt u.2)) (Fin.init x u)) *
        πX.prob (prefixState M πB s₀ (Fin.init x) ξ₀ v le_rfl) (x (Fin.last v))) •
        g₁ x (Fin.snoc ξ₀ ξLast)) =
      fun ξLast ↦
        ((∏ u : Fin v,
          πX.prob (prefixState M πB s₀ (Fin.init x) ξ₀ u.1 (Nat.le_of_lt u.2)) (Fin.init x u)) *
          πX.prob (prefixState M πB s₀ (Fin.init x) ξ₀ v le_rfl) (x (Fin.last v))) •
          H (Fin.init x) ξ₀ (x (Fin.last v)) ξLast := by
    ext1 ξLast
    simp [g₁, hinit_snoc]
  have hr : (fun ξLast : Ξ ↦
      ((∏ u : Fin v,
        πX.prob (prefixState M πB s₀ (Fin.init x) ξ₀ u.1 (Nat.le_of_lt u.2)) (Fin.init x u)) *
        πX.prob (prefixState M πB s₀ (Fin.init x) ξ₀ v le_rfl) (x (Fin.last v))) •
        g₂ x (Fin.snoc ξ₀ ξLast)) =
      fun _ ↦
        ((∏ u : Fin v,
          πX.prob (prefixState M πB s₀ (Fin.init x) ξ₀ u.1 (Nat.le_of_lt u.2)) (Fin.init x u)) *
          πX.prob (prefixState M πB s₀ (Fin.init x) ξ₀ v le_rfl) (x (Fin.last v))) •
          ∫ ξ', H (Fin.init x) ξ₀ (x (Fin.last v)) ξ' ∂M.noiseLaw := by
    ext1 ξLast
    simp [g₂, hinit_snoc]
  rw [hl, hr, integral_smul, integral_const]
  simp

/-- Conditioning out the epoch-$t$ discrete action $x_t \sim \pi^{\mathcal{X}}(\cdot \mid s_t)$
while holding $(x_{0:t-1}, \xi_{0:t-1})$ fixed under `hybridTrajMeasure`. -/
theorem integral_hybridTrajMeasure_cond_lastAction {dS p : ℕ} {X Ξ E : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ)
    {Ψ : (Fin t → X) → (Fin t → Ξ) → X → E} {B : ℝ}
    (hΨ_sm : ∀ x₀ xLast, StronglyMeasurable (fun ξ₀ : Fin t → Ξ ↦ Ψ x₀ ξ₀ xLast))
    (hΨ_bound : ∀ x₀ ξ₀ xLast, ‖Ψ x₀ ξ₀ xLast‖ ≤ B) :
    ∫ ω, Ψ (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2) (ω t).1
        ∂(hybridTrajMeasure M πX πB s₀) =
      ∫ ω, (∑ xLast : X, πX.prob (trajState M πB s₀ ω t) xLast •
          Ψ (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2) xLast)
        ∂(hybridTrajMeasure M πX πB s₀) := by
  let B' := max B 0
  let g₁ : (Fin (t + 1) → X) → (Fin (t + 1) → Ξ) → E := fun x ξ ↦
    Ψ (Fin.init x) (Fin.init ξ) (x (Fin.last t))
  let g₂ : (Fin t → X) → (Fin t → Ξ) → E := fun x₀ ξ₀ ↦
    ∑ xLast : X, πX.prob (prefixState M πB s₀ x₀ ξ₀ t le_rfl) xLast • Ψ x₀ ξ₀ xLast
  have hinit_meas : Measurable (Fin.init : (Fin (t + 1) → Ξ) → (Fin t → Ξ)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.castSucc
  have hg₁_slice : ∀ x : Fin (t + 1) → X, Integrable (fun ξ : Fin (t + 1) → Ξ ↦
      (∏ u : Fin (t + 1), πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) •
        g₁ x ξ) (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) := fun x ↦
    integrable_weighted_prefix_of_bound M πX πB s₀ x
      ((hΨ_sm (Fin.init x) (x (Fin.last t))).comp_measurable hinit_meas)
      (fun ξ ↦ (hΨ_bound _ _ _).trans (le_max_left B 0))
  have hg₂_slice : ∀ x₀ : Fin t → X, Integrable (fun ξ₀ : Fin t → Ξ ↦
      (∏ u : Fin t, πX.prob (prefixState M πB s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2)) (x₀ u)) •
        g₂ x₀ ξ₀) (Measure.pi (fun _ : Fin t ↦ M.noiseLaw)) := fun x₀ ↦ by
    have hsm : StronglyMeasurable (g₂ x₀) := by
      have hg₂_eq : g₂ x₀ = ∑ xLast : X, fun ξ₀ : Fin t → Ξ ↦
          πX.prob (prefixState M πB s₀ x₀ ξ₀ t le_rfl) xLast • Ψ x₀ ξ₀ xLast := by
        ext1 ξ₀
        simp [g₂, Finset.sum_apply]
      rw [hg₂_eq]
      exact Finset.stronglyMeasurable_sum (Finset.univ : Finset X) fun xLast _ ↦
        (((πX.measurable_prob xLast).comp
          ((measurable_prefixState M πB x₀ t le_rfl).comp
            ((measurable_const (a := s₀)).prodMk measurable_id))).stronglyMeasurable).smul
          (hΨ_sm x₀ xLast)
    refine integrable_weighted_prefix_of_bound (C := B') M πX πB s₀ x₀ hsm fun ξ₀ ↦ ?_
    calc
      ‖g₂ x₀ ξ₀‖
        ≤ ∑ xLast : X, ‖πX.prob (prefixState M πB s₀ x₀ ξ₀ t le_rfl) xLast • Ψ x₀ ξ₀ xLast‖ :=
          norm_sum_le _ _
      _ ≤ ∑ xLast : X, πX.prob (prefixState M πB s₀ x₀ ξ₀ t le_rfl) xLast * B' := by
          refine Finset.sum_le_sum fun xLast _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (πX.prob_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left ((hΨ_bound _ _ _).trans (le_max_left B 0))
            (πX.prob_nonneg _ _)
      _ = B' := by
          rw [← Finset.sum_mul, πX.prob_sum_one, one_mul]
  have hLHS : (fun ω : ℕ → X × Ξ ↦
      Ψ (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2) (ω t).1) =
      fun ω ↦ g₁ (fun k : Fin (t + 1) ↦ (ω k.1).1) (fun k : Fin (t + 1) ↦ (ω k.1).2) := by
    ext1 ω; rfl
  have hRHS : (fun ω : ℕ → X × Ξ ↦
      ∑ xLast : X, πX.prob (trajState M πB s₀ ω t) xLast •
        Ψ (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2) xLast) =
      fun ω ↦ g₂ (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2) := by
    ext1 ω
    simp only [g₂, prefixState_eq_trajState M πB s₀ ω t le_rfl]
  rw [hLHS, hRHS, integral_hybridTrajMeasure_prefix M πX πB s₀ (t + 1) hg₁_slice,
    integral_hybridTrajMeasure_prefix M πX πB s₀ t hg₂_slice]
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ X)), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Ξ) (Fin.last t)).symm
  have hmp : MeasurePreserving e
      (M.noiseLaw.prod (Measure.pi (fun _ : Fin t ↦ M.noiseLaw)))
      (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ M.noiseLaw) (Fin.last t)).symm
  have he_eq : ∀ (ξ₀ : Fin t → Ξ) (ξLast : Ξ), e (ξLast, ξ₀) = Fin.snoc ξ₀ ξLast := by
    intro ξ₀ ξLast; ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;>
      simp [e, MeasurableEquiv.piFinSuccAbove]
  have hterm : ∀ xLast : X,
      ∫ ξ : Fin (t + 1) → Ξ,
        (∏ u : Fin (t + 1),
          πX.prob (prefixState M πB s₀ (Fin.snoc (α := fun _ ↦ X) x₀ xLast) ξ u.1
            (Nat.le_of_lt u.2)) (Fin.snoc (α := fun _ ↦ X) x₀ xLast u)) •
          g₁ (Fin.snoc (α := fun _ ↦ X) x₀ xLast) ξ
        ∂(Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) =
      ∫ ξ₀ : Fin t → Ξ,
        (∏ u : Fin t, πX.prob (prefixState M πB s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2)) (x₀ u)) •
          (πX.prob (prefixState M πB s₀ x₀ ξ₀ t le_rfl) xLast • Ψ x₀ ξ₀ xLast)
        ∂(Measure.pi (fun _ : Fin t ↦ M.noiseLaw)) := by
    intro xLast
    let x' : Fin (t + 1) → X := Fin.snoc x₀ xLast
    have hm := hg₁_slice x'
    rw [← hmp.map_eq] at hm
    have hint : Integrable (fun z : Ξ × (Fin t → Ξ) ↦
        (∏ u : Fin (t + 1),
          πX.prob (prefixState M πB s₀ x' (e z) u.1 (Nat.le_of_lt u.2)) (x' u)) • g₁ x' (e z))
        (M.noiseLaw.prod (Measure.pi (fun _ : Fin t ↦ M.noiseLaw))) :=
      (integrable_map_measure hm.aestronglyMeasurable e.measurable.aemeasurable).1 hm
    change ∫ ξ : Fin (t + 1) → Ξ,
        (∏ u : Fin (t + 1),
          πX.prob (prefixState M πB s₀ x' ξ u.1 (Nat.le_of_lt u.2)) (x' u)) • g₁ x' ξ
        ∂(Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) = _
    rw [← hmp.map_eq, integral_map e.measurable.aemeasurable hm.aestronglyMeasurable,
      MeasureTheory.integral_prod_symm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun ξ₀ ↦ ?_)
    dsimp only
    have hconst : (fun ξLast : Ξ ↦
        (∏ u : Fin (t + 1),
          πX.prob (prefixState M πB s₀ x' (e (ξLast, ξ₀)) u.1 (Nat.le_of_lt u.2)) (x' u)) •
          g₁ x' (e (ξLast, ξ₀))) =
        fun _ ↦
          (∏ u : Fin t, πX.prob (prefixState M πB s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2)) (x₀ u)) •
            (πX.prob (prefixState M πB s₀ x₀ ξ₀ t le_rfl) xLast • Ψ x₀ ξ₀ xLast) := by
      ext1 ξLast
      rw [he_eq]
      dsimp only [x', g₁]
      rw [prefixProbProd_snoc M πX πB s₀ x₀ xLast ξ₀ ξLast, Fin.init_snoc, Fin.init_snoc,
        Fin.snoc_last, mul_smul]
    rw [hconst, integral_const]
    simp
  simp_rw [Fin.snocEquiv, Equiv.coe_fn_mk, hterm]
  have hpart_int : ∀ xLast : X, Integrable (fun ξ₀ : Fin t → Ξ ↦
      (∏ u : Fin t, πX.prob (prefixState M πB s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2)) (x₀ u)) •
        (πX.prob (prefixState M πB s₀ x₀ ξ₀ t le_rfl) xLast • Ψ x₀ ξ₀ xLast))
      (Measure.pi (fun _ : Fin t ↦ M.noiseLaw)) := fun xLast ↦
    integrable_weighted_prefix_of_bound (C := B') M πX πB s₀ x₀
      ((((πX.measurable_prob xLast).comp
        ((measurable_prefixState M πB x₀ t le_rfl).comp
          ((measurable_const (a := s₀)).prodMk measurable_id))).stronglyMeasurable).smul
        (hΨ_sm x₀ xLast))
      (fun ξ₀ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (πX.prob_nonneg _ _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (πX.prob_le_one _ _)).trans
          ((hΨ_bound _ _ _).trans (le_max_left B 0)))
  rw [← integral_finsetSum Finset.univ fun xLast _ ↦ hpart_int xLast]
  refine integral_congr_ae (Eventually.of_forall fun ξ₀ ↦ ?_)
  simp [g₂, Finset.smul_sum]

/-- Zero-mean score / baseline orthogonality identity: if
$\sum_{x \in X} \pi^{\mathcal{X}}(x \mid s) \bullet \Phi(s, x) = 0$ for all $s$, then
$\mathbb{E}_\pi[\Phi(s_t, x_t) \mid s_0] = 0$ at every epoch $t$. -/
theorem integral_zero_of_sum_prob_smul_eq_zero {dS p : ℕ} {X Ξ E : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ)
    {Φ : EuclideanSpace ℝ (Fin dS) → X → E} {B : ℝ}
    (hΦ_sm : ∀ x, StronglyMeasurable (fun s ↦ Φ s x))
    (hΦ_bound : ∀ s x, ‖Φ s x‖ ≤ B)
    (hΦ_zero : ∀ s, ∑ x : X, πX.prob s x • Φ s x = 0) :
    ∫ ω, Φ (trajState M πB s₀ ω t) (ω t).1 ∂(hybridTrajMeasure M πX πB s₀) = 0 := by
  let Ψ : (Fin t → X) → (Fin t → Ξ) → X → E := fun x₀ ξ₀ xLast ↦
    Φ (prefixState M πB s₀ x₀ ξ₀ t le_rfl) xLast
  have hΨ_sm : ∀ x₀ xLast, StronglyMeasurable (fun ξ₀ : Fin t → Ξ ↦ Ψ x₀ ξ₀ xLast) :=
    fun x₀ xLast ↦ (hΦ_sm xLast).comp_measurable
      ((measurable_prefixState M πB x₀ t le_rfl).comp (measurable_const.prodMk measurable_id))
  have hcongr : (fun ω : ℕ → X × Ξ ↦ Φ (trajState M πB s₀ ω t) (ω t).1) =
      fun ω ↦ Ψ (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2) (ω t).1 := by
    ext1 ω
    simp only [Ψ, prefixState_eq_trajState M πB s₀ ω t le_rfl]
  rw [hcongr, integral_hybridTrajMeasure_cond_lastAction M πX πB s₀ t hΨ_sm
    (fun _ _ _ ↦ hΦ_bound _ _)]
  have hzero : ∀ ω : ℕ → X × Ξ,
      (∑ xLast : X, πX.prob (trajState M πB s₀ ω t) xLast •
        Ψ (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2) xLast) = 0 := fun ω ↦ by
    simp only [Ψ, prefixState_eq_trajState M πB s₀ ω t le_rfl, hΦ_zero]
  simp [hzero]

end Papers.arxiv_2605_14297
