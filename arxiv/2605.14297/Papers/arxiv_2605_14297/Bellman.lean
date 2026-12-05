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

public import Papers.arxiv_2605_14297.ValueFunctions

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Markov Tower Identity, Bellman Equations, and Performance Difference Lemma

Banach-valued Markov tower identity for discounted continuation costs, state-value Bellman equation,
zero-mean post-discrete advantage identity, continuation Q-difference identity, and the Performance
Difference Lemma for hybrid discrete-continuous action MDPs.

## Main declarations

- `Papers.«arxiv-2605.14297».markov_tower_hybridTrajMeasure`: Banach-valued Markov tower identity
  replacing discounted continuation return $\sum_{k=0}^\infty \gamma^k c_{v+k}$ with
  $Q_\pi(s_v, a_v)$ against any bounded history-adapted weight at epoch $v$.
- `Papers.«arxiv-2605.14297».valueFn_eq_sum_postDiscreteQ`,
  `Papers.«arxiv-2605.14297».sum_prob_mul_postDiscreteAdv_eq_zero`: Bellman equation
  $V_\pi(s_0) = \sum_{x \in X} \pi^{\mathcal{X}}(x \mid s_0) \, \tilde{Q}_\pi(s_0, x)$ and zero
  policy-weighted post-discrete advantage.
- `Papers.«arxiv-2605.14297».postDiscreteQ_sub_eq`: continuation Q-difference identity
  (`eq:q-difference-bound`).
- `Papers.«arxiv-2605.14297».valueFn_sub_eq_expected_postDiscreteAdv`,
  `Papers.«arxiv-2605.14297».expectedValueFn_sub_eq_joint_postDiscreteAdv`: statewise and
  initial-distribution Performance Difference Lemma (`eq:advantage-bound`).

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
`\label{appendix:hybrid-gradient-proof}` (lines 1155--1169) and
`\label{sec:proof-of-vanishing-cross-term}` (lines 1178--1221, 1357--1383).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

private lemma hybridTrajMeasure_real_univ {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    (hybridTrajMeasure M πX πB s₀).real univ = 1 := by simp

private lemma tsum_eq_zero_add_shift {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} (hf : Summable f) :
    ∑' k : ℕ, f k = f 0 + ∑' m : ℕ, f (m + 1) := by
  have hf1 : Summable (fun m : ℕ ↦ f (m + 1)) := hf.comp_injective (add_left_injective 1)
  have h1 := hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), f i) atTop
      (𝓝 (f 0 + ∑' m : ℕ, f (m + 1))) := by
    simp_rw [Finset.sum_range_succ', add_comm _ (f 0)]
    exact tendsto_const_nhds.add hf1.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique h1 h2

/-- Banach-valued Markov tower identity (`\label{appendix:hybrid-gradient-proof}`,
lines 1155--1169): for any bounded measurable history-adapted weight
$\psi(x_{0:v-1}, \xi_{0:v-1}, x_v) \in E$,
$\mathbb{E}_\pi\!\left[(\sum_{k=0}^\infty \gamma^k c_{v+k}) \bullet \psi_v \,\middle|\, s_0\right]
= \mathbb{E}_\pi\!\left[Q_\pi(s_v, a_v) \bullet \psi_v \,\middle|\, s_0\right]$. -/
theorem markov_tower_hybridTrajMeasure {dS p : ℕ} {X Ξ E : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (v : ℕ)
    {ψ : (Fin v → X) → (Fin v → Ξ) → X → E} {B_ψ : ℝ}
    (hψ_sm : ∀ x₀ xLast, StronglyMeasurable (fun ξ₀ : Fin v → Ξ ↦ ψ x₀ ξ₀ xLast))
    (hψ_bound : ∀ x₀ ξ₀ xLast, ‖ψ x₀ ξ₀ xLast‖ ≤ B_ψ) :
    ∫ ω, (∑' k : ℕ, γ ^ k * trajStepCost M πB s₀ ω (v + k)) •
        ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1
        ∂(hybridTrajMeasure M πX πB s₀) =
      ∫ ω, actionValueFn M γ πX πB (trajState M πB s₀ ω v) (trajAction M πB s₀ ω v) •
          ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1
        ∂(hybridTrajMeasure M πX πB s₀) := by
  let B' := max B_ψ 0
  let G : (Fin (v + 1) → X) → (Fin (v + 1) → Ξ) → (ℕ → X × Ξ) → E := fun x ξ ω' ↦
    let sv := prefixState M πB s₀ x ξ v (Nat.le_succ v)
    let xv := x (Fin.last v)
    let av := (xv, πB.act sv xv)
    let ξv := ξ (Fin.last v)
    (M.cost sv av ξv + γ * ∑' m : ℕ, γ ^ m * trajStepCost M πB (M.step sv av ξv) ω' m) •
      ψ (Fin.init x) (Fin.init ξ) xv
  have hinit_meas : Measurable (Fin.init : (Fin (v + 1) → Ξ) → (Fin v → Ξ)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.castSucc
  have hG_meas : ∀ x : Fin (v + 1) → X, StronglyMeasurable
      (fun p : (Fin (v + 1) → Ξ) × (ℕ → X × Ξ) ↦ G x p.1 p.2) := fun x ↦ by
    let xv := x (Fin.last v)
    have hsv : Measurable (fun p : (Fin (v + 1) → Ξ) × (ℕ → X × Ξ) ↦
        prefixState M πB s₀ x p.1 v (Nat.le_succ v)) :=
      (measurable_prefixState M πB x v (Nat.le_succ v)).comp
        ((measurable_const (a := s₀)).prodMk measurable_fst)
    have hξv : Measurable (fun p : (Fin (v + 1) → Ξ) × (ℕ → X × Ξ) ↦ p.1 (Fin.last v)) :=
      (measurable_pi_apply (Fin.last v)).comp measurable_fst
    have hcost : Measurable (fun p : (Fin (v + 1) → Ξ) × (ℕ → X × Ξ) ↦
        M.cost (prefixState M πB s₀ x p.1 v (Nat.le_succ v))
          (xv, πB.act (prefixState M πB s₀ x p.1 v (Nat.le_succ v)) xv) (p.1 (Fin.last v))) :=
      (M.measurable_cost xv).comp ((hsv.prodMk ((πB.measurable_act xv).comp hsv)).prodMk hξv)
    have hnext : Measurable (fun p : (Fin (v + 1) → Ξ) × (ℕ → X × Ξ) ↦
        M.step (prefixState M πB s₀ x p.1 v (Nat.le_succ v))
          (xv, πB.act (prefixState M πB s₀ x p.1 v (Nat.le_succ v)) xv) (p.1 (Fin.last v))) :=
      (M.measurable_step xv).comp ((hsv.prodMk ((πB.measurable_act xv).comp hsv)).prodMk hξv)
    have htail : Measurable (fun p : (Fin (v + 1) → Ξ) × (ℕ → X × Ξ) ↦
        ∑' m : ℕ, γ ^ m * trajStepCost M πB
          (M.step (prefixState M πB s₀ x p.1 v (Nat.le_succ v))
            (xv, πB.act (prefixState M πB s₀ x p.1 v (Nat.le_succ v)) xv) (p.1 (Fin.last v)))
          p.2 m) :=
      (measurable_tsum_discountedStepCost hCost hγ0 hγ1 πB).comp (hnext.prodMk measurable_snd)
    have hψ_comp : StronglyMeasurable (fun p : (Fin (v + 1) → Ξ) × (ℕ → X × Ξ) ↦
        ψ (Fin.init x) (Fin.init p.1) xv) :=
      (hψ_sm (Fin.init x) xv).comp_measurable (hinit_meas.comp measurable_fst)
    exact ((hcost.add (measurable_const.mul htail)).stronglyMeasurable).smul hψ_comp
  have hsplit_return : ∀ ω : ℕ → X × Ξ,
      (∑' k : ℕ, γ ^ k * trajStepCost M πB s₀ ω (v + k)) •
        ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1 =
      G (fun k : Fin (v + 1) ↦ (ω k.1).1) (fun k : Fin (v + 1) ↦ (ω k.1).2)
        (fun m ↦ ω (v + 1 + m)) := fun ω ↦ by
    have hsum_k : Summable (fun k : ℕ ↦ γ ^ k * trajStepCost M πB s₀ ω (v + k)) := by
      have hshift : (fun k : ℕ ↦ γ ^ k * trajStepCost M πB s₀ ω (v + k)) =
          fun k ↦ γ ^ k * trajStepCost M πB (trajState M πB s₀ ω v) (fun i ↦ ω (v + i)) k := by
        ext1 k; rw [trajStepCost_shift]
      rw [hshift]
      exact summable_discountedStepCost hCost hγ0 hγ1 πB _ _
    rw [tsum_eq_zero_add_shift hsum_k]
    simp only [pow_zero, one_mul, Nat.add_zero]
    have htail_eq : (∑' m : ℕ, γ ^ (m + 1) * trajStepCost M πB s₀ ω (v + (m + 1))) =
        γ * ∑' m : ℕ, γ ^ m * trajStepCost M πB (trajState M πB s₀ ω (v + 1))
          (fun k ↦ ω (v + 1 + k)) m := by
      have hterm : (fun m : ℕ ↦ γ ^ (m + 1) * trajStepCost M πB s₀ ω (v + (m + 1))) =
          fun m ↦ γ * (γ ^ m * trajStepCost M πB (trajState M πB s₀ ω (v + 1))
            (fun k ↦ ω (v + 1 + k)) m) := by
        ext1 m
        rw [show v + (m + 1) = (v + 1) + m by omega,
          trajStepCost_shift M πB s₀ ω (v + 1) m, pow_succ', mul_assoc]
      rw [hterm, tsum_mul_left]
    rw [htail_eq]
    dsimp only [G]
    simp only [prefixState_eq_trajState M πB s₀ ω v (Nat.le_succ v), Fin.val_last,
      trajStepCost_apply, trajState_succ]
    rfl
  have hG_bound : ∀ x ξ ω', ‖G x ξ ω'‖ ≤ (B_c + γ * (B_c / (1 - γ))) * B' := fun x ξ ω' ↦ by
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs]
    have hsum_abs : |M.cost (prefixState M πB s₀ x ξ v (Nat.le_succ v))
          (x (Fin.last v), πB.act (prefixState M πB s₀ x ξ v (Nat.le_succ v)) (x (Fin.last v)))
          (ξ (Fin.last v)) +
        γ * ∑' m : ℕ, γ ^ m * trajStepCost M πB
          (M.step (prefixState M πB s₀ x ξ v (Nat.le_succ v))
            (x (Fin.last v), πB.act (prefixState M πB s₀ x ξ v (Nat.le_succ v)) (x (Fin.last v)))
            (ξ (Fin.last v))) ω' m| ≤ B_c + γ * (B_c / (1 - γ)) := by
      refine (abs_add_le _ _).trans (add_le_add (hCost.abs_cost_le _ _ _) ?_)
      rw [abs_mul, abs_of_nonneg hγ0]
      exact mul_le_mul_of_nonneg_left (abs_tsum_discountedStepCost_le hCost hγ0 hγ1 πB _ ω') hγ0
    exact mul_le_mul hsum_abs ((hψ_bound _ _ _).trans (le_max_left B_ψ 0)) (norm_nonneg _)
      (add_nonneg hCost.nonneg (mul_nonneg hγ0 (div_nonneg hCost.nonneg (sub_nonneg.2 hγ1.le))))
  have hG_int : Integrable (fun ω : ℕ → X × Ξ ↦
      G (fun k : Fin (v + 1) ↦ (ω k.1).1) (fun k : Fin (v + 1) ↦ (ω k.1).2)
        (fun m ↦ ω (v + 1 + m))) (hybridTrajMeasure M πX πB s₀) := by
    have hsm : StronglyMeasurable (fun ω : ℕ → X × Ξ ↦
        G (fun k : Fin (v + 1) ↦ (ω k.1).1) (fun k : Fin (v + 1) ↦ (ω k.1).2)
          (fun m ↦ ω (v + 1 + m))) := by
      simp_rw [← hsplit_return]
      have htsum_meas : Measurable (fun ω : ℕ → X × Ξ ↦
          ∑' k : ℕ, γ ^ k * trajStepCost M πB s₀ ω (v + k)) :=
        measurable_of_tendsto_metrizable
          (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦
            measurable_const.mul ((measurable_trajStepCost M πB (v + k)).comp
              ((measurable_const (a := s₀)).prodMk measurable_id)))
          (tendsto_pi_nhds.2 fun ω ↦ by
            change Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
              γ ^ k * trajStepCost M πB s₀ ω (v + k)) atTop _
            have hshift : (fun k : ℕ ↦ γ ^ k * trajStepCost M πB s₀ ω (v + k)) =
                fun k ↦
                  γ ^ k * trajStepCost M πB (trajState M πB s₀ ω v) (fun i ↦ ω (v + i)) k := by
              ext1 k; rw [trajStepCost_shift]
            rw [hshift]
            exact (summable_discountedStepCost hCost hγ0 hγ1 πB _ _).hasSum.tendsto_sum_nat)
      have hψ_all : StronglyMeasurable (fun ω : ℕ → X × Ξ ↦
          ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1) := by
        classical
        have heq : (fun ω : ℕ → X × Ξ ↦
            ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1) =
          ∑ p : (Fin v → X) × X, fun ω : ℕ → X × Ξ ↦
            (if ((fun i : Fin v ↦ (ω i.1).1), (ω v).1) = p then (1 : ℝ) else 0) •
              ψ p.1 (fun i : Fin v ↦ (ω i.1).2) p.2 := by
          ext1 ω
          simp [Finset.sum_apply]
        rw [heq]
        refine Finset.stronglyMeasurable_sum
          (Finset.univ : Finset ((Fin v → X) × X)) fun p _ ↦ ?_
        have hx_meas : Measurable
            (fun ω : ℕ → X × Ξ ↦ ((fun i : Fin v ↦ (ω i.1).1), (ω v).1)) :=
          (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)).prodMk
            (measurable_fst.comp (measurable_pi_apply v))
        have hind : Measurable (fun ω : ℕ → X × Ξ ↦
            if ((fun i : Fin v ↦ (ω i.1).1), (ω v).1) = p then (1 : ℝ) else 0) :=
          Measurable.ite (hx_meas (measurableSet_singleton p)) measurable_const measurable_const
        exact hind.stronglyMeasurable.smul
          ((hψ_sm p.1 p.2).comp_measurable
            (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.1)))
      exact htsum_meas.stronglyMeasurable.smul hψ_all
    exact Integrable.of_bound hsm.aestronglyMeasurable _
      (Eventually.of_forall fun ω ↦ hG_bound _ _ _)
  simp_rw [hsplit_return]
  rw [integral_hybridTrajMeasure_split M πX πB s₀ (v + 1) hG_meas hG_int]
  have hinner : ∀ ω : ℕ → X × Ξ,
      ∫ ω', G (fun k : Fin (v + 1) ↦ (ω k.1).1) (fun k : Fin (v + 1) ↦ (ω k.1).2) ω'
          ∂(hybridTrajMeasure M πX πB (trajState M πB s₀ ω (v + 1))) =
        (M.cost (trajState M πB s₀ ω v) (trajAction M πB s₀ ω v) (ω v).2 +
          γ * valueFn M γ πX πB (trajState M πB s₀ ω (v + 1))) •
          ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1 := fun ω ↦ by
    dsimp only [G]
    simp only [prefixState_eq_trajState M πB s₀ ω v (Nat.le_succ v), Fin.val_last]
    have hstep_eq : M.step (trajState M πB s₀ ω v)
        ((ω v).1, πB.act (trajState M πB s₀ ω v) (ω v).1) (ω v).2 =
        trajState M πB s₀ ω (v + 1) := (trajState_succ M πB s₀ ω v).symm
    simp_rw [hstep_eq]
    have hint_tail := integrable_tsum_discountedStepCost hCost hγ0 hγ1 πX πB
      (trajState M πB s₀ ω (v + 1))
    rw [integral_smul_const, integral_add (integrable_const _) (hint_tail.const_mul γ),
      integral_const, integral_const_mul, ← valueFn_def]
    have hinit1 : (Fin.init fun k : Fin (v + 1) ↦ (ω k.1).1) = fun i : Fin v ↦ (ω i.1).1 := by
      ext1 i; simp [Fin.init]
    have hinit2 : (Fin.init fun k : Fin (v + 1) ↦ (ω k.1).2) = fun i : Fin v ↦ (ω i.1).2 := by
      ext1 i; simp [Fin.init]
    rw [hinit1, hinit2]
    simp [trajAction_apply]
  simp_rw [hinner]
  let H : (Fin v → X) → (Fin v → Ξ) → X → Ξ → E := fun x₀ ξ₀ xLast ξLast ↦
    let sv := prefixState M πB s₀ x₀ ξ₀ v le_rfl
    let av := (xLast, πB.act sv xLast)
    (M.cost sv av ξLast + γ * valueFn M γ πX πB (M.step sv av ξLast)) • ψ x₀ ξ₀ xLast
  have hH_sm : ∀ x₀ xLast, StronglyMeasurable (fun q : (Fin v → Ξ) × Ξ ↦ H x₀ q.1 xLast q.2) :=
    fun x₀ xLast ↦ by
      have hsv : Measurable (fun q : (Fin v → Ξ) × Ξ ↦ prefixState M πB s₀ x₀ q.1 v le_rfl) :=
        (measurable_prefixState M πB x₀ v le_rfl).comp
          ((measurable_const (a := s₀)).prodMk measurable_fst)
      have hc : Measurable (fun q : (Fin v → Ξ) × Ξ ↦
          M.cost (prefixState M πB s₀ x₀ q.1 v le_rfl)
            (xLast, πB.act (prefixState M πB s₀ x₀ q.1 v le_rfl) xLast) q.2) :=
        (M.measurable_cost xLast).comp
          ((hsv.prodMk ((πB.measurable_act xLast).comp hsv)).prodMk measurable_snd)
      have hv : Measurable (fun q : (Fin v → Ξ) × Ξ ↦
          valueFn M γ πX πB (M.step (prefixState M πB s₀ x₀ q.1 v le_rfl)
            (xLast, πB.act (prefixState M πB s₀ x₀ q.1 v le_rfl) xLast) q.2)) :=
        (measurable_valueFn hCost hγ0 hγ1 πX πB).comp
          ((M.measurable_step xLast).comp
            ((hsv.prodMk ((πB.measurable_act xLast).comp hsv)).prodMk measurable_snd))
      exact ((hc.add (measurable_const.mul hv)).stronglyMeasurable).smul
        ((hψ_sm x₀ xLast).comp_measurable measurable_fst)
  have hH_bound : ∀ x₀ ξ₀ xLast ξLast,
      ‖H x₀ ξ₀ xLast ξLast‖ ≤ (B_c + γ * (B_c / (1 - γ))) * B' := fun x₀ ξ₀ xLast ξLast ↦ by
    dsimp only [H]
    rw [norm_smul, Real.norm_eq_abs]
    have hsum_abs : |M.cost (prefixState M πB s₀ x₀ ξ₀ v le_rfl)
          (xLast, πB.act (prefixState M πB s₀ x₀ ξ₀ v le_rfl) xLast) ξLast +
        γ * valueFn M γ πX πB (M.step (prefixState M πB s₀ x₀ ξ₀ v le_rfl)
          (xLast, πB.act (prefixState M πB s₀ x₀ ξ₀ v le_rfl) xLast) ξLast)| ≤
        B_c + γ * (B_c / (1 - γ)) := by
      refine (abs_add_le _ _).trans (add_le_add (hCost.abs_cost_le _ _ _) ?_)
      rw [abs_mul, abs_of_nonneg hγ0]
      exact mul_le_mul_of_nonneg_left (abs_valueFn_le hCost hγ0 hγ1 πX πB _) hγ0
    exact mul_le_mul hsum_abs ((hψ_bound _ _ _).trans (le_max_left B_ψ 0)) (norm_nonneg _)
      (add_nonneg hCost.nonneg (mul_nonneg hγ0 (div_nonneg hCost.nonneg (sub_nonneg.2 hγ1.le))))
  have hH_congr : ∀ ω : ℕ → X × Ξ,
      (M.cost (trajState M πB s₀ ω v) (trajAction M πB s₀ ω v) (ω v).2 +
        γ * valueFn M γ πX πB (trajState M πB s₀ ω (v + 1))) •
        ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1 =
      H (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1 (ω v).2 := fun ω ↦ by
    simp only [H, prefixState_eq_trajState M πB s₀ ω v le_rfl, trajAction_apply, trajState_succ]
  simp_rw [hH_congr]
  rw [integral_hybridTrajMeasure_cond_lastNoise M πX πB s₀ v hH_sm hH_bound]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [H]
  rw [integral_smul_const, ← actionValueFn_def]
  simp only [prefixState_eq_trajState M πB s₀ ω v le_rfl, trajAction_apply]

/-- State-value Bellman equation
$V_\pi(s_0) = \sum_{x \in X} \pi^{\mathcal{X}}(x \mid s_0) \, \tilde{Q}_\pi(s_0, x)$. -/
theorem valueFn_eq_sum_postDiscreteQ {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    valueFn M γ πX πB s₀ = ∑ x : X, πX.prob s₀ x * postDiscreteQ M γ πX πB s₀ x := by
  have htower := markov_tower_hybridTrajMeasure (E := ℝ) hCost hγ0 hγ1 πX πB s₀ 0
    (ψ := fun _ _ _ ↦ (1 : ℝ)) (B_ψ := 1) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ by simp)
  have hlhs : valueFn M γ πX πB s₀ =
      ∫ ω, (∑' k : ℕ, γ ^ k * trajStepCost M πB s₀ ω (0 + k)) • (1 : ℝ)
        ∂(hybridTrajMeasure M πX πB s₀) := by
    simp [valueFn_def]
  rw [hlhs, htower]
  let Ψ : (Fin 0 → X) → (Fin 0 → Ξ) → X → ℝ := fun _ _ x ↦ postDiscreteQ M γ πX πB s₀ x
  have hcongr : (fun ω : ℕ → X × Ξ ↦
      actionValueFn M γ πX πB (trajState M πB s₀ ω 0) (trajAction M πB s₀ ω 0) • (1 : ℝ)) =
      fun ω ↦ Ψ (fun i : Fin 0 ↦ (ω i.1).1) (fun i : Fin 0 ↦ (ω i.1).2) (ω 0).1 := by
    ext1 ω
    simp [Ψ]
  rw [hcongr, integral_hybridTrajMeasure_cond_lastAction M πX πB s₀ 0
    (Ψ := Ψ) (B := B_c / (1 - γ))
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ x ↦ by
      dsimp only [Ψ]
      rw [Real.norm_eq_abs, postDiscreteQ_apply]
      exact abs_actionValueFn_le hCost hγ0 hγ1 πX πB s₀ _)]
  simp [Ψ]

/-- Policy-weighted post-discrete advantage vanishes identically:
$\sum_{x \in X} \pi^{\mathcal{X}}(x \mid s) \, \tilde{A}_\pi(s, x) = 0$. -/
lemma sum_prob_mul_postDiscreteAdv_eq_zero {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) :
    ∑ x : X, πX.prob s x * postDiscreteAdv M γ πX πB s x = 0 := by
  simp_rw [postDiscreteAdv_def, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, πX.prob_sum_one s, one_mul,
    ← valueFn_eq_sum_postDiscreteQ hCost hγ0 hγ1 πX πB s, sub_self]

/-- Continuation Q-difference identity (`\label{eq:q-difference-bound}`, lines 1363--1374): two
discrete policies $\pi^{\mathcal{X}}, \pi^{\mathcal{X}'}$ sharing the same continuous controller
$\pi^{\mathcal{B}}$ have identical immediate cost and first-period action, so their post-discrete
Q-values differ solely by $\gamma$ times the expected continuation value difference. -/
theorem postDiscreteQ_sub_eq {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πX πX' : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (x : X) :
    postDiscreteQ M γ πX πB s x - postDiscreteQ M γ πX' πB s x =
      γ * ∫ ξ, (valueFn M γ πX πB (M.step s (x, πB.act s x) ξ) -
        valueFn M γ πX' πB (M.step s (x, πB.act s x) ξ)) ∂M.noiseLaw := by
  let a := (x, πB.act s x)
  have hstep_meas : Measurable (fun ξ : Ξ ↦ M.step s a ξ) :=
    (M.measurable_step x).comp ((measurable_const (a := (s, πB.act s x))).prodMk measurable_id)
  have hc_int : Integrable (fun ξ ↦ M.cost s a ξ) M.noiseLaw :=
    Integrable.of_bound
      (((M.measurable_cost x).comp
        ((measurable_const (a := (s, πB.act s x))).prodMk measurable_id)).aestronglyMeasurable)
      B_c (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hCost.abs_cost_le s a ξ)
  have hv₁_int : Integrable (fun ξ ↦ valueFn M γ πX πB (M.step s a ξ)) M.noiseLaw :=
    Integrable.of_bound
      (((measurable_valueFn hCost hγ0 hγ1 πX πB).comp hstep_meas).aestronglyMeasurable)
      (B_c / (1 - γ)) (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs]; exact abs_valueFn_le hCost hγ0 hγ1 πX πB _)
  have hv₂_int : Integrable (fun ξ ↦ valueFn M γ πX' πB (M.step s a ξ)) M.noiseLaw :=
    Integrable.of_bound
      (((measurable_valueFn hCost hγ0 hγ1 πX' πB).comp hstep_meas).aestronglyMeasurable)
      (B_c / (1 - γ)) (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs]; exact abs_valueFn_le hCost hγ0 hγ1 πX' πB _)
  rw [postDiscreteQ_apply, postDiscreteQ_apply, actionValueFn_def, actionValueFn_def,
    integral_add hc_int (hv₁_int.const_mul γ), integral_add hc_int (hv₂_int.const_mul γ),
    integral_const_mul, integral_const_mul, integral_sub hv₁_int hv₂_int]
  ring

private lemma measurable_trajPostDiscreteAdv {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX' : DiscretePolicy dS X) (πB : ContPolicy dS p X) (t : ℕ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
      postDiscreteAdv M γ πX' πB (trajState M πB z.1 z.2 t) (z.2 t).1) := by
  classical
  have hst := measurable_trajState M πB t
  have hxt : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ (z.2 t).1) :=
    measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)
  have heq : (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
      postDiscreteAdv M γ πX' πB (trajState M πB z.1 z.2 t) (z.2 t).1) =
      fun z ↦ ∑ x : X, (if (z.2 t).1 = x then (1 : ℝ) else 0) *
        postDiscreteAdv M γ πX' πB (trajState M πB z.1 z.2 t) x := by
    ext1 z; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  have hind : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
      if (z.2 t).1 = x then (1 : ℝ) else 0) :=
    Measurable.ite (hxt (measurableSet_singleton x)) measurable_const measurable_const
  have hQ : Measurable (fun s ↦ postDiscreteQ M γ πX' πB s x) := by
    simp_rw [postDiscreteQ_def]
    exact (measurable_actionValueFn hCost hγ0 hγ1 πX' πB x).comp
      (measurable_id.prodMk (πB.measurable_act x))
  have hadv_x : Measurable (fun s ↦ postDiscreteAdv M γ πX' πB s x) := by
    simp_rw [postDiscreteAdv_def]
    exact hQ.sub (measurable_valueFn hCost hγ0 hγ1 πX' πB)
  exact hind.mul (hadv_x.comp hst)

private lemma abs_postDiscreteAdv_le {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX' : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (x : X) :
    |postDiscreteAdv M γ πX' πB s x| ≤ 2 * (B_c / (1 - γ)) := by
  rw [postDiscreteAdv_apply]
  have hQ := abs_actionValueFn_le hCost hγ0 hγ1 πX' πB s (x, πB.act s x)
  have hV := abs_valueFn_le hCost hγ0 hγ1 πX' πB s
  linarith [abs_sub (actionValueFn M γ πX' πB s (x, πB.act s x)) (valueFn M γ πX' πB s)]

private lemma integrable_trajPostDiscreteAdv {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πX πX' : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) :
    Integrable (fun ω : ℕ → X × Ξ ↦
      postDiscreteAdv M γ πX' πB (trajState M πB s₀ ω t) (ω t).1)
      (hybridTrajMeasure M πX πB s₀) :=
  Integrable.of_bound
    (((measurable_trajPostDiscreteAdv hCost hγ0 hγ1 πX' πB t).comp
      ((measurable_const (a := s₀)).prodMk measurable_id)).aestronglyMeasurable)
    (2 * (B_c / (1 - γ))) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_postDiscreteAdv_le hCost hγ0 hγ1 πX' πB _ _)

private lemma integral_postDiscreteAdv_step_eq {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πX πX' : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) :
    ∫ ω, (γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB s₀ ω t) (ω t).1)
        ∂(hybridTrajMeasure M πX πB s₀) =
      γ ^ t * stageExpectedCost M πX πB s₀ t -
        (γ ^ t * ∫ ω, valueFn M γ πX' πB (trajState M πB s₀ ω t)
            ∂(hybridTrajMeasure M πX πB s₀) -
          γ ^ (t + 1) * ∫ ω, valueFn M γ πX' πB (trajState M πB s₀ ω (t + 1))
            ∂(hybridTrajMeasure M πX πB s₀)) := by
  have hV'_meas : Measurable (valueFn M γ πX' πB) := measurable_valueFn hCost hγ0 hγ1 πX' πB
  let H : (Fin t → X) → (Fin t → Ξ) → X → Ξ → ℝ := fun x₀ ξ₀ xLast ξLast ↦
    let st := prefixState M πB s₀ x₀ ξ₀ t le_rfl
    let at_ := (xLast, πB.act st xLast)
    M.cost st at_ ξLast + γ * valueFn M γ πX' πB (M.step st at_ ξLast)
  have hH_sm : ∀ x₀ xLast, StronglyMeasurable (fun q : (Fin t → Ξ) × Ξ ↦ H x₀ q.1 xLast q.2) :=
    fun x₀ xLast ↦ by
      have hst : Measurable (fun q : (Fin t → Ξ) × Ξ ↦ prefixState M πB s₀ x₀ q.1 t le_rfl) :=
        (measurable_prefixState M πB x₀ t le_rfl).comp
          ((measurable_const (a := s₀)).prodMk measurable_fst)
      have hc : Measurable (fun q : (Fin t → Ξ) × Ξ ↦
          M.cost (prefixState M πB s₀ x₀ q.1 t le_rfl)
            (xLast, πB.act (prefixState M πB s₀ x₀ q.1 t le_rfl) xLast) q.2) :=
        (M.measurable_cost xLast).comp
          ((hst.prodMk ((πB.measurable_act xLast).comp hst)).prodMk measurable_snd)
      have hv : Measurable (fun q : (Fin t → Ξ) × Ξ ↦
          valueFn M γ πX' πB (M.step (prefixState M πB s₀ x₀ q.1 t le_rfl)
            (xLast, πB.act (prefixState M πB s₀ x₀ q.1 t le_rfl) xLast) q.2)) :=
        hV'_meas.comp ((M.measurable_step xLast).comp
          ((hst.prodMk ((πB.measurable_act xLast).comp hst)).prodMk measurable_snd))
      exact (hc.add (measurable_const.mul hv)).stronglyMeasurable
  have hH_bound : ∀ x₀ ξ₀ xLast ξLast,
      ‖H x₀ ξ₀ xLast ξLast‖ ≤ B_c + γ * (B_c / (1 - γ)) := fun _ _ _ _ ↦ by
    dsimp only [H]
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add (hCost.abs_cost_le _ _ _) ?_)
    rw [abs_mul, abs_of_nonneg hγ0]
    exact mul_le_mul_of_nonneg_left (abs_valueFn_le hCost hγ0 hγ1 πX' πB _) hγ0
  have hcond := (integral_hybridTrajMeasure_cond_lastNoise M πX πB s₀ t hH_sm hH_bound).symm
  have hQ_eq : ∫ ω, postDiscreteQ M γ πX' πB (trajState M πB s₀ ω t) (ω t).1
        ∂(hybridTrajMeasure M πX πB s₀) =
      stageExpectedCost M πX πB s₀ t +
        γ * ∫ ω, valueFn M γ πX' πB (trajState M πB s₀ ω (t + 1))
          ∂(hybridTrajMeasure M πX πB s₀) := by
    have hlhs : (fun ω : ℕ → X × Ξ ↦
        postDiscreteQ M γ πX' πB (trajState M πB s₀ ω t) (ω t).1) =
        fun ω ↦ ∫ ξLast, H (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2) (ω t).1 ξLast
          ∂M.noiseLaw := by
      ext1 ω
      simp only [H, postDiscreteQ_apply, actionValueFn_def,
        prefixState_eq_trajState M πB s₀ ω t le_rfl]
    have hrhs : (fun ω : ℕ → X × Ξ ↦
        H (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2) (ω t).1 (ω t).2) =
        fun ω ↦ trajStepCost M πB s₀ ω t +
          γ * valueFn M γ πX' πB (trajState M πB s₀ ω (t + 1)) := by
      ext1 ω
      simp only [H, prefixState_eq_trajState M πB s₀ ω t le_rfl, trajStepCost_apply,
        trajState_succ]
    have hc_int : Integrable (fun ω ↦ trajStepCost M πB s₀ ω t)
        (hybridTrajMeasure M πX πB s₀) :=
      Integrable.of_bound
        (((measurable_trajStepCost M πB t).comp
          ((measurable_const (a := s₀)).prodMk measurable_id)).aestronglyMeasurable)
        B_c (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_trajStepCost_le hCost πB s₀ ω t)
    have hv_next_int : Integrable (fun ω ↦ valueFn M γ πX' πB (trajState M πB s₀ ω (t + 1)))
        (hybridTrajMeasure M πX πB s₀) :=
      Integrable.of_bound
        ((hV'_meas.comp ((measurable_trajState M πB (t + 1)).comp
          ((measurable_const (a := s₀)).prodMk measurable_id))).aestronglyMeasurable)
        (B_c / (1 - γ)) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_valueFn_le hCost hγ0 hγ1 πX' πB _)
    rw [hlhs, hcond, hrhs, integral_add hc_int (hv_next_int.const_mul γ),
      integral_const_mul, ← stageExpectedCost_def]
  have hv_t_int : Integrable (fun ω ↦ valueFn M γ πX' πB (trajState M πB s₀ ω t))
      (hybridTrajMeasure M πX πB s₀) :=
    Integrable.of_bound
      ((hV'_meas.comp ((measurable_trajState M πB t).comp
        ((measurable_const (a := s₀)).prodMk measurable_id))).aestronglyMeasurable)
      (B_c / (1 - γ)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_valueFn_le hCost hγ0 hγ1 πX' πB _)
  have hadv_t_int := integrable_trajPostDiscreteAdv hCost hγ0 hγ1 πX πX' πB s₀ t
  have hQ_int : Integrable (fun ω ↦ postDiscreteQ M γ πX' πB (trajState M πB s₀ ω t) (ω t).1)
      (hybridTrajMeasure M πX πB s₀) :=
    (hadv_t_int.add hv_t_int).congr (Eventually.of_forall fun ω ↦ by simp [Pi.add_apply])
  rw [integral_const_mul]
  simp_rw [postDiscreteAdv_def]
  rw [integral_sub hQ_int hv_t_int, hQ_eq, pow_succ']
  ring

private lemma tendsto_sum_expected_postDiscreteAdv {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πX πX' : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    Tendsto
      (fun N : ℕ ↦ ∑ t ∈ Finset.range N,
        ∫ ω, (γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB s₀ ω t) (ω t).1)
          ∂(hybridTrajMeasure M πX πB s₀))
      atTop (𝓝 (valueFn M γ πX πB s₀ - valueFn M γ πX' πB s₀)) := by
  have hev0 : ∫ ω, valueFn M γ πX' πB (trajState M πB s₀ ω 0)
      ∂(hybridTrajMeasure M πX πB s₀) = valueFn M γ πX' πB s₀ := by
    have hconst : (fun ω : ℕ → X × Ξ ↦ valueFn M γ πX' πB (trajState M πB s₀ ω 0)) =
        fun _ ↦ valueFn M γ πX' πB s₀ := funext fun ω ↦ by rw [trajState_zero]
    rw [hconst, integral_const, hybridTrajMeasure_real_univ, one_smul]
  have hev_bound : ∀ t : ℕ,
      |∫ ω, valueFn M γ πX' πB (trajState M πB s₀ ω t) ∂(hybridTrajMeasure M πX πB s₀)| ≤
        B_c / (1 - γ) := fun t ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := B_c / (1 - γ))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_valueFn_le hCost hγ0 hγ1 πX' πB _)).trans
      (by rw [hybridTrajMeasure_real_univ]; simp)
  have hsum_stage : Summable (fun t : ℕ ↦ γ ^ t * stageExpectedCost M πX πB s₀ t) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
        exact mul_le_mul_of_nonneg_left (abs_stageExpectedCost_le hCost πX πB s₀ t)
          (pow_nonneg hγ0 t))
      ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B_c)).of_norm
  have hpow0 : Tendsto (fun N : ℕ ↦ γ ^ N * (B_c / (1 - γ))) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (B_c / (1 - γ))
    rwa [zero_mul] at h
  have htail_zero : Tendsto (fun N : ℕ ↦ γ ^ N *
      ∫ ω, valueFn M γ πX' πB (trajState M πB s₀ ω N) ∂(hybridTrajMeasure M πX πB s₀))
      atTop (𝓝 0) :=
    squeeze_zero_norm
      (fun N ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 N)]
        exact mul_le_mul_of_nonneg_left (hev_bound N) (pow_nonneg hγ0 N))
      hpow0
  have halg : ∀ (S V c e₀ e₁ g0 g1 : ℝ),
      (S - V + g0 * e₀) + (g0 * c - (g0 * e₀ - g1 * e₁)) = (S + g0 * c) - V + g1 * e₁ :=
    fun _ _ _ _ _ _ _ ↦ by ring
  have hpartial : (fun N : ℕ ↦ ∑ t ∈ Finset.range N,
      ∫ ω, (γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB s₀ ω t) (ω t).1)
        ∂(hybridTrajMeasure M πX πB s₀)) =
      fun N ↦ (∑ t ∈ Finset.range N, γ ^ t * stageExpectedCost M πX πB s₀ t) -
        valueFn M γ πX' πB s₀ +
        γ ^ N * ∫ ω, valueFn M γ πX' πB (trajState M πB s₀ ω N)
          ∂(hybridTrajMeasure M πX πB s₀) := by
    ext1 N
    induction N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, pow_zero, one_mul, hev0,
        zero_sub, neg_add_cancel]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
        integral_postDiscreteAdv_step_eq hCost hγ0 hγ1 πX πX' πB s₀ n]
      exact halg _ _ _ _ _ _ _
  rw [hpartial, valueFn_eq_tsum_stageExpectedCost hCost hγ0 hγ1 πX πB s₀]
  have h := (hsum_stage.hasSum.tendsto_sum_nat.sub
    (tendsto_const_nhds (x := valueFn M γ πX' πB s₀))).add htail_zero
  rwa [add_zero] at h

/-- Performance Difference Lemma for hybrid MDP costs (`\label{sec:proof-of-vanishing-cross-term}`,
lines 1200--1211): for any two discrete policies $\pi^{\mathcal{X}}, \pi^{\mathcal{X}'}$ sharing
continuous controller $\pi^{\mathcal{B}}$,
$V_{(\pi^{\mathcal{X}}, \pi^{\mathcal{B}})}(s_0) -
V_{(\pi^{\mathcal{X}'}, \pi^{\mathcal{B}})}(s_0) =
\mathbb{E}_{(\pi^{\mathcal{X}}, \pi^{\mathcal{B}})}\!\left[\sum_{t=0}^\infty \gamma^t
\tilde{A}_{(\pi^{\mathcal{X}'}, \pi^{\mathcal{B}})}(s_t, x_t) \,\middle|\, s_0\right]$. -/
theorem valueFn_sub_eq_expected_postDiscreteAdv {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πX πX' : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    valueFn M γ πX πB s₀ - valueFn M γ πX' πB s₀ =
      ∫ ω, (∑' t : ℕ, γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB s₀ ω t) (ω t).1)
        ∂(hybridTrajMeasure M πX πB s₀) := by
  have hF_int : ∀ t : ℕ, Integrable (fun ω : ℕ → X × Ξ ↦
      γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB s₀ ω t) (ω t).1)
      (hybridTrajMeasure M πX πB s₀) := fun t ↦
    (integrable_trajPostDiscreteAdv hCost hγ0 hγ1 πX πX' πB s₀ t).const_mul (γ ^ t)
  have hF_sum : Summable (fun t : ℕ ↦ ∫ ω,
      ‖γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB s₀ ω t) (ω t).1‖
      ∂(hybridTrajMeasure M πX πB s₀)) := by
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (2 * (B_c / (1 - γ))))
    have hb : ∀ ω : ℕ → X × Ξ,
        ‖γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB s₀ ω t) (ω t).1‖ ≤
          γ ^ t * (2 * (B_c / (1 - γ))) := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
      exact mul_le_mul_of_nonneg_left
        (abs_postDiscreteAdv_le hCost hγ0 hγ1 πX' πB _ _) (pow_nonneg hγ0 t)
    exact (integral_mono (hF_int t).norm
      (integrable_const (γ ^ t * (2 * (B_c / (1 - γ))))) hb).trans
      (by rw [integral_const, hybridTrajMeasure_real_univ, one_smul])
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hsum_adv : Summable (fun t : ℕ ↦
      ∫ ω, (γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB s₀ ω t) (ω t).1)
        ∂(hybridTrajMeasure M πX πB s₀)) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_integral_le_integral_norm _) hF_sum).of_norm
  exact (tendsto_nhds_unique hsum_adv.hasSum.tendsto_sum_nat
    (tendsto_sum_expected_postDiscreteAdv hCost hγ0 hγ1 πX πX' πB s₀)).symm

/-- Initial-distribution Performance Difference Lemma (`\label{eq:advantage-bound}`,
lines 1201--1221). -/
theorem expectedValueFn_sub_eq_joint_postDiscreteAdv {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure (EuclideanSpace ℝ (Fin dS))) [IsFiniteMeasure ρ]
    (πX πX' : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    expectedValueFn M γ ρ πX πB - expectedValueFn M γ ρ πX' πB =
      ∫ z, (∑' t : ℕ, γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB z.1 z.2 t) (z.2 t).1)
        ∂(hybridJointMeasure M ρ πX πB) := by
  let B_V := B_c / (1 - γ)
  have hadv_bound : ∀ (s : EuclideanSpace ℝ (Fin dS)) (x : X),
      |postDiscreteAdv M γ πX' πB s x| ≤ 2 * B_V :=
    abs_postDiscreteAdv_le hCost hγ0 hγ1 πX' πB
  have hsum_z : ∀ z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ),
      Summable (fun t : ℕ ↦
        ‖γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB z.1 z.2 t) (z.2 t).1‖) := fun z ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
        exact mul_le_mul_of_nonneg_left (hadv_bound _ _) (pow_nonneg hγ0 t))
      ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (2 * B_V))
  have hmeas_joint : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
      ∑' t : ℕ, γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB z.1 z.2 t) (z.2 t).1) :=
    measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_sum (Finset.range N) fun t _ ↦
        measurable_const.mul (measurable_trajPostDiscreteAdv hCost hγ0 hγ1 πX' πB t))
      (tendsto_pi_nhds.2 fun z ↦ (hsum_z z).of_norm.hasSum.tendsto_sum_nat)
  have hint_joint : Integrable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
      ∑' t : ℕ, γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB z.1 z.2 t) (z.2 t).1)
      (hybridJointMeasure M ρ πX πB) := by
    rw [hybridJointMeasure_def]
    refine Integrable.of_bound hmeas_joint.aestronglyMeasurable ((2 * B_V) / (1 - γ))
      (Eventually.of_forall fun z ↦ ?_)
    calc
      ‖∑' t : ℕ, γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB z.1 z.2 t) (z.2 t).1‖
        ≤ ∑' t : ℕ, ‖γ ^ t * postDiscreteAdv M γ πX' πB (trajState M πB z.1 z.2 t) (z.2 t).1‖ :=
          norm_tsum_le_tsum_norm (hsum_z z)
      _ ≤ ∑' t : ℕ, γ ^ t * (2 * B_V) :=
          (hsum_z z).tsum_le_tsum
            (fun t ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
              exact mul_le_mul_of_nonneg_left (hadv_bound _ _) (pow_nonneg hγ0 t))
            ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (2 * B_V))
      _ = (2 * B_V) / (1 - γ) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv, mul_comm]
  rw [expectedValueFn_def, expectedValueFn_def,
    ← integral_sub (integrable_valueFn hCost hγ0 hγ1 πX πB ρ)
      (integrable_valueFn hCost hγ0 hγ1 πX' πB ρ)]
  rw [hybridJointMeasure_def] at hint_joint ⊢
  rw [Measure.integral_compProd hint_joint]
  refine integral_congr_ae (Eventually.of_forall fun s₀ ↦ ?_)
  dsimp only
  rw [← hybridTrajMeasure_def]
  exact valueFn_sub_eq_expected_postDiscreteAdv hCost hγ0 hγ1 πX πX' πB s₀

end Papers.arxiv_2605_14297
