module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyu Lu, Zijun Chen, Nian Si,
   "Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees
   under Weak Communication", arXiv:2609.32727 (v1), https://arxiv.org/abs/2609.32727v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32727.ConstantGain

import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Order.Filter.LiminfLimsup

/-!
# Trajectory Telescoping, Bellman Verification, and Stationary Optimal Policies

This module formalizes the long-run trajectory potential telescoping identities, the Bellman
optimality verification theorem (Section 2.3, lines 147–151), the discounted-drift lower bound on
`stationaryRobustGain` used in the finite-sample policy analysis of Theorem 1, and Corollary 1
from Section 3.1 and Appendix A
(`BasicProperties.tex`, lines 767–813) of Chenyu Lu, Zijun Chen, and Nian Si, *Distributionally
Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees under Weak Communication*
(`arXiv:2609.32727v1`):

- **Trajectory potential expectations (`stateExpect`)**: initial evaluation, uniform span drift
  bound, one-step Markov conditioning, and stage-payoff telescoping identity.
- **Stationary and discounted-drift gain bounds**: `policyRobustGain_le_optimalRobustGain`,
  `stationaryRobustGain_le_optimalRobustGain`, `le_stationaryRobustGain_of_disc_bellman_lb`,
  `le_stationaryRobustGain_of_bellman_lb`, and `le_stationaryRobustGain_of_step_lb`.
- **Bellman verification and Corollary 1**: minimax verification
  `optimalRobustGain_eq_of_isConstantGainSolution`, stationary randomized policy attainment
  `cor_stationary_average_optimal_policy`, and SA-rectangular deterministic policy attainment
  `exists_detPolicy_optimalRobustGain_saLift` and `cor_stationary_average_optimal_policy_sa`.

## Main declarations

- `Papers.arxiv_2609_32727.stateExpect`
- `Papers.arxiv_2609_32727.policyRobustGain_le_optimalRobustGain`,
  `Papers.arxiv_2609_32727.stationaryRobustGain_le_optimalRobustGain`
- `Papers.arxiv_2609_32727.le_stationaryRobustGain_of_disc_bellman_lb`,
  `Papers.arxiv_2609_32727.le_stationaryRobustGain_of_bellman_lb`,
  `Papers.arxiv_2609_32727.le_stationaryRobustGain_of_step_lb`
- `Papers.arxiv_2609_32727.optimalRobustGain_le_of_isConstantGainSolution`,
  `Papers.arxiv_2609_32727.exists_stationaryPolicy_eq_optAvgBellmanOp`,
  `Papers.arxiv_2609_32727.optimalRobustGain_eq_of_isConstantGainSolution`,
  `Papers.arxiv_2609_32727.exists_detPolicy_optimalRobustGain_saLift`,
  `Papers.arxiv_2609_32727.cor_stationary_average_optimal_policy`,
  `Papers.arxiv_2609_32727.cor_stationary_average_optimal_policy_sa`

## Source correspondence

- `sections/PreliminariesAndProblemFormulation.tex` (`arXiv:2609.32727v1`, lines 147–151):
  `optimalRobustGain_eq_of_isConstantGainSolution`.
- `sections/SRectangularAndSARectangularDR_AMDP.tex` and `appendices/BasicProperties.tex`
  (`arXiv:2609.32727v1`):
  - `\label{cor:stationary-average-optimal-policy}`: `cor_stationary_average_optimal_policy`,
    `cor_stationary_average_optimal_policy_sa`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2609_32727

section TrajectoryAndVerification

variable {S A : Type*}

private lemma bddBelow_stateExpect_bv [Fintype S] [Fintype A] {P_set : S → Set (A → S → ℝ)}
    (hState : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) (γ : ℝ) {φ : A → ℝ}
    (hφ : IsProbDist φ) (v : S → ℝ) (s : S) :
    BddBelow ((fun q_s : A → S → ℝ ↦
      ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s) := by
  refine ⟨-∑ a : A, φ a * ‖stagePayoff r γ v s a‖, ?_⟩
  rintro _ ⟨q_s, hq, rfl⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have habs := abs_expect_le_norm (hState.isProbDist hq a) (stagePayoff r γ v s a)
  linarith [mul_le_mul_of_nonneg_left (neg_le.mp ((neg_le_abs _).trans habs)) (hφ.nonneg a)]

/-- Stage-`t` trajectory expectation `E_Q^π[u(S_t) | S_0 = s₀]` of a state potential `u : S → ℝ`
under history-dependent policy `π` and adaptive kernel sequence `Qseq`. -/
def stateExpect [Fintype S] [Fintype A] (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (s₀ : S) (u : S → ℝ) (t : ℕ) : ℝ :=
  ∑ h : History S A t, trajProb π Qseq s₀ t h * u (currState h)

/-- Definitional equation for `stateExpect`. -/
lemma stateExpect_def [Fintype S] [Fintype A] (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (s₀ : S) (u : S → ℝ) (t : ℕ) :
    stateExpect π Qseq s₀ u t = ∑ h : History S A t, trajProb π Qseq s₀ t h * u (currState h) := by
  unfold stateExpect
  rfl

/-- At `t = 0`, `stateExpect π Qseq s₀ u 0 = u s₀`. -/
@[simp]
theorem stateExpect_zero [Fintype S] [Fintype A] (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (s₀ : S) (u : S → ℝ) :
    stateExpect π Qseq s₀ u 0 = u s₀ := by
  classical
  rw [stateExpect_def, Fintype.sum_prod_type]
  have hrow : ∀ x : S, (∑ y : Fin 0 → A × S, trajProb π Qseq s₀ 0 (x, y) * u (currState (x, y))) =
      if x = s₀ then u s₀ else 0 := fun x ↦ by
    rw [Finset.univ_unique, Finset.sum_singleton, trajProb_zero_apply, currState_zero]
    dsimp only
    split_ifs with hx
    · subst hx; simp
    · simp
  simp_rw [hrow]
  simp

/-- Under any history-dependent policy and transition kernel sequence, the potential drift
`|stateExpect π Qseq s₀ u t - u s₀|` is bounded by `spanNorm u`. -/
theorem abs_stateExpect_sub_le_spanNorm [Fintype S] [Nonempty S] [Fintype A]
    {π : ∀ t : ℕ, History S A t → A → ℝ} (hπ : IsHistoryPolicy π)
    {Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ}
    (hQ : ∀ t h, IsTransitionKernel (Qseq t h)) (s₀ : S) (u : S → ℝ) (t : ℕ) :
    |stateExpect π Qseq s₀ u t - u s₀| ≤ spanNorm u := by
  have hp := isProbDist_trajProb hπ hQ s₀ t
  have hdiff : stateExpect π Qseq s₀ u t - u s₀ =
      ∑ h : History S A t, trajProb π Qseq s₀ t h * (u (currState h) - u s₀) := by
    simp only [stateExpect_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hp.sum_eq_one, one_mul]
  rw [hdiff]
  calc
    |∑ h : History S A t, trajProb π Qseq s₀ t h * (u (currState h) - u s₀)|
      ≤ ∑ h : History S A t, |trajProb π Qseq s₀ t h * (u (currState h) - u s₀)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h : History S A t, trajProb π Qseq s₀ t h * spanNorm u := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hp.nonneg h)]
        refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ?_) (hp.nonneg h)
        exact ⟨sub_le_spanNorm u (currState h) s₀, sub_le_spanNorm u s₀ (currState h)⟩
    _ = spanNorm u := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- One-step Markov conditioning identity for `stateExpect` at time `t + 1`. -/
theorem stateExpect_succ [Fintype S] [Fintype A] (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (s₀ : S) (u : S → ℝ) (t : ℕ) :
    stateExpect π Qseq s₀ u (t + 1) =
      ∑ h : History S A t, trajProb π Qseq s₀ t h *
        ∑ a : A, π t h a * expect (Qseq t h (currState h) a) u := by
  rw [stateExpect_def, ← Equiv.sum_comp (historyStepEquiv S A t)]
  simp only [historyStepEquiv_apply, trajProb_succ_appendStep, currState_appendStep]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [expect_def, Finset.mul_sum, mul_assoc]

/-- Combined one-step reward plus discounted next-state potential identity in terms of
`stagePayoff`. -/
theorem stepExpectedReward_add_mul_stateExpect_succ [Fintype S] [Fintype A]
    (r : S → A → S → ℝ) (π : ∀ t : ℕ, History S A t → A → ℝ)
    (Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ) (s₀ : S) (γ : ℝ) (u : S → ℝ) (t : ℕ) :
    stepExpectedReward r π Qseq t s₀ + γ * stateExpect π Qseq s₀ u (t + 1) =
      ∑ h : History S A t, trajProb π Qseq s₀ t h *
        ∑ a : A, π t h a * expect (Qseq t h (currState h) a) (stagePayoff r γ u (currState h) a) :=
  by
    rw [stepExpectedReward_def, stateExpect_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← mul_assoc, mul_comm γ (trajProb π Qseq s₀ t h), mul_assoc, ← mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [expect_def, stagePayoff_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring

private lemma abs_stepExpectedReward_le_norm [Fintype S] [Fintype A]
    (r : S → A → S → ℝ) {π : ∀ t : ℕ, History S A t → A → ℝ} (hπ : IsHistoryPolicy π)
    {Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ}
    (hQ : ∀ t h, IsTransitionKernel (Qseq t h)) (t : ℕ) (s₀ : S) :
    |stepExpectedReward r π Qseq t s₀| ≤ ‖r‖ := by
  have hp := isProbDist_trajProb hπ hQ s₀ t
  rw [stepExpectedReward_def]
  calc
    |∑ h : History S A t, trajProb π Qseq s₀ t h *
        ∑ a : A, π t h a * ∑ s' : S, Qseq t h (currState h) a s' * r (currState h) a s'|
      ≤ ∑ h : History S A t, trajProb π Qseq s₀ t h *
          ∑ a : A, π t h a * ∑ s' : S, Qseq t h (currState h) a s' * ‖r‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hp.nonneg h)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ ↦ ?_)) (hp.nonneg h)
        rw [abs_mul, abs_of_nonneg ((hπ t h).nonneg a)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun s' _ ↦ ?_)) ((hπ t h).nonneg a)
        rw [abs_mul, abs_of_nonneg ((hQ t h (currState h) a).nonneg s')]
        refine mul_le_mul_of_nonneg_left ?_ ((hQ t h (currState h) a).nonneg s')
        exact (norm_le_pi_norm (r (currState h) a) s').trans
          ((norm_le_pi_norm (r (currState h)) a).trans (norm_le_pi_norm r (currState h)))
    _ = ‖r‖ := by
        have h1 : ∀ h a, ∑ s' : S, Qseq t h (currState h) a s' * ‖r‖ = ‖r‖ := fun h a ↦ by
          rw [← Finset.sum_mul, (hQ t h (currState h) a).sum_eq_one, one_mul]
        have h2 : ∀ h, ∑ a : A, π t h a * ‖r‖ = ‖r‖ := fun h ↦ by
          rw [← Finset.sum_mul, (hπ t h).sum_eq_one, one_mul]
        simp_rw [h1, h2]
        rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

private lemma expectedAvgReward_eventually_mem_Icc [Fintype S] [Fintype A]
    (r : S → A → S → ℝ) {π : ∀ t : ℕ, History S A t → A → ℝ} (hπ : IsHistoryPolicy π)
    {Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ}
    (hQ : ∀ t h, IsTransitionKernel (Qseq t h)) (s₀ : S) :
    ∀ᶠ T : ℕ in atTop, expectedAvgReward r π Qseq T s₀ ∈ Set.Icc (-‖r‖) ‖r‖ := by
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Set.mem_Icc, ← abs_le, expectedAvgReward_def, abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
  calc
    (T : ℝ)⁻¹ * |∑ t ∈ Finset.range T, stepExpectedReward r π Qseq t s₀|
      ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, |stepExpectedReward r π Qseq t s₀| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hT_pos.le)
    _ ≤ (T : ℝ)⁻¹ * ∑ _ ∈ Finset.range T, ‖r‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun t _ ↦ abs_stepExpectedReward_le_norm r hπ hQ t s₀)
          (inv_nonneg.mpr hT_pos.le)
    _ = ‖r‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hT_pos.ne', one_mul]

private lemma limsup_expectedAvgReward_mem_Icc [Fintype S] [Fintype A]
    (r : S → A → S → ℝ) {π : ∀ t : ℕ, History S A t → A → ℝ} (hπ : IsHistoryPolicy π)
    {Qseq : ∀ t : ℕ, History S A t → S → A → S → ℝ}
    (hQ : ∀ t h, IsTransitionKernel (Qseq t h)) (s₀ : S) :
    limsup (fun T : ℕ ↦ expectedAvgReward r π Qseq T s₀) atTop ∈ Set.Icc (-‖r‖) ‖r‖ := by
  have hev := expectedAvgReward_eventually_mem_Icc r hπ hQ s₀
  exact ⟨(Filter.le_liminf_of_eventually_mem_Icc hev).trans
    (Filter.liminf_le_limsup_of_eventually_mem_Icc hev),
    Filter.limsup_le_of_eventually_mem_Icc hev⟩

private lemma bddBelow_admissibleLimsup [Fintype S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) {π : ∀ t : ℕ, History S A t → A → ℝ} (hπ : IsHistoryPolicy π)
    (s₀ : S) :
    BddBelow {x : ℝ | ∃ Qseq, IsAdmissibleKernelSeq P_set Qseq ∧
      x = limsup (fun T : ℕ ↦ expectedAvgReward r π Qseq T s₀) atTop} := by
  refine ⟨-‖r‖, ?_⟩
  rintro _ ⟨Qseq, hQ, rfl⟩
  exact (limsup_expectedAvgReward_mem_Icc r hπ
    (fun t h s a ↦ hState.isProbDist (hQ t h s) a) s₀).1

private lemma bddAbove_historyPolicyGain [Fintype S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) (s₀ : S) :
    BddAbove {x : ℝ | ∃ π, IsHistoryPolicy π ∧ x = policyRobustGain P_set r π s₀} := by
  obtain ⟨Q₀, hQ₀, hQ₀_ker⟩ := hState.exists_inUncertaintySet
  refine ⟨‖r‖, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  rw [policyRobustGain_def]
  exact (csInf_le (bddBelow_admissibleLimsup hState r hπ s₀)
    ⟨constKernelSeq Q₀, isAdmissibleKernelSeq_const hQ₀, rfl⟩).trans
    (limsup_expectedAvgReward_mem_Icc r hπ (fun _ _ ↦ hQ₀_ker) s₀).2

/-- Every history-dependent policy `π ∈ Π_HD` has robust average gain bounded above by
`optimalRobustGain`. -/
theorem policyRobustGain_le_optimalRobustGain [Fintype S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) {π : ∀ t : ℕ, History S A t → A → ℝ} (hπ : IsHistoryPolicy π)
    (s : S) : policyRobustGain P_set r π s ≤ optimalRobustGain P_set r s :=
  le_csSup (bddAbove_historyPolicyGain hState r s) ⟨π, hπ, rfl⟩

/-- Every stationary randomized policy `π ∈ Π_SR` has robust average gain bounded above by
`optimalRobustGain`. -/
theorem stationaryRobustGain_le_optimalRobustGain [Fintype S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (s : S) :
    stationaryRobustGain P_set r π s ≤ optimalRobustGain P_set r s :=
  policyRobustGain_le_optimalRobustGain hState r (isHistoryPolicy_stationaryToHistory hπ) s

/-- Discounted-drift trajectory lower bound on `stationaryRobustGain` (`MainResults.tex`, lines
242–285): if `v - δ_err 1 ≤ sPolicyBellmanOp P_set r γ π v` for `γ ∈ [0, 1]`, then
`(1 - γ) * min_x v(x) - δ_err ≤ stationaryRobustGain P_set r π s` for every initial state `s`. -/
theorem le_stationaryRobustGain_of_disc_bellman_lb [Fintype S] [Nonempty S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {v : S → ℝ} {δ_err : ℝ}
    (hv : v - Function.const S δ_err ≤ sPolicyBellmanOp P_set r γ π v) (s₀ : S) :
    (1 - γ) * Finset.univ.inf' Finset.univ_nonempty v - δ_err ≤
      stationaryRobustGain P_set r π s₀ := by
  let m_v := Finset.univ.inf' Finset.univ_nonempty v
  let π_H := stationaryToHistory π
  have hπ_H : IsHistoryPolicy π_H := isHistoryPolicy_stationaryToHistory hπ
  obtain ⟨Q₀, hQ₀, -⟩ := hState.exists_inUncertaintySet
  rw [stationaryRobustGain_def, policyRobustGain_def]
  refine le_csInf ⟨_, constKernelSeq Q₀, isAdmissibleKernelSeq_const hQ₀, rfl⟩ ?_
  rintro _ ⟨Qseq, hQ_adm, rfl⟩
  have hQ_ker : ∀ t h, IsTransitionKernel (Qseq t h) :=
    fun t h x a ↦ hState.isProbDist (hQ_adm t h x) a
  have hstep : ∀ t : ℕ, (1 - γ) * m_v - δ_err +
      γ * (stateExpect π_H Qseq s₀ v t - stateExpect π_H Qseq s₀ v (t + 1)) ≤
      stepExpectedReward r π_H Qseq t s₀ := fun t ↦ by
    have hp := isProbDist_trajProb hπ_H hQ_ker s₀ t
    have hpt : ∀ h : History S A t, v (currState h) - δ_err ≤
        ∑ a : A, π (currState h) a *
          expect (Qseq t h (currState h) a) (stagePayoff r γ v (currState h) a) := fun h ↦
      (hv (currState h)).trans (csInf_le (bddBelow_stateExpect_bv hState r γ (hπ (currState h)) v
        (currState h)) ⟨Qseq t h (currState h), hQ_adm t h (currState h), rfl⟩)
    have hsum_le : stateExpect π_H Qseq s₀ v t - δ_err ≤
        stepExpectedReward r π_H Qseq t s₀ + γ * stateExpect π_H Qseq s₀ v (t + 1) := by
      rw [stepExpectedReward_add_mul_stateExpect_succ]
      have hlhs : stateExpect π_H Qseq s₀ v t - δ_err =
          ∑ h : History S A t, trajProb π_H Qseq s₀ t h * (v (currState h) - δ_err) := by
        simp only [stateExpect_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hp.sum_eq_one, one_mul]
      rw [hlhs]
      exact Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hpt h) (hp.nonneg h)
    have hmv_le : m_v ≤ stateExpect π_H Qseq s₀ v t := by
      calc
        m_v = ∑ h : History S A t, trajProb π_H Qseq s₀ t h * m_v := by
          rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
        _ ≤ stateExpect π_H Qseq s₀ v t := Finset.sum_le_sum fun h _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le v (Finset.mem_univ (currState h))) (hp.nonneg h)
    have h1γ_mv : (1 - γ) * m_v ≤ (1 - γ) * stateExpect π_H Qseq s₀ v t :=
      mul_le_mul_of_nonneg_left hmv_le (sub_nonneg.mpr hγ₁)
    linarith
  let lb_seq : ℕ → ℝ := fun T ↦ ((1 - γ) * m_v - δ_err) - (γ * spanNorm v) / (T : ℝ)
  have hlb_le : lb_seq ≤ᶠ[atTop] fun T ↦ expectedAvgReward r π_H Qseq T s₀ := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have htel : ∑ t ∈ Finset.range T,
        (stateExpect π_H Qseq s₀ v t - stateExpect π_H Qseq s₀ v (t + 1)) =
        v s₀ - stateExpect π_H Qseq s₀ v T := by
      rw [Finset.sum_range_sub' (fun t ↦ stateExpect π_H Qseq s₀ v t) T, stateExpect_zero]
    have hspan : -spanNorm v ≤ v s₀ - stateExpect π_H Qseq s₀ v T := by
      have habs := abs_stateExpect_sub_le_spanNorm hπ_H hQ_ker s₀ v T
      linarith [(abs_sub_le_iff.mp habs).1]
    have hsum_T : (T : ℝ) * ((1 - γ) * m_v - δ_err) - γ * spanNorm v ≤
        ∑ t ∈ Finset.range T, stepExpectedReward r π_H Qseq t s₀ := by
      have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htel, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at h1
      linarith [mul_le_mul_of_nonneg_left hspan hγ₀]
    rw [expectedAvgReward_def]
    dsimp only [lb_seq]
    calc
      ((1 - γ) * m_v - δ_err) - γ * spanNorm v / (T : ℝ)
        = (T : ℝ)⁻¹ * ((T : ℝ) * ((1 - γ) * m_v - δ_err) - γ * spanNorm v) := by
          field_simp [hT_pos.ne']
      _ ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, stepExpectedReward r π_H Qseq t s₀ :=
          mul_le_mul_of_nonneg_left hsum_T (inv_nonneg.mpr hT_pos.le)
  have hlb_tend : Tendsto lb_seq atTop (𝓝 ((1 - γ) * m_v - δ_err)) := by
    simpa [lb_seq] using
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (γ * spanNorm v))
  have hlb_bdd : ∀ᶠ T in atTop,
      lb_seq T ∈ Set.Icc (((1 - γ) * m_v - δ_err) - 1) (((1 - γ) * m_v - δ_err) + 1) :=
    hlb_tend.eventually (Icc_mem_nhds (by linarith) (by linarith))
  calc
    (1 - γ) * m_v - δ_err = limsup lb_seq atTop := hlb_tend.limsup_eq.symm
    _ ≤ limsup (fun T : ℕ ↦ expectedAvgReward r π_H Qseq T s₀) atTop :=
        Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc hlb_bdd
          (expectedAvgReward_eventually_mem_Icc r hπ_H hQ_ker s₀) hlb_le

/-- Average-reward Bellman lower bound on `stationaryRobustGain`: if
`u + Function.const S c ≤ sPolicyBellmanOp P_set r 1 π u`, then
`c ≤ stationaryRobustGain P_set r π s` for every state `s`. -/
theorem le_stationaryRobustGain_of_bellman_lb [Fintype S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    {u : S → ℝ} {c : ℝ} (hu : u + Function.const S c ≤ sPolicyBellmanOp P_set r 1 π u) (s : S) :
    c ≤ stationaryRobustGain P_set r π s := by
  have : Nonempty S := ⟨s⟩
  have hu' : u - Function.const S (-c) ≤ sPolicyBellmanOp P_set r 1 π u := fun x ↦ by
    simpa using hu x
  simpa using le_stationaryRobustGain_of_disc_bellman_lb hState hπ zero_le_one le_rfl hu' s

/-- Pointwise one-step lower bound on `stationaryRobustGain`: if
`u s + c ≤ ∑ a, π s a * expect (q_s a) (fun s' ↦ r s a s' + u s')` for all `s` and `q_s ∈ P_set s`,
then `c ≤ stationaryRobustGain P_set r π s` for every state `s`. -/
theorem le_stationaryRobustGain_of_step_lb [Fintype S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    {u : S → ℝ} {c : ℝ}
    (hstep : ∀ s, ∀ q_s ∈ P_set s,
      u s + c ≤ ∑ a : A, π s a * expect (q_s a) (fun s' ↦ r s a s' + u s')) :
    ∀ s, c ≤ stationaryRobustGain P_set r π s := by
  intro s₀
  refine le_stationaryRobustGain_of_bellman_lb hState hπ (u := u) (fun s ↦ ?_) s₀
  rw [sPolicyBellmanOp_apply]
  refine le_csInf ((hState.nonempty s).image _) ?_
  rintro _ ⟨q_s, hq, rfl⟩
  have hpay : ∀ a : A, stagePayoff r 1 u s a = fun s' ↦ r s a s' + u s' := fun a ↦ by
    ext s'; simp [stagePayoff_apply]
  simp_rw [hpay]
  exact hstep s q_s hq

private lemma policyRobustGain_le_of_kernel_ub [Fintype S] [Nonempty S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {u : S → ℝ} {c : ℝ} {Q : S → A → S → ℝ}
    (hQ_mem : inUncertaintySet P_set Q)
    (hub : ∀ s a, expect (Q s a) (fun s' ↦ r s a s' + u s') ≤ u s + c)
    {π : ∀ t : ℕ, History S A t → A → ℝ} (hπ : IsHistoryPolicy π) (s₀ : S) :
    policyRobustGain P_set r π s₀ ≤ c := by
  let Qseq := constKernelSeq Q
  have hQ_adm : IsAdmissibleKernelSeq P_set Qseq := isAdmissibleKernelSeq_const hQ_mem
  have hQ_ker : ∀ t h, IsTransitionKernel (Qseq t h) :=
    fun _ _ x a ↦ hState.isProbDist (hQ_mem x) a
  have hstep : ∀ t : ℕ, stepExpectedReward r π Qseq t s₀ ≤
      c + (stateExpect π Qseq s₀ u t - stateExpect π Qseq s₀ u (t + 1)) := fun t ↦ by
    have hp := isProbDist_trajProb hπ hQ_ker s₀ t
    have hsum_le : stepExpectedReward r π Qseq t s₀ + stateExpect π Qseq s₀ u (t + 1) ≤
        stateExpect π Qseq s₀ u t + c := by
      have h1 := stepExpectedReward_add_mul_stateExpect_succ r π Qseq s₀ 1 u t
      rw [one_mul] at h1
      rw [h1]
      have hrhs : stateExpect π Qseq s₀ u t + c =
          ∑ h : History S A t, trajProb π Qseq s₀ t h * (u (currState h) + c) := by
        simp only [stateExpect_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          hp.sum_eq_one, one_mul]
      rw [hrhs]
      refine Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.nonneg h)
      calc
        ∑ a : A, π t h a * expect (Q (currState h) a) (stagePayoff r 1 u (currState h) a)
          ≤ ∑ a : A, π t h a * (u (currState h) + c) := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (by
              have hpay : stagePayoff r 1 u (currState h) a =
                  fun s' ↦ r (currState h) a s' + u s' := by ext s'; simp [stagePayoff_apply]
              rw [hpay]; exact hub (currState h) a)
              ((hπ t h).nonneg a)
        _ = u (currState h) + c := by rw [← Finset.sum_mul, (hπ t h).sum_eq_one, one_mul]
    linarith
  let ub_seq : ℕ → ℝ := fun T ↦ c + spanNorm u / (T : ℝ)
  have hub_ge : (fun T ↦ expectedAvgReward r π Qseq T s₀) ≤ᶠ[atTop] ub_seq := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have htel : ∑ t ∈ Finset.range T,
        (stateExpect π Qseq s₀ u t - stateExpect π Qseq s₀ u (t + 1)) =
        u s₀ - stateExpect π Qseq s₀ u T := by
      rw [Finset.sum_range_sub' (fun t ↦ stateExpect π Qseq s₀ u t) T, stateExpect_zero]
    have hspan : u s₀ - stateExpect π Qseq s₀ u T ≤ spanNorm u :=
      (abs_sub_le_iff.mp (abs_stateExpect_sub_le_spanNorm hπ hQ_ker s₀ u T)).2
    have hsum_T : ∑ t ∈ Finset.range T, stepExpectedReward r π Qseq t s₀ ≤
        (T : ℝ) * c + spanNorm u := by
      have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
      simp only [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at h1
      linarith
    rw [expectedAvgReward_def]
    dsimp only [ub_seq]
    calc
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, stepExpectedReward r π Qseq t s₀
        ≤ (T : ℝ)⁻¹ * ((T : ℝ) * c + spanNorm u) :=
          mul_le_mul_of_nonneg_left hsum_T (inv_nonneg.mpr hT_pos.le)
      _ = c + spanNorm u / (T : ℝ) := by field_simp [hT_pos.ne']
  have hub_tend : Tendsto ub_seq atTop (𝓝 c) := by
    simpa [ub_seq] using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (spanNorm u))
  have hub_bdd : ∀ᶠ T in atTop, ub_seq T ∈ Set.Icc (c - 1) (c + 1) :=
    hub_tend.eventually (Icc_mem_nhds (by linarith) (by linarith))
  rw [policyRobustGain_def]
  refine (csInf_le (bddBelow_admissibleLimsup hState r hπ s₀) ⟨Qseq, hQ_adm, rfl⟩).trans ?_
  calc
    limsup (fun T : ℕ ↦ expectedAvgReward r π Qseq T s₀) atTop
      ≤ limsup ub_seq atTop :=
        Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc
          (expectedAvgReward_eventually_mem_Icc r hπ hQ_ker s₀) hub_bdd hub_ge
    _ = c := hub_tend.limsup_eq

/-- Under statewise convexity of `P_set`, any constant-gain Bellman solution `(u_star, g_star)`
upper-bounds `optimalRobustGain P_set r s` at every state `s`. -/
theorem optimalRobustGain_le_of_isConstantGainSolution [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (hConv : ∀ s, Convex ℝ (P_set s)) {r : S → A → S → ℝ} {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution P_set r u_star g_star) (s₀ : S) :
    optimalRobustGain P_set r s₀ ≤ g_star := by
  have : Nonempty S := ⟨s₀⟩
  have hminimax : ∀ s : S,
      sInf ((fun q_s : A → S → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ expect (q_s a) (fun x ↦ r s a x + u_star x))) '' P_set s) =
      u_star s + g_star := fun s ↦ by
    let X : Set (A → S → ℝ) := P_set s
    let Y : Set (A → ℝ) := {φ | IsProbDist φ}
    let L₀ : (A → S → ℝ) → (A → ℝ) → ℝ := fun q_s φ ↦
      ∑ a : A, φ a * expect (q_s a) (fun x ↦ r s a x + u_star x)
    have hY_ne : Y.Nonempty := ⟨_, isStationaryPolicy_unifPolicy s⟩
    have hbdd_below : ∀ φ ∈ Y, BddBelow ((fun q_s ↦ L₀ q_s φ) '' X) := fun φ hφ ↦ by
      refine ⟨-∑ a : A, φ a * ‖fun x ↦ r s a x + u_star x‖, fun _ ⟨q_s, hq, h⟩ ↦ h ▸ ?_⟩
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun a _ ↦ ?_
      have habs := abs_expect_le_norm (hState.isProbDist hq a) (fun x ↦ r s a x + u_star x)
      linarith [mul_le_mul_of_nonneg_left (neg_le.mp ((neg_le_abs _).trans habs)) (hφ.nonneg a)]
    have hcont_x : ∀ φ ∈ Y, ContinuousOn (fun q_s ↦ L₀ q_s φ) X := fun _ _ ↦
      (continuous_finsetSum Finset.univ fun a _ ↦ continuous_const.mul
        (continuous_finsetSum Finset.univ fun x _ ↦
          ((continuous_apply x).comp
            (continuous_apply a : Continuous fun q_s : A → S → ℝ ↦ q_s a)).mul
            continuous_const)).continuousOn
    have hconv_x : ∀ φ ∈ Y, ConvexOn ℝ X (fun q_s ↦ L₀ q_s φ) := fun _ _ ↦
      ⟨hConv s, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by
        simp only [L₀, expect_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring⟩
    have hcont_y : ∀ q_s ∈ X, ContinuousOn (fun φ ↦ L₀ q_s φ) Y := fun _ _ ↦
      (continuous_finsetSum Finset.univ fun a _ ↦
        (continuous_apply a).mul continuous_const).continuousOn
    have hconc_y : ∀ q_s ∈ X, ConcaveOn ℝ Y (fun φ ↦ L₀ q_s φ) := fun _ _ ↦
      ⟨convex_setOf_isProbDist, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by
        simp only [L₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
    have hsion := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
      (hState.nonempty s) hY_ne isCompact_setOf_isProbDist hbdd_below hcont_x hconv_x hcont_y
      hconc_y
    have hmax : GameTheory.maximinValue X Y L₀ = u_star s + g_star := by
      have hpay : ∀ a : A, stagePayoff r 1 u_star s a = fun x ↦ r s a x + u_star x := fun a ↦ by
        ext x; simp [stagePayoff_apply]
      have hop : optAvgBellmanOp P_set r u_star s = GameTheory.maximinValue X Y L₀ := by
        rw [optAvgBellmanOp_eq_optDiscBellmanOp_one, optDiscBellmanOp_apply,
          GameTheory.maximinValue_def]
        simp_rw [hpay]; rfl
      rw [← hop, isConstantGainSolution_iff.mp hSol]; rfl
    have hmin : GameTheory.minimaxValue X Y L₀ =
        sInf ((fun q_s : A → S → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ expect (q_s a) (fun x ↦ r s a x + u_star x))) '' P_set s) := by
      rw [GameTheory.minimaxValue_def]
      congr 1; ext v; simp only [Set.mem_image]
      refine exists_congr fun q_s ↦ and_congr_right fun _ ↦ ?_
      dsimp only [L₀, Y]
      rw [sSup_probDist_mul_eq_sup']
    exact hmin.symm.trans (hsion.symm.trans hmax)
  rw [optimalRobustGain_def]
  have hpol_ne : {x : ℝ | ∃ π, IsHistoryPolicy π ∧ x = policyRobustGain P_set r π s₀}.Nonempty :=
    ⟨_, stationaryToHistory (unifPolicy S),
      isHistoryPolicy_stationaryToHistory isStationaryPolicy_unifPolicy, rfl⟩
  refine csSup_le hpol_ne ?_
  rintro _ ⟨π, hπ, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex_Q : ∀ s : S, ∃ q_s ∈ P_set s, ∀ a : A,
      expect (q_s a) (fun x ↦ r s a x + u_star x) ≤ u_star s + (g_star + ε) := fun s ↦ by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hbdd : BddBelow ((fun q_s : A → S → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ expect (q_s a) (fun x ↦ r s a x + u_star x))) '' P_set s) :=
      ⟨-‖fun x ↦ r s a₀ x + u_star x‖, fun _ ⟨q_s, hq, h⟩ ↦ h ▸
        (neg_le.mp ((neg_le_abs _).trans (abs_expect_le_norm (hState.isProbDist hq a₀) _))).trans
          (Finset.le_sup' (fun a ↦ expect (q_s a) (fun x ↦ r s a x + u_star x))
            (Finset.mem_univ a₀))⟩
    have hlt : sInf ((fun q_s : A → S → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ expect (q_s a) (fun x ↦ r s a x + u_star x))) '' P_set s) <
        u_star s + (g_star + ε) := by rw [hminimax s]; linarith
    obtain ⟨_, ⟨q_s, hq, rfl⟩, hq_lt⟩ := (csInf_lt_iff hbdd ((hState.nonempty s).image _)).mp hlt
    exact ⟨q_s, hq, fun a ↦ (Finset.le_sup' (fun b ↦ expect (q_s b) (fun x ↦ r s b x + u_star x))
      (Finset.mem_univ a)).trans hq_lt.le⟩
  choose Q_ε hQ_ε_mem hQ_ε_ub using hex_Q
  exact policyRobustGain_le_of_kernel_ub hState hQ_ε_mem hQ_ε_ub hπ s₀

/-- Existence of a greedy stationary randomized policy attaining `optAvgBellmanOp P_set r u`. -/
theorem exists_stationaryPolicy_eq_optAvgBellmanOp [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) (u : S → ℝ) :
    ∃ π_star : S → A → ℝ, IsStationaryPolicy π_star ∧
      sPolicyBellmanOp P_set r 1 π_star u = optAvgBellmanOp P_set r u := by
  have hex : ∀ s : S, ∃ φ_s : A → ℝ, IsProbDist φ_s ∧
      sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ_s a * expect (q_s a) (stagePayoff r 1 u s a)) ''
        P_set s) = optDiscBellmanOp P_set r 1 u s := fun s ↦ by
    let Y : Set (A → ℝ) := {φ | IsProbDist φ}
    let F : (A → ℝ) → ℝ := fun φ ↦
      sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (stagePayoff r 1 u s a)) ''
        P_set s)
    let M : ℝ := ∑ a : A, ‖stagePayoff r 1 u s a‖
    have hF_lip : ∀ φ₁ ∈ Y, ∀ φ₂ ∈ Y, |F φ₁ - F φ₂| ≤ M * ‖φ₁ - φ₂‖ := fun φ₁ hφ₁ φ₂ hφ₂ ↦ by
      have hle : ∀ {ψ₁ ψ₂ : A → ℝ}, IsProbDist ψ₁ → IsProbDist ψ₂ →
          F ψ₁ - F ψ₂ ≤ M * ‖ψ₁ - ψ₂‖ := fun {ψ₁ ψ₂} hψ₁ hψ₂ ↦ by
        rw [sub_le_comm]
        refine le_csInf ((hState.nonempty s).image _) ?_
        rintro _ ⟨q_s, hq, rfl⟩
        rw [sub_le_iff_le_add]
        calc
          F ψ₁ ≤ ∑ a : A, ψ₁ a * expect (q_s a) (stagePayoff r 1 u s a) :=
            csInf_le (bddBelow_stateExpect_bv hState r 1 hψ₁ u s) ⟨q_s, hq, rfl⟩
          _ = (∑ a : A, ψ₂ a * expect (q_s a) (stagePayoff r 1 u s a)) +
              ∑ a : A, (ψ₁ a - ψ₂ a) * expect (q_s a) (stagePayoff r 1 u s a) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ ≤ (∑ a : A, ψ₂ a * expect (q_s a) (stagePayoff r 1 u s a)) + M * ‖ψ₁ - ψ₂‖ := by
              refine add_le_add_right ?_ _
              rw [Finset.sum_mul]
              refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun a _ ↦ ?_))
              rw [abs_mul, mul_comm (‖stagePayoff r 1 u s a‖)]
              exact mul_le_mul (norm_le_pi_norm (ψ₁ - ψ₂) a)
                (abs_expect_le_norm (hState.isProbDist hq a) _) (abs_nonneg _) (norm_nonneg _)
      exact abs_sub_le_iff.mpr ⟨hle hφ₁ hφ₂, by rw [norm_sub_rev]; exact hle hφ₂ hφ₁⟩
    have hF_cont : ContinuousOn F Y := by
      intro φ hφ
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / (M + 1), div_pos hε (by positivity : 0 < M + 1), fun ψ hψ hdist ↦ ?_⟩
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ norm_nonneg _
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hdist
      calc
        |F ψ - F φ| ≤ M * ‖ψ - φ‖ := hF_lip ψ hψ φ hφ
        _ ≤ (M + 1) * ‖ψ - φ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hY_ne : Y.Nonempty := ⟨_, isStationaryPolicy_unifPolicy s⟩
    obtain ⟨φ_s, hφ_s, hmax⟩ := isCompact_setOf_isProbDist.exists_isMaxOn hY_ne hF_cont
    have hbdd_sup : BddAbove (F '' Y) := ⟨F φ_s, by rintro _ ⟨φ, hφ, rfl⟩; exact hmax hφ⟩
    refine ⟨φ_s, hφ_s, le_antisymm (le_csSup hbdd_sup ⟨φ_s, hφ_s, rfl⟩)
      (csSup_le (hY_ne.image F) ?_)⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact hmax hφ
  choose π_star hπ_star hπ_eq using hex
  refine ⟨π_star, hπ_star, ?_⟩
  rw [optAvgBellmanOp_eq_optDiscBellmanOp_one]
  ext s
  rw [sPolicyBellmanOp_apply]
  exact hπ_eq s

/-- Bellman verification theorem (`PreliminariesAndProblemFormulation.tex`, lines 147–151): under
statewise convexity of `P_set`, if `(u_star, g_star)` solves `IsConstantGainSolution P_set r u_star
g_star`, then `optimalRobustGain P_set r s = g_star` at every initial state `s`. -/
theorem optimalRobustGain_eq_of_isConstantGainSolution [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (hConv : ∀ s, Convex ℝ (P_set s)) {r : S → A → S → ℝ} {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution P_set r u_star g_star) :
    ∀ s, optimalRobustGain P_set r s = g_star := by
  obtain ⟨π_star, hπ_star, hπ_eq⟩ := exists_stationaryPolicy_eq_optAvgBellmanOp hState r u_star
  rw [isConstantGainSolution_iff.mp hSol] at hπ_eq
  intro s
  apply le_antisymm (optimalRobustGain_le_of_isConstantGainSolution hState hConv hSol s)
  exact (le_stationaryRobustGain_of_bellman_lb hState hπ_star hπ_eq.symm.le s).trans
    (stationaryRobustGain_le_optimalRobustGain hState r hπ_star s)

/-- SA-rectangular deterministic policy verification: if `IsConstantGainSolution (saLift P_sa) r
u_star g_star` holds for a well-formed SA-rectangular family `saLift P_sa`, then there exists a
deterministic stationary policy `d_star : S → A` attaining `detRobustGain = optimalRobustGain =
g_star` from every initial state `s`. -/
theorem exists_detPolicy_optimalRobustGain_saLift [Fintype S] [Fintype A] [Nonempty A]
    {P_sa : S → A → Set (S → ℝ)} (hState : IsStateUncertaintySet (saLift P_sa))
    {r : S → A → S → ℝ} {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution (saLift P_sa) r u_star g_star) :
    ∃ d_star : S → A, ∀ s,
      detRobustGain (saLift P_sa) r d_star s = g_star ∧
        optimalRobustGain (saLift P_sa) r s = g_star := by
  classical
  have hne : ∀ s a, (P_sa s a).Nonempty := fun s a ↦
    ⟨(hState.nonempty s).some a, (hState.nonempty s).some_mem a⟩
  have hprob : ∀ s a, ∀ q ∈ P_sa s a, IsProbDist q := fun s a q hq ↦ by
    let q_s := Function.update (hState.nonempty s).some a q
    have hmem : q_s ∈ saLift P_sa s := fun b ↦ by
      by_cases hb : b = a
      · subst hb; simpa [q_s] using hq
      · simpa [q_s, hb] using (hState.nonempty s).some_mem b
    simpa [q_s] using hState.isProbDist hmem a
  choose d_star _ hd_star using fun s : S ↦ Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ sInf ((fun q : S → ℝ ↦ expect q (fun x ↦ r s a x + u_star x)) '' P_sa s a))
  have hbell_d : u_star + Function.const S g_star ≤
      sPolicyBellmanOp (saLift P_sa) r 1 (detPolicy d_star) u_star := by
    rw [sPolicyBellmanOp_saLift hne hprob r 1 (isStationaryPolicy_detPolicy d_star) u_star]
    intro s
    have hsol_s := congr_fun (isConstantGainSolution_iff.mp hSol) s
    rw [optAvgBellmanOp_saLift hne hprob r u_star s, hd_star s] at hsol_s
    have hpay : stagePayoff r 1 u_star s (d_star s) = fun x ↦ r s (d_star s) x + u_star x := by
      ext x; simp [stagePayoff_apply]
    rw [saPolicyBellmanOp_apply]
    simpa [detPolicy_apply, hpay] using hsol_s.symm.le
  have hub_opt : ∀ s₀ : S, optimalRobustGain (saLift P_sa) r s₀ ≤ g_star := fun s₀ ↦ by
    have : Nonempty S := ⟨s₀⟩
    rw [optimalRobustGain_def]
    have hpol_ne : {x : ℝ | ∃ π, IsHistoryPolicy π ∧
        x = policyRobustGain (saLift P_sa) r π s₀}.Nonempty :=
      ⟨_, stationaryToHistory (unifPolicy S),
        isHistoryPolicy_stationaryToHistory isStationaryPolicy_unifPolicy, rfl⟩
    refine csSup_le hpol_ne ?_
    rintro _ ⟨π, hπ, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hex_Q : ∀ s a, ∃ q ∈ P_sa s a,
        expect q (fun x ↦ r s a x + u_star x) ≤ u_star s + (g_star + ε) := fun s a ↦ by
      have hsol_s := congr_fun (isConstantGainSolution_iff.mp hSol) s
      rw [optAvgBellmanOp_saLift hne hprob r u_star s] at hsol_s
      have hle_sup : sInf ((fun q : S → ℝ ↦ expect q (fun x ↦ r s a x + u_star x)) '' P_sa s a) ≤
          u_star s + g_star :=
        (Finset.le_sup' (fun b ↦ sInf ((fun q ↦ expect q (fun x ↦ r s b x + u_star x)) ''
          P_sa s b)) (Finset.mem_univ a)).trans_eq hsol_s
      have hbdd : BddBelow ((fun q : S → ℝ ↦ expect q (fun x ↦ r s a x + u_star x)) '' P_sa s a) :=
        ⟨-‖fun x ↦ r s a x + u_star x‖, fun _ ⟨q, hq, h⟩ ↦ h ▸
          neg_le.mp ((neg_le_abs _).trans (abs_expect_le_norm (hprob s a q hq) _))⟩
      have hlt : sInf ((fun q : S → ℝ ↦ expect q (fun x ↦ r s a x + u_star x)) '' P_sa s a) <
          u_star s + (g_star + ε) := lt_of_le_of_lt hle_sup (by linarith)
      obtain ⟨_, ⟨q, hq, rfl⟩, hq_lt⟩ := (csInf_lt_iff hbdd ((hne s a).image _)).mp hlt
      exact ⟨q, hq, hq_lt.le⟩
    choose Q_ε hQ_ε_mem hQ_ε_ub using hex_Q
    exact policyRobustGain_le_of_kernel_ub hState hQ_ε_mem hQ_ε_ub hπ s₀
  refine ⟨d_star, fun s ↦ ?_⟩
  have hlb_d : g_star ≤ detRobustGain (saLift P_sa) r d_star s :=
    le_stationaryRobustGain_of_bellman_lb hState (isStationaryPolicy_detPolicy d_star) hbell_d s
  have hle_opt : detRobustGain (saLift P_sa) r d_star s ≤ optimalRobustGain (saLift P_sa) r s :=
    stationaryRobustGain_le_optimalRobustGain hState r (isStationaryPolicy_detPolicy d_star) s
  have hub := hub_opt s
  exact ⟨le_antisymm (hle_opt.trans hub) hlb_d, le_antisymm hub (hlb_d.trans hle_opt)⟩

/-- **Corollary 1** (`arXiv:2609.32727v1`,
`SRectangularAndSARectangularDR_AMDP.tex` lines 103–111, proof in `BasicProperties.tex` lines
767–813): under Assumption 1 (`IsDivergenceUncertainty`) or Assumption 2 (`IsMetricUncertainty`) and
bounded rewards `r ∈ [0, 1]`, there exist a constant-gain Bellman solution `(u_star, g_star)` and a
stationary randomized policy `π_star ∈ Π_SR` attaining `stationaryRobustGain = optimalRobustGain =
g_star` at every initial state, and whenever `U_map P` is SA-rectangular (`U_map P = saLift P_sa`)
there exists a stationary deterministic policy `d_star ∈ Π_SD` attaining `detRobustGain =
optimalRobustGain = g_star`. -/
theorem cor_stationary_average_optimal_policy [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {δ : ℝ}
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) :
    ∃ (u_star : S → ℝ) (g_star : ℝ) (π_star : S → A → ℝ),
      g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution (U_map P) r u_star g_star ∧
      IsStationaryPolicy π_star ∧
      (∀ s, stationaryRobustGain (U_map P) r π_star s = g_star ∧
        optimalRobustGain (U_map P) r s = g_star) ∧
      (∀ P_sa : S → A → Set (S → ℝ), U_map P = saLift P_sa →
        ∃ d_star : S → A, ∀ s,
          detRobustGain (U_map P) r d_star s = g_star ∧
            optimalRobustGain (U_map P) r s = g_star) := by
  have hState := isStateUncertaintySet_of_divergence_or_metric hP hU
  have hConv := convex_of_divergence_or_metric hP hU
  have hex_sol : ∃ (u_star : S → ℝ) (g_star : ℝ), g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution (U_map P) r u_star g_star := by
    rcases hU with hDiv | hMet
    · obtain ⟨u_star, g_star, hg, hSol, -⟩ := prop_divergence_constant_gain hDiv hr
      exact ⟨u_star, g_star, hg, hSol⟩
    · obtain ⟨u_star, g_star, hg, hSol, -⟩ := prop_metric_constant_gain hP hMet hr
      exact ⟨u_star, g_star, hg, hSol⟩
  obtain ⟨u_star, g_star, hg_mem, hSol⟩ := hex_sol
  obtain ⟨π_star, hπ_star, hπ_eq⟩ := exists_stationaryPolicy_eq_optAvgBellmanOp hState r u_star
  rw [isConstantGainSolution_iff.mp hSol] at hπ_eq
  have hopt_eq := optimalRobustGain_eq_of_isConstantGainSolution hState hConv hSol
  refine ⟨u_star, g_star, π_star, hg_mem, hSol, hπ_star, fun s ↦ ?_, fun P_sa hSA ↦ ?_⟩
  · have hlb := le_stationaryRobustGain_of_bellman_lb hState hπ_star hπ_eq.symm.le s
    have hub := (stationaryRobustGain_le_optimalRobustGain hState r hπ_star s).trans_eq (hopt_eq s)
    exact ⟨le_antisymm hub hlb, hopt_eq s⟩
  · rw [hSA] at hState hSol ⊢
    exact exists_detPolicy_optimalRobustGain_saLift hState hSol

/-- Explicit SA-rectangular deterministic refinement of Corollary 1 across the four SA-rectangular
uncertainty sets (`klSASet`, `fkSASet`, `tvSASet`, `wassersteinSASet`): under Assumption 1 or
Assumption 2, there exists a stationary deterministic policy `d_star : S → A` attaining
`detRobustGain = optimalRobustGain = g_star` from every initial state `s`. -/
theorem cor_stationary_average_optimal_policy_sa [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {δ : ℝ}
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map)
    (hSA : U_map P = klSASet P δ ∨ (∃ k : ℝ, U_map P = fkSASet k P δ) ∨
      U_map P = tvSASet P δ ∨
      (∃ (ms : MetricSpace S) (ℓ : ℝ),
        U_map P = @wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ P δ))
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) :
    ∃ (u_star : S → ℝ) (g_star : ℝ) (d_star : S → A),
      g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution (U_map P) r u_star g_star ∧
      ∀ s, detRobustGain (U_map P) r d_star s = g_star ∧
        optimalRobustGain (U_map P) r s = g_star := by
  obtain ⟨u_star, g_star, -, hg_mem, hSol, -, -, hdet⟩ :=
    cor_stationary_average_optimal_policy hP hU hr
  have hex_lift : ∃ P_sa : S → A → Set (S → ℝ), U_map P = saLift P_sa := by
    rcases hSA with hkl | ⟨k, hfk⟩ | htv | ⟨ms, ℓ, hw⟩
    · exact ⟨_, hkl⟩
    · exact ⟨_, hfk⟩
    · exact ⟨_, htv⟩
    · exact ⟨_, hw⟩
  obtain ⟨P_sa, hP_sa⟩ := hex_lift
  obtain ⟨d_star, hd_star⟩ := hdet P_sa hP_sa
  exact ⟨u_star, g_star, d_star, hg_mem, hSol, hd_star⟩

end TrajectoryAndVerification

end Papers.arxiv_2609_32727
