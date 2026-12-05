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

public import Papers.arxiv_2609_32727.BellmanVerification
public import Papers.arxiv_2609_32727.PerturbationFkEnvelope
public import Papers.arxiv_2609_32727.PerturbationKLTVW
public import Papers.arxiv_2609_32727.SpanBounds
public import Papers.arxiv_2609_32727.TightnessAndHardMDP

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Empirical DR-DMDP Perturbation and Finite-Sample DR-ARL Guarantees

This module formalizes the unified empirical discounted Bellman perturbation analysis (Lemmas 19–20
in Appendix D, `EmpiricalDR_DMDP.tex`), the high-probability empirical DR-DMDP value error bound
(Lemma 27 in Appendix F, `MainResults.tex`), and the main finite-sample theorem for Algorithm 1
(Theorem 1, in Section 3.2 and Appendix F) of Chenyu Lu,
Zijun Chen, and Nian Si, *Distributionally Robust Average-Reward Reinforcement Learning:
Finite-Sample Guarantees under Weak Communication* (`arXiv:2609.32727v1`):

- **Lemma 19 (`lem_empirical_operator_perturbation`)**: uniform fixed-policy Bellman perturbation
  bound `‖T̂_γ^π(v) - T_γ^π(v)‖_∞ ≤ 3 η (1 + Span(v))` on `goodEvent P n η` (`η ≤ 1 / 2`) across all
  eight SA- and S-rectangular KL, `f_k`, TV, and `ℓ`-Wasserstein uncertainty sets.
- **Lemma 20 (`lem_empirical_discounted_value_perturbation`)**: optimal discounted value error bound
  `(1 - γ) ‖v̂_γ^* - v_γ^*‖_∞ ≤ 3 η (1 + Span(v_γ^*))` on `goodEvent P n η`.
- **Lemma 27 (`lem_empirical_dr_dmdp_error`)**: high-probability `1 - β` uniform error bound for the
  empirical optimal discounted value `v̂_γ^*` under `n ≥ (16 / p_∧) log(2 |S|² |A| / β)`.
- **Greedy empirical policy existence (`exists_isGreedyEmpiricalPolicy`)** and **Theorem 1
  (`thm_robust_average_reward_error`)**: simultaneous `Õ(n^{-1/2})` finite-sample guarantees for
  both robust gain estimation (`16` constant) and returned-policy robust average-reward
  suboptimality (`151` constant) across all eight uncertainty configurations.

## Main declarations

- `Papers.arxiv_2609_32727.lem_empirical_operator_perturbation`
- `Papers.arxiv_2609_32727.lem_empirical_discounted_value_perturbation`
- `Papers.arxiv_2609_32727.lem_empirical_dr_dmdp_error`
- `Papers.arxiv_2609_32727.exists_isGreedyEmpiricalPolicy`,
  `Papers.arxiv_2609_32727.thm_robust_average_reward_error_on_goodEvent`,
  `Papers.arxiv_2609_32727.thm_robust_average_reward_error`

## Source correspondence

- `appendices/EmpiricalDR_DMDP.tex` (`arXiv:2609.32727v1`, lines 12–159):
  - `\label{lem:empirical-operator-perturbation}`: `lem_empirical_operator_perturbation`.
  - `\label{lem:empirical-discounted-value-perturbation}`:
    `lem_empirical_discounted_value_perturbation`.
- `sections/SRectangularAndSARectangularDR_AMDP.tex` (lines 168–191) and
  `appendices/MainResults.tex` (lines 17–395):
  - `\label{lem:empirical-dr-dmdp-error}`: `lem_empirical_dr_dmdp_error`.
  - `\label{thm:robust-average-reward-error}`: `thm_robust_average_reward_error_on_goodEvent`,
    `thm_robust_average_reward_error`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Lemmas 19 & 20: Unified Empirical Bellman Operator and Value Perturbation -/

section EmpiricalDMDPPerturbation

variable {S A : Type*}

private lemma eta_nonneg_sc [Fintype S] [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {n : ℕ} {η : ℝ} {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η) :
    0 ≤ η := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨s', hs'⟩ := (isTransitionKernel_iff.mp hP s₀ a₀).exists_pos
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (mem_goodEvent_iff.mp hω s₀ a₀ s')) hs'

private lemma bddAbove_actionSup_sc [Fintype S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    BddAbove ((fun φ : A → ℝ ↦
      sInf ((fun q_s : A → S → ℝ ↦
        ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s)) ''
      {φ | IsProbDist φ}) := by
  obtain ⟨q₀, hq₀⟩ := hState.nonempty s
  refine ⟨∑ a : A, ‖stagePayoff r γ v s a‖, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hbdd_inf : BddBelow ((fun q_s : A → S → ℝ ↦
      ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s) := by
    refine ⟨-∑ a : A, φ a * ‖stagePayoff r γ v s a‖, ?_⟩
    rintro _ ⟨q_s, hq, rfl⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have habs := abs_expect_le_norm (hState.isProbDist hq a) (stagePayoff r γ v s a)
    linarith [mul_le_mul_of_nonneg_left (neg_le.mp ((neg_le_abs _).trans habs)) (hφ.nonneg a)]
  refine (csInf_le hbdd_inf ⟨q₀, hq₀, rfl⟩).trans ?_
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have habs := abs_expect_le_norm (hState.isProbDist hq₀ a) (stagePayoff r γ v s a)
  calc
    φ a * expect (q₀ a) (stagePayoff r γ v s a)
      ≤ φ a * ‖stagePayoff r γ v s a‖ :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) (hφ.nonneg a)
    _ ≤ 1 * ‖stagePayoff r γ v s a‖ :=
        mul_le_mul_of_nonneg_right (hφ.le_one a) (norm_nonneg _)
    _ = ‖stagePayoff r γ v s a‖ := one_mul _

private lemma abs_sSup_image_sub_le_sc {α : Type*} {T : Set α} (hT : T.Nonempty)
    {f g : α → ℝ} (hf : BddAbove (f '' T)) (hg : BddAbove (g '' T)) {B : ℝ}
    (hfg : ∀ x ∈ T, |f x - g x| ≤ B) :
    |sSup (f '' T) - sSup (g '' T)| ≤ B := by
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (csSup_le (hT.image f) ?_),
    sub_le_iff_le_add'.mpr (csSup_le (hT.image g) ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    linarith [(abs_sub_le_iff.mp (hfg x hx)).1, le_csSup hg ⟨x, hx, rfl⟩]
  · rintro _ ⟨x, hx, rfl⟩
    linarith [(abs_sub_le_iff.mp (hfg x hx)).2, le_csSup hf ⟨x, hx, rfl⟩]

/-- **Lemma 19**: across all eight SA- and
S-rectangular KL-divergence, `f_k`-divergence (`k > 1`), total-variation, and `ℓ`-Wasserstein
(`ℓ ≥ 1`) uncertainty sets (`δ ≥ 0`), on the good relative-error event `goodEvent P n η` with
`η ≤ 1 / 2`, simultaneously for every `v : S → ℝ`, stationary randomized policy `π`, and discount
`γ ∈ [0, 1]`, `‖T̂_γ^π(v) - T_γ^π(v)‖_∞ ≤ 3 * η * (1 + spanNorm v)`
(`appendices/EmpiricalDR_DMDP.tex`, lines 12–66). -/
theorem lem_empirical_operator_perturbation_of_shape [Fintype S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hShape : U_map = (fun P' ↦ klSASet P' δ) ∨
      U_map = (fun P' ↦ klSSet P' δ) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSASet k P' δ)) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSSet k P' δ)) ∨
      U_map = (fun P' ↦ tvSASet P' δ) ∨
      U_map = (fun P' ↦ tvSSet P' δ) ∨
      (∃ (ms : MetricSpace S) (ℓ : ℝ), 1 ≤ ℓ ∧
        (U_map = (fun P' ↦ @wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ P' δ) ∨
          U_map = (fun P' ↦ @wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ P' δ))))
    {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η ≤ 1 / 2)
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) :
    ‖sPolicyBellmanOp (U_map (empiricalKernel ω)) r γ π v -
      sPolicyBellmanOp (U_map P) r γ π v‖ ≤ 3 * η * (1 + spanNorm v) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hA : Nonempty A := (isStationaryPolicy_iff.mp hπ s₀).nonempty
  have hη₀ : 0 ≤ η := eta_nonneg_sc hP hω
  have hsp_nn : 0 ≤ 1 + spanNorm v := by linarith [spanNorm_nonneg v]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro s
  rw [Real.norm_eq_abs, Pi.sub_apply]
  rcases hShape with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | rfl | rfl | ⟨ms, ℓ, hℓ, hW⟩
  · exact cor_sa_rec_kl_perturbation hP hr hδ hn hη hω hγ₀ hγ₁ hπ v s
  · exact cor_s_rec_kl_perturbation hP hr hδ hn hη hω hγ₀ hγ₁ hπ v s
  · exact (cor_sa_rec_fk_perturbation hk hP hr hδ hn hη hω hγ₀ hγ₁ hπ v s).trans (by nlinarith)
  · exact (cor_s_rec_fk_perturbation hk hP hr hδ hn hη hω hγ₀ hγ₁ hπ v s).trans (by nlinarith)
  · exact (cor_sa_rec_tv_perturbation hP hr hδ hn hω hγ₀ hγ₁ hπ v s).trans (by nlinarith)
  · exact (cor_s_rec_tv_perturbation hP hr hδ hn hω hγ₀ hγ₁ hπ v s).trans (by nlinarith)
  · let _ : MetricSpace S := ms
    rcases hW with rfl | rfl
    · exact (cor_sa_rec_wasserstein_perturbation hℓ hP hr hδ hn hω hγ₀ hγ₁ hπ v s).trans
        (by nlinarith)
    · exact (cor_s_rec_wasserstein_perturbation hℓ hP hr hδ hn hω hγ₀ hγ₁ hπ v s).trans
        (by nlinarith)

private lemma shape_of_divergence_or_metric [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} {hP : IsTransitionKernel P} {δ : ℝ}
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map) :
    0 ≤ δ ∧
      (U_map = (fun P' ↦ klSASet P' δ) ∨
        U_map = (fun P' ↦ klSSet P' δ) ∨
        (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSASet k P' δ)) ∨
        (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSSet k P' δ)) ∨
        U_map = (fun P' ↦ tvSASet P' δ) ∨
        U_map = (fun P' ↦ tvSSet P' δ) ∨
        (∃ (ms : MetricSpace S) (ℓ : ℝ), 1 ≤ ℓ ∧
          (U_map = (fun P' ↦ @wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ P' δ) ∨
            U_map = (fun P' ↦ @wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ P' δ)))) := by
  rw [isDivergenceUncertainty_iff, isMetricUncertainty_iff] at hU
  rcases hU with ⟨-, hδ, hdiv⟩ | ⟨hδ_pos, hmet⟩
  · refine ⟨hδ, ?_⟩
    rcases hdiv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, hk, rfl, -⟩ | ⟨k, hk, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩)))
  · refine ⟨hδ_pos.le, ?_⟩
    rcases hmet with rfl | rfl | ⟨ms, ℓ, hℓ, hW⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ms, ℓ, hℓ, hW⟩)))))

/-- **Lemma 19**: under Assumption 1
(`IsDivergenceUncertainty`) or Assumption 2 (`IsMetricUncertainty`), on `goodEvent P n η` with
`η ≤ 1 / 2`, simultaneously for all `v`, `π ∈ Π_SR`, and `γ ∈ [0, 1]`,
`‖T̂_γ^π(v) - T_γ^π(v)‖_∞ ≤ 3 * η * (1 + spanNorm v)`. -/
theorem lem_empirical_operator_perturbation [Fintype S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η ≤ 1 / 2)
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) :
    ‖sPolicyBellmanOp (U_map (empiricalKernel ω)) r γ π v -
      sPolicyBellmanOp (U_map P) r γ π v‖ ≤ 3 * η * (1 + spanNorm v) := by
  obtain ⟨hδ, hShape⟩ := shape_of_divergence_or_metric hU
  exact lem_empirical_operator_perturbation_of_shape hP hr hδ hShape hn hη hω hγ₀ hγ₁ hπ v

private lemma norm_optDiscBellmanOp_empirical_sub_le [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hShape : U_map = (fun P' ↦ klSASet P' δ) ∨
      U_map = (fun P' ↦ klSSet P' δ) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSASet k P' δ)) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSSet k P' δ)) ∨
      U_map = (fun P' ↦ tvSASet P' δ) ∨
      U_map = (fun P' ↦ tvSSet P' δ) ∨
      (∃ (ms : MetricSpace S) (ℓ : ℝ), 1 ≤ ℓ ∧
        (U_map = (fun P' ↦ @wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ P' δ) ∨
          U_map = (fun P' ↦ @wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ P' δ))))
    (hState : IsStateUncertaintySet (U_map P)) {n : ℕ} (hn : 1 ≤ n)
    (hState_hat : ∀ ω : SampleSpace S A n, IsStateUncertaintySet (U_map (empiricalKernel ω)))
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {η : ℝ} (hη : η ≤ 1 / 2)
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (v : S → ℝ) :
    ‖optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v -
      optDiscBellmanOp (U_map P) r γ v‖ ≤ 3 * η * (1 + spanNorm v) := by
  have hη₀ : 0 ≤ η := eta_nonneg_sc hP hω
  have hsp_nn : 0 ≤ 1 + spanNorm v := by linarith [spanNorm_nonneg v]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro s
  rw [Real.norm_eq_abs, Pi.sub_apply, optDiscBellmanOp_apply, optDiscBellmanOp_apply]
  refine abs_sSup_image_sub_le_sc ⟨_, isStationaryPolicy_unifPolicy s⟩
    (bddAbove_actionSup_sc (hState_hat ω) r γ v s) (bddAbove_actionSup_sc hState r γ v s) ?_
  intro φ (hφ : IsProbDist φ)
  let π_φ : S → A → ℝ := fun _ ↦ φ
  have hπ_φ : IsStationaryPolicy π_φ := fun _ ↦ hφ
  have hpert := lem_empirical_operator_perturbation_of_shape hP hr hδ hShape hn hη hω hγ₀ hγ₁
    hπ_φ v
  have hs := (norm_le_pi_norm (sPolicyBellmanOp (U_map (empiricalKernel ω)) r γ π_φ v -
    sPolicyBellmanOp (U_map P) r γ π_φ v) s).trans hpert
  simpa [Real.norm_eq_abs, sPolicyBellmanOp_apply, π_φ] using hs

private lemma isStateUncertaintySet_of_shape [Fintype S] [Fintype A]
    {P' : S → A → S → ℝ} (hP' : IsTransitionKernel P') {δ : ℝ} (hδ : 0 ≤ δ)
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hShape : U_map = (fun Q ↦ klSASet Q δ) ∨
      U_map = (fun Q ↦ klSSet Q δ) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun Q ↦ fkSASet k Q δ)) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun Q ↦ fkSSet k Q δ)) ∨
      U_map = (fun Q ↦ tvSASet Q δ) ∨
      U_map = (fun Q ↦ tvSSet Q δ) ∨
      (∃ (ms : MetricSpace S) (ℓ : ℝ), 1 ≤ ℓ ∧
        (U_map = (fun Q ↦ @wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ Q δ) ∨
          U_map = (fun Q ↦ @wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ Q δ)))) :
    IsStateUncertaintySet (U_map P') := by
  rcases hShape with rfl | rfl | ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ | rfl | rfl | ⟨ms, ℓ, hℓ, hW⟩
  · exact ⟨fun s ↦ ⟨P' s, fun a ↦ center_mem_klLocalSet (isTransitionKernel_iff.mp hP' s a) hδ⟩,
      fun _ _ hq a ↦ (mem_klLocalSet_iff.mp (hq a)).1⟩
  · exact ⟨fun s ↦ ⟨P' s, fun a ↦ ⟨isTransitionKernel_iff.mp hP' s a, absCont_refl _⟩,
      by simp only [klDivDist_self, Finset.sum_const_zero]; positivity⟩,
      fun _ _ hq a ↦ (hq.1 a).1⟩
  · exact ⟨fun s ↦ ⟨P' s, fun a ↦ mem_fkLocalSet_iff.mpr
      ⟨isTransitionKernel_iff.mp hP' s a, absCont_refl _, by rw [fkDivDist_self]; exact hδ⟩⟩,
      fun _ _ hq a ↦ (mem_fkLocalSet_iff.mp (hq a)).1⟩
  · exact ⟨fun s ↦ ⟨P' s, fun a ↦ ⟨isTransitionKernel_iff.mp hP' s a, absCont_refl _⟩,
      by simp only [fkDivDist_self, Finset.sum_const_zero]; positivity⟩,
      fun _ _ hq a ↦ (hq.1 a).1⟩
  · exact ⟨fun s ↦ ⟨P' s, fun a ↦ center_mem_tvLocalSet (isTransitionKernel_iff.mp hP' s a) hδ⟩,
      fun _ _ hq a ↦ (mem_tvLocalSet_iff.mp (hq a)).1⟩
  · exact ⟨fun s ↦ ⟨P' s, fun a ↦ isTransitionKernel_iff.mp hP' s a,
      by simp only [finTvDist_self, Finset.sum_const_zero]; positivity⟩,
      fun _ _ hq a ↦ hq.1 a⟩
  · let _ : MetricSpace S := ms
    have hℓ_pos : 0 < ℓ := by linarith
    rcases hW with rfl | rfl
    · exact ⟨fun s ↦ ⟨P' s, fun a ↦
        center_mem_wassersteinLocalSet hℓ (isTransitionKernel_iff.mp hP' s a) hδ⟩,
        fun _ _ hq a ↦ (mem_wassersteinLocalSet_iff.mp (hq a)).1⟩
    · refine ⟨fun s ↦ ⟨P' s, fun a ↦ isTransitionKernel_iff.mp hP' s a, ?_⟩,
        fun _ _ hq a ↦ hq.1 a⟩
      rw [Finset.sum_eq_zero fun a _ ↦ by
        rw [wassersteinDist_self hℓ (isTransitionKernel_iff.mp hP' s a),
          Real.zero_rpow hℓ_pos.ne']]
      positivity

/-- **Lemma 20**: across all eight SA- and
S-rectangular KL, `f_k`, TV, and `ℓ`-Wasserstein uncertainty sets (`δ ≥ 0`), on `goodEvent P n η`
with `η ≤ 1 / 2`, for every `γ ∈ [0, 1)`,
`(1 - γ) * ‖v̂_γ^* - v_γ^*‖_∞ ≤ 3 * η * (1 + spanNorm v_γ^*)`
(`appendices/EmpiricalDR_DMDP.tex`, lines 68–159). -/
theorem lem_empirical_discounted_value_perturbation_of_shape
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hShape : U_map = (fun P' ↦ klSASet P' δ) ∨
      U_map = (fun P' ↦ klSSet P' δ) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSASet k P' δ)) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSSet k P' δ)) ∨
      U_map = (fun P' ↦ tvSASet P' δ) ∨
      U_map = (fun P' ↦ tvSSet P' δ) ∨
      (∃ (ms : MetricSpace S) (ℓ : ℝ), 1 ≤ ℓ ∧
        (U_map = (fun P' ↦ @wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ P' δ) ∨
          U_map = (fun P' ↦ @wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ P' δ))))
    {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η ≤ 1 / 2)
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (1 - γ) * ‖optDiscValue (U_map (empiricalKernel ω)) r γ - optDiscValue (U_map P) r γ‖ ≤
      3 * η * (1 + spanNorm (optDiscValue (U_map P) r γ)) := by
  have hState : IsStateUncertaintySet (U_map P) := isStateUncertaintySet_of_shape hP hδ hShape
  have hState_hat : ∀ ω' : SampleSpace S A n, IsStateUncertaintySet (U_map (empiricalKernel ω')) :=
    fun ω' ↦ isStateUncertaintySet_of_shape (isTransitionKernel_empiricalKernel hn ω') hδ hShape
  set v_hat := optDiscValue (U_map (empiricalKernel ω)) r γ
  set v := optDiscValue (U_map P) r γ
  have hfix_hat : optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v_hat = v_hat :=
    optDiscBellmanOp_optDiscValue (hState_hat ω) r hγ₀ hγ₁
  have hfix : optDiscBellmanOp (U_map P) r γ v = v :=
    optDiscBellmanOp_optDiscValue hState r hγ₀ hγ₁
  have hcontr : ‖optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v_hat -
      optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v‖ ≤ γ * ‖v_hat - v‖ :=
    norm_optDiscBellmanOp_sub_le (hState_hat ω) r hγ₀ v_hat v
  have hpert : ‖optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v -
      optDiscBellmanOp (U_map P) r γ v‖ ≤ 3 * η * (1 + spanNorm v) :=
    norm_optDiscBellmanOp_empirical_sub_le hP hδ hShape hState hn hState_hat hr hη hω hγ₀ hγ₁.le v
  have htri : ‖v_hat - v‖ ≤ γ * ‖v_hat - v‖ + 3 * η * (1 + spanNorm v) := by
    calc
      ‖v_hat - v‖
        = ‖(optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v_hat -
              optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v) +
            (optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v -
              optDiscBellmanOp (U_map P) r γ v)‖ := by
          rw [sub_add_sub_cancel, hfix_hat, hfix]
      _ ≤ ‖optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v_hat -
            optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v‖ +
          ‖optDiscBellmanOp (U_map (empiricalKernel ω)) r γ v -
            optDiscBellmanOp (U_map P) r γ v‖ := norm_add_le _ _
      _ ≤ γ * ‖v_hat - v‖ + 3 * η * (1 + spanNorm v) := add_le_add hcontr hpert
  linarith

/-- **Lemma 20**: under Assumption 1
(`IsDivergenceUncertainty`) or Assumption 2 (`IsMetricUncertainty`), on `goodEvent P n η` with
`η ≤ 1 / 2`, for every `γ ∈ [0, 1)`,
`(1 - γ) * ‖v̂_γ^* - v_γ^*‖_∞ ≤ 3 * η * (1 + spanNorm v_γ^*)`. -/
theorem lem_empirical_discounted_value_perturbation
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η ≤ 1 / 2)
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (1 - γ) * ‖optDiscValue (U_map (empiricalKernel ω)) r γ - optDiscValue (U_map P) r γ‖ ≤
      3 * η * (1 + spanNorm (optDiscValue (U_map P) r γ)) := by
  obtain ⟨hδ, hShape⟩ := shape_of_divergence_or_metric hU
  exact lem_empirical_discounted_value_perturbation_of_shape hP hr hδ hShape hn hη hω hγ₀ hγ₁

end EmpiricalDMDPPerturbation

/-! ### 2. Sample-Size Arithmetic, Greedy Policy Existence, Lemma 27, and Theorem 1 -/

section MainFiniteSampleGuarantees

variable {S A : Type*}

private lemma two_le_card_of_one_le_spanNorm [Fintype S] [Nonempty S] {u : S → ℝ}
    (hu : 1 ≤ spanNorm u) : 2 ≤ Fintype.card S := by
  by_contra hlt
  have hle1 : Fintype.card S ≤ 1 := by omega
  have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hle1
  have hsp0 : spanNorm u ≤ 0 := by
    rw [spanNorm_le_iff]
    intro s s'
    rw [Subsingleton.elim s s', sub_self]
  linarith

private lemma one_le_log_and_sample_regime [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {u_star : S → ℝ} (hu_span : 1 ≤ spanNorm u_star)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {n : ℕ}
    (hn_sample : (16 / minSupport P) *
      Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β) ≤ (n : ℝ)) :
    let L := Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β)
    let w := L / ((n : ℝ) * minSupport P)
    let σ := Real.sqrt w
    let η := goodEventRadius P n β
    16 ≤ n ∧ 1 ≤ L ∧ 1 ≤ L / minSupport P ∧
      w ≤ 1 / 16 ∧ σ ≤ 1 / 4 ∧ (Real.sqrt (n : ℝ))⁻¹ ≤ σ ∧
      η ≤ (1 / 12 + Real.sqrt 2) * σ ∧ η ≤ (3 / 2) * σ ∧ η ≤ 3 / 8 ∧
      9 * η ≤ 14 * σ := by
  intro L w σ η
  have hcardS : (2 : ℝ) ≤ (Fintype.card S : ℝ) :=
    Nat.ofNat_le_cast.mpr (two_le_card_of_one_le_spanNorm hu_span)
  have hcardA : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hp_pos : 0 < minSupport P := minSupport_pos hP
  have hp_le1 : minSupport P ≤ 1 := minSupport_le_one hP
  have hexp1_le : Real.exp 1 ≤ 2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β := by
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h8 : (8 : ℝ) ≤ 2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) := by nlinarith
    have hdiv8 : (8 : ℝ) ≤ 2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β := by
      rw [le_div_iff₀ hβ₀]; nlinarith
    linarith
  have h1_le_L : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 1) hexp1_le
    rwa [Real.log_exp] at this
  have h1_le_Lp : 1 ≤ L / minSupport P := by
    rw [le_div_iff₀ hp_pos]; linarith
  have h16_le_nR : (16 : ℝ) ≤ (n : ℝ) := by
    have hrew : (16 / minSupport P) * L = 16 * (L / minSupport P) := by ring
    linarith
  have h16_le_n : 16 ≤ n := by exact_mod_cast h16_le_nR
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hnp_pos : 0 < (n : ℝ) * minSupport P := mul_pos hn_pos hp_pos
  have hw_nn : 0 ≤ w := div_nonneg (by linarith) hnp_pos.le
  have hw_le : w ≤ 1 / 16 := by
    dsimp only [w]
    rw [div_le_iff₀ hnp_pos]
    have hmul := mul_le_mul_of_nonneg_right hn_sample hp_pos.le
    have hlhs : (16 / minSupport P) * L * minSupport P = 16 * L := by field_simp [hp_pos.ne']
    linarith
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg w
  have hσ_le : σ ≤ 1 / 4 := by
    calc
      σ ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hw_le
      _ = 1 / 4 := by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv_sqrt_n : (Real.sqrt (n : ℝ))⁻¹ ≤ σ := by
    have h1 : (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (1 / (n : ℝ)) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    rw [h1]
    refine Real.sqrt_le_sqrt ?_
    dsimp only [w]
    rw [div_le_div_iff₀ hn_pos hnp_pos]
    have : (n : ℝ) * minSupport P ≤ (n : ℝ) * L :=
      mul_le_mul_of_nonneg_left (hp_le1.trans h1_le_L) hn_pos.le
    linarith
  have hw_le_qσ : w ≤ (1 / 4) * σ := by
    have hsq : w = σ ^ 2 := (Real.sq_sqrt hw_nn).symm
    nlinarith
  have hη_eq : η = w / 3 + Real.sqrt 2 * σ := by
    dsimp only [η, σ, w, L]
    rw [goodEventRadius_def]
    dsimp only
    rw [show 2 * L / ((n : ℝ) * minSupport P) = 2 * (L / ((n : ℝ) * minSupport P)) by ring,
      Real.sqrt_mul zero_le_two]
    ring
  have hη_le1 : η ≤ (1 / 12 + Real.sqrt 2) * σ := by
    rw [hη_eq]; linarith
  have hsqrt2 : Real.sqrt 2 ≤ 17 / 12 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hη_le2 : η ≤ (3 / 2) * σ := hη_le1.trans (mul_le_mul_of_nonneg_right (by linarith) hσ_nn)
  have hη_le3 : η ≤ 3 / 8 := by linarith
  have h9η : 9 * η ≤ 14 * σ := by
    calc
      9 * η ≤ 9 * ((3 / 2) * σ) := mul_le_mul_of_nonneg_left hη_le2 (by norm_num)
      _ ≤ 14 * σ := by linarith
  exact ⟨h16_le_n, h1_le_L, h1_le_Lp, hw_le, hσ_le, hinv_sqrt_n, hη_le1, hη_le2, hη_le3, h9η⟩

/-- Deterministic on-event version of Lemma 27: on
`goodEvent P n (goodEventRadius P n β)` under `n ≥ (16 / p_∧) log(2 |S|² |A| / β)`,
`‖v̂_γ^* - v_γ^*‖_∞ ≤ (14 / (1 - γ)) * √(log(2 |S|² |A| / β) / (n p_∧)) * spanNorm u_star`. -/
theorem lem_empirical_dr_dmdp_error_on_goodEvent
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution (U_map P) r u_star g_star)
    (hu_span : 1 ≤ spanNorm u_star)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {n : ℕ}
    (hn_sample : (16 / minSupport P) *
      Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β) ≤ (n : ℝ))
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n (goodEventRadius P n β)) :
    ‖optDiscValue (U_map (empiricalKernel ω)) r γ - optDiscValue (U_map P) r γ‖ ≤
      (14 / (1 - γ)) *
        Real.sqrt (Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β) /
          ((n : ℝ) * minSupport P)) *
        spanNorm u_star := by
  obtain ⟨h16_le_n, -, -, -, -, -, -, -, hη_le3, h9η⟩ :=
    one_le_log_and_sample_regime hP hu_span hβ₀ hβ₁ hn_sample
  have hn1 : 1 ≤ n := by omega
  have hState : IsStateUncertaintySet (U_map P) :=
    isStateUncertaintySet_of_divergence_or_metric hP hU
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set η := goodEventRadius P n β
  set L := Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β)
  set σ := Real.sqrt (L / ((n : ℝ) * minSupport P))
  have hη₀ : 0 ≤ η := eta_nonneg_sc hP hω
  have hpert := lem_empirical_discounted_value_perturbation hP hU hr hn1
    (hη_le3.trans (by norm_num)) hω hγ₀.le hγ₁
  have hspan_v := lem_discounted_value_span_bound hState hSol hγ₀ hγ₁
  have hchain : (1 - γ) *
      ‖optDiscValue (U_map (empiricalKernel ω)) r γ - optDiscValue (U_map P) r γ‖ ≤
      14 * σ * spanNorm u_star := by
    calc
      (1 - γ) * ‖optDiscValue (U_map (empiricalKernel ω)) r γ - optDiscValue (U_map P) r γ‖
        ≤ 3 * η * (1 + spanNorm (optDiscValue (U_map P) r γ)) := hpert
      _ ≤ 3 * η * (1 + 2 * spanNorm u_star) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 9 * η * spanNorm u_star := by nlinarith
      _ ≤ (14 * σ) * spanNorm u_star :=
          mul_le_mul_of_nonneg_right h9η (by linarith)
  rw [show (14 / (1 - γ)) * σ * spanNorm u_star = (14 * σ * spanNorm u_star) / (1 - γ) by ring,
    le_div_iff₀ h1γ]
  linarith

/-- **Lemma 27**: under Assumption 1
(`IsDivergenceUncertainty`) or Assumption 2 (`IsMetricUncertainty`), for any constant-gain Bellman
solution `(u_star, g_star)` with `1 ≤ spanNorm u_star`, `β ∈ (0, 1)`, `γ ∈ (0, 1)`, and
`n ≥ (16 / p_∧) log(2 |S|² |A| / β)`, the empirical optimal discounted value `v̂_γ^*` satisfies
`‖v̂_γ^* - v_γ^*‖_∞ ≤ (14 / (1 - γ)) √(log(2 |S|² |A| / β) / (n p_∧)) spanNorm u_star` with
generative probability at least `1 - β` (`appendices/MainResults.tex`, lines 17–95). -/
theorem lem_empirical_dr_dmdp_error
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution (U_map P) r u_star g_star)
    (hu_span : 1 ≤ spanNorm u_star)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {n : ℕ}
    (hn_sample : (16 / minSupport P) *
      Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β) ≤ (n : ℝ)) :
    1 - β ≤ generativeProb P hP n
      {ω : SampleSpace S A n |
        ‖optDiscValue (U_map (empiricalKernel ω)) r γ - optDiscValue (U_map P) r γ‖ ≤
          (14 / (1 - γ)) *
            Real.sqrt (Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β) /
              ((n : ℝ) * minSupport P)) *
            spanNorm u_star} := by
  have hn1 : 1 ≤ n := by
    obtain ⟨h16, -⟩ := one_le_log_and_sample_regime hP hu_span hβ₀ hβ₁ hn_sample
    omega
  exact (one_sub_le_generativeProb_goodEvent hP hn1 hβ₀ hβ₁).trans
    (generativeProb_mono hP n fun ω hω ↦
      lem_empirical_dr_dmdp_error_on_goodEvent hP hU hr hSol hu_span hβ₀ hβ₁ hγ₀ hγ₁ hn_sample hω)

private lemma exists_stationaryPolicy_eq_optDiscBellmanOp [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) :
    ∃ π_star : S → A → ℝ, IsStationaryPolicy π_star ∧
      sPolicyBellmanOp P_set r γ π_star v = optDiscBellmanOp P_set r γ v := by
  have hex : ∀ s : S, ∃ φ_s : A → ℝ, IsProbDist φ_s ∧
      sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ_s a * expect (q_s a) (stagePayoff r γ v s a)) ''
        P_set s) = optDiscBellmanOp P_set r γ v s := fun s ↦ by
    let Y : Set (A → ℝ) := {φ | IsProbDist φ}
    let F : (A → ℝ) → ℝ := fun φ ↦
      sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) ''
        P_set s)
    let M : ℝ := ∑ a : A, ‖stagePayoff r γ v s a‖
    have hbdd_inf : ∀ φ : A → ℝ, IsProbDist φ → BddBelow ((fun q_s : A → S → ℝ ↦
        ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s) := fun φ hφ ↦ by
      refine ⟨-∑ a : A, φ a * ‖stagePayoff r γ v s a‖, ?_⟩
      rintro _ ⟨q_s, hq, rfl⟩
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have habs := abs_expect_le_norm (hState.isProbDist hq a) (stagePayoff r γ v s a)
      linarith [mul_le_mul_of_nonneg_left (neg_le.mp ((neg_le_abs _).trans habs)) (hφ.nonneg a)]
    have hF_lip : ∀ φ₁ ∈ Y, ∀ φ₂ ∈ Y, |F φ₁ - F φ₂| ≤ M * ‖φ₁ - φ₂‖ := fun φ₁ hφ₁ φ₂ hφ₂ ↦ by
      have hle : ∀ {ψ₁ ψ₂ : A → ℝ}, IsProbDist ψ₁ → IsProbDist ψ₂ →
          F ψ₁ - F ψ₂ ≤ M * ‖ψ₁ - ψ₂‖ := fun {ψ₁ ψ₂} hψ₁ hψ₂ ↦ by
        rw [sub_le_comm]
        refine le_csInf ((hState.nonempty s).image _) ?_
        rintro _ ⟨q_s, hq, rfl⟩
        rw [sub_le_iff_le_add]
        calc
          F ψ₁ ≤ ∑ a : A, ψ₁ a * expect (q_s a) (stagePayoff r γ v s a) :=
            csInf_le (hbdd_inf ψ₁ hψ₁) ⟨q_s, hq, rfl⟩
          _ = (∑ a : A, ψ₂ a * expect (q_s a) (stagePayoff r γ v s a)) +
              ∑ a : A, (ψ₁ a - ψ₂ a) * expect (q_s a) (stagePayoff r γ v s a) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ ≤ (∑ a : A, ψ₂ a * expect (q_s a) (stagePayoff r γ v s a)) + M * ‖ψ₁ - ψ₂‖ := by
              refine add_le_add_right ?_ _
              rw [Finset.sum_mul]
              refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun a _ ↦ ?_))
              rw [abs_mul, mul_comm (‖stagePayoff r γ v s a‖)]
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
    obtain ⟨φ_s, hφ_s, hmax⟩ := isCompact_setOf_isProbDist.exists_isMaxOn
      ⟨_, isStationaryPolicy_unifPolicy s⟩ hF_cont
    have hbdd_sup : BddAbove (F '' Y) := ⟨F φ_s, by rintro _ ⟨φ, hφ, rfl⟩; exact hmax hφ⟩
    refine ⟨φ_s, hφ_s, le_antisymm (le_csSup hbdd_sup ⟨φ_s, hφ_s, rfl⟩)
      (csSup_le ⟨F φ_s, φ_s, hφ_s, rfl⟩ ?_)⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact hmax hφ
  choose π_star hπ_star hπ_eq using hex
  exact ⟨π_star, hπ_star, funext hπ_eq⟩

/-- Existence of a greedy empirical policy returned by Algorithm 1 (`DR-ARL`) for every sample
outcome `ω ∈ SampleSpace S A n` when `n ≥ 2` (`sections/SRectangularAndSARectangularDR_AMDP.tex`,
lines 149–162). -/
theorem exists_isGreedyEmpiricalPolicy [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} {hP : IsTransitionKernel P}
    {δ : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map)
    (r : S → A → S → ℝ) {n : ℕ} (hn : 2 ≤ n) (ω : SampleSpace S A n) :
    ∃ π_hat : S → A → ℝ, IsGreedyEmpiricalPolicy U_map r n ω π_hat := by
  obtain ⟨hδ, hShape⟩ := shape_of_divergence_or_metric hU
  have hState_hat : IsStateUncertaintySet (U_map (empiricalKernel ω)) :=
    isStateUncertaintySet_of_shape (isTransitionKernel_empiricalKernel (by omega) ω) hδ hShape
  have hsqrt : 1 < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hn)
  have hγ₀ : 0 ≤ discountSchedule n := by
    rw [discountSchedule_def]
    linarith [inv_le_one_of_one_le₀ hsqrt.le]
  have hγ₁ : discountSchedule n < 1 := by
    rw [discountSchedule_def]
    linarith [inv_pos.mpr (zero_lt_one.trans hsqrt)]
  set v_hat := optDiscValue (U_map (empiricalKernel ω)) r (discountSchedule n)
  obtain ⟨π_hat, hπ_hat, hπ_eq⟩ :=
    exists_stationaryPolicy_eq_optDiscBellmanOp hState_hat r (discountSchedule n) v_hat
  rw [optDiscBellmanOp_optDiscValue hState_hat r hγ₀ hγ₁] at hπ_eq
  exact ⟨π_hat, isGreedyEmpiricalPolicy_iff.mpr ⟨hπ_hat, hπ_eq⟩⟩

private lemma discountSchedule_bounds {n : ℕ} (hn : 16 ≤ n) :
    0 < discountSchedule n ∧ discountSchedule n < 1 ∧
      1 - discountSchedule n = (Real.sqrt (n : ℝ))⁻¹ := by
  have hn_R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : 4 ≤ Real.sqrt (n : ℝ) := by
    calc
      (4 : ℝ) = Real.sqrt 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_R
  have hinv_pos : 0 < (Real.sqrt (n : ℝ))⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hsqrt
  rw [discountSchedule_def]
  exact ⟨by linarith, by linarith, by ring⟩

/-- Deterministic simultaneous on-event version of **Theorem 1**
(`\label{thm:robust-average-reward-error}`, `appendices/MainResults.tex` lines 137–395): on the
single good event `goodEvent P n (goodEventRadius P n β)` under `n ≥ (16 / p_∧) log(2 |S|² |A| / β)`
and `1 ≤ spanNorm u_star`, Algorithm 1's value estimator `drArlValueEst` and *every* greedy
empirical policy `π_hat` (`IsGreedyEmpiricalPolicy U_map r n ω π_hat`, including
`detPolicy (drArlSAPolicy ...)` under SA-rectangularity) simultaneously satisfy the gain-estimation
bound (`16` constant) and the policy suboptimality bound (`151` constant). -/
theorem thm_robust_average_reward_error_on_goodEvent
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution (U_map P) r u_star g_star)
    (hu_span : 1 ≤ spanNorm u_star)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {n : ℕ}
    (hn_sample : (16 / minSupport P) *
      Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β) ≤ (n : ℝ))
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n (goodEventRadius P n β)) :
    let L := Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β)
    ‖drArlValueEst U_map r n ω - Function.const S g_star‖ ≤
        (16 * spanNorm u_star / Real.sqrt ((n : ℝ) * minSupport P)) * Real.sqrt L ∧
      ∀ π_hat : S → A → ℝ, IsGreedyEmpiricalPolicy U_map r n ω π_hat →
        ‖Function.const S g_star - stationaryRobustGain (U_map P) r π_hat‖ ≤
          (151 * spanNorm u_star / (Real.sqrt (n : ℝ) * minSupport P)) * L := by
  intro L
  obtain ⟨h16_le_n, h1_le_L, h1_le_Lp, -, -, hinv_sqrt_n, -, hη_le2, hη_le3, h9η⟩ :=
    one_le_log_and_sample_regime hP hu_span hβ₀ hβ₁ hn_sample
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hγ_pos, hγ_lt1, h1_sub_γ⟩ := discountSchedule_bounds h16_le_n
  have hState : IsStateUncertaintySet (U_map P) :=
    isStateUncertaintySet_of_divergence_or_metric hP hU
  have hConv : ∀ s, Convex ℝ (U_map P s) := convex_of_divergence_or_metric hP hU
  have hopt_eq : ∀ s, optimalRobustGain (U_map P) r s = g_star :=
    optimalRobustGain_eq_of_isConstantGainSolution hState hConv hSol
  set γ_n := discountSchedule n
  set v_hat := optDiscValue (U_map (empiricalKernel ω)) r γ_n
  set v_n := optDiscValue (U_map P) r γ_n
  set η := goodEventRadius P n β
  set w := L / ((n : ℝ) * minSupport P)
  set σ := Real.sqrt w
  have hη₀ : 0 ≤ η := eta_nonneg_sc hP hω
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hp_pos : 0 < minSupport P := minSupport_pos hP
  have hpert_val := lem_empirical_discounted_value_perturbation hP hU hr hn1
    (hη_le3.trans (by norm_num)) hω hγ_pos.le hγ_lt1
  have hspan_vn := lem_discounted_value_span_bound hState hSol hγ_pos hγ_lt1
  have hbridge := lem_discounted_average_reward_bridge hState hSol hγ_pos hγ_lt1
  have hdiff_9η : (1 - γ_n) * ‖v_hat - v_n‖ ≤ 9 * η * spanNorm u_star := by
    calc
      (1 - γ_n) * ‖v_hat - v_n‖
        ≤ 3 * η * (1 + spanNorm v_n) := hpert_val
      _ ≤ 3 * η * (1 + 2 * spanNorm u_star) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 9 * η * spanNorm u_star := by nlinarith
  have hdr_eq : drArlValueEst U_map r n ω = (1 - γ_n) • v_hat := by
    rw [drArlValueEst_def, h1_sub_γ]
  have hval_raw : ‖drArlValueEst U_map r n ω - Function.const S g_star‖ ≤
      (9 * η + 2 * (Real.sqrt (n : ℝ))⁻¹) * spanNorm u_star := by
    calc
      ‖drArlValueEst U_map r n ω - Function.const S g_star‖
        = ‖(1 - γ_n) • (v_hat - v_n) + ((1 - γ_n) • v_n - Function.const S g_star)‖ := by
          rw [hdr_eq, smul_sub, sub_add_sub_cancel]
      _ ≤ ‖(1 - γ_n) • (v_hat - v_n)‖ + ‖(1 - γ_n) • v_n - Function.const S g_star‖ :=
          norm_add_le _ _
      _ = (1 - γ_n) * ‖v_hat - v_n‖ + ‖(1 - γ_n) • v_n - Function.const S g_star‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sub_pos.mpr hγ_lt1).le]
      _ ≤ 9 * η * spanNorm u_star + 2 * (1 - γ_n) * spanNorm u_star :=
          add_le_add hdiff_9η hbridge
      _ = (9 * η + 2 * (Real.sqrt (n : ℝ))⁻¹) * spanNorm u_star := by
          rw [h1_sub_γ]; ring
  have hσ_rewrite : σ = Real.sqrt L / Real.sqrt ((n : ℝ) * minSupport P) := by
    dsimp only [σ, w]
    exact Real.sqrt_div (by linarith) _
  have hval_bound : ‖drArlValueEst U_map r n ω - Function.const S g_star‖ ≤
      (16 * spanNorm u_star / Real.sqrt ((n : ℝ) * minSupport P)) * Real.sqrt L := by
    have h16σ : (9 * η + 2 * (Real.sqrt (n : ℝ))⁻¹) * spanNorm u_star ≤
        16 * σ * spanNorm u_star :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine hval_raw.trans (h16σ.trans_eq ?_)
    rw [hσ_rewrite]
    ring
  refine ⟨hval_bound, fun π_hat hπ_greedy ↦ ?_⟩
  obtain ⟨hπ_stat, hπ_fix⟩ := isGreedyEmpiricalPolicy_iff.mp hπ_greedy
  have hpert_pol := lem_empirical_operator_perturbation hP hU hr hn1 (hη_le3.trans (by norm_num))
    hω hγ_pos.le hγ_lt1.le hπ_stat v_hat
  have hdisc_lb : v_hat - Function.const S (3 * η * (1 + spanNorm v_hat)) ≤
      sPolicyBellmanOp (U_map P) r γ_n π_hat v_hat := fun s ↦ by
    have hs := (norm_le_pi_norm (sPolicyBellmanOp (U_map (empiricalKernel ω)) r γ_n π_hat v_hat -
      sPolicyBellmanOp (U_map P) r γ_n π_hat v_hat) s).trans hpert_pol
    rw [hπ_fix, Real.norm_eq_abs, Pi.sub_apply] at hs
    simp only [Pi.sub_apply, Function.const_apply]
    linarith [(abs_sub_le_iff.mp hs).1]
  have hgain_lb : ∀ s : S,
      (1 - γ_n) * Finset.univ.inf' Finset.univ_nonempty v_hat - 3 * η * (1 + spanNorm v_hat) ≤
        stationaryRobustGain (U_map P) r π_hat s :=
    le_stationaryRobustGain_of_disc_bellman_lb hState hπ_stat hγ_pos.le hγ_lt1.le hdisc_lb
  have hgain_ub : ∀ s : S, stationaryRobustGain (U_map P) r π_hat s ≤ g_star := fun s ↦
    (stationaryRobustGain_le_optimalRobustGain hState r hπ_stat s).trans_eq (hopt_eq s)
  obtain ⟨x_min, -, hx_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v_hat
  have hg_sub_min : g_star - (1 - γ_n) * Finset.univ.inf' Finset.univ_nonempty v_hat ≤
      (9 * η + 2 * (Real.sqrt (n : ℝ))⁻¹) * spanNorm u_star := by
    rw [hx_min, h1_sub_γ]
    have hpt := (norm_le_pi_norm (drArlValueEst U_map r n ω - Function.const S g_star)
      x_min).trans hval_raw
    rw [Real.norm_eq_abs, Pi.sub_apply, drArlValueEst_apply, Function.const_apply] at hpt
    linarith [(abs_sub_le_iff.mp hpt).2]
  have hnorm_diff : ‖v_hat - v_n‖ ≤ 9 * Real.sqrt (n : ℝ) * η * spanNorm u_star := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_9η hsqrt_n_pos.le
    rw [h1_sub_γ, ← mul_assoc, mul_inv_cancel₀ hsqrt_n_pos.ne', one_mul] at hmul
    linarith
  have hspan_vhat : spanNorm v_hat ≤ (2 + 18 * Real.sqrt (n : ℝ) * η) * spanNorm u_star := by
    calc
      spanNorm v_hat = spanNorm (v_n + (v_hat - v_n)) := by rw [add_sub_cancel]
      _ ≤ spanNorm v_n + spanNorm (v_hat - v_n) := spanNorm_add_le _ _
      _ ≤ 2 * spanNorm u_star + 2 * ‖v_hat - v_n‖ :=
          add_le_add hspan_vn (spanNorm_le_two_mul_norm _)
      _ ≤ 2 * spanNorm u_star + 2 * (9 * Real.sqrt (n : ℝ) * η * spanNorm u_star) := by linarith
      _ = (2 + 18 * Real.sqrt (n : ℝ) * η) * spanNorm u_star := by ring
  have hpol_step1 : ∀ s : S, |g_star - stationaryRobustGain (U_map P) r π_hat s| ≤
      (2 * (Real.sqrt (n : ℝ))⁻¹ + 18 * η + 54 * Real.sqrt (n : ℝ) * η ^ 2) * spanNorm u_star :=
    fun s ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (hgain_ub s))]
      have h1 := hgain_lb s
      have h3η : 3 * η * (1 + spanNorm v_hat) ≤
          (9 * η + 54 * Real.sqrt (n : ℝ) * η ^ 2) * spanNorm u_star := by
        calc
          3 * η * (1 + spanNorm v_hat)
            ≤ 3 * η * (spanNorm u_star + (2 + 18 * Real.sqrt (n : ℝ) * η) * spanNorm u_star) :=
              mul_le_mul_of_nonneg_left (add_le_add hu_span hspan_vhat) (by positivity)
          _ = (9 * η + 54 * Real.sqrt (n : ℝ) * η ^ 2) * spanNorm u_star := by ring
      linarith
  have hsqrt_Lp : Real.sqrt n * σ = Real.sqrt (L / minSupport P) := by
    dsimp only [σ, w]
    rw [← Real.sqrt_mul hn_pos.le,
      show (n : ℝ) * (L / ((n : ℝ) * minSupport P)) = L / minSupport P by
        field_simp [hn_pos.ne', hp_pos.ne']]
  have hη_sq : Real.sqrt (n : ℝ) * η ^ 2 ≤
      (9 / 4) * (Real.sqrt (n : ℝ))⁻¹ * (L / minSupport P) := by
    have hsq : η ^ 2 ≤ (9 / 4) * w := by
      have := pow_le_pow_left₀ hη₀ hη_le2 2
      calc
        η ^ 2 ≤ ((3 / 2) * σ) ^ 2 := this
        _ = (9 / 4) * σ ^ 2 := by ring
        _ = (9 / 4) * w := by rw [Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
    calc
      Real.sqrt (n : ℝ) * η ^ 2
        ≤ Real.sqrt (n : ℝ) * ((9 / 4) * (L / ((n : ℝ) * minSupport P))) :=
          mul_le_mul_of_nonneg_left hsq hsqrt_n_pos.le
      _ = (9 / 4) * (Real.sqrt (n : ℝ))⁻¹ * (L / minSupport P) := by
          have hdenom : (n : ℝ) * minSupport P =
              Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) * minSupport P := by
            rw [Real.mul_self_sqrt hn_pos.le]
          rw [hdenom]
          field_simp [hsqrt_n_pos.ne', hp_pos.ne']
  have hη_lin : η ≤ (3 / 2) * (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (L / minSupport P) := by
    have : σ = (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (L / minSupport P) := by
      rw [← hsqrt_Lp, ← mul_assoc, inv_mul_cancel₀ hsqrt_n_pos.ne', one_mul]
    rw [this] at hη_le2
    linarith
  have hsqrt_Lp_le : Real.sqrt (L / minSupport P) ≤ L / minSupport P := by
    have hsq_self : L / minSupport P =
        Real.sqrt (L / minSupport P) * Real.sqrt (L / minSupport P) :=
      (Real.mul_self_sqrt (by linarith)).symm
    have h1_sqrt : 1 ≤ Real.sqrt (L / minSupport P) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h1_le_Lp
    nlinarith
  have hcoeff_151 :
      2 * (Real.sqrt (n : ℝ))⁻¹ + 18 * η + 54 * Real.sqrt (n : ℝ) * η ^ 2 ≤
        151 * (Real.sqrt (n : ℝ))⁻¹ * (L / minSupport P) := by
    have h1 : 2 * (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * (Real.sqrt (n : ℝ))⁻¹ * (L / minSupport P) := by
      have := mul_le_mul_of_nonneg_left h1_le_Lp (by positivity : 0 ≤ 2 * (Real.sqrt (n : ℝ))⁻¹)
      linarith
    have h2 : 18 * η ≤ 27 * (Real.sqrt (n : ℝ))⁻¹ * (L / minSupport P) := by
      calc
        18 * η ≤ 18 * ((3 / 2) * (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (L / minSupport P)) :=
          mul_le_mul_of_nonneg_left hη_lin (by norm_num)
        _ = 27 * (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (L / minSupport P) := by ring
        _ ≤ 27 * (Real.sqrt (n : ℝ))⁻¹ * (L / minSupport P) :=
          mul_le_mul_of_nonneg_left hsqrt_Lp_le (by positivity)
    have h3 : 54 * Real.sqrt (n : ℝ) * η ^ 2 ≤
        (243 / 2) * (Real.sqrt (n : ℝ))⁻¹ * (L / minSupport P) := by
      linarith
    have hsum : (2 + 27 + 243 / 2 : ℝ) ≤ 151 := by norm_num
    have hinv_Lp_nn : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ * (L / minSupport P) := by positivity
    nlinarith
  have hrhs_nn : 0 ≤ (151 * spanNorm u_star / (Real.sqrt (n : ℝ) * minSupport P)) * L := by
    have : 0 ≤ spanNorm u_star := by linarith
    positivity
  rw [pi_norm_le_iff_of_nonneg hrhs_nn]
  intro s
  rw [Real.norm_eq_abs, Pi.sub_apply, Function.const_apply]
  refine (hpol_step1 s).trans ?_
  calc
    (2 * (Real.sqrt (n : ℝ))⁻¹ + 18 * η + 54 * Real.sqrt (n : ℝ) * η ^ 2) * spanNorm u_star
      ≤ (151 * (Real.sqrt (n : ℝ))⁻¹ * (L / minSupport P)) * spanNorm u_star :=
        mul_le_mul_of_nonneg_right hcoeff_151 (by linarith)
    _ = (151 * spanNorm u_star / (Real.sqrt (n : ℝ) * minSupport P)) * L := by
        field_simp [hsqrt_n_pos.ne', hp_pos.ne']

/-- **Theorem 1**: under Assumption 1
(`IsDivergenceUncertainty`) or Assumption 2 (`IsMetricUncertainty`), for any solution
`(u_star, g_star)` of the constant-gain optimal average-reward Bellman equation with
`1 ≤ spanNorm u_star` (Section 2.3 standing assumption), any `β ∈ (0, 1)`, any sample size
`n ≥ (16 / p_∧) log(2 |S|² |A| / β)`, and any greedy empirical policy output `π_hat ω` of
Algorithm 1 (`DR-ARL`), with generative probability at least `1 - β`, both the gain-estimation
bound `\eqref{equ:value_error}` (`16` constant) and the policy suboptimality bound
`\eqref{equ:policy_error}` (`151` constant) hold simultaneously (`arXiv:2609.32727v1`,
`sections/SRectangularAndSARectangularDR_AMDP.tex` lines 168–191, proof in
`appendices/MainResults.tex` lines 137–395). -/
theorem thm_robust_average_reward_error
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution (U_map P) r u_star g_star)
    (hu_span : 1 ≤ spanNorm u_star)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {n : ℕ}
    (hn_sample : (16 / minSupport P) *
      Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β) ≤ (n : ℝ))
    {π_hat : SampleSpace S A n → S → A → ℝ}
    (hπ_hat : ∀ ω, IsGreedyEmpiricalPolicy U_map r n ω (π_hat ω)) :
    let L := Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β)
    1 - β ≤ generativeProb P hP n
      {ω : SampleSpace S A n |
        ‖drArlValueEst U_map r n ω - Function.const S g_star‖ ≤
            (16 * spanNorm u_star / Real.sqrt ((n : ℝ) * minSupport P)) * Real.sqrt L ∧
          ‖Function.const S g_star - stationaryRobustGain (U_map P) r (π_hat ω)‖ ≤
            (151 * spanNorm u_star / (Real.sqrt (n : ℝ) * minSupport P)) * L} := by
  intro L
  have hn1 : 1 ≤ n := by
    obtain ⟨h16, -⟩ := one_le_log_and_sample_regime hP hu_span hβ₀ hβ₁ hn_sample
    omega
  refine (one_sub_le_generativeProb_goodEvent hP hn1 hβ₀ hβ₁).trans
    (generativeProb_mono hP n fun ω hω ↦ ?_)
  obtain ⟨hval, hpol⟩ :=
    thm_robust_average_reward_error_on_goodEvent hP hU hr hSol hu_span hβ₀ hβ₁ hn_sample hω
  exact ⟨hval, hpol (π_hat ω) (hπ_hat ω)⟩

private lemma exists_hardMDP_klSSet_witness :
    ∃ (P : Fin 3 → Fin 2 → Fin 3 → ℝ) (hP : IsTransitionKernel P)
      (r : Fin 3 → Fin 2 → Fin 3 → ℝ) (u_star : Fin 3 → ℝ) (g_star : ℝ),
      ¬ (inducedMatrix P (detPolicy (fun _ ↦ 0))).IsUnichain ∧
      IsDivergenceUncertainty P hP (1 / 32) (fun P' ↦ klSSet P' (1 / 32)) ∧
      IsRewardBounded r ∧
      IsConstantGainSolution (klSSet P (1 / 32)) r u_star g_star ∧
      1 ≤ spanNorm u_star ∧
      spanNorm u_star ≤
        (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card (Fin 3) - 1) - 1) := by
  let P0 := hardMDPKernel (1 / 2)
  let r0 := hardMDPReward
  let δ : ℝ := 1 / 32
  have hP0 : IsTransitionKernel P0 :=
    isTransitionKernel_hardMDPKernel (p := 1 / 2) (by norm_num) (by norm_num)
  have hWC0 : IsWeaklyCommunicating P0 hP0 :=
    isWeaklyCommunicating_hardMDPKernel (p := 1 / 2) (by norm_num) (by norm_num)
  have hNotUni0 : ¬ (inducedMatrix P0 (detPolicy (fun _ ↦ 0))).IsUnichain :=
    not_isUnichain_hardMDPKernel_action0 (p := 1 / 2) (by norm_num) (by norm_num)
  have hr0 : IsRewardBounded r0 := isRewardBounded_hardMDPReward
  have hmin0 : minSupport P0 = 1 / 2 := by
    rw [minSupport_hardMDPKernel (p := 1 / 2) (by norm_num) (by norm_num)]
    norm_num
  have hδ_rad : δ ≤ minSupport P0 / (8 * (Fintype.card (Fin 2) : ℝ)) := by
    rw [hmin0]
    norm_num [δ, Fintype.card_fin]
  obtain ⟨u_star, g_star, -, hSol, hub⟩ :=
    thm_kl_bias_span_bound hP0 hWC0 hr0 (by norm_num [δ]) (Or.inr ⟨rfl, hδ_rad⟩)
  have hDiv : IsDivergenceUncertainty P0 hP0 δ (fun P' ↦ klSSet P' δ) := by
    rw [isDivergenceUncertainty_iff]
    refine ⟨hWC0, by norm_num [δ], Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
    have hexp := Real.add_one_le_exp (-(Fintype.card (Fin 2) : ℝ) * δ)
    rw [hmin0]
    norm_num [δ, Fintype.card_fin] at hexp ⊢
    linarith
  have hState0 : IsStateUncertaintySet (klSSet P0 δ) :=
    isStateUncertaintySet_klSSet hP0 (by norm_num [δ])
  let φ0 : Fin 2 → ℝ := detPolicy (fun _ : Fin 3 ↦ (0 : Fin 2)) 1
  have hφ0 : IsProbDist φ0 := isStationaryPolicy_detPolicy _ 1
  have hg1 : 1 ≤ g_star := by
    have hb1 : optDiscBellmanOp (klSSet P0 δ) r0 1 u_star 1 = u_star 1 + g_star := by
      rw [← optAvgBellmanOp_eq_optDiscBellmanOp_one]
      exact congr_fun (isConstantGainSolution_iff.mp hSol) 1
    rw [optDiscBellmanOp_apply] at hb1
    have hle_sup := le_csSup (bddAbove_actionSup_sc hState0 r0 1 u_star 1) ⟨φ0, hφ0, rfl⟩
    have hinf_ge : 1 + u_star 1 ≤ sInf ((fun q_s : Fin 2 → Fin 3 → ℝ ↦
        ∑ a : Fin 2, φ0 a * expect (q_s a) (stagePayoff r0 1 u_star 1 a)) '' klSSet P0 δ 1) := by
      refine le_csInf ((hState0.nonempty 1).image _) ?_
      rintro _ ⟨q_s, hq, rfl⟩
      have hq0_prob : IsProbDist (q_s 0) := (hq.1 0).1
      have hq0_ac : AbsCont (q_s 0) (P0 1 0) := (hq.1 0).2
      have hq00 : q_s 0 0 = 0 := hq0_ac 0 (by simp [P0, hardMDPKernel_apply])
      have hq02 : q_s 0 2 = 0 := hq0_ac 2 (by simp [P0, hardMDPKernel_apply])
      have hq01 : q_s 0 1 = 1 := by
        have hsum := hq0_prob.sum_eq_one
        rw [Fin.sum_univ_three, hq00, hq02] at hsum
        linarith
      dsimp only
      rw [Fin.sum_univ_two]
      simp [φ0, expect_def, Fin.sum_univ_three, hq00, hq01, hq02, stagePayoff_apply, r0,
        hardMDPReward_apply]
    dsimp only at hle_sup
    linarith [hinf_ge.trans hle_sup]
  have hu_span : 1 ≤ spanNorm u_star := by
    have hb0 : optDiscBellmanOp (klSSet P0 δ) r0 1 u_star 0 = u_star 0 + g_star := by
      rw [← optAvgBellmanOp_eq_optDiscBellmanOp_one]
      exact congr_fun (isConstantGainSolution_iff.mp hSol) 0
    have hP0_mem : P0 0 ∈ klSSet P0 δ 0 :=
      ⟨fun a ↦ ⟨hP0 0 a, absCont_refl _⟩, by
        simp only [klDivDist_self, Finset.sum_const_zero]; positivity⟩
    let M := max (u_star 1) (u_star 2)
    have hsup_le : optDiscBellmanOp (klSSet P0 δ) r0 1 u_star 0 ≤
        (1 / 2) * u_star 0 + (1 / 2) * M := by
      rw [optDiscBellmanOp_apply]
      refine csSup_le ⟨_, φ0, hφ0, rfl⟩ ?_
      rintro _ ⟨φ, hφ, rfl⟩
      have hbdd_inf : BddBelow ((fun q_s : Fin 2 → Fin 3 → ℝ ↦
          ∑ a : Fin 2, φ a * expect (q_s a) (stagePayoff r0 1 u_star 0 a)) '' klSSet P0 δ 0) := by
        refine ⟨-∑ a : Fin 2, φ a * ‖stagePayoff r0 1 u_star 0 a‖, ?_⟩
        rintro _ ⟨q_s, hq, rfl⟩
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have habs := abs_expect_le_norm (hState0.isProbDist hq a) (stagePayoff r0 1 u_star 0 a)
        linarith [mul_le_mul_of_nonneg_left (neg_le.mp ((neg_le_abs _).trans habs)) (hφ.nonneg a)]
      refine (csInf_le hbdd_inf ⟨P0 0, hP0_mem, rfl⟩).trans ?_
      have hφ_sum : φ 0 + φ 1 = 1 := by simpa [Fin.sum_univ_two] using hφ.sum_eq_one
      have hφ0_nn := hφ.nonneg 0
      have hφ1_nn := hφ.nonneg 1
      have hexp0 : expect (P0 0 0) (stagePayoff r0 1 u_star 0 0) =
          (1 / 2) * u_star 0 + (1 / 2) * u_star 1 := by
        rw [expect_def, Fin.sum_univ_three]
        dsimp only [P0, r0]
        simp only [hardMDPKernel_apply, stagePayoff_apply, hardMDPReward_apply, ↓reduceIte]
        norm_num
      have hexp1 : expect (P0 0 1) (stagePayoff r0 1 u_star 0 1) =
          (1 / 2) * u_star 0 + (1 / 2) * u_star 2 := by
        rw [expect_def, Fin.sum_univ_three]
        dsimp only [P0, r0]
        simp only [hardMDPKernel_apply, stagePayoff_apply, hardMDPReward_apply, ↓reduceIte]
        norm_num
      dsimp only
      rw [Fin.sum_univ_two, hexp0, hexp1]
      have h0M := mul_le_mul_of_nonneg_left (show u_star 1 ≤ M from le_max_left _ _) hφ0_nn
      have h1M := mul_le_mul_of_nonneg_left (show u_star 2 ≤ M from le_max_right _ _) hφ1_nn
      have hu0 : (φ 0 + φ 1) * u_star 0 = u_star 0 := by rw [hφ_sum, one_mul]
      have hM1 : (φ 0 + φ 1) * M = M := by rw [hφ_sum, one_mul]
      linarith
    have h2_le : 2 ≤ M - u_star 0 := by linarith
    rcases max_choice (u_star 1) (u_star 2) with hmax | hmax
    · linarith [show M = u_star 1 from hmax, sub_le_spanNorm u_star 1 0]
    · linarith [show M = u_star 2 from hmax, sub_le_spanNorm u_star 2 0]
  exact ⟨P0, hP0, r0, u_star, g_star, hNotUni0, hDiv, hr0, hSol, hu_span, hub⟩

/-- Concrete intended-domain joint non-vacuity witness for **Theorem 1**
(`thm_robust_average_reward_error`) and **Theorem 2** (`thm_divergence_bias_span_bounds`) on the
non-degenerate three-state, two-action weakly communicating non-unichain benchmark MDP
(`S = Fin 3`, `A = Fin 2`, `hardMDPKernel (1 / 2)`, `hardMDPReward`) under coupled S-rectangular KL
divergence uncertainty (`klSSet P (1 / 32)`): all hypotheses (`IsTransitionKernel`, non-unichain
transition structure, `IsDivergenceUncertainty`, `IsRewardBounded`, `IsConstantGainSolution`,
`1 ≤ spanNorm u_star`, `β ∈ (0, 1)`, sample-size lower bound, and multi-action greedy empirical
policy selector `IsGreedyEmpiricalPolicy`) and both conclusions hold simultaneously. -/
theorem nonvacuous_thm_robust_average_reward_error :
    ∃ (P : Fin 3 → Fin 2 → Fin 3 → ℝ) (hP : IsTransitionKernel P)
      (r : Fin 3 → Fin 2 → Fin 3 → ℝ) (δ : ℝ) (u_star : Fin 3 → ℝ) (g_star : ℝ)
      (n : ℕ) (π_hat : SampleSpace (Fin 3) (Fin 2) n → Fin 3 → Fin 2 → ℝ),
      ¬ (inducedMatrix P (detPolicy (fun _ ↦ 0))).IsUnichain ∧
      IsDivergenceUncertainty P hP δ (fun P' ↦ klSSet P' δ) ∧
      IsRewardBounded r ∧
      IsConstantGainSolution (klSSet P δ) r u_star g_star ∧
      1 ≤ spanNorm u_star ∧
      spanNorm u_star ≤
        (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card (Fin 3) - 1) - 1) ∧
      (16 / minSupport P) *
        Real.log (2 * (Fintype.card (Fin 3) : ℝ) ^ 2 * (Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)) ≤
        (n : ℝ) ∧
      (∀ ω, IsGreedyEmpiricalPolicy (fun P' ↦ klSSet P' δ) r n ω (π_hat ω)) ∧
      (1 / 2 : ℝ) ≤ generativeProb P hP n
        {ω : SampleSpace (Fin 3) (Fin 2) n |
          let L := Real.log
            (2 * (Fintype.card (Fin 3) : ℝ) ^ 2 * (Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ))
          ‖drArlValueEst (fun P' ↦ klSSet P' δ) r n ω - Function.const (Fin 3) g_star‖ ≤
              (16 * spanNorm u_star / Real.sqrt ((n : ℝ) * minSupport P)) * Real.sqrt L ∧
            ‖Function.const (Fin 3) g_star - stationaryRobustGain (klSSet P δ) r (π_hat ω)‖ ≤
              (151 * spanNorm u_star / (Real.sqrt (n : ℝ) * minSupport P)) * L} := by
  obtain ⟨P, hP, r, u_star, g_star, hNotUni, hDiv, hr, hSol, hu_span, hub⟩ :=
    exists_hardMDP_klSSet_witness
  let δ : ℝ := 1 / 32
  let B_req : ℝ := (16 / minSupport P) *
    Real.log (2 * (Fintype.card (Fin 3) : ℝ) ^ 2 * (Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ))
  let n : ℕ := max 2 ⌈B_req⌉₊
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_sample : B_req ≤ (n : ℝ) :=
    (Nat.le_ceil B_req).trans (by exact_mod_cast le_max_right 2 ⌈B_req⌉₊)
  choose π_hat hπ_hat using fun ω : SampleSpace (Fin 3) (Fin 2) n ↦
    exists_isGreedyEmpiricalPolicy (Or.inl hDiv) r hn2 ω
  have hmain := thm_robust_average_reward_error hP (Or.inl hDiv) hr hSol hu_span
    (β := 1 / 2) (by norm_num) (by norm_num) hn_sample hπ_hat
  exact ⟨P, hP, r, δ, u_star, g_star, n, π_hat, hNotUni, hDiv, hr, hSol, hu_span, hub, hn_sample,
    hπ_hat, (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 2).trans hmain⟩

end MainFiniteSampleGuarantees

end Papers.arxiv_2609_32727
