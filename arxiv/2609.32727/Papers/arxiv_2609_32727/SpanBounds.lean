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

import PaperLib.Computability.Complexity.MiddleStep
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Explicit Optimal Bias-Span Upper Bounds across Rectangular Uncertainty Sets

This module formalizes Section 3.2 (`\label{thm:divergence-bias-span-bounds}`, lines 230–261) and
its proof in Appendix F (`MainResults.tex`, lines 397–727) of Chenyu Lu, Zijun Chen, and Nian Si,
*Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees under Weak
Communication* (`arXiv:2609.32727v1`):

- **Total-variation and Wasserstein bias-span bounds (`thm_tv_bias_span_bound`,
  `thm_wasserstein_bias_span_bound`)**: point-mass mixtures toward a minimizing state of the optimal
  discounted value function `optDiscValue` yield uniform discounted span bounds `1 / δ` (TV) and
  `(c / δ) ^ ℓ` (`ℓ`-Wasserstein, `c = max_{x, y ∈ S} dist x y`), which transfer to a constant-gain
  Bellman solution via `exists_constantGainSolution_of_uniform_disc_span_bound`.
- **KL and `f_k` coordinate lower bounds and finite simple-path drift bounds
  (`thm_divergence_bias_span_bound_any_solution`, `thm_kl_bias_span_bound`,
  `thm_fk_bias_span_bound`)**: scalar convexity estimates at `1 / 2` for `klFun` and `fkGen k`
  ensure `Q s a s' ≥ (1 / 2) * P s a s' ≥ minSupport P / 2` on the nominal support, and shortest
  positive-probability paths on a worst-case weakly communicating kernel `Q` bound `spanNorm u_star`
  by `(2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1)` for every
  constant-gain Bellman solution `(u_star, g_star)`.
- **Unified eight-configuration theorem (`thm_divergence_bias_span_bounds`)**: combines the KL,
  `f_k`, TV, and `ℓ`-Wasserstein bounds across both SA-rectangular (`ζ = 1`) and S-rectangular
  (`ζ = |A|`) uncertainty structures under Assumption 1 or Assumption 2.

## Main declarations

- `Papers.arxiv_2609_32727.thm_tv_bias_span_bound`
- `Papers.arxiv_2609_32727.thm_wasserstein_bias_span_bound`
- `Papers.arxiv_2609_32727.thm_divergence_bias_span_bound_any_solution`
- `Papers.arxiv_2609_32727.thm_kl_bias_span_bound`
- `Papers.arxiv_2609_32727.thm_fk_bias_span_bound`
- `Papers.arxiv_2609_32727.thm_divergence_bias_span_bounds`

## Source correspondence

- `sections/SRectangularAndSARectangularDR_AMDP.tex` (lines 230–261) and
  `appendices/MainResults.tex` (lines 397–727) (`arXiv:2609.32727v1`):
  - `\label{thm:divergence-bias-span-bounds}`: `thm_tv_bias_span_bound`,
    `thm_wasserstein_bias_span_bound`, `thm_divergence_bias_span_bound_any_solution`,
    `thm_kl_bias_span_bound`, `thm_fk_bias_span_bound`, `thm_divergence_bias_span_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Metric Uncertainty Bias-Span Bounds (Total Variation and Wasserstein) -/

section MetricSpanBounds

variable {S A : Type*}

private lemma bddBelow_stateExpect_sb [Fintype S] [Fintype A] {P_set : S → Set (A → S → ℝ)}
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

private lemma spanNorm_optDiscValue_le_of_pointMass_mix
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hmix : ∀ (s_min : S) [DecidableEq S],
      inUncertaintySet P_set
        (fun s a x ↦ (1 - α) * P s a x + α * (if x = s_min then 1 else 0)))
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    spanNorm (optDiscValue P_set r γ) ≤ 1 / α := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let v := optDiscValue P_set r γ
  have hfix : optDiscBellmanOp P_set r γ v = v :=
    optDiscBellmanOp_optDiscValue hState r hγ₀.le hγ₁
  let M := Finset.univ.sup' Finset.univ_nonempty v
  let m := Finset.univ.inf' Finset.univ_nonempty v
  obtain ⟨s_min, -, hs_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  let Q_v : S → A → S → ℝ :=
    fun s a x ↦ (1 - α) * P s a x + α * (if x = s_min then 1 else 0)
  have hQv_mem : inUncertaintySet P_set Q_v := hmix s_min
  have hM_ub : M ≤ 1 + γ * ((1 - α) * M + α * m) := by
    refine Finset.sup'_le Finset.univ_nonempty v fun s _ ↦ ?_
    rw [← congr_fun hfix s, optDiscBellmanOp_apply]
    have hne : ({φ : A → ℝ | IsProbDist φ}).Nonempty := ⟨_, isStationaryPolicy_unifPolicy s⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    refine (csInf_le (bddBelow_stateExpect_sb hState r γ hφ v s) ⟨Q_v s, hQv_mem s, rfl⟩).trans ?_
    have hexp_a : ∀ a : A, expect (Q_v s a) (stagePayoff r γ v s a) ≤
        1 + γ * ((1 - α) * M + α * m) := fun a ↦ by
      have hq := hState.isProbDist (hQv_mem s) a
      have hpay_eq : stagePayoff r γ v s a = r s a + γ • v := rfl
      rw [hpay_eq, expect_add, expect_smul]
      have hr_le : expect (Q_v s a) (r s a) ≤ 1 :=
        (expect_mono hq.nonneg (hr.le_one s a)).trans_eq (expect_const hq 1)
      have hexp_v : expect (Q_v s a) v = (1 - α) * expect (P s a) v + α * v s_min := by
        simp only [Q_v, expect_def, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hp_le_M : expect (P s a) v ≤ M := expect_le_sup_of_isProbDist (hP s a) v
      have hv_le : expect (Q_v s a) v ≤ (1 - α) * M + α * m := by
        rw [hexp_v, ← hs_min]
        linarith [mul_le_mul_of_nonneg_left hp_le_M (sub_nonneg.mpr hα₁)]
      linarith [mul_le_mul_of_nonneg_left hv_le hγ₀.le]
    calc
      ∑ a : A, φ a * expect (Q_v s a) (stagePayoff r γ v s a)
        ≤ ∑ a : A, φ a * (1 + γ * ((1 - α) * M + α * m)) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hexp_a a) (hφ.nonneg a)
      _ = 1 + γ * ((1 - α) * M + α * m) := by rw [← Finset.sum_mul, hφ.sum_eq_one, one_mul]
  have hm_lb : γ * m ≤ m := by
    refine Finset.le_inf' Finset.univ_nonempty v fun s _ ↦ ?_
    rw [← congr_fun hfix s]
    let π₀ := detPolicy (fun _ : S ↦ a₀)
    have hπ₀ : IsStationaryPolicy π₀ := isStationaryPolicy_detPolicy (fun _ : S ↦ a₀)
    refine le_trans ?_ (sPolicyBellmanOp_le_optDiscBellmanOp hState r γ hπ₀ v s)
    refine le_csInf ((hState.nonempty s).image _) ?_
    rintro _ ⟨q_s, hq, rfl⟩
    have hexp_lb : ∀ a : A, γ * m ≤ expect (q_s a) (stagePayoff r γ v s a) := fun a ↦
      (expect_const (hState.isProbDist hq a) (γ * m)).symm.trans_le
        (expect_mono (hState.isProbDist hq a).nonneg fun x ↦ by
          simp only [Function.const_apply, stagePayoff_apply]
          linarith [hr.nonneg s a x,
            mul_le_mul_of_nonneg_left (Finset.inf'_le v (Finset.mem_univ x)) hγ₀.le])
    calc
      γ * m = ∑ a : A, π₀ s a * (γ * m) := by rw [← Finset.sum_mul, (hπ₀ s).sum_eq_one, one_mul]
      _ ≤ ∑ a : A, π₀ s a * expect (q_s a) (stagePayoff r γ v s a) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hexp_lb a) ((hπ₀ s).nonneg a)
  have hsp_eq : spanNorm v = M - m := spanNorm_def v
  have halg : γ * ((1 - α) * M + α * m) - γ * m = γ * ((1 - α) * spanNorm v) := by
    rw [hsp_eq]; ring
  have h1 : spanNorm v ≤ 1 + γ * ((1 - α) * spanNorm v) := by linarith
  have h2 : γ * ((1 - α) * spanNorm v) ≤ (1 - α) * spanNorm v :=
    mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hα₁) (spanNorm_nonneg v)) hγ₁.le
  rw [le_div_iff₀ hα₀]
  linarith

/-- Total-variation optimal bias-span bound (`\label{thm:divergence-bias-span-bounds}`, Case 1 in
`MainResults.tex`, lines 417–485, `arXiv:2609.32727v1`): for any nominal transition kernel `P`,
bounded rewards `r ∈ [0, 1]`, and radius `δ ∈ (0, 1]` under either SA-rectangular (`tvSASet`) or
S-rectangular (`tvSSet`) total-variation uncertainty, there exists a constant-gain Bellman solution
`(u_star, g_star)` with `g_star ∈ [0, 1]` and `spanNorm u_star ≤ 1 / δ`. -/
theorem thm_tv_bias_span_bound [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : U_map = (fun P' ↦ tvSASet P' δ) ∨ U_map = (fun P' ↦ tvSSet P' δ)) :
    ∃ (u_star : S → ℝ) (g_star : ℝ), g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution (U_map P) r u_star g_star ∧
      spanNorm u_star ≤ 1 / δ := by
  have hMet : IsMetricUncertainty δ U_map := by
    rw [isMetricUncertainty_iff]
    rcases hU with rfl | rfl
    · exact ⟨hδ₀, Or.inl rfl⟩
    · exact ⟨hδ₀, Or.inr (Or.inl rfl)⟩
  have hState := isStateUncertaintySet_of_divergence_or_metric (P := P) (hP := hP) hP (Or.inr hMet)
  have htv_local : ∀ (s_min : S) [DecidableEq S] (s : S) (a : A),
      let q : S → ℝ := fun x ↦ (1 - δ) * P s a x + δ * (if x = s_min then 1 else 0)
      IsProbDist q ∧ finTvDist q (P s a) ≤ δ := by
    intro s_min _ s a
    let δ_pt : S → ℝ := fun x ↦ if x = s_min then 1 else 0
    have hpt : IsProbDist δ_pt := isProbDist_ite_eq s_min
    have hq_prob : IsProbDist (fun x ↦ (1 - δ) * P s a x + δ * δ_pt x) :=
      convex_setOf_isProbDist (hP s a) hpt (sub_nonneg.mpr hδ₁) hδ₀.le (by ring)
    refine ⟨hq_prob, ?_⟩
    rw [finTvDist_apply]
    have hsum : ∑ x : S, |((1 - δ) * P s a x + δ * δ_pt x) - P s a x| ≤ 2 * δ := by
      calc
        ∑ x : S, |((1 - δ) * P s a x + δ * δ_pt x) - P s a x|
          ≤ ∑ x : S, δ * (δ_pt x + P s a x) := Finset.sum_le_sum fun x _ ↦ by
            have hid : ((1 - δ) * P s a x + δ * δ_pt x) - P s a x = δ * (δ_pt x - P s a x) := by
              ring
            rw [hid, abs_mul, abs_of_pos hδ₀]
            exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq
              (by rw [abs_of_nonneg (hpt.nonneg x), abs_of_nonneg ((hP s a).nonneg x)])) hδ₀.le
        _ = 2 * δ := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, hpt.sum_eq_one, (hP s a).sum_eq_one]
            ring
    linarith
  refine exists_constantGainSolution_of_uniform_disc_span_bound hState hr fun γ hγ₀ hγ₁ ↦
    spanNorm_optDiscValue_le_of_pointMass_mix hP hState hr hδ₀ hδ₁ (fun s_min _ ↦ ?_) hγ₀ hγ₁
  rcases hU with rfl | rfl
  · intro s a
    exact htv_local s_min s a
  · intro s
    refine ⟨fun a ↦ (htv_local s_min s a).1, ?_⟩
    calc
      ∑ a : A, finTvDist (fun x ↦ (1 - δ) * P s a x + δ * (if x = s_min then 1 else 0)) (P s a)
        ≤ ∑ _ : A, δ := Finset.sum_le_sum fun a _ ↦ (htv_local s_min s a).2
      _ = (Fintype.card A : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- `ℓ`-Wasserstein optimal bias-span bound (`\label{thm:divergence-bias-span-bounds}`, Case 2 in
`MainResults.tex`, lines 487–540, `arXiv:2609.32727v1`): on a finite pseudometric state space `S`
with diameter `c = max_{x, y ∈ S} dist x y`, for `1 ≤ ℓ`, nominal transition kernel `P`, bounded
rewards `r ∈ [0, 1]`, and radius `δ ∈ (0, c]` under SA-rectangular (`wassersteinSASet`) or
S-rectangular (`wassersteinSSet`) Wasserstein uncertainty, there exists a constant-gain Bellman
solution `(u_star, g_star)` with `g_star ∈ [0, 1]` and `spanNorm u_star ≤ (c / δ) ^ ℓ`. -/
theorem thm_wasserstein_bias_span_bound [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    [PseudoMetricSpace S] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ₀ : 0 < δ)
    (hδc : δ ≤ Finset.univ.sup' Finset.univ_nonempty (fun xy : S × S ↦ dist xy.1 xy.2))
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : U_map = (fun P' ↦ wassersteinSASet ℓ P' δ) ∨
      U_map = (fun P' ↦ wassersteinSSet ℓ P' δ)) :
    ∃ (u_star : S → ℝ) (g_star : ℝ), g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution (U_map P) r u_star g_star ∧
      spanNorm u_star ≤
        (Finset.univ.sup' Finset.univ_nonempty (fun xy : S × S ↦ dist xy.1 xy.2) / δ) ^ ℓ := by
  let c : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun xy : S × S ↦ dist xy.1 xy.2)
  have hc_pos : 0 < c := lt_of_lt_of_le hδ₀ hδc
  have hℓ_pos : 0 < ℓ := by linarith
  let α : ℝ := (δ / c) ^ ℓ
  have hδc_pos : 0 < δ / c := div_pos hδ₀ hc_pos
  have hδc_le1 : δ / c ≤ 1 := (div_le_one hc_pos).mpr hδc
  have hα₀ : 0 < α := Real.rpow_pos_of_pos hδc_pos ℓ
  have hα₁ : α ≤ 1 := Real.rpow_le_one hδc_pos.le hδc_le1 hℓ_pos.le
  have hState : IsStateUncertaintySet (U_map P) := by
    rcases hU with rfl | rfl
    · exact isStateUncertaintySet_wassersteinSASet hℓ hP hδ₀.le
    · exact isStateUncertaintySet_wassersteinSSet hℓ hP hδ₀.le
  have hw_local : ∀ (s_min : S) [DecidableEq S] (s : S) (a : A),
      let q : S → ℝ := fun x ↦ (1 - α) * P s a x + α * (if x = s_min then 1 else 0)
      IsProbDist q ∧ wassersteinDist ℓ q (P s a) ≤ δ ∧
        wassersteinDist ℓ q (P s a) ^ ℓ ≤ δ ^ ℓ := by
    intro s_min _ s a
    let δ_pt : S → ℝ := fun x ↦ if x = s_min then 1 else 0
    have hpt : IsProbDist δ_pt := isProbDist_ite_eq s_min
    let q : S → ℝ := fun x ↦ (1 - α) * P s a x + α * δ_pt x
    have hq_prob : IsProbDist q :=
      convex_setOf_isProbDist (hP s a) hpt (sub_nonneg.mpr hα₁) hα₀.le (by ring)
    let ξ : S → S → ℝ := fun x y ↦
      (1 - α) * (if x = y then P s a x else 0) + α * (if x = s_min then P s a y else 0)
    have hξ : IsDiscreteCoupling q (P s a) ξ := by
      rw [isDiscreteCoupling_iff]
      refine ⟨fun x y ↦ add_nonneg
        (mul_nonneg (sub_nonneg.mpr hα₁) (by split_ifs <;> [exact (hP s a).nonneg x; exact le_rfl]))
        (mul_nonneg hα₀.le (by split_ifs <;> [exact (hP s a).nonneg y; exact le_rfl])),
        fun x ↦ ?_, fun y ↦ ?_⟩
      · simp only [ξ, q, δ_pt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        split_ifs with hx
        · simp [(hP s a).sum_eq_one]
        · simp
      · simp only [ξ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
    have hcost_le : ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y ≤ δ ^ ℓ := by
      have hdiag0 : ∀ x y : S, dist x y ^ ℓ * ((1 - α) * if x = y then P s a x else 0) = 0 :=
        fun x y ↦ by
          rcases eq_or_ne x y with rfl | hne
          · simp [Real.zero_rpow hℓ_pos.ne']
          · simp [hne]
      have h1 : (∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y) =
          α * ∑ y : S, dist s_min y ^ ℓ * P s a y := by
        simp only [ξ, mul_add, hdiag0, zero_add]
        rw [Finset.sum_eq_single s_min
          (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
          (fun h ↦ (h (Finset.mem_univ s_min)).elim)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by simp; ring
      have h2 : ∑ y : S, dist s_min y ^ ℓ * P s a y ≤ c ^ ℓ := by
        calc
          ∑ y : S, dist s_min y ^ ℓ * P s a y
            ≤ ∑ y : S, c ^ ℓ * P s a y := Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg
                (Finset.le_sup' (fun xy : S × S ↦ dist xy.1 xy.2) (Finset.mem_univ (s_min, y)))
                hℓ_pos.le) ((hP s a).nonneg y)
          _ = c ^ ℓ := by rw [← Finset.mul_sum, (hP s a).sum_eq_one, mul_one]
      have hαc : α * c ^ ℓ = δ ^ ℓ := by
        dsimp [α]
        rw [← Real.mul_rpow hδc_pos.le hc_pos.le, div_mul_cancel₀ _ hc_pos.ne']
      rw [h1]
      exact (mul_le_mul_of_nonneg_left h2 hα₀.le).trans_eq hαc
    let S_cost : Set ℝ := {v : ℝ | ∃ ξ', IsDiscreteCoupling q (P s a) ξ' ∧
      v = ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ' x y}
    have hnn : ∀ v ∈ S_cost, 0 ≤ v := by
      rintro _ ⟨ξ', hξ', rfl⟩
      exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ'.nonneg x y)
    have hsInf_nn : 0 ≤ sInf S_cost := Real.sInf_nonneg hnn
    have hsInf_le : sInf S_cost ≤ δ ^ ℓ := (csInf_le ⟨0, hnn⟩ ⟨ξ, hξ, rfl⟩).trans hcost_le
    have hw_le : wassersteinDist ℓ q (P s a) ≤ δ := by
      rw [wassersteinDist_def]
      exact (Real.rpow_le_rpow hsInf_nn hsInf_le (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hδ₀.le, mul_one_div_cancel hℓ_pos.ne', Real.rpow_one])
    have hw_nn : 0 ≤ wassersteinDist ℓ q (P s a) := by
      rw [wassersteinDist_def]
      exact Real.rpow_nonneg hsInf_nn _
    exact ⟨hq_prob, hw_le, Real.rpow_le_rpow hw_nn hw_le hℓ_pos.le⟩
  have hinv_α : 1 / α = (c / δ) ^ ℓ := by
    dsimp [α]
    rw [one_div, ← Real.inv_rpow hδc_pos.le ℓ, inv_div]
  rw [← hinv_α]
  refine exists_constantGainSolution_of_uniform_disc_span_bound hState hr fun γ hγ₀ hγ₁ ↦
    spanNorm_optDiscValue_le_of_pointMass_mix hP hState hr hα₀ hα₁ (fun s_min _ ↦ ?_) hγ₀ hγ₁
  rcases hU with rfl | rfl
  · intro s a
    exact ⟨(hw_local s_min s a).1, (hw_local s_min s a).2.1⟩
  · intro s
    refine ⟨fun a ↦ (hw_local s_min s a).1, ?_⟩
    calc
      ∑ a : A, wassersteinDist ℓ
          (fun x ↦ (1 - α) * P s a x + α * (if x = s_min then 1 else 0)) (P s a) ^ ℓ
        ≤ ∑ _ : A, δ ^ ℓ := Finset.sum_le_sum fun a _ ↦ (hw_local s_min s a).2.2
      _ = (Fintype.card A : ℝ) * δ ^ ℓ := by simp [Finset.sum_const, nsmul_eq_mul]

end MetricSpanBounds

/-! ### 2. Scalar Divergence Generator Bounds and Coordinate Lower Bounds -/

section DivergenceGeneratorBounds

variable {S A : Type*}

private lemma strict_anti_at_half_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hhalf : 0 < f (1 / 2)) {t : ℝ} (ht₀ : 0 ≤ t) (ht_lt : t < 1 / 2) :
    f (1 / 2) < f t := by
  have h1t : 1 / 2 < 1 - t := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  let a : ℝ := (1 / 2) / (1 - t)
  let b : ℝ := (1 / 2 - t) / (1 - t)
  have ha_pos : 0 < a := div_pos (by norm_num) h1t_pos
  have ha_lt1 : a < 1 := (div_lt_one h1t_pos).mpr h1t
  have hb_pos : 0 < b := div_pos (by linarith) h1t_pos
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [h1t_pos.ne']; ring
  have hcomb : a * t + b * 1 = 1 / 2 := by dsimp [a, b]; field_simp [h1t_pos.ne']; ring
  have hcvx := hf.2 ht₀ zero_le_one ha_pos.le hb_pos.le hab
  simp only [smul_eq_mul, hcomb, hf1, mul_zero, add_zero] at hcvx
  have hft_pos : 0 < f t := pos_of_mul_pos_right (lt_of_lt_of_le hhalf hcvx) ha_pos.le
  exact hcvx.trans_lt (mul_lt_of_lt_one_left hft_pos ha_lt1)

private lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  have hval : (2 : ℝ) < ∑ i ∈ Finset.range 4, (7 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  exact hval.trans_le hsum

private lemma one_eighth_lt_klFun_half : (1 / 8 : ℝ) < InformationTheory.klFun (1 / 2) := by
  rw [InformationTheory.klFun_apply, one_div (2 : ℝ), Real.log_inv]
  linarith [log_two_lt_seven_tenths]

private lemma convexOn_fkGen_sb {k : ℝ} (hk : 1 < k) : ConvexOn ℝ (Set.Ici 0) (fkGen k) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hpow := (convexOn_rpow (by linarith : 1 ≤ k)).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hpow ⊢
  have hk_pos : 0 < k * (k - 1) := mul_pos (by linarith) (by linarith)
  rw [fkGen_def, fkGen_def, fkGen_def, div_le_iff₀ hk_pos]
  have hrhs : (a * ((x ^ k - k * x + k - 1) / (k * (k - 1))) +
      b * ((y ^ k - k * y + k - 1) / (k * (k - 1)))) * (k * (k - 1)) =
      a * x ^ k + b * y ^ k - k * (a * x + b * y) + (a + b) * (k - 1) := by
    field_simp [hk_pos.ne']; ring
  rw [hrhs, hab, one_mul]
  linarith

private lemma inv_max_le_fkGen_half {k : ℝ} (hk : 1 < k) :
    1 / max 8 (4 * k) ≤ fkGen k (1 / 2) := by
  have hk_pos : 0 < k := by linarith
  have hk1_pos : 0 < k - 1 := by linarith
  have hkk1_pos : 0 < k * (k - 1) := mul_pos hk_pos hk1_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 := log_two_lt_seven_tenths
  have hexp_neg_log2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  have hrpow_half : ∀ x : ℝ, (1 / 2 : ℝ) ^ x = Real.exp (-(x * Real.log 2)) := fun x ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2) x, one_div, Real.log_inv]
    ring_nf
  rcases le_total 2 k with hk2 | hk_le2
  · have hmax : max (8 : ℝ) (4 * k) = 4 * k := max_eq_right (by linarith)
    rw [hmax, fkGen_def, div_le_div_iff₀ (by positivity) hkk1_pos]
    let s : ℝ := k - 2
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have hk_eq : k = 2 + s := by dsimp [s]; ring
    have hpow_eq : 4 * (1 / 2 : ℝ) ^ k = Real.exp (-(s * Real.log 2)) := by
      rw [hk_eq, hrpow_half, show -((2 + s) * Real.log 2) =
        (-Real.log 2 + -Real.log 2) + -(s * Real.log 2) by ring,
        Real.exp_add, Real.exp_add, hexp_neg_log2]
      ring
    have hexp_lb : 1 - s * Real.log 2 ≤ Real.exp (-(s * Real.log 2)) := by
      linarith [Real.add_one_le_exp (-(s * Real.log 2))]
    have hs_prod : 0 ≤ s * (1 - Real.log 2) := mul_nonneg hs (by linarith)
    have hnum_nn : 0 ≤ 4 * (1 / 2 : ℝ) ^ k + k - 3 := by
      rw [hpow_eq, hk_eq]
      linarith
    have halg : ((1 / 2 : ℝ) ^ k - k * (1 / 2) + k - 1) * (4 * k) - 1 * (k * (k - 1)) =
        k * (4 * (1 / 2 : ℝ) ^ k + k - 3) := by ring
    nlinarith
  · have hmax : max (8 : ℝ) (4 * k) = 8 := max_eq_left (by linarith)
    rw [hmax, fkGen_def, div_le_div_iff₀ (by norm_num) hkk1_pos]
    let ψ : ℝ → ℝ := fun x ↦ 4 * Real.exp (-Real.log 2 * x) - x ^ 2 + 3 * x - 4
    let ψ' : ℝ → ℝ := fun x ↦ -4 * Real.log 2 * Real.exp (-Real.log 2 * x) - 2 * x + 3
    have hderiv1 : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
      have h1 := ((Real.hasDerivAt_exp (-Real.log 2 * x)).comp x
        ((hasDerivAt_id x).const_mul (-Real.log 2))).const_mul 4
      have h2 := hasDerivAt_pow 2 x
      have h3 := (hasDerivAt_id x).const_mul (3 : ℝ)
      have hcomb : HasDerivAt ψ
          (4 * (Real.exp (-Real.log 2 * x) * (-Real.log 2 * 1)) -
            (2 : ℕ) * x ^ (2 - 1) + 3 * 1) x :=
        (((h1.sub h2).add h3).sub_const 4)
      exact (show 4 * (Real.exp (-Real.log 2 * x) * (-Real.log 2 * 1)) -
          (2 : ℕ) * x ^ (2 - 1) + 3 * 1 = ψ' x by dsimp [ψ']; ring) ▸ hcomb
    have hderiv1_eq : deriv ψ = ψ' := funext fun x ↦ (hderiv1 x).deriv
    have hderiv2 : ∀ x : ℝ,
        HasDerivAt ψ' (4 * (Real.log 2) ^ 2 * Real.exp (-Real.log 2 * x) - 2) x := fun x ↦ by
      have h1 := ((Real.hasDerivAt_exp (-Real.log 2 * x)).comp x
        ((hasDerivAt_id x).const_mul (-Real.log 2))).const_mul (-4 * Real.log 2)
      have h2 := (hasDerivAt_id x).const_mul (2 : ℝ)
      have hcomb : HasDerivAt ψ'
          ((-4 * Real.log 2 * (Real.exp (-Real.log 2 * x) * (-Real.log 2 * 1)) - 2 * 1) + 0) x :=
        (h1.sub h2).add (hasDerivAt_const x 3)
      exact (show (-4 * Real.log 2 * (Real.exp (-Real.log 2 * x) * (-Real.log 2 * 1)) - 2 * 1) +
          0 = 4 * (Real.log 2) ^ 2 * Real.exp (-Real.log 2 * x) - 2 by ring) ▸ hcomb
    have hcont : ContinuousOn ψ (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (hderiv1 x).continuousAt).continuousOn
    have hconc : ConcaveOn ℝ (Set.Icc 0 1) ψ := by
      refine (strictConcaveOn_of_deriv2_neg' (convex_Icc 0 1) hcont fun x hx ↦ ?_).concaveOn
      rw [Function.iterate_succ_apply', Function.iterate_one, hderiv1_eq, (hderiv2 x).deriv]
      have hexp_le1 : Real.exp (-Real.log 2 * x) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [hx.1])
      have hsq_lt : (Real.log 2) ^ 2 < 49 / 100 := by nlinarith
      have hprod_le : (Real.log 2) ^ 2 * Real.exp (-Real.log 2 * x) ≤ 49 / 100 := by
        nlinarith [Real.exp_pos (-Real.log 2 * x)]
      linarith
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ1 : ψ 1 = 0 := by
      dsimp [ψ]
      rw [mul_one, hexp_neg_log2]
      norm_num
    let s : ℝ := k - 1
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hψs_nn : 0 ≤ ψ s := by
      have hcv := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr hs1) hs0 (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hψ0, hψ1, add_zero] at hcv
      exact hcv
    have hk_eq : k = 1 + s := by dsimp [s]; ring
    have hpow_eq : 8 * (1 / 2 : ℝ) ^ k = 4 * Real.exp (-Real.log 2 * s) := by
      rw [hk_eq, hrpow_half, show -((1 + s) * Real.log 2) = -Real.log 2 + -Real.log 2 * s by
        ring, Real.exp_add, hexp_neg_log2]
      ring
    have halg : ((1 / 2 : ℝ) ^ k - k * (1 / 2) + k - 1) * 8 - 1 * (k * (k - 1)) = ψ s := by
      dsimp [ψ]
      rw [← hpow_eq, hk_eq]
      ring
    linarith

private lemma sum_filter_pos_eq_one_sb [Fintype S] {q p : S → ℝ} [DecidablePred (0 < p ·)]
    (hq : IsProbDist q) (hp : ∀ x, 0 ≤ p x) (hac : AbsCont q p) :
    ∑ x ∈ Finset.univ.filter (0 < p ·), q x = 1 := by
  have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S) (0 < p ·) q
  have hz : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < p x), q x = 0 := Finset.sum_eq_zero fun x hx ↦
    hac x (le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hp x))
  linarith [hq.sum_eq_one]

private lemma half_mul_le_of_klDivDist_le [Fintype S] {q p : S → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) (hac : AbsCont q p) {x : S} (hpx : 0 < p x)
    (hkl : klDivDist q p ≤ p x / 8) :
    (1 / 2) * p x ≤ q x := by
  classical
  have hkl_sum : klDivDist q p =
      ∑ y ∈ Finset.univ.filter (0 < p ·), p y * InformationTheory.klFun (q y / p y) := by
    have hterm : ∀ y ∈ Finset.univ.filter (0 < p ·), q y * Real.log (q y / p y) =
        p y * InformationTheory.klFun (q y / p y) - p y + q y := fun y hy ↦ by
      have hpy : p y ≠ 0 := (Finset.mem_filter.mp hy).2.ne'
      rw [InformationTheory.klFun_apply]; field_simp [hpy]; ring
    rw [klDivDist_eq_sum_filter, Finset.sum_congr rfl hterm]
    simp [sub_add, Finset.sum_sub_distrib, sum_filter_pos_eq_one_sb hp hp.nonneg (absCont_refl p),
      sum_filter_pos_eq_one_sb hq hp.nonneg hac]
  have hsingle : p x * InformationTheory.klFun (q x / p x) ≤ klDivDist q p := by
    rw [hkl_sum]
    exact Finset.single_le_sum (fun y _ ↦ mul_nonneg (hp.nonneg y)
      (InformationTheory.klFun_nonneg (div_nonneg (hq.nonneg y) (hp.nonneg y))))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx⟩)
  have hval_le : InformationTheory.klFun (q x / p x) ≤ 1 / 8 := by
    have h1 : p x * InformationTheory.klFun (q x / p x) ≤ p x * (1 / 8) := by
      linarith [hsingle.trans hkl]
    exact le_of_mul_le_mul_left h1 hpx
  by_contra hlt
  push Not at hlt
  have hrat_lt : q x / p x < 1 / 2 := (div_lt_iff₀ hpx).mpr hlt
  have hgt := strict_anti_at_half_of_convexOn InformationTheory.convexOn_klFun
    InformationTheory.klFun_one (lt_trans (by norm_num) one_eighth_lt_klFun_half)
    (div_nonneg (hq.nonneg x) hpx.le) hrat_lt
  linarith [one_eighth_lt_klFun_half]

private lemma half_mul_le_of_fkDivDist_le [Fintype S] {k : ℝ} (hk : 1 < k) {q p : S → ℝ}
    (hq : ∀ y, 0 ≤ q y) {x : S} (hpx : 0 < p x)
    (hfk : fkDivDist k q p ≤ p x / max 8 (4 * k)) :
    (1 / 2) * p x ≤ q x := by
  classical
  have hsingle : p x * fkGen k (q x / p x) ≤ fkDivDist k q p := by
    rw [fkDivDist_eq_sum_filter]
    exact Finset.single_le_sum (fun y hy ↦ mul_nonneg (Finset.mem_filter.mp hy).2.le
      (fkGen_nonneg hk (div_nonneg (hq y) (Finset.mem_filter.mp hy).2.le)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx⟩)
  have hval_le : fkGen k (q x / p x) ≤ 1 / max 8 (4 * k) := by
    have h1 : p x * fkGen k (q x / p x) ≤ p x * (1 / max 8 (4 * k)) := by
      rw [mul_one_div]
      exact hsingle.trans hfk
    exact le_of_mul_le_mul_left h1 hpx
  have hmax_pos : 0 < max (8 : ℝ) (4 * k) := lt_of_lt_of_le (by norm_num) (le_max_left 8 (4 * k))
  have hfk_half_pos : 0 < fkGen k (1 / 2) :=
    lt_of_lt_of_le (one_div_pos.mpr hmax_pos) (inv_max_le_fkGen_half hk)
  by_contra hlt
  push Not at hlt
  have hrat_lt : q x / p x < 1 / 2 := (div_lt_iff₀ hpx).mpr hlt
  have hgt := strict_anti_at_half_of_convexOn (convexOn_fkGen_sb hk) (fkGen_one k) hfk_half_pos
    (div_nonneg (hq x) hpx.le) hrat_lt
  linarith [inv_max_le_fkGen_half hk]

private lemma isDivergenceUncertainty_and_half_lb_of_radius
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (hWC : IsWeaklyCommunicating P hP)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hRad :
      (U_map = (fun P' ↦ klSASet P' δ) ∧ δ ≤ minSupport P / 8) ∨
      (U_map = (fun P' ↦ klSSet P' δ) ∧ δ ≤ minSupport P / (8 * (Fintype.card A : ℝ))) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSASet k P' δ) ∧
        δ ≤ minSupport P / max 8 (4 * k)) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSSet k P' δ) ∧
        δ ≤ minSupport P / ((Fintype.card A : ℝ) * max 8 (4 * k)))) :
    IsDivergenceUncertainty P hP δ U_map ∧
      ∀ {Q : S → A → S → ℝ}, inUncertaintySet (U_map P) Q →
        ∀ s a s', 0 < P s a s' → (1 / 2) * P s a s' ≤ Q s a s' := by
  have hp_pos : 0 < minSupport P := minSupport_pos hP
  have hcardA : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_bound : ∀ {x : ℝ}, x ≤ minSupport P / 8 → 1 - minSupport P < Real.exp (-x) :=
    fun {x} hx ↦ by
      have h1 : 1 - minSupport P < 1 - minSupport P / 8 := by linarith
      have h2 : 1 - minSupport P / 8 ≤ Real.exp (-(minSupport P / 8)) := by
        linarith [Real.add_one_le_exp (-(minSupport P / 8))]
      have h3 : Real.exp (-(minSupport P / 8)) ≤ Real.exp (-x) :=
        Real.exp_le_exp.mpr (by linarith)
      exact h1.trans_le (h2.trans h3)
  rcases hRad with ⟨rfl, hδ⟩ | ⟨rfl, hδ⟩ | ⟨k, hk, rfl, hδ⟩ | ⟨k, hk, rfl, hδ⟩
  · refine ⟨⟨hWC, hδ₀, Or.inl ⟨rfl, hexp_bound hδ⟩⟩, fun {Q} hQ s a s' hp ↦ ?_⟩
    have hmem := hQ s a
    rw [mem_klLocalSet_iff] at hmem
    refine half_mul_le_of_klDivDist_le hmem.1 (hP s a) hmem.2.1 hp ?_
    exact hmem.2.2.trans (hδ.trans (div_le_div_of_nonneg_right (minSupport_le_of_pos hp)
      (by norm_num)))
  · have hAδ : (Fintype.card A : ℝ) * δ ≤ minSupport P / 8 := by
      calc
        (Fintype.card A : ℝ) * δ
          ≤ (Fintype.card A : ℝ) * (minSupport P / (8 * (Fintype.card A : ℝ))) :=
            mul_le_mul_of_nonneg_left hδ hcardA.le
        _ = minSupport P / 8 := by field_simp [hcardA.ne']
    refine ⟨⟨hWC, hδ₀, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩, fun {Q} hQ s a s' hp ↦ ?_⟩
    · simpa [neg_mul] using hexp_bound hAδ
    · have hmem := hQ s
      rw [mem_klSSet_iff] at hmem
      have hkl_a : klDivDist (Q s a) (P s a) ≤ (Fintype.card A : ℝ) * δ :=
        (Finset.single_le_sum (fun b _ ↦ klDivDist_nonneg (hmem.1 b).1 (hP s b) (hmem.1 b).2)
          (Finset.mem_univ a)).trans hmem.2
      exact half_mul_le_of_klDivDist_le (hmem.1 a).1 (hP s a) (hmem.1 a).2 hp
        (hkl_a.trans (hAδ.trans (div_le_div_of_nonneg_right (minSupport_le_of_pos hp)
          (by norm_num))))
  · have hk_lt_max : k < max (8 : ℝ) (4 * k) :=
      lt_of_lt_of_le (by linarith) (le_max_right 8 (4 * k))
    have hδ_lt : δ < minSupport P / k :=
      hδ.trans_lt (div_lt_div_of_pos_left hp_pos (by linarith) hk_lt_max)
    refine ⟨⟨hWC, hδ₀, Or.inr (Or.inr (Or.inl ⟨k, hk, rfl, hδ_lt⟩))⟩, fun {Q} hQ s a s' hp ↦ ?_⟩
    have hmem := hQ s a
    rw [mem_fkLocalSet_iff] at hmem
    refine half_mul_le_of_fkDivDist_le hk hmem.1.nonneg hp ?_
    exact hmem.2.2.trans (hδ.trans (div_le_div_of_nonneg_right (minSupport_le_of_pos hp)
      (le_trans (by norm_num) (le_max_left 8 (4 * k)))))
  · have hmax_pos : 0 < max (8 : ℝ) (4 * k) := lt_of_lt_of_le (by norm_num) (le_max_left 8 (4 * k))
    have hk_lt_max : k * (Fintype.card A : ℝ) < (Fintype.card A : ℝ) * max 8 (4 * k) := by
      have hk4 : k < max (8 : ℝ) (4 * k) := lt_of_lt_of_le (by linarith) (le_max_right 8 (4 * k))
      nlinarith
    have hδ_lt : δ < minSupport P / (k * (Fintype.card A : ℝ)) :=
      hδ.trans_lt (div_lt_div_of_pos_left hp_pos (mul_pos (by linarith) hcardA) hk_lt_max)
    have hAδ : (Fintype.card A : ℝ) * δ ≤ minSupport P / max 8 (4 * k) := by
      calc
        (Fintype.card A : ℝ) * δ
          ≤ (Fintype.card A : ℝ) * (minSupport P / ((Fintype.card A : ℝ) * max 8 (4 * k))) :=
            mul_le_mul_of_nonneg_left hδ hcardA.le
        _ = minSupport P / max 8 (4 * k) := by field_simp [hcardA.ne', hmax_pos.ne']
    refine ⟨⟨hWC, hδ₀, Or.inr (Or.inr (Or.inr ⟨k, hk, rfl, hδ_lt⟩))⟩, fun {Q} hQ s a s' hp ↦ ?_⟩
    have hmem := hQ s
    rw [mem_fkSSet_iff] at hmem
    have hfk_a : fkDivDist k (Q s a) (P s a) ≤ (Fintype.card A : ℝ) * δ :=
      (Finset.single_le_sum (fun b _ ↦ fkDivDist_nonneg hk (hmem.1 b).1.nonneg)
        (Finset.mem_univ a)).trans hmem.2
    exact half_mul_le_of_fkDivDist_le hk (hmem.1 a).1.nonneg hp
      (hfk_a.trans (hAδ.trans (div_le_div_of_nonneg_right (minSupport_le_of_pos hp) hmax_pos.le)))

end DivergenceGeneratorBounds

/-! ### 3. Finite Simple-Path Drift Bound and Divergence Bias-Span Bounds -/

section DivergenceSpanBounds

variable {S A : Type*}

private lemma drift_upper_bound [Fintype S] {Q : S → A → S → ℝ} (hQ : IsTransitionKernel Q)
    (d : S → A) (S₀ : Set S) (w : S → ℝ) {c_step : ℝ} (hc : 0 ≤ c_step)
    {q_min : ℝ} (hq_min : 0 < q_min)
    (hq_lb : ∀ s s', 0 < Q s (d s) s' → q_min ≤ Q s (d s) s')
    (hw_zero : ∀ y ∈ S₀, w y ≤ 0)
    (hw_step : ∀ s, s ∉ S₀ → w s ≤ c_step + expect (Q s (d s)) w)
    (hreach : ∀ s : S, ∃ y ∈ S₀, Relation.ReflTransGen (fun x z ↦ 0 < Q x (d x) z) s y)
    (s : S) :
    w s ≤ c_step * ∑ i ∈ Finset.range (Fintype.card S - 1), (1 / q_min) ^ (i + 1) := by
  classical
  have : Nonempty S := ⟨s⟩
  let W : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hws_le : w s ≤ W := Finset.le_sup' w (Finset.mem_univ s)
  have hrhs_nn : 0 ≤ c_step * ∑ i ∈ Finset.range (Fintype.card S - 1), (1 / q_min) ^ (i + 1) :=
    mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ pow_nonneg (by positivity) _)
  rcases le_or_gt W 0 with hW_np | hW_pos
  · exact (hws_le.trans hW_np).trans hrhs_nn
  · obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    have hws₀ : w s₀ = W := hs₀.symm
    let R : S → S → Prop := fun x z ↦ 0 < Q x (d x) z
    obtain ⟨y₁, hy₁, hry₁⟩ := hreach s₀
    obtain ⟨k₁, hk₁_card, hrek₁⟩ := Relation.exists_reachesExact_lt_card_of_reflTransGen hry₁
    have hex : ∃ m : ℕ, ∃ z ∈ S₀, Relation.ReachesExact R m s₀ z := ⟨k₁, y₁, hy₁, hrek₁⟩
    let m₀ : ℕ := Nat.find hex
    have hm₀_le_k₁ : m₀ ≤ k₁ := Nat.find_min' hex ⟨y₁, hy₁, hrek₁⟩
    have hm₀_le : m₀ ≤ Fintype.card S - 1 := by omega
    obtain ⟨z₀, hz₀, hm₀_reach⟩ := Nat.find_spec hex
    obtain ⟨seq, hseq0, hseqlast, hstep_pos⟩ :=
      Relation.reachesExact_iff_exists_finWalk.mp hm₀_reach
    have hprefix_reach : ∀ j : Fin (m₀ + 1), Relation.ReachesExact R j.val s₀ (seq j) :=
      Fin.induction (by rw [Fin.val_zero, hseq0]; exact Relation.reachesExact_zero_self R s₀)
        (fun j ih ↦ by
          rw [Fin.val_succ]
          exact ih.tail (hstep_pos j))
    have hnot_mem : ∀ i : Fin m₀, seq i.castSucc ∉ S₀ := fun i hmem ↦
      Nat.find_min hex i.isLt ⟨seq i.castSucc, hmem, by
        simpa [Fin.val_castSucc] using hprefix_reach i.castSucc⟩
    have hstep_gap : ∀ i : Fin m₀,
        W - w (seq i.succ) ≤ (1 / q_min) * (W - w (seq i.castSucc)) + c_step * (1 / q_min) :=
      fun i ↦ by
        let x := seq i.castSucc
        let x' := seq i.succ
        have hq_dist := hQ x (d x)
        have hpi_lb : q_min ≤ Q x (d x) x' := hq_lb x x' (hstep_pos i)
        have hWx'_nn : 0 ≤ W - w x' := sub_nonneg.mpr (Finset.le_sup' w (Finset.mem_univ x'))
        have hsingle : Q x (d x) x' * (W - w x') ≤ W - expect (Q x (d x)) w := by
          have hexp_diff : W - expect (Q x (d x)) w = expect (Q x (d x)) (Function.const S W - w) :=
            by rw [expect_sub, expect_const hq_dist W]
          rw [hexp_diff, expect_def]
          exact Finset.single_le_sum (fun u _ ↦ mul_nonneg (hq_dist.nonneg u)
            (sub_nonneg.mpr (Finset.le_sup' w (Finset.mem_univ u)))) (Finset.mem_univ x')
        have hwx := hw_step x (hnot_mem i)
        have hmul_le : q_min * (W - w x') ≤ (W - w x) + c_step :=
          (mul_le_mul_of_nonneg_right hpi_lb hWx'_nn).trans (by linarith)
        have hdiv := (le_div_iff₀' hq_min).mpr hmul_le
        calc
          W - w x' ≤ ((W - w x) + c_step) / q_min := hdiv
          _ = (1 / q_min) * (W - w x) + c_step * (1 / q_min) := by ring
    have hind : ∀ j : Fin (m₀ + 1),
        W - w (seq j) ≤ c_step * ∑ k ∈ Finset.range j.val, (1 / q_min) ^ (k + 1) :=
      Fin.induction
        (by rw [Fin.val_zero, Finset.range_zero, Finset.sum_empty, mul_zero, hseq0, hws₀, sub_self])
        (fun j ih ↦ by
          rw [Fin.val_castSucc] at ih
          have hgap := hstep_gap j
          have h1q_nn : 0 ≤ 1 / q_min := by positivity
          have hsum_rec : ∑ k ∈ Finset.range (j.succ).val, (1 / q_min) ^ (k + 1) =
              (1 / q_min) * (∑ k ∈ Finset.range j.val, (1 / q_min) ^ (k + 1)) + (1 / q_min) := by
            rw [Fin.val_succ, Finset.sum_range_succ' (fun k ↦ (1 / q_min) ^ (k + 1)) j.val,
              Finset.mul_sum]
            simp only [zero_add, pow_one]
            refine congrArg (· + 1 / q_min) (Finset.sum_congr rfl fun k _ ↦ ?_)
            rw [pow_succ']
          rw [hsum_rec, mul_add, ← mul_assoc, mul_comm c_step (1 / q_min), mul_assoc]
          exact hgap.trans (add_le_add_left (mul_le_mul_of_nonneg_left ih h1q_nn) _)
            |>.trans_eq (by ring))
    have hlast := hind (Fin.last m₀)
    rw [Fin.val_last, hseqlast] at hlast
    have hwz₀ : w z₀ ≤ 0 := hw_zero z₀ hz₀
    have hW_le_m₀ : W ≤ c_step * ∑ k ∈ Finset.range m₀, (1 / q_min) ^ (k + 1) := by linarith
    have hmono_sum : ∑ k ∈ Finset.range m₀, (1 / q_min) ^ (k + 1) ≤
        ∑ k ∈ Finset.range (Fintype.card S - 1), (1 / q_min) ^ (k + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm₀_le)
        fun _ _ _ ↦ pow_nonneg (by positivity) _
    exact hws_le.trans (hW_le_m₀.trans (mul_le_mul_of_nonneg_left hmono_sum hc))

private lemma geom_sum_two_div {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, (2 / p) ^ (i + 1) = (2 / (2 - p)) * ((2 / p) ^ N - 1) := by
  have hp_ne : p ≠ 0 := hp₀.ne'
  have h2p_ne : 2 - p ≠ 0 := by linarith
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    field_simp [hp_ne, h2p_ne]
    ring

private lemma exists_worstCase_kernel_of_isConstantGainSolution
    [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (hComp : ∀ s, IsCompact (P_set s)) (hConv : ∀ s, Convex ℝ (P_set s))
    {r : S → A → S → ℝ} {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution P_set r u_star g_star) :
    ∃ Q : S → A → S → ℝ, inUncertaintySet P_set Q ∧ ∀ s : S,
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ expect (Q s a) (fun x ↦ r s a x + u_star x)) = u_star s + g_star := by
  have hex : ∀ s : S, ∃ q_s ∈ P_set s,
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ expect (q_s a) (fun x ↦ r s a x + u_star x)) = u_star s + g_star := fun s ↦ by
    let X : Set (A → S → ℝ) := P_set s
    let Y : Set (A → ℝ) := {φ | IsProbDist φ}
    let L₀ : (A → S → ℝ) → (A → ℝ) → ℝ := fun q_s φ ↦
      ∑ a : A, φ a * expect (q_s a) (fun x ↦ r s a x + u_star x)
    have hY_ne : Y.Nonempty := ⟨_, isStationaryPolicy_unifPolicy s⟩
    have hbdd_below : ∀ φ ∈ Y, BddBelow ((fun q_s ↦ L₀ q_s φ) '' X) := fun φ hφ ↦ by
      refine ⟨-∑ a : A, φ a * ‖fun x ↦ r s a x + u_star x‖, fun _ ⟨q_s, hq, h⟩ ↦ h ▸ ?_⟩
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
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
    let obj : (A → S → ℝ) → ℝ := fun q_s ↦
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ expect (q_s a) (fun x ↦ r s a x + u_star x))
    have hmin : GameTheory.minimaxValue X Y L₀ = sInf (obj '' P_set s) := by
      rw [GameTheory.minimaxValue_def]
      congr 1; ext v; simp only [Set.mem_image]
      refine exists_congr fun q_s ↦ and_congr_right fun _ ↦ ?_
      dsimp only [L₀, Y, obj]
      rw [sSup_probDist_mul_eq_sup']
    have hsInf_eq : sInf (obj '' P_set s) = u_star s + g_star :=
      hmin.symm.trans (hsion.symm.trans hmax)
    have hobj_cont : Continuous obj :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun a _ ↦
        continuous_finsetSum Finset.univ fun x _ ↦
          ((continuous_apply x).comp
            (continuous_apply a : Continuous fun q_s : A → S → ℝ ↦ q_s a)).mul continuous_const
    obtain ⟨q_s, hq_s, hq_min⟩ :=
      (hComp s).exists_isMinOn (hState.nonempty s) hobj_cont.continuousOn
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hbdd_obj : BddBelow (obj '' P_set s) :=
      ⟨-‖fun x ↦ r s a₀ x + u_star x‖, fun _ ⟨q', hq', h⟩ ↦ h ▸
        (neg_le.mp ((neg_le_abs _).trans (abs_expect_le_norm (hState.isProbDist hq' a₀) _))).trans
          (Finset.le_sup' (fun a ↦ expect (q' a) (fun x ↦ r s a x + u_star x))
            (Finset.mem_univ a₀))⟩
    have hobj_eq : obj q_s = sInf (obj '' P_set s) :=
      le_antisymm (le_csInf ((hState.nonempty s).image _) fun _ ⟨q', hq', h⟩ ↦ h ▸ hq_min hq')
        (csInf_le hbdd_obj ⟨q_s, hq_s, rfl⟩)
    exact ⟨q_s, hq_s, hobj_eq.trans hsInf_eq⟩
  choose Q hQ_mem hQ_eq using hex
  exact ⟨Q, hQ_mem, hQ_eq⟩

private lemma matrix_pow_pos_imp_reflTransGen [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) :
    ∀ (m : ℕ) {x y : S}, 0 < (M ^ m) x y → Relation.ReflTransGen (fun u v ↦ 0 < M u v) x y
  | 0, x, y, h => by
    rw [pow_zero, Matrix.one_apply] at h
    by_cases hxy : x = y
    · exact hxy ▸ .refl
    · simp [hxy] at h
  | m + 1, x, y, h => by
    rw [pow_succ', Matrix.mul_apply] at h
    have hnn : ∀ u v, 0 ≤ (M ^ m) u v := by
      have hst : IsStochasticMatrix (M ^ m) :=
        (isStochasticMatrix_iff_mem_rowStochastic _).mpr
          (Submonoid.pow_mem _ ((isStochasticMatrix_iff_mem_rowStochastic M).mp hM) m)
      exact hst.1
    have hex : ∃ z : S, 0 < M x z * (M ^ m) z y := by
      by_contra! hall
      exact h.not_ge (Finset.sum_nonpos fun z _ ↦ hall z)
    obtain ⟨z, hz⟩ := hex
    have hxz : 0 < M x z := pos_of_mul_pos_left hz (hnn z y)
    have hzy : 0 < (M ^ m) z y := pos_of_mul_pos_right hz (hM.1 x z)
    exact .head hxz (matrix_pow_pos_imp_reflTransGen hM m hzy)

private lemma exists_det_policy_reaches_target [Nonempty A]
    {Q : S → A → S → ℝ} (y_target : S)
    (hE_reach : ∀ s : S, Relation.ReflTransGen (fun x z ↦ ∃ a : A, 0 < Q x a z) s y_target) :
    ∃ d_reach : S → A, ∀ s : S,
      Relation.ReflTransGen (fun x z ↦ 0 < Q x (d_reach x) z) s y_target := by
  classical
  let E : S → S → Prop := fun x z ↦ ∃ a : A, 0 < Q x a z
  have hex_E : ∀ x : S, ∃ m : ℕ, Relation.ReachesExact E m x y_target := fun x ↦
    Relation.reflTransGen_iff_exists_reachesExact.mp (hE_reach x)
  let distToY : S → ℕ := fun x ↦ Nat.find (hex_E x)
  have hex_step : ∀ x : S, x ≠ y_target →
      ∃ a : A, ∃ z : S, 0 < Q x a z ∧ distToY z < distToY x := fun x hx ↦ by
    have hspec : Relation.ReachesExact E (distToY x) x y_target := Nat.find_spec (hex_E x)
    rcases eq_zero_or_pos (distToY x) with h0 | hpos
    · rw [h0, Relation.reachesExact_zero] at hspec
      exact (hx hspec).elim
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hk, Relation.reachesExact_succ] at hspec
      obtain ⟨z, ⟨a, hQxz⟩, hzy⟩ := hspec
      have hdz : distToY z ≤ k := Nat.find_min' (hex_E z) hzy
      exact ⟨a, z, hQxz, by omega⟩
  let d_reach : S → A := fun x ↦
    if hx : x = y_target then Classical.arbitrary A else (hex_step x hx).choose
  refine ⟨d_reach, fun s ↦ ?_⟩
  have hind : ∀ (n : ℕ) (x : S), distToY x ≤ n →
      Relation.ReflTransGen (fun u v ↦ 0 < Q u (d_reach u) v) x y_target := fun n ↦ by
    induction n with
    | zero =>
      intro x hx0
      have h0 : distToY x = 0 := Nat.eq_zero_of_le_zero hx0
      have hspec : Relation.ReachesExact E (distToY x) x y_target := Nat.find_spec (hex_E x)
      rw [h0, Relation.reachesExact_zero] at hspec
      exact hspec ▸ .refl
    | succ n ih =>
      intro x hxn
      by_cases hx : x = y_target
      · exact hx ▸ .refl
      · have hd_eq : d_reach x = (hex_step x hx).choose := by simp [d_reach, hx]
        obtain ⟨z, hQxz, hdz⟩ := (hex_step x hx).choose_spec
        rw [← hd_eq] at hQxz
        exact .head hQxz (ih z (by omega))
  exact hind (distToY s) s le_rfl

/-- Bias-span upper bound for **every** constant-gain Bellman solution under KL or `f_k` divergence
uncertainty (`\label{thm:divergence-bias-span-bounds}`, Case 3 in `MainResults.tex`, lines 543–727,
`arXiv:2609.32727v1`): when `(S, A, P, r)` is weakly communicating with `r ∈ [0, 1]` and radius
`δ ≥ 0` satisfying `δ ≤ minSupport P / (8 * ζ)` (for KL) or
`δ ≤ minSupport P / (ζ * max 8 (4 * k))` (for `f_k`, `k > 1`), where `ζ = 1` under
SA-rectangularity and `ζ = |A|` under S-rectangularity, every solution `(u_star, g_star)` of
`IsConstantGainSolution (U_map P) r u_star g_star` satisfies `g_star ∈ [0, 1]` and
`spanNorm u_star ≤ (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1)`. -/
theorem thm_divergence_bias_span_bound_any_solution
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (hWC : IsWeaklyCommunicating P hP)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hRad :
      (U_map = (fun P' ↦ klSASet P' δ) ∧ δ ≤ minSupport P / 8) ∨
      (U_map = (fun P' ↦ klSSet P' δ) ∧ δ ≤ minSupport P / (8 * (Fintype.card A : ℝ))) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSASet k P' δ) ∧
        δ ≤ minSupport P / max 8 (4 * k)) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSSet k P' δ) ∧
        δ ≤ minSupport P / ((Fintype.card A : ℝ) * max 8 (4 * k))))
    {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution (U_map P) r u_star g_star) :
    g_star ∈ Set.Icc 0 1 ∧
      spanNorm u_star ≤
        (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1) := by
  classical
  obtain ⟨hDiv, hq_half⟩ := isDivergenceUncertainty_and_half_lb_of_radius hP hWC hδ₀ hRad
  have hState := isStateUncertaintySet_of_divergence_or_metric hP (Or.inl hDiv)
  have hComp := isCompact_of_divergence_or_metric hP (Or.inl hDiv)
  have hConv := convex_of_divergence_or_metric hP (Or.inl hDiv)
  obtain ⟨Q, hQ_mem, hQ_bell⟩ :=
    exists_worstCase_kernel_of_isConstantGainSolution hState hComp hConv hSol
  have hQ : IsTransitionKernel Q := fun s a ↦ hState.isProbDist (hQ_mem s) a
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨s_min, -, hs_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u_star
  obtain ⟨s_max, -, hs_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u_star
  have hg_nonneg : 0 ≤ g_star := by
    have hle_sup : expect (Q s_min a₀) (fun x ↦ r s_min a₀ x + u_star x) ≤ u_star s_min + g_star :=
      (Finset.le_sup' (fun a ↦ expect (Q s_min a) (fun x ↦ r s_min a x + u_star x))
        (Finset.mem_univ a₀)).trans_eq (hQ_bell s_min)
    have hlb : u_star s_min ≤ expect (Q s_min a₀) (fun x ↦ r s_min a₀ x + u_star x) :=
      (hs_min ▸ inf_le_expect_of_isProbDist (hQ s_min a₀) u_star).trans
        (expect_mono (hQ s_min a₀).nonneg fun x ↦ by linarith [hr.nonneg s_min a₀ x])
    linarith
  have hg_le1 : g_star ≤ 1 := by
    have hub : Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ expect (Q s_max a) (fun x ↦ r s_max a x + u_star x)) ≤ 1 + u_star s_max :=
      Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ by
        have hexp : expect (Q s_max a) (fun x ↦ r s_max a x + u_star x) ≤
            expect (Q s_max a) (Function.const S (1 + u_star s_max)) :=
          expect_mono (hQ s_max a).nonneg fun x ↦ by
            simp only [Function.const_apply]
            linarith [hr.le_one s_max a x,
              hs_max ▸ Finset.le_sup' u_star (Finset.mem_univ x)]
        exact hexp.trans_eq (expect_const (hQ s_max a) _)
    linarith [hQ_bell s_max]
  obtain ⟨hQ', hWC_Q⟩ := lem_adversarial_weak_communication hDiv Q hQ_mem
  have hWC_Q' : IsWeaklyCommunicating Q hQ := Subsingleton.elim hQ' hQ ▸ hWC_Q
  obtain ⟨C, T, -, huniv, hcomm, htrans⟩ := isWeaklyCommunicating_iff hQ |>.mp hWC_Q'
  have hex_rec : ∀ (π : S → A → ℝ), IsStationaryPolicy π → ∀ w : S,
      ∃ z ∈ C, ∃ m : ℕ, 0 < ((inducedMatrix Q π) ^ m) w z := fun π hπ w ↦ by
    let ms : MeasurableSpace S := ⊤
    have hms : MeasurableSingletonClass S := @MeasurableSingletonClass.mk S ⊤ fun _ ↦ trivial
    let κ : ProbabilityTheory.Kernel S S := inducedKernel hQ hπ
    have hmk : ProbabilityTheory.IsMarkovKernel κ := isMarkovKernel_inducedKernel hQ hπ
    obtain ⟨z, hwz, hret⟩ := κ.exists_reaches_forall_reaches_reaches_of_finite (Set.toFinite _)
    have hzC : z ∈ C := (huniv ▸ Set.mem_univ z).resolve_right fun hzT ↦
      (ProbabilityTheory.Kernel.isTransient_iff.mp (htrans z hzT π hπ))
        ((inducedKernel_isRecurrent_iff hQ hπ z).mpr hret)
    obtain ⟨m, hm⟩ := (inducedKernel_reaches_iff hQ hπ w z).mp hwz
    exact ⟨z, hzC, m, hm⟩
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨z₀, hz₀C, -⟩ := hex_rec (unifPolicy S) isStationaryPolicy_unifPolicy s₀
  have hC_fin : (Finset.univ.filter (· ∈ C)).Nonempty :=
    ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀C⟩⟩
  obtain ⟨y_pos, hy_mem, hy_sup⟩ := Finset.exists_mem_eq_sup' hC_fin u_star
  have hy_posC : y_pos ∈ C := (Finset.mem_filter.mp hy_mem).2
  have hp_pos : 0 < minSupport P := minSupport_pos hP
  have hp_le1 : minSupport P ≤ 1 := minSupport_le_one hP
  let q_min : ℝ := minSupport P / 2
  have hq_min_pos : 0 < q_min := half_pos hp_pos
  have hq_lb_all : ∀ s a s', 0 < Q s a s' → q_min ≤ Q s a s' := fun s a s' hQpos ↦ by
    have hPpos : 0 < P s a s' :=
      (pos_iff_pos_of_isDivergenceUncertainty hDiv hQ_mem s a s').mpr hQpos
    have hmin_le : minSupport P ≤ P s a s' := minSupport_le_of_pos hPpos
    have hhalf := hq_half hQ_mem s a s' hPpos
    dsimp [q_min]
    linarith
  have h1q_eq : 1 / q_min = 2 / minSupport P := by dsimp [q_min]; ring
  let M_geo : ℝ := (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1)
  have hsum_eq : ∑ i ∈ Finset.range (Fintype.card S - 1), (1 / q_min) ^ (i + 1) = M_geo := by
    rw [h1q_eq]
    exact geom_sum_two_div hp_pos hp_le1 (Fintype.card S - 1)
  choose d_star _ hd_star using fun s : S ↦ Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ expect (Q s a) (fun x ↦ r s a x + u_star x))
  have hd_star_eq : ∀ s : S,
      expect (Q s (d_star s)) (fun x ↦ r s (d_star s) x + u_star x) = u_star s + g_star :=
    fun s ↦ (hd_star s).symm.trans (hQ_bell s)
  have hdrift1 : ∀ s : S, u_star s - u_star y_pos ≤ (1 - g_star) * M_geo := fun s ↦ by
    rw [← hsum_eq]
    refine drift_upper_bound hQ d_star C (fun x ↦ u_star x - u_star y_pos) (sub_nonneg.mpr hg_le1)
      hq_min_pos (fun x x' ↦ hq_lb_all x (d_star x) x') (fun c hc ↦ ?_) (fun x _ ↦ ?_)
      (fun x ↦ ?_) s
    · linarith [hy_sup ▸ Finset.le_sup' u_star (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)]
    · have hbell_x := hd_star_eq x
      have hexp_split : expect (Q x (d_star x)) (fun z ↦ r x (d_star x) z + u_star z) =
          expect (Q x (d_star x)) (r x (d_star x)) + expect (Q x (d_star x)) u_star :=
        expect_add _ _ _
      have hr_le : expect (Q x (d_star x)) (r x (d_star x)) ≤ 1 :=
        (expect_mono (hQ x (d_star x)).nonneg (hr.le_one x (d_star x))).trans_eq
          (expect_const (hQ x (d_star x)) 1)
      have hw_exp : expect (Q x (d_star x)) (fun z ↦ u_star z - u_star y_pos) =
          expect (Q x (d_star x)) u_star - u_star y_pos := by
        change expect (Q x (d_star x)) (u_star - Function.const S (u_star y_pos)) = _
        rw [expect_sub, expect_const (hQ x (d_star x))]
      linarith
    · let π_d := detPolicy d_star
      have hπ_d : IsStationaryPolicy π_d := isStationaryPolicy_detPolicy d_star
      obtain ⟨z, hzC, m, hm⟩ := hex_rec π_d hπ_d x
      have hrt := matrix_pow_pos_imp_reflTransGen (isStochasticMatrix_inducedMatrix hQ hπ_d) m hm
      have hrel_eq : (fun u v ↦ 0 < inducedMatrix Q π_d u v) =
          (fun u v ↦ 0 < Q u (d_star u) v) := by
        ext u v
        simp [π_d, inducedMatrix_apply, detPolicy_apply]
      rw [hrel_eq] at hrt
      exact ⟨z, hzC, hrt⟩
  have hmat_imp_E : ∀ (π : S → A → ℝ), IsStationaryPolicy π → ∀ {u v : S} (m : ℕ),
      0 < ((inducedMatrix Q π) ^ m) u v →
        Relation.ReflTransGen (fun x z ↦ ∃ a : A, 0 < Q x a z) u v := fun π hπ {u v} m hm ↦ by
    have hrt := matrix_pow_pos_imp_reflTransGen (isStochasticMatrix_inducedMatrix hQ hπ) m hm
    obtain ⟨k, hk⟩ := Relation.reflTransGen_iff_exists_reachesExact.mp hrt
    refine (hk.mono_rel fun x z hxz ↦ ?_).reflTransGen
    rw [inducedMatrix_apply] at hxz
    by_contra! hall
    exact hxz.not_ge (Finset.sum_nonpos fun a _ ↦
      mul_nonpos_of_nonneg_of_nonpos ((hπ x).nonneg a) (hall a))
  have hE_reach : ∀ s : S, Relation.ReflTransGen (fun x z ↦ ∃ a : A, 0 < Q x a z) s y_pos :=
    fun s ↦ by
      obtain ⟨z, hzC, m₁, hm₁⟩ := hex_rec (unifPolicy S) isStationaryPolicy_unifPolicy s
      have hsz := hmat_imp_E (unifPolicy S) isStationaryPolicy_unifPolicy m₁ hm₁
      obtain ⟨π_zy, hπ_zy, hzy_comm⟩ := hcomm z hzC y_pos hy_posC
      obtain ⟨⟨m₂, hm₂⟩, -⟩ := (inducedKernel_communicates_iff hQ hπ_zy z y_pos).mp hzy_comm
      exact hsz.trans (hmat_imp_E π_zy hπ_zy m₂ hm₂)
  obtain ⟨d_reach, hd_reach⟩ := exists_det_policy_reaches_target y_pos hE_reach
  have hdrift2 : ∀ s' : S, u_star y_pos - u_star s' ≤ g_star * M_geo := fun s' ↦ by
    rw [← hsum_eq]
    refine drift_upper_bound hQ d_reach {y_pos} (fun x ↦ u_star y_pos - u_star x) hg_nonneg
      hq_min_pos (fun x x' ↦ hq_lb_all x (d_reach x) x')
      (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, sub_self]) (fun x _ ↦ ?_)
      (fun x ↦ ⟨y_pos, Set.mem_singleton y_pos, hd_reach x⟩) s'
    have hle_sup : expect (Q x (d_reach x)) (fun z ↦ r x (d_reach x) z + u_star z) ≤
        u_star x + g_star :=
      (Finset.le_sup' (fun a ↦ expect (Q x a) (fun z ↦ r x a z + u_star z))
        (Finset.mem_univ (d_reach x))).trans_eq (hQ_bell x)
    have hu_le : expect (Q x (d_reach x)) u_star ≤
        expect (Q x (d_reach x)) (fun z ↦ r x (d_reach x) z + u_star z) :=
      expect_mono (hQ x (d_reach x)).nonneg fun z ↦ by linarith [hr.nonneg x (d_reach x) z]
    have hw_exp : expect (Q x (d_reach x)) (fun z ↦ u_star y_pos - u_star z) =
        u_star y_pos - expect (Q x (d_reach x)) u_star := by
      change expect (Q x (d_reach x)) (Function.const S (u_star y_pos) - u_star) = _
      rw [expect_sub, expect_const (hQ x (d_reach x))]
    linarith
  refine ⟨⟨hg_nonneg, hg_le1⟩, spanNorm_le_iff.mpr fun s s' ↦ ?_⟩
  linarith [hdrift1 s, hdrift2 s', show (1 - g_star) * M_geo + g_star * M_geo = M_geo by ring]

/-- Kullback–Leibler optimal bias-span bound (`\label{thm:divergence-bias-span-bounds}`, KL case in
`MainResults.tex`, lines 543–727, `arXiv:2609.32727v1`): for any weakly communicating nominal MDP
`(S, A, P, r)` with `r ∈ [0, 1]` and radius `δ ≥ 0` satisfying `δ ≤ minSupport P / 8` under
SA-rectangular KL uncertainty (`klSASet`) or `δ ≤ minSupport P / (8 * |A|)` under S-rectangular KL
uncertainty (`klSSet`), there exists a constant-gain Bellman solution `(u_star, g_star)` with
`g_star ∈ [0, 1]` and
`spanNorm u_star ≤ (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1)`. -/
theorem thm_kl_bias_span_bound [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (hWC : IsWeaklyCommunicating P hP)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : (U_map = (fun P' ↦ klSASet P' δ) ∧ δ ≤ minSupport P / 8) ∨
      (U_map = (fun P' ↦ klSSet P' δ) ∧ δ ≤ minSupport P / (8 * (Fintype.card A : ℝ)))) :
    ∃ (u_star : S → ℝ) (g_star : ℝ), g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution (U_map P) r u_star g_star ∧
      spanNorm u_star ≤
        (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1) := by
  have hRad :
      (U_map = (fun P' ↦ klSASet P' δ) ∧ δ ≤ minSupport P / 8) ∨
      (U_map = (fun P' ↦ klSSet P' δ) ∧ δ ≤ minSupport P / (8 * (Fintype.card A : ℝ))) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSASet k P' δ) ∧
        δ ≤ minSupport P / max 8 (4 * k)) ∨
      (∃ k : ℝ, 1 < k ∧ U_map = (fun P' ↦ fkSSet k P' δ) ∧
        δ ≤ minSupport P / ((Fintype.card A : ℝ) * max 8 (4 * k))) :=
    hU.imp id Or.inl
  obtain ⟨hDiv, -⟩ := isDivergenceUncertainty_and_half_lb_of_radius hP hWC hδ₀ hRad
  obtain ⟨u_star, g_star, hg_mem, hSol, -⟩ := prop_divergence_constant_gain hDiv hr
  exact ⟨u_star, g_star, hg_mem, hSol,
    (thm_divergence_bias_span_bound_any_solution hP hWC hr hδ₀ hRad hSol).2⟩

/-- `f_k`-divergence optimal bias-span bound (`\label{thm:divergence-bias-span-bounds}`, `f_k` case
in `MainResults.tex`, lines 543–727, `arXiv:2609.32727v1`): for `1 < k`, any weakly communicating
nominal MDP `(S, A, P, r)` with `r ∈ [0, 1]`, and radius `δ ≥ 0` satisfying
`δ ≤ minSupport P / max 8 (4 * k)` under SA-rectangular `f_k` uncertainty (`fkSASet k`) or
`δ ≤ minSupport P / (|A| * max 8 (4 * k))` under S-rectangular `f_k` uncertainty (`fkSSet k`),
there exists a constant-gain Bellman solution `(u_star, g_star)` with `g_star ∈ [0, 1]` and
`spanNorm u_star ≤ (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1)`. -/
theorem thm_fk_bias_span_bound [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {k : ℝ} (hk : 1 < k)
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (hWC : IsWeaklyCommunicating P hP)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : (U_map = (fun P' ↦ fkSASet k P' δ) ∧ δ ≤ minSupport P / max 8 (4 * k)) ∨
      (U_map = (fun P' ↦ fkSSet k P' δ) ∧
        δ ≤ minSupport P / ((Fintype.card A : ℝ) * max 8 (4 * k)))) :
    ∃ (u_star : S → ℝ) (g_star : ℝ), g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution (U_map P) r u_star g_star ∧
      spanNorm u_star ≤
        (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1) := by
  have hRad :
      (U_map = (fun P' ↦ klSASet P' δ) ∧ δ ≤ minSupport P / 8) ∨
      (U_map = (fun P' ↦ klSSet P' δ) ∧ δ ≤ minSupport P / (8 * (Fintype.card A : ℝ))) ∨
      (∃ k' : ℝ, 1 < k' ∧ U_map = (fun P' ↦ fkSASet k' P' δ) ∧
        δ ≤ minSupport P / max 8 (4 * k')) ∨
      (∃ k' : ℝ, 1 < k' ∧ U_map = (fun P' ↦ fkSSet k' P' δ) ∧
        δ ≤ minSupport P / ((Fintype.card A : ℝ) * max 8 (4 * k'))) := by
    rcases hU with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨k, hk, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k, hk, h1, h2⟩))
  obtain ⟨hDiv, -⟩ := isDivergenceUncertainty_and_half_lb_of_radius hP hWC hδ₀ hRad
  obtain ⟨u_star, g_star, hg_mem, hSol, -⟩ := prop_divergence_constant_gain hDiv hr
  exact ⟨u_star, g_star, hg_mem, hSol,
    (thm_divergence_bias_span_bound_any_solution hP hWC hr hδ₀ hRad hSol).2⟩

end DivergenceSpanBounds

/-! ### 4. Unified Bias-Span Bounds across All Eight Configurations -/

section UnifiedSpanBounds

variable {S A : Type*}

private lemma subsingleton_of_isMetricUncertainty_absCont
    [Fintype S] [Fintype A] [Nonempty A] {δ : ℝ}
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hMet : IsMetricUncertainty δ U_map)
    (hac : ∀ (P' Q : S → A → S → ℝ),
      inUncertaintySet (U_map P') Q → ∀ s a, AbsCont (Q s a) (P' s a)) :
    Subsingleton S := by
  classical
  refine ⟨fun s₀ s₁ ↦ ?_⟩
  by_contra hne
  have : Nonempty S := ⟨s₀⟩
  let P₀ : S → A → S → ℝ := fun s _ x ↦ if x = s then 1 else 0
  have hP₀ : IsTransitionKernel P₀ := fun s _ ↦ isProbDist_ite_eq s
  let r₀ : S → A → S → ℝ := fun s _ _ ↦ if s = s₀ then 1 else 0
  have hr₀ : IsRewardBounded r₀ := fun s _ _ ↦ by
    dsimp [r₀]; split_ifs <;> constructor <;> norm_num
  have hState₀ := isStateUncertaintySet_of_divergence_or_metric (P := P₀) (hP := hP₀) hP₀
    (Or.inr hMet)
  obtain ⟨u_star, g_star, -, hSol, -⟩ := prop_metric_constant_gain hP₀ hMet hr₀
  have hq_eq : ∀ s : S, ∀ q_s ∈ U_map P₀ s, ∀ a : A, q_s a = P₀ s a := fun s q_s hq a ↦ by
    have hprob := hState₀.isProbDist hq a
    have hac_s : AbsCont (q_s a) (P₀ s a) := by
      let Q : S → A → S → ℝ := fun x ↦ if x = s then q_s else (hState₀.nonempty x).some
      have hQ_mem : inUncertaintySet (U_map P₀) Q := fun x ↦ by
        by_cases hx : x = s
        · subst hx; simpa [Q] using hq
        · simpa [Q, hx] using (hState₀.nonempty x).some_mem
      simpa [Q] using hac P₀ Q hQ_mem s a
    have hzero : ∀ x : S, x ≠ s → q_s a x = 0 := fun x hx ↦ hac_s x (by simp [P₀, hx])
    have h1 := Finset.add_sum_erase Finset.univ (q_s a) (Finset.mem_univ s)
    rw [hprob.sum_eq_one, Finset.sum_eq_zero fun x hx ↦
      hzero x (Finset.mem_erase.mp hx).1, add_zero] at h1
    ext x
    by_cases hx : x = s
    · subst hx; simp [P₀, h1]
    · simp [P₀, hx, hzero x hx]
  have hop_val : ∀ s : S, optAvgBellmanOp (U_map P₀) r₀ u_star s =
      (if s = s₀ then 1 else 0) + u_star s := fun s ↦ by
    rw [optAvgBellmanOp_apply]
    have hconst_q : ∀ φ : A → ℝ, IsProbDist φ →
        sInf ((fun q_s : A → S → ℝ ↦
          ∑ a : A, φ a * expect (q_s a) (fun x ↦ r₀ s a x + u_star x)) '' U_map P₀ s) =
        (if s = s₀ then 1 else 0) + u_star s := fun φ hφ ↦ by
      have himg : ((fun q_s : A → S → ℝ ↦
          ∑ a : A, φ a * expect (q_s a) (fun x ↦ r₀ s a x + u_star x)) '' U_map P₀ s) =
          {(if s = s₀ then 1 else 0) + u_star s} := by
        ext v; simp only [Set.mem_image, Set.mem_singleton_iff]
        refine ⟨fun ⟨q_s, hq, hv⟩ ↦ hv.symm.trans ?_, fun hv ↦ ?_⟩
        · have hexp : ∀ a : A, expect (q_s a) (fun x ↦ r₀ s a x + u_star x) =
              (if s = s₀ then 1 else 0) + u_star s := fun a ↦ by
            rw [hq_eq s q_s hq a, expect_def]
            simp [P₀, r₀]
          simp [hexp, ← Finset.sum_mul, hφ.sum_eq_one]
        · obtain ⟨q₀, hq₀⟩ := hState₀.nonempty s
          refine ⟨q₀, hq₀, ?_⟩
          have hexp : ∀ a : A, expect (q₀ a) (fun x ↦ r₀ s a x + u_star x) =
              (if s = s₀ then 1 else 0) + u_star s := fun a ↦ by
            rw [hq_eq s q₀ hq₀ a, expect_def]
            simp [P₀, r₀]
          simp [hexp, ← Finset.sum_mul, hφ.sum_eq_one, hv]
      rw [himg, csInf_singleton]
    have himg2 : ((fun φ : A → ℝ ↦
        sInf ((fun q_s : A → S → ℝ ↦
          ∑ a : A, φ a * expect (q_s a) (fun x ↦ r₀ s a x + u_star x)) '' U_map P₀ s)) ''
        {φ | IsProbDist φ}) = {(if s = s₀ then 1 else 0) + u_star s} := by
      ext v; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨fun ⟨φ, hφ, hv⟩ ↦ hv.symm.trans (hconst_q φ hφ), fun hv ↦ ?_⟩
      exact ⟨_, isStationaryPolicy_unifPolicy s,
        (hconst_q _ (isStationaryPolicy_unifPolicy s)).trans hv.symm⟩
    rw [himg2, csSup_singleton]
  have hs₀ := congr_fun (isConstantGainSolution_iff.mp hSol) s₀
  have hs₁ := congr_fun (isConstantGainSolution_iff.mp hSol) s₁
  rw [hop_val s₀] at hs₀
  rw [hop_val s₁] at hs₁
  simp only [↓reduceIte, Ne.symm hne, Pi.add_apply, Function.const_apply] at hs₀ hs₁
  linarith

/-- Unified explicit optimal bias-span bounds (`\label{thm:divergence-bias-span-bounds}` in
`SRectangularAndSARectangularDR_AMDP.tex`, lines 230–261, proved in `MainResults.tex`, lines
397–727, `arXiv:2609.32727v1`): under Assumption 1 (`IsDivergenceUncertainty`) or Assumption 2
(`IsMetricUncertainty`) and bounded rewards `r ∈ [0, 1]`, if the uncertainty radius `δ` and bound
`B` match any of the eight SA-rectangular (`ζ = 1`) or S-rectangular (`ζ = |A|`) configurations for
KL divergence, `f_k`-divergence (`k > 1`), total variation, or `ℓ`-Wasserstein (`ℓ ≥ 1`), then the
optimal average-reward Bellman equation admits a constant-gain solution `(u_star, g_star)` with
`g_star ∈ [0, 1]` and `spanNorm u_star ≤ B`. -/
theorem thm_divergence_bias_span_bounds [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ B : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map)
    (hSpec :
      (∃ ζ : ℝ,
        ((U_map = (fun P' ↦ klSASet P' δ) ∧ ζ = 1) ∨
          (U_map = (fun P' ↦ klSSet P' δ) ∧ ζ = (Fintype.card A : ℝ))) ∧
        δ ≤ minSupport P / (8 * ζ) ∧
        B = (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1)) ∨
      (∃ (k ζ : ℝ), 1 < k ∧
        ((U_map = (fun P' ↦ fkSASet k P' δ) ∧ ζ = 1) ∨
          (U_map = (fun P' ↦ fkSSet k P' δ) ∧ ζ = (Fintype.card A : ℝ))) ∧
        δ ≤ minSupport P / (ζ * max 8 (4 * k)) ∧
        B = (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1)) ∨
      ((U_map = (fun P' ↦ tvSASet P' δ) ∨ U_map = (fun P' ↦ tvSSet P' δ)) ∧
        0 < δ ∧ δ ≤ 1 ∧ B = 1 / δ) ∨
      (∃ (ms : MetricSpace S) (ℓ : ℝ), 1 ≤ ℓ ∧
        (U_map = (fun P' ↦ @wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ P' δ) ∨
          U_map = (fun P' ↦ @wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ P' δ)) ∧
        let c := Finset.univ.sup' Finset.univ_nonempty
          (fun xy : S × S ↦ @Dist.dist S ms.toDist xy.1 xy.2)
        0 < δ ∧ δ ≤ c ∧ B = (c / δ) ^ ℓ)) :
    ∃ (u_star : S → ℝ) (g_star : ℝ), g_star ∈ Set.Icc 0 1 ∧
      IsConstantGainSolution (U_map P) r u_star g_star ∧
      spanNorm u_star ≤ B := by
  have hsub_sol : ∀ {U' : (S → A → S → ℝ) → S → Set (A → S → ℝ)},
      IsMetricUncertainty δ U' → Subsingleton S →
      ∃ (u_star : S → ℝ) (g_star : ℝ), g_star ∈ Set.Icc 0 1 ∧
        IsConstantGainSolution (U' P) r u_star g_star ∧
        spanNorm u_star ≤
          (2 / (2 - minSupport P)) * ((2 / minSupport P) ^ (Fintype.card S - 1) - 1) :=
    fun hMet hSub ↦ by
      obtain ⟨u_star, g_star, hg, hSol, -⟩ := prop_metric_constant_gain hP hMet hr
      have hcard : Fintype.card S ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hSub
      have hsub0 : Fintype.card S - 1 = 0 := Nat.sub_eq_zero_of_le hcard
      have hsp0 : spanNorm u_star ≤ 0 := spanNorm_le_iff.mpr fun s s' ↦ by
        rw [hSub.elim s s', sub_self]
      refine ⟨u_star, g_star, hg, hSol, ?_⟩
      rw [hsub0, pow_zero, sub_self, mul_zero]
      exact hsp0
  rcases hSpec with
    ⟨ζ, hrect, hδ, rfl⟩ | ⟨k, ζ, hk, hrect, hδ, rfl⟩ | ⟨htv, hδ₀, hδ₁, rfl⟩ |
      ⟨ms, ℓ, hℓ, hw, hδ₀, hδc, rfl⟩
  · rcases hU with hDiv | hMet
    · obtain ⟨hWC, hδ₀, -⟩ := isDivergenceUncertainty_iff.mp hDiv
      refine thm_kl_bias_span_bound hP hWC hr hδ₀ ?_
      rcases hrect with ⟨hU_eq, rfl⟩ | ⟨hU_eq, rfl⟩
      · exact Or.inl ⟨hU_eq, by simpa using hδ⟩
      · exact Or.inr ⟨hU_eq, hδ⟩
    · refine hsub_sol hMet (subsingleton_of_isMetricUncertainty_absCont hMet ?_)
      rcases hrect with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact fun P' Q hQ s a ↦ (hQ s a).2.1
      · exact fun P' Q hQ s a ↦ ((hQ s).1 a).2
  · rcases hU with hDiv | hMet
    · obtain ⟨hWC, hδ₀, -⟩ := isDivergenceUncertainty_iff.mp hDiv
      refine thm_fk_bias_span_bound hk hP hWC hr hδ₀ ?_
      rcases hrect with ⟨hU_eq, rfl⟩ | ⟨hU_eq, rfl⟩
      · exact Or.inl ⟨hU_eq, by simpa using hδ⟩
      · exact Or.inr ⟨hU_eq, hδ⟩
    · refine hsub_sol hMet (subsingleton_of_isMetricUncertainty_absCont hMet ?_)
      rcases hrect with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact fun P' Q hQ s a ↦ (hQ s a).2.1
      · exact fun P' Q hQ s a ↦ ((hQ s).1 a).2
  · exact thm_tv_bias_span_bound hP hr hδ₀ hδ₁ htv
  · let _ : MetricSpace S := ms
    exact thm_wasserstein_bias_span_bound hℓ hP hr hδ₀ hδc hw

end UnifiedSpanBounds

end Papers.arxiv_2609_32727
