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

public import Papers.arxiv_2609_32727.Bellman

/-!
# Total-Variation Span Perturbation and Discounted-to-Average Bellman Comparison

This module formalizes the total-variation-to-span pairing inequality and the comparison theory
linking the optimal discounted value function `v_γ^*` (`optDiscValue`) to constant-gain solutions
`(u_δ^*, g_δ^*)` (`IsConstantGainSolution`) of the optimal average-reward Bellman equation from
Appendices C, D, and E of `arXiv:2609.32727v1`:

- Total-variation vs. span inequality bounding `|(p - q)[h]| ≤ d_TV(p, q) * Span(h)` via midpoint
  centering.
- Uniform discounted-value span bound `Span(v_γ^*) ≤ 2 * Span(u_δ^*)` across `γ ∈ (0, 1)` obtained
  from normalized upper and lower Bellman subsolutions and supersolutions and contraction
  monotonicity.
- Pointwise comparison of `T^*(v_γ^*)` against `v_γ^* + (1 - γ) m 1` and `v_γ^* + (1 - γ) M 1`,
  iterated `T^*` drift comparison, the Collatz–Wielandt gain sandwich
  `min_s (T^*(v) - v)(s) ≤ g_δ^* ≤ max_s (T^*(v) - v)(s)`, and the discounted-to-average-reward
  bridge `‖(1 - γ) v_γ^* - g_δ^* 1‖_∞ ≤ 2 (1 - γ) Span(u_δ^*)`.

## Main declarations

- `Papers.arxiv_2609_32727.lem_tv_span_sum`, `Papers.arxiv_2609_32727.lem_tv_span`
- `Papers.arxiv_2609_32727.lem_discounted_value_span_bound`
- `Papers.arxiv_2609_32727.lem_average_operator_comparison`
- `Papers.arxiv_2609_32727.lem_iterated_operator_comparison`
- `Papers.arxiv_2609_32727.lem_gain_sandwich`
- `Papers.arxiv_2609_32727.lem_discounted_average_reward_bridge`
- `Papers.arxiv_2609_32727.lem_bellman_comparison`

## Source correspondence

- `appendices/PerturbationBounds.tex` (`arXiv:2609.32727v1`):
  - `\label{lem:tv-span}`: `lem_tv_span_sum`, `lem_tv_span`.
- `appendices/EmpiricalDR_DMDP.tex` (`arXiv:2609.32727v1`):
  - `\label{lem:discounted-value-span-bound}`: `lem_discounted_value_span_bound`.
- `appendices/EmpiricalDR_AMDP.tex` (`arXiv:2609.32727v1`):
  - `\label{lem:average-operator-comparison}`: `lem_average_operator_comparison`.
  - `\label{lem:iterated-operator-comparison}`: `lem_iterated_operator_comparison`.
  - `\label{lem:gain-sandwich}`: `lem_gain_sandwich`.
  - `\label{lem:discounted-average-reward-bridge}`: `lem_discounted_average_reward_bridge`.
  - `\label{lem:bellman-comparison}`: `lem_bellman_comparison`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Total-Variation and Span Seminorm Pairing Bound -/

section TvSpanBound

variable {S : Type*} [Fintype S] [Nonempty S]

/-- For any two finite probability distributions `p, q` and any function `h : S → ℝ`, the signed
pairing `|∑ x, (p x - q x) * h x|` is bounded by `finTvDist p q * spanNorm h`. -/
theorem lem_tv_span_sum {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (h : S → ℝ) :
    |∑ x : S, (p x - q x) * h x| ≤ finTvDist p q * spanNorm h := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty h
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty h
  let c : ℝ := (M + m) / 2
  have hcenter_sum : (∑ x : S, (p x - q x) * c) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self,
      zero_mul]
  have hshift : (∑ x : S, (p x - q x) * h x) = ∑ x : S, (p x - q x) * (h x - c) := by
    calc
      ∑ x : S, (p x - q x) * h x
        = (∑ x : S, (p x - q x) * h x) - ∑ x : S, (p x - q x) * c := by
            rw [hcenter_sum, sub_zero]
      _ = ∑ x : S, (p x - q x) * (h x - c) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
  have habs_le : ∀ x : S, |h x - c| ≤ spanNorm h / 2 := fun x ↦ by
    have hx_le : h x ≤ M := Finset.le_sup' h (Finset.mem_univ x)
    have hm_le : m ≤ h x := Finset.inf'_le h (Finset.mem_univ x)
    have hspan : spanNorm h = M - m := spanNorm_def h
    rw [abs_le]
    constructor <;> dsimp [c] <;> linarith
  rw [hshift]
  calc
    |∑ x : S, (p x - q x) * (h x - c)|
      ≤ ∑ x : S, |(p x - q x) * (h x - c)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : S, |p x - q x| * |h x - c| :=
        Finset.sum_congr rfl fun x _ ↦ abs_mul _ _
    _ ≤ ∑ x : S, |p x - q x| * (spanNorm h / 2) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (habs_le x) (abs_nonneg _)
    _ = ((1 / 2 : ℝ) * ∑ x : S, |p x - q x|) * spanNorm h := by
        rw [← Finset.sum_mul]
        ring
    _ = finTvDist p q * spanNorm h := by rw [← finTvDist_apply]

/-- Expectation difference between two finite probability distributions `p` and `q` against `h` is
bounded by `finTvDist p q * spanNorm h`. -/
theorem lem_tv_span {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (h : S → ℝ) :
    |expect p h - expect q h| ≤ finTvDist p q * spanNorm h := by
  have hdiff : expect p h - expect q h = ∑ x : S, (p x - q x) * h x := by
    rw [expect_def, expect_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (sub_mul (p x) (q x) (h x)).symm
  rw [hdiff]
  exact lem_tv_span_sum hp hq h

end TvSpanBound

/-! ### 2. Discounted-to-Average Bellman Operator Bounds and Span Comparison -/

section BellmanComparison

variable {S A : Type*}

private lemma bddBelow_stateExpect_cmp [Fintype S] [Fintype A] {P_set : S → Set (A → S → ℝ)}
    (hState : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) (γ : ℝ) {φ : A → ℝ}
    (hφ : IsProbDist φ) (v : S → ℝ) (s : S) :
    BddBelow ((fun q_s : A → S → ℝ ↦
      ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s) := by
  refine ⟨-∑ a : A, φ a * ‖stagePayoff r γ v s a‖, ?_⟩
  rintro _ ⟨q_s, hq, rfl⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have habs := abs_expect_le_norm (hState.isProbDist hq a) (stagePayoff r γ v s a)
  have hlow : -‖stagePayoff r γ v s a‖ ≤ expect (q_s a) (stagePayoff r γ v s a) :=
    neg_le.mp ((neg_le_abs _).trans habs)
  linarith [mul_le_mul_of_nonneg_left hlow (hφ.nonneg a)]

private lemma bddAbove_actionSup_cmp [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set) (r : S → A → S → ℝ)
    (γ : ℝ) (v : S → ℝ) (s : S) :
    BddAbove ((fun φ : A → ℝ ↦
      sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) ''
        P_set s)) '' {φ | IsProbDist φ}) := by
  obtain ⟨q₀, hq₀⟩ := hState.nonempty s
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ‖stagePayoff r γ v s a‖), ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  calc
    sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) ''
        P_set s)
      ≤ ∑ a : A, φ a * expect (q₀ a) (stagePayoff r γ v s a) :=
        csInf_le (bddBelow_stateExpect_cmp hState r γ hφ v s) ⟨q₀, hq₀, rfl⟩
    _ ≤ ∑ a : A, φ a * Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ‖stagePayoff r γ v s b‖) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (((le_abs_self _).trans (abs_expect_le_norm (hState.isProbDist hq₀ a) _)).trans
            (Finset.le_sup' (fun b ↦ ‖stagePayoff r γ v s b‖) (Finset.mem_univ a)))
          (hφ.nonneg a)
    _ = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ‖stagePayoff r γ v s b‖) := by
        rw [← Finset.sum_mul, hφ.sum_eq_one, one_mul]

private lemma probDist_nonempty_cmp [Fintype A] [Nonempty A] :
    ({φ : A → ℝ | IsProbDist φ}).Nonempty := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact ⟨_, isProbDist_ite_eq a₀⟩

/-- General pointwise shift comparison between two discounted Bellman operators `T_{γ₁}^*` and
`T_{γ₂}^*` when `γ₁ * w x + c ≤ γ₂ * w x` for every state `x`. -/
private lemma optDiscBellmanOp_add_const_le_of_mul_add_le [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set) (r : S → A → S → ℝ)
    {γ₁ γ₂ c : ℝ} {w : S → ℝ} (hw : ∀ x : S, γ₁ * w x + c ≤ γ₂ * w x) :
    optDiscBellmanOp P_set r γ₁ w + Function.const S c ≤ optDiscBellmanOp P_set r γ₂ w := by
  intro s
  simp only [Pi.add_apply, Function.const_apply, optDiscBellmanOp_apply]
  rw [← le_sub_iff_add_le]
  refine csSup_le (probDist_nonempty_cmp.image _) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  dsimp only
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (le_csSup (bddAbove_actionSup_cmp hState r γ₂ w s) ⟨φ, hφ, rfl⟩)
  dsimp only
  refine le_csInf ((hState.nonempty s).image _) ?_
  rintro _ ⟨q_s, hq, rfl⟩
  calc
    sInf ((fun q_s' : A → S → ℝ ↦
        ∑ a : A, φ a * expect (q_s' a) (stagePayoff r γ₁ w s a)) '' P_set s) + c
      ≤ (∑ a : A, φ a * expect (q_s a) (stagePayoff r γ₁ w s a)) + c :=
        add_le_add_left (csInf_le (bddBelow_stateExpect_cmp hState r γ₁ hφ w s) ⟨q_s, hq, rfl⟩) c
    _ = ∑ a : A, φ a * (expect (q_s a) (stagePayoff r γ₁ w s a) + c) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hφ.sum_eq_one, one_mul]
    _ ≤ ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ₂ w s a) := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hφ.nonneg a)
        rw [← expect_const (hState.isProbDist hq a) c, ← expect_add]
        refine expect_mono (hState.isProbDist hq a).nonneg fun x ↦ ?_
        simp only [Pi.add_apply, Function.const_apply, stagePayoff_apply]
        linarith [hw x]

/-- Constant-shift invariance of `IsConstantGainSolution`: adding a constant vector to `u`
preserves the constant-gain Bellman equation with the same gain `g`. -/
private lemma isConstantGainSolution_add_const [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {u : S → ℝ} {g : ℝ} (hSol : IsConstantGainSolution P_set r u g)
    (c : ℝ) :
    IsConstantGainSolution P_set r (u + Function.const S c) g := by
  rw [isConstantGainSolution_iff] at hSol ⊢
  rw [optAvgBellmanOp_add_const hState r u c, hSol]
  ext s
  simp [add_right_comm]

/-- If `(u_star, g_star)` solves the constant-gain optimal average-reward Bellman equation, then
for every discount factor `γ ∈ (0, 1)`, the span of `optDiscValue P_set r γ` is at most
`2 * spanNorm u_star`. -/
theorem lem_discounted_value_span_bound [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution P_set r u_star g_star)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    spanNorm (optDiscValue P_set r γ) ≤ 2 * spanNorm u_star := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let m_u : ℝ := Finset.univ.inf' Finset.univ_nonempty u_star
  let u₀ : S → ℝ := u_star + Function.const S (-m_u)
  have hu₀_nonneg : ∀ s : S, 0 ≤ u₀ s := fun s ↦ by
    have hm : m_u ≤ u_star s := Finset.inf'_le u_star (Finset.mem_univ s)
    dsimp [u₀]
    linarith
  have hu₀_le_span : ∀ s : S, u₀ s ≤ spanNorm u_star := fun s ↦ by
    have hM : u_star s ≤ Finset.univ.sup' Finset.univ_nonempty u_star :=
      Finset.le_sup' u_star (Finset.mem_univ s)
    have hdef := spanNorm_def u_star
    dsimp [u₀, m_u]
    linarith
  have hSol₀ : IsConstantGainSolution P_set r u₀ g_star :=
    isConstantGainSolution_add_const hState hSol (-m_u)
  have hdisc_le_avg : optDiscBellmanOp P_set r γ u₀ ≤ optAvgBellmanOp P_set r u₀ := by
    rw [optAvgBellmanOp_eq_optDiscBellmanOp_one]
    have h0 := optDiscBellmanOp_add_const_le_of_mul_add_le hState r
      (γ₁ := γ) (γ₂ := 1) (c := 0) (w := u₀) fun x ↦ by
        nlinarith [hu₀_nonneg x]
    simpa using h0
  have havg_le_disc : optAvgBellmanOp P_set r u₀ +
      Function.const S (-(1 - γ) * spanNorm u_star) ≤ optDiscBellmanOp P_set r γ u₀ := by
    rw [optAvgBellmanOp_eq_optDiscBellmanOp_one]
    exact optDiscBellmanOp_add_const_le_of_mul_add_le hState r
      (γ₁ := 1) (γ₂ := γ) (c := -(1 - γ) * spanNorm u_star) (w := u₀) fun x ↦ by
        nlinarith [hu₀_le_span x]
  let v_upper : S → ℝ := u₀ + Function.const S (g_star / (1 - γ))
  let v_lower : S → ℝ := u₀ + Function.const S (g_star / (1 - γ) - spanNorm u_star)
  have hv_upper : optDiscBellmanOp P_set r γ v_upper ≤ v_upper := by
    intro s
    have hshift := congr_fun (optDiscBellmanOp_add_const hState r γ u₀ (g_star / (1 - γ))) s
    have hle := hdisc_le_avg s
    rw [isConstantGainSolution_iff.mp hSol₀] at hle
    simp only [v_upper, hshift, Pi.add_apply, Function.const_apply] at hle ⊢
    have halg : g_star + γ * (g_star / (1 - γ)) = g_star / (1 - γ) := by
      field_simp [h1γ.ne']
      ring
    linarith
  have hv_lower : v_lower ≤ optDiscBellmanOp P_set r γ v_lower := by
    intro s
    have hshift := congr_fun
      (optDiscBellmanOp_add_const hState r γ u₀ (g_star / (1 - γ) - spanNorm u_star)) s
    have hle := havg_le_disc s
    rw [isConstantGainSolution_iff.mp hSol₀] at hle
    simp only [v_lower, hshift, Pi.add_apply, Function.const_apply] at hle ⊢
    have halg : g_star + -(1 - γ) * spanNorm u_star +
        γ * (g_star / (1 - γ) - spanNorm u_star) = g_star / (1 - γ) - spanNorm u_star := by
      field_simp [h1γ.ne']
      ring
    linarith
  have h_le_up : optDiscValue P_set r γ ≤ v_upper :=
    optDiscValue_le_of_optDiscBellmanOp_le hState r hγ₀.le hγ₁ hv_upper
  have h_low_le : v_lower ≤ optDiscValue P_set r γ :=
    le_optDiscValue_of_le_optDiscBellmanOp hState r hγ₀.le hγ₁ hv_lower
  rw [spanNorm_le_iff]
  intro s s'
  have hs := h_le_up s
  have hs' := h_low_le s'
  dsimp [v_upper, v_lower] at hs hs'
  linarith [hu₀_le_span s, hu₀_nonneg s']

/-- For `v := optDiscValue P_set r γ` with `m := min_s v(s)` and `M := max_s v(s)`, the optimal
average-reward Bellman image `optAvgBellmanOp P_set r v` is sandwiched between
`v + (1 - γ) m` and `v + (1 - γ) M`. -/
theorem lem_average_operator_comparison [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let v := optDiscValue P_set r γ
    let m := Finset.univ.inf' Finset.univ_nonempty v
    let M := Finset.univ.sup' Finset.univ_nonempty v
    v + Function.const S ((1 - γ) * m) ≤ optAvgBellmanOp P_set r v ∧
      optAvgBellmanOp P_set r v ≤ v + Function.const S ((1 - γ) * M) := by
  dsimp only
  set v := optDiscValue P_set r γ
  set m := Finset.univ.inf' Finset.univ_nonempty v
  set M := Finset.univ.sup' Finset.univ_nonempty v
  have hfix : optDiscBellmanOp P_set r γ v = v := optDiscBellmanOp_optDiscValue hState r hγ₀ hγ₁
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
  constructor
  · rw [optAvgBellmanOp_eq_optDiscBellmanOp_one]
    nth_rw 1 [← hfix]
    exact optDiscBellmanOp_add_const_le_of_mul_add_le hState r
      (γ₁ := γ) (γ₂ := 1) (c := (1 - γ) * m) (w := v) fun x ↦ by
        have hm : m ≤ v x := Finset.inf'_le v (Finset.mem_univ x)
        nlinarith
  · have hupper := optDiscBellmanOp_add_const_le_of_mul_add_le hState r
      (γ₁ := 1) (γ₂ := γ) (c := -(1 - γ) * M) (w := v) fun x ↦ by
        have hM : v x ≤ M := Finset.le_sup' v (Finset.mem_univ x)
        nlinarith
    intro s
    rw [optAvgBellmanOp_eq_optDiscBellmanOp_one]
    have hs := hupper s
    rw [hfix] at hs
    simp only [Pi.add_apply, Function.const_apply] at hs ⊢
    linarith

/-- Iterated drift comparison for `optAvgBellmanOp`: if `C₁ ≤ (T^*(v) - v)(s) ≤ C₂` for all `s`,
then `n * C₁ ≤ ((T^*)^[n](v) - v)(s) ≤ n * C₂` for every `n : ℕ` and every state `s`. -/
theorem lem_iterated_operator_comparison [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {v : S → ℝ} {C₁ C₂ : ℝ}
    (h₁ : Function.const S C₁ ≤ optAvgBellmanOp P_set r v - v)
    (h₂ : optAvgBellmanOp P_set r v - v ≤ Function.const S C₂) (n : ℕ) :
    Function.const S ((n : ℝ) * C₁) ≤ (optAvgBellmanOp P_set r)^[n] v - v ∧
      (optAvgBellmanOp P_set r)^[n] v - v ≤ Function.const S ((n : ℝ) * C₂) := by
  induction n with
  | zero =>
    constructor <;> intro s <;> simp
  | succ n ih =>
    rcases ih with ⟨ih₁, ih₂⟩
    have hv₁ : v + Function.const S ((n : ℝ) * C₁) ≤ (optAvgBellmanOp P_set r)^[n] v := fun s ↦ by
      have hs := ih₁ s
      simp only [Pi.add_apply, Pi.sub_apply, Function.const_apply] at hs ⊢
      linarith
    have hv₂ : (optAvgBellmanOp P_set r)^[n] v ≤ v + Function.const S ((n : ℝ) * C₂) := fun s ↦ by
      have hs := ih₂ s
      simp only [Pi.add_apply, Pi.sub_apply, Function.const_apply] at hs ⊢
      linarith
    have hstep₁ := optAvgBellmanOp_mono hState r hv₁
    rw [optAvgBellmanOp_add_const hState r v ((n : ℝ) * C₁)] at hstep₁
    have hstep₂ := optAvgBellmanOp_mono hState r hv₂
    rw [optAvgBellmanOp_add_const hState r v ((n : ℝ) * C₂)] at hstep₂
    constructor
    · intro s
      rw [Function.iterate_succ_apply']
      have hs₁ := h₁ s
      have hst₁ := hstep₁ s
      simp only [Pi.add_apply, Pi.sub_apply, Function.const_apply, Nat.cast_succ] at hs₁ hst₁ ⊢
      linarith
    · intro s
      rw [Function.iterate_succ_apply']
      have hs₂ := h₂ s
      have hst₂ := hstep₂ s
      simp only [Pi.add_apply, Pi.sub_apply, Function.const_apply, Nat.cast_succ] at hs₂ hst₂ ⊢
      linarith

private lemma optAvgBellmanOp_iterate_mono [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) (n : ℕ) {u v : S → ℝ} (huv : u ≤ v) :
    (optAvgBellmanOp P_set r)^[n] u ≤ (optAvgBellmanOp P_set r)^[n] v := by
  induction n with
  | zero => exact huv
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact optAvgBellmanOp_mono hState r ih

private lemma optAvgBellmanOp_iterate_add_const [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) (n : ℕ) (v : S → ℝ) (c : ℝ) :
    (optAvgBellmanOp P_set r)^[n] (v + Function.const S c) =
      (optAvgBellmanOp P_set r)^[n] v + Function.const S c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, optAvgBellmanOp_add_const hState r _ c,
      Function.iterate_succ_apply']

private lemma optAvgBellmanOp_iterate_solution [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution P_set r u_star g_star) (n : ℕ) :
    (optAvgBellmanOp P_set r)^[n] u_star = u_star + Function.const S ((n : ℝ) * g_star) := by
  induction n with
  | zero =>
    ext s
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, optAvgBellmanOp_add_const hState r,
      isConstantGainSolution_iff.mp hSol]
    ext s
    simp only [Pi.add_apply, Function.const_apply, Nat.cast_succ]
    ring

/-- Collatz–Wielandt gain sandwich: if `(u_star, g_star)` solves `IsConstantGainSolution`, then for
every vector `v : S → ℝ`, `g_star` lies between `min_s (T^*(v) - v)(s)` and
`max_s (T^*(v) - v)(s)`. -/
theorem lem_gain_sandwich [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution P_set r u_star g_star) (v : S → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (optAvgBellmanOp P_set r v - v) ≤ g_star ∧
      g_star ≤ Finset.univ.sup' Finset.univ_nonempty (optAvgBellmanOp P_set r v - v) := by
  let C₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty (optAvgBellmanOp P_set r v - v)
  let C₂ : ℝ := Finset.univ.sup' Finset.univ_nonempty (optAvgBellmanOp P_set r v - v)
  have hC₁ : Function.const S C₁ ≤ optAvgBellmanOp P_set r v - v := fun s ↦
    Finset.inf'_le (optAvgBellmanOp P_set r v - v) (Finset.mem_univ s)
  have hC₂ : optAvgBellmanOp P_set r v - v ≤ Function.const S C₂ := fun s ↦
    Finset.le_sup' (optAvgBellmanOp P_set r v - v) (Finset.mem_univ s)
  let B₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty (v - u_star)
  let B₂ : ℝ := Finset.univ.sup' Finset.univ_nonempty (v - u_star)
  have hB₁ : u_star + Function.const S B₁ ≤ v := fun s ↦ by
    have hs : B₁ ≤ (v - u_star) s := Finset.inf'_le (v - u_star) (Finset.mem_univ s)
    simp only [Pi.add_apply, Pi.sub_apply, Function.const_apply] at hs ⊢
    linarith
  have hB₂ : v ≤ u_star + Function.const S B₂ := fun s ↦ by
    have hs : (v - u_star) s ≤ B₂ := Finset.le_sup' (v - u_star) (Finset.mem_univ s)
    simp only [Pi.add_apply, Pi.sub_apply, Function.const_apply] at hs ⊢
    linarith
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hbound : ∀ n : ℕ, 1 ≤ n →
      C₁ ≤ g_star + (B₂ - B₁) / (n : ℝ) ∧ g_star - (B₂ - B₁) / (n : ℝ) ≤ C₂ := by
    intro n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hiter₁, hiter₂⟩ := lem_iterated_operator_comparison hState hC₁ hC₂ n
    have hlow := optAvgBellmanOp_iterate_mono hState r n hB₁
    rw [optAvgBellmanOp_iterate_add_const hState r n u_star B₁,
      optAvgBellmanOp_iterate_solution hState hSol n] at hlow
    have hhigh := optAvgBellmanOp_iterate_mono hState r n hB₂
    rw [optAvgBellmanOp_iterate_add_const hState r n u_star B₂,
      optAvgBellmanOp_iterate_solution hState hSol n] at hhigh
    have hs_iter₁ := hiter₁ s₀
    have hs_iter₂ := hiter₂ s₀
    have hs_low := hlow s₀
    have hs_high := hhigh s₀
    have hs_B₁ := hB₁ s₀
    have hs_B₂ := hB₂ s₀
    simp only [Pi.sub_apply, Function.const_apply] at hs_iter₁ hs_iter₂
    simp only [Pi.add_apply, Function.const_apply] at hs_low hs_high hs_B₁ hs_B₂
    constructor
    · rw [← sub_le_iff_le_add', le_div_iff₀ hn_pos]
      linarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hn_pos]
      linarith
  have hlim_zero : Tendsto (fun n : ℕ ↦ (B₂ - B₁) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (B₂ - B₁)
  constructor
  · have hlim : Tendsto (fun n : ℕ ↦ g_star + (B₂ - B₁) / (n : ℝ)) atTop (𝓝 g_star) := by
      simpa using tendsto_const_nhds.add hlim_zero
    exact ge_of_tendsto hlim (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hbound n hn).1)
  · have hlim : Tendsto (fun n : ℕ ↦ g_star - (B₂ - B₁) / (n : ℝ)) atTop (𝓝 g_star) := by
      simpa using tendsto_const_nhds.sub hlim_zero
    exact le_of_tendsto hlim (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hbound n hn).2)

/-- Uniqueness of the optimal constant gain: any two solutions `(u₁, g₁)` and `(u₂, g₂)` of
`IsConstantGainSolution` on a nonempty state space have `g₁ = g₂`. -/
theorem IsConstantGainSolution.gain_unique [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {u₁ u₂ : S → ℝ} {g₁ g₂ : ℝ}
    (h₁ : IsConstantGainSolution P_set r u₁ g₁) (h₂ : IsConstantGainSolution P_set r u₂ g₂) :
    g₁ = g₂ := by
  have hdiff : optAvgBellmanOp P_set r u₂ - u₂ = Function.const S g₂ := by
    rw [isConstantGainSolution_iff.mp h₂]
    ext s
    simp
  obtain ⟨hlow, hhigh⟩ := lem_gain_sandwich hState h₁ u₂
  rw [hdiff] at hlow hhigh
  have hinf : g₂ ≤ Finset.univ.inf' Finset.univ_nonempty (Function.const S g₂) :=
    Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl
  have hsup : Finset.univ.sup' Finset.univ_nonempty (Function.const S g₂) ≤ g₂ :=
    Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ le_rfl
  linarith

/-- Discounted-to-average-reward approximation bridge: if `(u_star, g_star)` solves
`IsConstantGainSolution`, then for every `γ ∈ (0, 1)`, the normalized discounted value
`(1 - γ) • optDiscValue P_set r γ` approximates `Function.const S g_star` in supremum norm within
`2 * (1 - γ) * spanNorm u_star`. -/
theorem lem_discounted_average_reward_bridge [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution P_set r u_star g_star)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ‖(1 - γ) • optDiscValue P_set r γ - Function.const S g_star‖ ≤
      2 * (1 - γ) * spanNorm u_star := by
  let v := optDiscValue P_set r γ
  let m := Finset.univ.inf' Finset.univ_nonempty v
  let M := Finset.univ.sup' Finset.univ_nonempty v
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
  obtain ⟨havg_low, havg_high⟩ := lem_average_operator_comparison hState r hγ₀.le hγ₁
  obtain ⟨hsand_low, hsand_high⟩ := lem_gain_sandwich hState hSol v
  have hm_le_inf : (1 - γ) * m ≤
      Finset.univ.inf' Finset.univ_nonempty (optAvgBellmanOp P_set r v - v) := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_
    have hs := havg_low s
    simp only [Pi.add_apply, Pi.sub_apply, Function.const_apply] at hs ⊢
    linarith
  have hsup_le_M : Finset.univ.sup' Finset.univ_nonempty (optAvgBellmanOp P_set r v - v) ≤
      (1 - γ) * M := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
    have hs := havg_high s
    simp only [Pi.add_apply, Pi.sub_apply, Function.const_apply] at hs ⊢
    linarith
  have hg_low : (1 - γ) * m ≤ g_star := hm_le_inf.trans hsand_low
  have hg_high : g_star ≤ (1 - γ) * M := hsand_high.trans hsup_le_M
  have hnorm_v : ‖(1 - γ) • v - Function.const S g_star‖ ≤ (1 - γ) * spanNorm v := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg h1γ (spanNorm_nonneg v))]
    intro s
    have hm_s : m ≤ v s := Finset.inf'_le v (Finset.mem_univ s)
    have hM_s : v s ≤ M := Finset.le_sup' v (Finset.mem_univ s)
    have hv_low : (1 - γ) * m ≤ (1 - γ) * v s := mul_le_mul_of_nonneg_left hm_s h1γ
    have hv_high : (1 - γ) * v s ≤ (1 - γ) * M := mul_le_mul_of_nonneg_left hM_s h1γ
    rw [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply,
      spanNorm_def, mul_sub, abs_le]
    constructor <;> linarith
  have hspan := lem_discounted_value_span_bound hState hSol hγ₀ hγ₁
  calc
    ‖(1 - γ) • v - Function.const S g_star‖
      ≤ (1 - γ) * spanNorm v := hnorm_v
    _ ≤ (1 - γ) * (2 * spanNorm u_star) := mul_le_mul_of_nonneg_left hspan h1γ
    _ = 2 * (1 - γ) * spanNorm u_star := by ring

/-- Combined discounted-value span bound and discounted-to-average-reward norm bridge for any
constant-gain Bellman solution `(u_star, g_star)` and every discount factor `γ ∈ (0, 1)`. -/
theorem lem_bellman_comparison [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {u_star : S → ℝ} {g_star : ℝ}
    (hSol : IsConstantGainSolution P_set r u_star g_star)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    spanNorm (optDiscValue P_set r γ) ≤ 2 * spanNorm u_star ∧
      ‖(1 - γ) • optDiscValue P_set r γ - Function.const S g_star‖ ≤
        2 * (1 - γ) * spanNorm u_star :=
  ⟨lem_discounted_value_span_bound hState hSol hγ₀ hγ₁,
    lem_discounted_average_reward_bridge hState hSol hγ₀ hγ₁⟩

end BellmanComparison

end Papers.arxiv_2609_32727
