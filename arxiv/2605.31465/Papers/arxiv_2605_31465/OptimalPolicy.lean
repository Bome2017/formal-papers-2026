module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_31465.BellmanEquation
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Nonparametric Kiefer–Weiss Problem: Optimal Stopping Policy and Dual Formulation

This module formalizes the unlimited-randomness optimal stopping theorem (Theorem 4.9,
`\label{th:optimal_stopping}`, `\label{eq:stopping_rule}`,
Appendix H `\label{apx:optimal_stopping}`),
existence of an optimal stopping policy (Lemma 3.3, `\label{lm:existence}`), sample-budget
telescoping, feasibility, and equalization conditions (Section 5, bullet 1), mixture optimality for
non-integer budgets (Section 5, bullet 4), log-domain budget selection (Section 5, bullet 5), and
the constrained dual formulation (`\label{eq:nonpa_kiwei_alternative}`, Section 5, bullet 6) from
Fauss, Poor, and Zoubir (`arXiv:2605.31465v1`), verified under standard Lean axioms.

## Main declarations

* `antitoneOn_unlimitedRandGain_Ici_mStar`,
  `unlimitedRandGain_max_mStar_eq_supUnlimitedRandGain`: antitonicity of `b ↦ r(z, b)` on
  `[m*(z), ∞)` via concavity of `b ↦ g(z) - E₀[ρ(z * stepLR, b - 1)]`, yielding `\eqref{eq:b_opt}`.
* `sum_survivalProb_budgetStoppingPolicy`, `condExpectedSampleSize_budgetStoppingPolicy_le`,
  `budgetStoppingPolicy_mem_feasibleStoppingPolicies`,
  `condExpectedSampleSize_budgetStoppingPolicy_eq_iff`,
  `condExpectedSampleSize_budgetStoppingPolicy_eq_of_bounded`: universal sample-budget telescoping
  identity, unconditional feasibility of `budgetStoppingPolicy` for every measurable `m : ℝ → ℕ≥1`,
  and exact equalization characterization.
* `optStoppingPolicy`, `stoppingCost_optStoppingPolicy`, `isMinOn_stoppingCost_optStoppingPolicy`,
  `isMinOn_weightedError_optStoppingPolicy`: **Theorem 4.9** optimality of `optStoppingPolicy`
  proved by `K`-step Bellman contraction without assuming everywhere equalization.
* `exists_isMinOn_stoppingCost`, `exists_isMinOn_weightedError`: **Lemma 3.3** attainment.
* `isMinOn_stoppingCost_mix_floor_ceil`, `mStarLLR`: non-integer convex-mixture optimality and
  log-domain optimal budget selector.
* `strictAntiOn_minimalStoppingCost_c`, `minimaxExpectedSampleSize`,
  `expectedSampleSize_sup_eq_of_isOptimal`, `le_iSup_expectedSampleSize_of_error_le`,
  `isMinOn_minimaxExpectedSampleSize`: strict decrease of `ρ(z, ·)` under standing Section 2
  assumptions and Lagrange-duality optimality for `\eqref{eq:nonpa_kiwei_alternative}`.

## Source correspondence

* Section 4.2 & Appendix H (`\label{th:optimal_stopping}`, `\label{eq:stopping_rule}`,
  `\label{eq:b_opt}`): `antitoneOn_unlimitedRandGain_Ici_mStar`,
  `unlimitedRandGain_max_mStar_eq_supUnlimitedRandGain`, `optStoppingPolicy`,
  `stoppingCost_optStoppingPolicy`, `isMinOn_stoppingCost_optStoppingPolicy`,
  `isMinOn_weightedError_optStoppingPolicy`.
* Section 3.2 & Appendix C (`\label{lm:existence}`): `exists_isMinOn_stoppingCost`,
  `exists_isMinOn_weightedError`.
* Section 5 (`\label{sec:discussion}`, bullets 1, 4, 5, 6 & `\label{eq:nonpa_kiwei_alternative}`):
  `sum_survivalProb_budgetStoppingPolicy`, `condExpectedSampleSize_budgetStoppingPolicy_le`,
  `budgetStoppingPolicy_mem_feasibleStoppingPolicies`,
  `condExpectedSampleSize_budgetStoppingPolicy_eq_iff`,
  `condExpectedSampleSize_budgetStoppingPolicy_eq_of_bounded`,
  `isMinOn_stoppingCost_mix_floor_ceil`, `mStarLLR`, `strictAntiOn_minimalStoppingCost_c`,
  `minimaxExpectedSampleSize`, `expectedSampleSize_sup_eq_of_isOptimal`,
  `le_iSup_expectedSampleSize_of_error_le`, `isMinOn_minimaxExpectedSampleSize`.

## Formalization notes

Appendix H (`manuscript.tex:1043`) justifies `\argmax_{b \ge c} r(z, b) = c` for `c > m*(z)` by
writing that "`\rho(z, \bullet)` is convex, it is non-decreasing on `\Rbb_{\ge m*(z)}`." In fact,
`\rho(z, \bullet)` is non-increasing on all of `[0, ∞)` (`antitone_minimalStoppingCost_c`); what
holds by concavity of `b ↦ g(z) - E₀[\rho(z \cdot LR, b - 1)]` on `[1, ∞)` is that `b ↦ r(z, b)`
is non-increasing on `[m*(z), ∞)` (`antitoneOn_unlimitedRandGain_Ici_mStar`), which proves
`\eqref{eq:b_opt}` (`not_monotoneOn_minimalStoppingCost_c_Ici_mStar`). Discrepancies in the
Section 5 line 414 universal equalization claim are formalized separately in
`EqualizationErrata.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Antitonicity of `unlimitedRandGain` Beyond `m*(z)` & App. H Eq. (`\label{eq:b_opt}`) -/

section GainMaximizer

variable {X : Type*} [MeasurableSpace X]

/-- Concavity of the numerator `b ↦ g(z) - E₀[ρ(z * stepLR, b - 1)]` on `[1, ∞)` under `P₁ ≪ P₀`
and `0 ≤ z`. -/
private lemma concaveOn_gain_numerator {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) :
    ConcaveOn ℝ (Set.Ici (1 : ℝ))
      (fun b ↦ kwCap z - ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) := by
  refine ⟨convex_Ici 1, fun b₁ hb₁ b₂ hb₂ u v hu hv huv ↦ ?_⟩
  have h1 : 0 ≤ b₁ - 1 := sub_nonneg.mpr hb₁
  have h2 : 0 ≤ b₂ - 1 := sub_nonneg.mpr hb₂
  have hi₁ := integrable_minimalStoppingCost_stepLR hP hz (b₁ - 1)
  have hi₂ := integrable_minimalStoppingCost_stepLR hP hz (b₂ - 1)
  have hi₁₂ := integrable_minimalStoppingCost_stepLR hP hz ((u * b₁ + v * b₂) - 1)
  have hconv_pt : ∀ x₀ : X,
      minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) ((u * b₁ + v * b₂) - 1) ≤
        u * minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b₁ - 1) +
          v * minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b₂ - 1) := fun x₀ ↦ by
    have hcv := (convexOn_minimalStoppingCost_c P₀ P₁
      (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀))).2 h1 h2 hu hv huv
    simp only [smul_eq_mul] at hcv
    rwa [show u * (b₁ - 1) + v * (b₂ - 1) = (u * b₁ + v * b₂) - 1 by linear_combination -huv] at hcv
  have hint := integral_mono hi₁₂ ((hi₁.const_mul u).add (hi₂.const_mul v)) hconv_pt
  have hint' : ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) ((u * b₁ + v * b₂) - 1) ∂P₀ ≤
      u * ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b₁ - 1) ∂P₀ +
        v * ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b₂ - 1) ∂P₀ := by
    refine hint.trans_eq ?_
    change ∫ x₀, (u * minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b₁ - 1) +
        v * minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b₂ - 1)) ∂P₀ = _
    rw [integral_add (hi₁.const_mul u) (hi₂.const_mul v), integral_const_mul, integral_const_mul]
  linear_combination (kwCap z) * huv + hint'

/-- Under `P₁ ≪ P₀` and `0 ≤ z`, `b ↦ unlimitedRandGain P₀ P₁ z b` is non-increasing on
`[m*(z), ∞)` (sharp repair of Appendix H `manuscript.tex:1043`). -/
theorem antitoneOn_unlimitedRandGain_Ici_mStar {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) :
    AntitoneOn (fun b ↦ unlimitedRandGain P₀ P₁ z b) (Set.Ici (mStar P₀ P₁ z : ℝ)) := by
  intro c hc b hb hcb
  dsimp only
  let m : ℝ := (mStar P₀ P₁ z : ℝ)
  have hm1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast one_le_mStar P₀ P₁ z
  have hm_pos : 0 < m := zero_lt_one.trans_le hm1
  have hc1 : 1 ≤ c := hm1.trans hc
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  have hb1 : 1 ≤ b := hc1.trans hcb
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  rcases eq_or_lt_of_le hcb with rfl | hlt_cb
  · exact le_rfl
  · have hmb_pos : 0 < b - m := sub_pos.mpr (lt_of_le_of_lt hc hlt_cb)
    let t : ℝ := (c - m) / (b - m)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hc) hmb_pos.le
    have ht1 : t ≤ 1 := (div_le_one hmb_pos).mpr (by linarith)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hc_eq : (1 - t) * m + t * b = c := by
      dsimp only [t]; field_simp [hmb_pos.ne']; ring
    let f : ℝ → ℝ := fun w ↦
      kwCap z - ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (w - 1) ∂P₀
    have hconc := (concaveOn_gain_numerator hP hz).2 hm1 hb1 h1t ht0 (by ring)
    simp only [smul_eq_mul] at hconc
    change (1 - t) * f m + t * f b ≤ f ((1 - t) * m + t * b) at hconc
    rw [hc_eq] at hconc
    have hfm : f m = m * supUnlimitedRandGain P₀ P₁ z 1 := by
      have hm_eq := unlimitedRandGain_mStar_eq_supUnlimitedRandGain hP hz
      rw [← hm_eq, unlimitedRandGain_apply]
      dsimp only [f, m] at hm_pos ⊢
      field_simp [hm_pos.ne']
    have hfb : f b = b * unlimitedRandGain P₀ P₁ z b := by
      dsimp only [f]; rw [unlimitedRandGain_apply]; field_simp [hb_pos.ne']
    have hfc : f c = c * unlimitedRandGain P₀ P₁ z c := by
      dsimp only [f]; rw [unlimitedRandGain_apply]; field_simp [hc_pos.ne']
    have hrb_le : unlimitedRandGain P₀ P₁ z b ≤ supUnlimitedRandGain P₀ P₁ z 1 :=
      unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz le_rfl hb1
    rw [hfc, hfm, hfb] at hconc
    have hstep : ((1 - t) * m) * unlimitedRandGain P₀ P₁ z b ≤
        ((1 - t) * m) * supUnlimitedRandGain P₀ P₁ z 1 :=
      mul_le_mul_of_nonneg_left hrb_le (mul_nonneg h1t hm_pos.le)
    have hcomb : c * unlimitedRandGain P₀ P₁ z b ≤ c * unlimitedRandGain P₀ P₁ z c := by
      calc c * unlimitedRandGain P₀ P₁ z b
          = ((1 - t) * m) * unlimitedRandGain P₀ P₁ z b +
              t * (b * unlimitedRandGain P₀ P₁ z b) := by rw [← hc_eq]; ring
        _ ≤ (1 - t) * (m * supUnlimitedRandGain P₀ P₁ z 1) +
              t * (b * unlimitedRandGain P₀ P₁ z b) := by linarith
        _ ≤ c * unlimitedRandGain P₀ P₁ z c := hconc
    exact le_of_mul_le_mul_left hcomb hc_pos

/-- **Appendix H Eq. (`\label{eq:b_opt}`)**: for all `0 ≤ z` and `c : ℝ`,
`b^* = \max\{m^*(z), c\}` attains `\sup_{b \ge \max\{1, c\}} r(z, b)` under `P₁ ≪ P₀`. -/
theorem unlimitedRandGain_max_mStar_eq_supUnlimitedRandGain {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) :
    unlimitedRandGain P₀ P₁ z (max (mStar P₀ P₁ z : ℝ) c) =
      supUnlimitedRandGain P₀ P₁ z (max 1 c) := by
  have hm1 : (1 : ℝ) ≤ (mStar P₀ P₁ z : ℝ) := by exact_mod_cast one_le_mStar P₀ P₁ z
  by_cases hcm : c ≤ (mStar P₀ P₁ z : ℝ)
  · rw [max_eq_left hcm]
    have hmem : (mStar P₀ P₁ z : ℝ) ∈ Set.Ici (max 1 c) := Set.mem_Ici.mpr (max_le hm1 hcm)
    refine le_antisymm
      (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz (le_max_left 1 c) hmem) ?_
    rw [unlimitedRandGain_mStar_eq_supUnlimitedRandGain hP hz]
    exact antitoneOn_supUnlimitedRandGain hP hz le_rfl (le_max_left 1 c) (le_max_left 1 c)
  · have hmc : (mStar P₀ P₁ z : ℝ) < c := lt_of_not_ge hcm
    have hc1 : 1 ≤ c := hm1.trans hmc.le
    rw [max_eq_right hmc.le, max_eq_right hc1]
    refine le_antisymm
      (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz hc1 (Set.mem_Ici.mpr le_rfl)) ?_
    refine supUnlimitedRandGain_le P₀ P₁ z c
      (unlimitedRandGain_nonneg hP hz (zero_le_one.trans hc1)) fun b hb ↦ ?_
    exact antitoneOn_unlimitedRandGain_Ici_mStar hP hz hmc.le (hmc.le.trans hb) hb

end GainMaximizer

/-! ### 2. Sample-Budget Telescoping, Feasibility, and Equalization for `budgetStoppingPolicy` -/

section BudgetEqualization

variable {X : Type*} [MeasurableSpace X]

/-- Stagewise survival-budget conservation identity for `budgetStoppingPolicy`: for any `m : ℝ → ℕ`
with `∀ z, 1 ≤ m z` and any `0 ≤ c₀`, `S_{t+1} + S_{t+1} c_{t+1} = S_t c_t`. -/
theorem survivalProb_succ_mul_budget_add_eq {P₀ P₁ : Measure X} {m : ℝ → ℕ}
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (t : ℕ) (x : ℕ → X) :
    let ψ := budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀
    let c := fun k ↦ (budgetState P₀ P₁ m z₀ c₀ k (seqPrefix k x)).2
    survivalProb ψ (t + 1) x + survivalProb ψ (t + 1) x * c (t + 1) =
      survivalProb ψ t x * c t := by
  intro ψ c
  let s := budgetState P₀ P₁ m z₀ c₀ t (seqPrefix t x)
  have hm1 : (1 : ℝ) ≤ (m s.1 : ℝ) := by exact_mod_cast hm_pos s.1
  have hMpos : 0 < max s.2 (m s.1 : ℝ) := (zero_lt_one.trans_le hm1).trans_le (le_max_right _ _)
  have hc_succ : c (t + 1) = max s.2 (m s.1 : ℝ) - 1 := by
    dsimp only [c, s]
    have hpre : Fin.init (seqPrefix (t + 1) x) = seqPrefix t x := by
      ext i; simp [Fin.init_def, seqPrefix_apply]
    rw [budgetState_succ, hpre, budgetStepState_apply]
  have hS : survivalProb ψ (t + 1) x = survivalProb ψ t x * (s.2 / max s.2 (m s.1 : ℝ)) := by
    rw [survivalProb_succ, budgetStoppingPolicy_prob]
    dsimp only [s]; ring
  rw [hc_succ, hS]
  calc survivalProb ψ t x * (s.2 / max s.2 (m s.1 : ℝ)) +
        survivalProb ψ t x * (s.2 / max s.2 (m s.1 : ℝ)) * (max s.2 (m s.1 : ℝ) - 1)
      = survivalProb ψ t x * (s.2 * max s.2 (m s.1 : ℝ) / max s.2 (m s.1 : ℝ)) := by ring
    _ = survivalProb ψ t x * s.2 := by rw [mul_div_cancel_right₀ _ hMpos.ne']

/-- Exact finite-horizon sample-budget remainder identity for `budgetStoppingPolicy`:
`\sum_{t=0}^{N-1} S_{t+1}(x) = c_0 - S_N(x) c_N(x)`. -/
theorem sum_survivalProb_budgetStoppingPolicy {P₀ P₁ : Measure X} {m : ℝ → ℕ}
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (N : ℕ) (x : ℕ → X) :
    let ψ := budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀
    let c := fun k ↦ (budgetState P₀ P₁ m z₀ c₀ k (seqPrefix k x)).2
    ∑ t ∈ Finset.range N, survivalProb ψ (t + 1) x = c₀ - survivalProb ψ N x * c N := by
  intro ψ c
  induction N with
  | zero => simp [c]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    linarith [survivalProb_succ_mul_budget_add_eq (P₀ := P₀) (P₁ := P₁) hm_meas hm_pos
      z₀ c₀ hc₀ N x]

/-- Universal pointwise sample-size bound for `budgetStoppingPolicy`: holds for **every** measurable
`m : ℝ → ℕ≥1`, `z₀ : ℝ`, `0 ≤ c₀`, and trajectory `x : ℕ → X`. -/
theorem condExpectedSampleSize_budgetStoppingPolicy_le {P₀ P₁ : Measure X} {m : ℝ → ℕ}
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (x : ℕ → X) :
    condExpectedSampleSize (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀) x ≤
      ENNReal.ofReal c₀ := by
  let ψ := budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀
  rw [condExpectedSampleSize_def,
    ENNReal.tsum_eq_iSup_nat (f := fun t ↦ ENNReal.ofReal (survivalProb ψ (t + 1) x))]
  refine iSup_le fun N ↦ ?_
  have hsum : ∑ t ∈ Finset.range N, ENNReal.ofReal (survivalProb ψ (t + 1) x) =
      ENNReal.ofReal (∑ t ∈ Finset.range N, survivalProb ψ (t + 1) x) :=
    (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ survivalProb_nonneg ψ (t + 1) x).symm
  rw [hsum, sum_survivalProb_budgetStoppingPolicy hm_meas hm_pos z₀ c₀ hc₀ N x]
  refine ENNReal.ofReal_le_ofReal (sub_le_self c₀ (mul_nonneg (survivalProb_nonneg ψ N x) ?_))
  exact budgetState_snd_nonneg P₀ P₁ hm_pos z₀ hc₀ N (seqPrefix N x)

/-- **Section 5 Bullet 1 (Unconditional Feasibility)**: `budgetStoppingPolicy` belongs to
`feasibleStoppingPolicies X c₀` for every measurable `m : ℝ → ℕ` with `∀ z, 1 ≤ m z`. -/
theorem budgetStoppingPolicy_mem_feasibleStoppingPolicies {P₀ P₁ : Measure X} {m : ℝ → ℕ}
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀) :
    budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀ ∈ feasibleStoppingPolicies X c₀ :=
  mem_feasibleStoppingPolicies_iff.mpr
    (condExpectedSampleSize_budgetStoppingPolicy_le hm_meas hm_pos z₀ c₀ hc₀)

/-- Exact characterization of sample-budget equalization for `budgetStoppingPolicy`:
`condExpectedSampleSize ψ x = ENNReal.ofReal c₀ ↔ Tendsto (fun N ↦ S_N(x) * c_N(x)) atTop (𝓝 0)`.
-/
theorem condExpectedSampleSize_budgetStoppingPolicy_eq_iff {P₀ P₁ : Measure X} {m : ℝ → ℕ}
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (x : ℕ → X) :
    condExpectedSampleSize (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀) x =
        ENNReal.ofReal c₀ ↔
      Tendsto (fun N ↦ survivalProb (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀) N x *
        (budgetState P₀ P₁ m z₀ c₀ N (seqPrefix N x)).2) atTop (𝓝 0) := by
  let ψ := budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀
  let rem : ℕ → ℝ := fun N ↦
    survivalProb ψ N x * (budgetState P₀ P₁ m z₀ c₀ N (seqPrefix N x)).2
  have hfin : condExpectedSampleSize ψ x ≠ ⊤ :=
    ((condExpectedSampleSize_budgetStoppingPolicy_le hm_meas hm_pos z₀ c₀ hc₀ x).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hs := summable_survivalProb_succ_of_condExpectedSampleSize_ne_top hfin
  have htoReal : (condExpectedSampleSize ψ x).toReal = ∑' t : ℕ, survivalProb ψ (t + 1) x := by
    rw [condExpectedSampleSize_def,
      ← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ survivalProb_nonneg ψ (t + 1) x) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun t ↦ survivalProb_nonneg ψ (t + 1) x)]
  have hrem_tend : Tendsto rem atTop (𝓝 (c₀ - (condExpectedSampleSize ψ x).toReal)) := by
    rw [htoReal]
    have heq : rem = fun N ↦ c₀ - ∑ t ∈ Finset.range N, survivalProb ψ (t + 1) x :=
      funext fun N ↦ by
        dsimp only [rem]
        linarith [sum_survivalProb_budgetStoppingPolicy (P₀ := P₀) (P₁ := P₁) hm_meas hm_pos
          z₀ c₀ hc₀ N x]
    rw [heq]; exact tendsto_const_nhds.sub hs.hasSum.tendsto_sum_nat
  constructor
  · intro heq
    have heq' : (condExpectedSampleSize ψ x).toReal = c₀ := by
      rw [heq, ENNReal.toReal_ofReal hc₀]
    rwa [heq', sub_self] at hrem_tend
  · intro htend
    have h0 : c₀ - (condExpectedSampleSize ψ x).toReal = 0 := tendsto_nhds_unique hrem_tend htend
    rw [← ENNReal.ofReal_toReal hfin, sub_eq_zero.mp h0]

/-- Sufficient condition for sample-budget equalization: whenever `t ↦ m(z_t)` is bounded along
trajectory `x`, `condExpectedSampleSize (budgetStoppingPolicy ...) x = ENNReal.ofReal c₀`. -/
theorem condExpectedSampleSize_budgetStoppingPolicy_eq_of_bounded {P₀ P₁ : Measure X} {m : ℝ → ℕ}
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (x : ℕ → X) (M : ℕ)
    (hM : ∀ t : ℕ, m (budgetState P₀ P₁ m z₀ c₀ t (seqPrefix t x)).1 ≤ M) :
    condExpectedSampleSize (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀) x =
      ENNReal.ofReal c₀ := by
  rw [condExpectedSampleSize_budgetStoppingPolicy_eq_iff hm_meas hm_pos z₀ c₀ hc₀ x]
  let ψ := budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀
  let c : ℕ → ℝ := fun k ↦ (budgetState P₀ P₁ m z₀ c₀ k (seqPrefix k x)).2
  let rem : ℕ → ℝ := fun N ↦ survivalProb ψ N x * c N
  let B : ℝ := max c₀ (M : ℝ)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hm_pos _).trans (hM 0)
  have hB1 : 1 ≤ B := hM1.trans (le_max_right _ _)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hc_le : ∀ t : ℕ, c t ≤ B := fun t ↦ by
    induction t with
    | zero => simp only [c, budgetState_zero]; exact le_max_left c₀ (M : ℝ)
    | succ t ih =>
      have hpre : Fin.init (seqPrefix (t + 1) x) = seqPrefix t x := by
        ext i; simp [Fin.init_def, seqPrefix_apply]
      dsimp only [c]; rw [budgetState_succ, hpre, budgetStepState_apply]
      have hm_le : (m (budgetState P₀ P₁ m z₀ c₀ t (seqPrefix t x)).1 : ℝ) ≤ B :=
        (by exact_mod_cast hM t : _ ≤ (M : ℝ)).trans (le_max_right _ _)
      linarith [max_le ih hm_le]
  have hq0 : 0 ≤ 1 - 1 / B := sub_nonneg.mpr (div_le_self zero_le_one hB1)
  have hq1 : 1 - 1 / B < 1 := sub_lt_self 1 (one_div_pos.mpr hB0)
  have hrem_nn : ∀ N, 0 ≤ rem N := fun N ↦
    mul_nonneg (survivalProb_nonneg ψ N x) (budgetState_snd_nonneg P₀ P₁ hm_pos z₀ hc₀ N _)
  have hrem_le : ∀ N : ℕ, rem N ≤ (1 - 1 / B) ^ N * c₀ := fun N ↦ by
    induction N with
    | zero => simp [rem, c]
    | succ N ih =>
      have hstep := survivalProb_succ_mul_budget_add_eq (P₀ := P₀) (P₁ := P₁) hm_meas hm_pos
        z₀ c₀ hc₀ N x
      change survivalProb ψ (N + 1) x + rem (N + 1) = rem N at hstep
      let s := budgetState P₀ P₁ m z₀ c₀ N (seqPrefix N x)
      have hmax_le : max s.2 (m s.1 : ℝ) ≤ B :=
        max_le (hc_le N) ((by exact_mod_cast hM N : _ ≤ (M : ℝ)).trans (le_max_right _ _))
      have hdiv : rem N / B ≤ survivalProb ψ (N + 1) x := by
        rw [survivalProb_succ, budgetStoppingPolicy_prob]
        dsimp only [rem, c, s]
        rw [show 1 - (1 - s.2 / max s.2 (m s.1 : ℝ)) = s.2 / max s.2 (m s.1 : ℝ) by ring,
          show survivalProb ψ N x * (s.2 / max s.2 (m s.1 : ℝ)) =
            (survivalProb ψ N x * s.2) / max s.2 (m s.1 : ℝ) by ring]
        refine div_le_div_of_nonneg_left (hrem_nn N) ?_ hmax_le
        exact (zero_lt_one.trans_le (by exact_mod_cast hm_pos s.1 :
          (1 : ℝ) ≤ (m s.1 : ℝ))).trans_le (le_max_right _ _)
      calc rem (N + 1) = rem N - survivalProb ψ (N + 1) x := by linarith
        _ ≤ rem N - rem N / B := sub_le_sub_left hdiv _
        _ = (1 - 1 / B) * rem N := by ring
        _ ≤ (1 - 1 / B) * ((1 - 1 / B) ^ N * c₀) := mul_le_mul_of_nonneg_left ih hq0
        _ = (1 - 1 / B) ^ (N + 1) * c₀ := by rw [pow_succ']; ring
  exact squeeze_zero hrem_nn hrem_le
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const c₀)

end BudgetEqualization

/-! ### 3. Theorem 4.9 (`\label{th:optimal_stopping}`), Lemma 3.3, Mixtures & Log-LR -/

section OptimalStoppingTheorem

variable {X : Type*} [MeasurableSpace X]

/-- Optimal nonparametric Kiefer–Weiss stopping policy `\psi^*` from Theorem 4.9
(`\label{eq:stopping_rule}`), instantiated via `budgetStoppingPolicy` with `m = mStar P₀ P₁`. -/
noncomputable def optStoppingPolicy (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀) : StoppingPolicy X :=
  budgetStoppingPolicy P₀ P₁ (mStar P₀ P₁) (measurable_mStar hP) (one_le_mStar P₀ P₁)
    z₀ c₀ hc₀

/-- Definitional unfolding of `optStoppingPolicy`. -/
theorem optStoppingPolicy_def (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀) :
    optStoppingPolicy P₀ P₁ hP z₀ c₀ hc₀ =
      budgetStoppingPolicy P₀ P₁ (mStar P₀ P₁) (measurable_mStar hP) (one_le_mStar P₀ P₁)
        z₀ c₀ hc₀ := by rfl

/-- Initial stopping probability of `optStoppingPolicy` at `t = 0`. -/
@[simp, grind =]
theorem optStoppingPolicy_prob_zero (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀) (u : Fin 0 → X) :
    (optStoppingPolicy P₀ P₁ hP z₀ c₀ hc₀).prob 0 u =
      1 - c₀ / max c₀ (mStar P₀ P₁ z₀ : ℝ) :=
  budgetStoppingPolicy_prob_zero P₀ P₁ (mStar P₀ P₁) (measurable_mStar hP) (one_le_mStar P₀ P₁)
    z₀ c₀ hc₀ u

/-- Shifting `optStoppingPolicy` by observation `x₀` produces `optStoppingPolicy` at the updated
state `(z₀ * stepLR P₀ P₁ x₀, max c₀ (m*(z₀)) - 1)`. -/
theorem shiftStoppingPolicy_optStoppingPolicy (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀) (x₀ : X) :
    shiftStoppingPolicy (optStoppingPolicy P₀ P₁ hP z₀ c₀ hc₀) x₀ =
      optStoppingPolicy P₀ P₁ hP (z₀ * stepLR P₀ P₁ x₀) (max c₀ (mStar P₀ P₁ z₀ : ℝ) - 1)
        (sub_nonneg.mpr ((by exact_mod_cast one_le_mStar P₀ P₁ z₀ :
          (1 : ℝ) ≤ (mStar P₀ P₁ z₀ : ℝ)).trans (le_max_right _ _))) :=
  shiftStoppingPolicy_budgetStoppingPolicy P₀ P₁ (mStar P₀ P₁) (measurable_mStar hP)
    (one_le_mStar P₀ P₁) z₀ c₀ hc₀ x₀

/-- Feasibility of `optStoppingPolicy P₀ P₁ hP z₀ c₀ hc₀` in `feasibleStoppingPolicies X c₀`. -/
theorem optStoppingPolicy_mem_feasibleStoppingPolicies (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z₀ c₀ : ℝ)
    (hc₀ : 0 ≤ c₀) :
    optStoppingPolicy P₀ P₁ hP z₀ c₀ hc₀ ∈ feasibleStoppingPolicies X c₀ :=
  budgetStoppingPolicy_mem_feasibleStoppingPolicies (measurable_mStar hP) (one_le_mStar P₀ P₁)
    z₀ c₀ hc₀

/-- Equalization of `optStoppingPolicy` whenever `m*(z_t)` is bounded along trajectory `x`. -/
theorem condExpectedSampleSize_optStoppingPolicy_eq_of_bounded (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z₀ c₀ : ℝ)
    (hc₀ : 0 ≤ c₀) (x : ℕ → X) (M : ℕ)
    (hM : ∀ t : ℕ, mStar P₀ P₁
      (budgetState P₀ P₁ (mStar P₀ P₁) z₀ c₀ t (seqPrefix t x)).1 ≤ M) :
    condExpectedSampleSize (optStoppingPolicy P₀ P₁ hP z₀ c₀ hc₀) x = ENNReal.ofReal c₀ :=
  condExpectedSampleSize_budgetStoppingPolicy_eq_of_bounded (measurable_mStar hP)
    (one_le_mStar P₀ P₁) z₀ c₀ hc₀ x M hM

private lemma integrable_stoppingCost_shift_local (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) {ψ : StoppingPolicy X} (h1 : ψ.prob 0 Fin.elim0 ≠ 1) :
    Integrable (fun x₀ ↦ stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀)
      (shiftStoppingPolicy ψ x₀)) P₀ := by
  let F : StoppingPolicy X → ℝ → (ℕ → X) → ℝ := fun φ w x ↦
    ∑' t : ℕ, kwCap (w * seqLR P₀ P₁ t x) * stopMass φ t x
  have hmeas_F : ∀ φ w, Measurable (F φ w) := fun φ w ↦ Measurable.tsum fun t ↦
    (measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ t))).mul
      (measurable_stopMass φ t)
  have hsumm : ∀ φ {w} (_ : 0 ≤ w) x,
      Summable (fun t : ℕ ↦ kwCap (w * seqLR P₀ P₁ t x) * stopMass φ t x) := fun φ {_} hw x ↦
    Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hw
      (seqLR_nonneg P₀ P₁ t x))) (stopMass_nonneg φ t x))
      (fun t ↦ mul_le_of_le_one_left (stopMass_nonneg φ t x) (kwCap_le_one _))
      (summable_stopMass φ x)
  have hIcc : ∀ φ {w} (_ : 0 ≤ w) x, F φ w x ∈ Set.Icc (0 : ℝ) 1 := fun φ {_} hw x ↦
    ⟨tsum_nonneg fun t ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hw (seqLR_nonneg P₀ P₁ t x)))
      (stopMass_nonneg φ t x), ((hsumm φ hw x).tsum_le_tsum (fun t ↦ mul_le_of_le_one_left
        (stopMass_nonneg φ t x) (kwCap_le_one _)) (summable_stopMass φ x)).trans
      (tsum_stopMass_le_one φ x)⟩
  have hG_int : Integrable (fun p : X × (ℕ → X) ↦ F ψ z (consSeq p.1 p.2))
      (P₀.prod (iidSeqMeasure P₀)) :=
    Integrable.of_mem_Icc 0 1 ((hmeas_F ψ z).comp measurable_consSeq_uncurry).aemeasurable
      (Eventually.of_forall fun _ ↦ hIcc ψ hz _)
  have hinner : ∀ x₀ : X, ∫ x, F ψ z (consSeq x₀ x) ∂(iidSeqMeasure P₀) =
      ψ.prob 0 Fin.elim0 * kwCap z + (1 - ψ.prob 0 Fin.elim0) *
        stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀) := fun x₀ ↦ by
    have hshift_int : Integrable (fun x ↦
        F (shiftStoppingPolicy ψ x₀) (z * stepLR P₀ P₁ x₀) x) (iidSeqMeasure P₀) :=
      Integrable.of_mem_Icc 0 1 (hmeas_F _ _).aemeasurable (Eventually.of_forall fun x ↦
        hIcc (shiftStoppingPolicy ψ x₀) (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) x)
    have hcons : (fun x ↦ F ψ z (consSeq x₀ x)) = fun x ↦ ψ.prob 0 Fin.elim0 * kwCap z +
        (1 - ψ.prob 0 Fin.elim0) * F (shiftStoppingPolicy ψ x₀) (z * stepLR P₀ P₁ x₀) x := by
      ext x; dsimp only [F]
      rw [(hsumm ψ hz (consSeq x₀ x)).tsum_eq_zero_add, seqLR_zero, mul_one, stopMass_zero,
        seqPrefix_zero_eq, mul_comm (kwCap z), ← tsum_mul_left]
      congr 1; refine tsum_congr fun t ↦ ?_
      rw [seqLR_succ_consSeq, stopMass_succ_eq_mul_shift, seqPrefix_zero_eq, consSeq_zero,
        tailSeq_consSeq]; simp_rw [mul_assoc]; ring
    rw [hcons, integral_add (integrable_const _) (hshift_int.const_mul _), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
      ← stoppingCost_def]
  have hpos : 1 - ψ.prob 0 Fin.elim0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [show (fun x₀ : X ↦ stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀)) =
      fun x₀ ↦ ((∫ x, F ψ z (consSeq x₀ x) ∂(iidSeqMeasure P₀)) -
        ψ.prob 0 Fin.elim0 * kwCap z) / (1 - ψ.prob 0 Fin.elim0) by
    ext x₀; rw [hinner x₀]; field_simp [hpos]; ring]
  exact (hG_int.integral_prod_left.sub (integrable_const _)).div_const _

/-- **Theorem 4.9 (`\label{th:optimal_stopping}`)**: for all `z ≥ 0` and `c ≥ 0` under `P₁ ≪ P₀`,
`optStoppingPolicy P₀ P₁ hP z c hc` attains `minimalStoppingCost P₀ P₁ z c`. -/
theorem stoppingCost_optStoppingPolicy {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    stoppingCost P₀ P₁ z (optStoppingPolicy P₀ P₁ hP z c hc) =
      minimalStoppingCost P₀ P₁ z c := by
  have hstep : ∀ (K : ℕ) (w d : ℝ) (hw : 0 ≤ w) (hd : 0 ≤ d),
      |stoppingCost P₀ P₁ w (optStoppingPolicy P₀ P₁ hP w d hd) -
        minimalStoppingCost P₀ P₁ w d| ≤ min 1 (d / ((K + 1 : ℕ) : ℝ)) := by
    intro K
    induction K with
    | zero =>
      intro w d hw hd
      refine le_min ?_ ?_
      · have hV0 := stoppingCost_nonneg P₀ P₁ hw (optStoppingPolicy P₀ P₁ hP w d hd)
        have hV1 := stoppingCost_le_one P₀ P₁ hw (optStoppingPolicy P₀ P₁ hP w d hd)
        have hr0 := minimalStoppingCost_nonneg P₀ P₁ hw d
        have hr1 := minimalStoppingCost_le_one P₀ P₁ hw d
        rw [abs_le]; constructor <;> linarith
      · simp only [zero_add]
        push_cast
        rcases eq_or_lt_of_le hd with rfl | hd_pos
        · rw [stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ w
              (optStoppingPolicy_mem_feasibleStoppingPolicies P₀ P₁ hP w 0 le_rfl),
            minimalStoppingCost_zero_right, sub_self, abs_zero]
          norm_num
        · let bStar : ℝ := max d (mStar P₀ P₁ w : ℝ)
          have hb_def : max d (mStar P₀ P₁ w : ℝ) = bStar := rfl
          have hm1 : (1 : ℝ) ≤ (mStar P₀ P₁ w : ℝ) := by exact_mod_cast one_le_mStar P₀ P₁ w
          have hb1 : 1 ≤ bStar := hm1.trans (le_max_right _ _)
          have hbpos : 0 < bStar := zero_lt_one.trans_le hb1
          have hb1_nn : 0 ≤ bStar - 1 := sub_nonneg.mpr hb1
          let ψ := optStoppingPolicy P₀ P₁ hP w d hd
          have hne1 : ψ.prob 0 Fin.elim0 ≠ 1 := by
            rw [optStoppingPolicy_prob_zero]
            intro h
            have h0 : d / bStar = 0 := by linarith
            exact (div_pos hd_pos hbpos).ne' h0
          have hshift : ∀ x₀, shiftStoppingPolicy ψ x₀ =
              optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn :=
            fun x₀ ↦ shiftStoppingPolicy_optStoppingPolicy P₀ P₁ hP w d hd x₀
          have hV_eq : stoppingCost P₀ P₁ w ψ = (1 - d / bStar) * kwCap w + (d / bStar) *
              ∫ x₀, stoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
                (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn) ∂P₀ := by
            rw [stoppingCost_eq_one_step P₀ P₁ hw ψ, optStoppingPolicy_prob_zero, hb_def]
            simp_rw [hshift]; ring
          have hr_eq : minimalStoppingCost P₀ P₁ w d = (1 - d / bStar) * kwCap w + (d / bStar) *
              ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀) (bStar - 1) ∂P₀ := by
            have hbell := minimalStoppingCost_bellman hP hw hd_pos
            have hmax := unlimitedRandGain_max_mStar_eq_supUnlimitedRandGain hP hw (c := d)
            rw [max_comm (mStar P₀ P₁ w : ℝ) d] at hmax
            have hmul := congrArg (d * ·) (show (kwCap w - minimalStoppingCost P₀ P₁ w d) / d =
              (kwCap w - ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀) (bStar - 1) ∂P₀) /
                bStar from hbell.trans (hmax.symm.trans (unlimitedRandGain_apply P₀ P₁ w bStar)))
            rw [mul_div_cancel₀ _ hd_pos.ne'] at hmul
            have heq_d : minimalStoppingCost P₀ P₁ w d = kwCap w - d * ((kwCap w -
                ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
                  (bStar - 1) ∂P₀) / bStar) := by
              linarith
            rw [heq_d]; ring
          have hi₁ : Integrable (fun x₀ ↦ stoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
              (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn)) P₀ := by
            have hloc := integrable_stoppingCost_shift_local P₀ P₁ hw hne1
            simpa only [← hshift] using hloc
          have hi₂ := integrable_minimalStoppingCost_stepLR hP hw (bStar - 1)
          let diff : X → ℝ := fun x₀ ↦
            stoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
              (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn) -
              minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀) (bStar - 1)
          have hsub : stoppingCost P₀ P₁ w ψ - minimalStoppingCost P₀ P₁ w d =
              (d / bStar) * ∫ x₀, diff x₀ ∂P₀ := by
            rw [hV_eq, hr_eq]
            calc (1 - d / bStar) * kwCap w + (d / bStar) *
                    ∫ x₀, stoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
                      (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn) ∂P₀ -
                  ((1 - d / bStar) * kwCap w + (d / bStar) *
                    ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀) (bStar - 1) ∂P₀)
                = (d / bStar) * (∫ x₀, stoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
                    (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn) ∂P₀ -
                    ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
                      (bStar - 1) ∂P₀) := by ring
              _ = (d / bStar) * ∫ x₀, diff x₀ ∂P₀ := by rw [← integral_sub hi₁ hi₂]
          rw [hsub, abs_mul, abs_of_nonneg (div_nonneg hd_pos.le hbpos.le)]
          have hint_le : |∫ x₀, diff x₀ ∂P₀| ≤ 1 :=
            abs_integral_le_integral_abs.trans ((integral_mono (hi₁.sub hi₂).abs
              (integrable_const 1) fun x₀ ↦ by
              have hw' := mul_nonneg hw (stepLR_nonneg P₀ P₁ x₀)
              have hV0 := stoppingCost_nonneg P₀ P₁ hw'
                (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn)
              have hV1 := stoppingCost_le_one P₀ P₁ hw'
                (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn)
              have hr0 := minimalStoppingCost_nonneg P₀ P₁ hw' (bStar - 1)
              have hr1 := minimalStoppingCost_le_one P₀ P₁ hw' (bStar - 1)
              simp only [Pi.sub_apply]; rw [abs_le]; constructor <;> linarith).trans_eq (by simp))
          calc (d / bStar) * |∫ x₀, diff x₀ ∂P₀| ≤ (d / bStar) * 1 :=
                mul_le_mul_of_nonneg_left hint_le (div_nonneg hd_pos.le hbpos.le)
            _ = d / bStar := mul_one _
            _ ≤ d / 1 := div_le_div_of_nonneg_left hd_pos.le zero_lt_one hb1
            _ = d / 1 := rfl
    | succ K ih =>
      intro w d hw hd
      refine le_min ?_ ?_
      · have hV0 := stoppingCost_nonneg P₀ P₁ hw (optStoppingPolicy P₀ P₁ hP w d hd)
        have hV1 := stoppingCost_le_one P₀ P₁ hw (optStoppingPolicy P₀ P₁ hP w d hd)
        have hr0 := minimalStoppingCost_nonneg P₀ P₁ hw d
        have hr1 := minimalStoppingCost_le_one P₀ P₁ hw d
        rw [abs_le]; constructor <;> linarith
      · rcases eq_or_lt_of_le hd with rfl | hd_pos
        · rw [stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ w
              (optStoppingPolicy_mem_feasibleStoppingPolicies P₀ P₁ hP w 0 le_rfl),
            minimalStoppingCost_zero_right, sub_self, abs_zero, zero_div]
        · let bStar : ℝ := max d (mStar P₀ P₁ w : ℝ)
          have hb_def : max d (mStar P₀ P₁ w : ℝ) = bStar := rfl
          have hm1 : (1 : ℝ) ≤ (mStar P₀ P₁ w : ℝ) := by exact_mod_cast one_le_mStar P₀ P₁ w
          have hb1 : 1 ≤ bStar := hm1.trans (le_max_right _ _)
          have hbpos : 0 < bStar := zero_lt_one.trans_le hb1
          have hb1_nn : 0 ≤ bStar - 1 := sub_nonneg.mpr hb1
          let ψ := optStoppingPolicy P₀ P₁ hP w d hd
          have hne1 : ψ.prob 0 Fin.elim0 ≠ 1 := by
            rw [optStoppingPolicy_prob_zero]
            intro h
            have h0 : d / bStar = 0 := by linarith
            exact (div_pos hd_pos hbpos).ne' h0
          have hshift : ∀ x₀, shiftStoppingPolicy ψ x₀ =
              optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn :=
            fun x₀ ↦ shiftStoppingPolicy_optStoppingPolicy P₀ P₁ hP w d hd x₀
          have hV_eq : stoppingCost P₀ P₁ w ψ = (1 - d / bStar) * kwCap w + (d / bStar) *
              ∫ x₀, stoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
                (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn) ∂P₀ := by
            rw [stoppingCost_eq_one_step P₀ P₁ hw ψ, optStoppingPolicy_prob_zero, hb_def]
            simp_rw [hshift]; ring
          have hr_eq : minimalStoppingCost P₀ P₁ w d = (1 - d / bStar) * kwCap w + (d / bStar) *
              ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀) (bStar - 1) ∂P₀ := by
            have hbell := minimalStoppingCost_bellman hP hw hd_pos
            have hmax := unlimitedRandGain_max_mStar_eq_supUnlimitedRandGain hP hw (c := d)
            rw [max_comm (mStar P₀ P₁ w : ℝ) d] at hmax
            have hmul := congrArg (d * ·) (show (kwCap w - minimalStoppingCost P₀ P₁ w d) / d =
              (kwCap w - ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀) (bStar - 1) ∂P₀) /
                bStar from hbell.trans (hmax.symm.trans (unlimitedRandGain_apply P₀ P₁ w bStar)))
            rw [mul_div_cancel₀ _ hd_pos.ne'] at hmul
            have heq_d : minimalStoppingCost P₀ P₁ w d = kwCap w - d * ((kwCap w -
                ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
                  (bStar - 1) ∂P₀) / bStar) := by
              linarith
            rw [heq_d]; ring
          have hi₁ : Integrable (fun x₀ ↦ stoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
              (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn)) P₀ := by
            have hloc := integrable_stoppingCost_shift_local P₀ P₁ hw hne1
            simpa only [← hshift] using hloc
          have hi₂ := integrable_minimalStoppingCost_stepLR hP hw (bStar - 1)
          let diff : X → ℝ := fun x₀ ↦
            stoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
              (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn) -
              minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀) (bStar - 1)
          have hsub : stoppingCost P₀ P₁ w ψ - minimalStoppingCost P₀ P₁ w d =
              (d / bStar) * ∫ x₀, diff x₀ ∂P₀ := by
            rw [hV_eq, hr_eq]
            calc (1 - d / bStar) * kwCap w + (d / bStar) *
                    ∫ x₀, stoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
                      (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn) ∂P₀ -
                  ((1 - d / bStar) * kwCap w + (d / bStar) *
                    ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀) (bStar - 1) ∂P₀)
                = (d / bStar) * (∫ x₀, stoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
                    (optStoppingPolicy P₀ P₁ hP (w * stepLR P₀ P₁ x₀) (bStar - 1) hb1_nn) ∂P₀ -
                    ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀)
                      (bStar - 1) ∂P₀) := by ring
              _ = (d / bStar) * ∫ x₀, diff x₀ ∂P₀ := by rw [← integral_sub hi₁ hi₂]
          have hint_le : |∫ x₀, diff x₀ ∂P₀| ≤
              min 1 ((bStar - 1) / ((K + 1 : ℕ) : ℝ)) :=
            abs_integral_le_integral_abs.trans ((integral_mono (hi₁.sub hi₂).abs
              (integrable_const _) fun x₀ ↦ ih (w * stepLR P₀ P₁ x₀) (bStar - 1)
                (mul_nonneg hw (stepLR_nonneg P₀ P₁ x₀)) hb1_nn).trans_eq (by simp))
          have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
          have hK2pos : (0 : ℝ) < ((K + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (K + 1)
          have hdiv_le : min 1 ((bStar - 1) / ((K + 1 : ℕ) : ℝ)) / bStar ≤
              1 / ((K + 1 + 1 : ℕ) : ℝ) := by
            by_cases hbK : bStar ≤ ((K + 1 : ℕ) : ℝ) + 1
            · calc min 1 ((bStar - 1) / ((K + 1 : ℕ) : ℝ)) / bStar
                  ≤ ((bStar - 1) / ((K + 1 : ℕ) : ℝ)) / bStar :=
                    div_le_div_of_nonneg_right (min_le_right _ _) hbpos.le
                _ = (bStar - 1) / (((K + 1 : ℕ) : ℝ) * bStar) := by ring
                _ ≤ 1 / ((K + 1 + 1 : ℕ) : ℝ) := by
                    rw [div_le_div_iff₀ (mul_pos hK1pos hbpos) hK2pos, one_mul]
                    push_cast at hbK ⊢; nlinarith
            · exact (div_le_div_of_nonneg_right (min_le_left _ _) hbpos.le).trans
                (div_le_div_of_nonneg_left zero_le_one hK2pos
                  (by push_cast at hbK ⊢; exact le_of_not_ge hbK))
          rw [hsub, abs_mul, abs_of_nonneg (div_nonneg hd_pos.le hbpos.le)]
          calc (d / bStar) * |∫ x₀, diff x₀ ∂P₀|
              ≤ (d / bStar) * min 1 ((bStar - 1) / ((K + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hint_le (div_nonneg hd_pos.le hbpos.le)
            _ = d * (min 1 ((bStar - 1) / ((K + 1 : ℕ) : ℝ)) / bStar) := by ring
            _ ≤ d * (1 / ((K + 1 + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hdiv_le hd_pos.le
            _ = d / ((K + 1 + 1 : ℕ) : ℝ) := by ring
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((tendsto_const_nhds (x := c)).div_atTop
      ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))) fun K ↦
    (hstep K z c hz hc).trans (min_le_right _ _)) (abs_nonneg _)

/-- **Theorem 4.9 (Global Optimality)**: under `P₁ ≪ P₀`, `0 ≤ z`, and `0 ≤ c`,
`optStoppingPolicy P₀ P₁ hP z c hc` minimizes `stoppingCost P₀ P₁ z` over
`feasibleStoppingPolicies X c`. -/
theorem isMinOn_stoppingCost_optStoppingPolicy {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    IsMinOn (stoppingCost P₀ P₁ z) (feasibleStoppingPolicies X c)
      (optStoppingPolicy P₀ P₁ hP z c hc) := fun _ hψ ↦ by
  rw [stoppingCost_optStoppingPolicy hP hz hc]
  exact minimalStoppingCost_le_stoppingCost P₀ P₁ hz hψ

/-- Joint `(psi*, delta*)` optimality for `\eqref{eq:nonpa_kiwei}`:
`(optStoppingPolicy P₀ P₁ hP z c hc, optLRDecisionPolicy P₀ P₁ z)` attains
`minimalStoppingCost P₀ P₁ z c` and minimizes `weightedError P₀ P₁ z` over all
`ψ ∈ feasibleStoppingPolicies X c` and `δ : DecisionPolicy X`. -/
theorem isMinOn_weightedError_optStoppingPolicy {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    weightedError P₀ P₁ z (optStoppingPolicy P₀ P₁ hP z c hc) (optLRDecisionPolicy P₀ P₁ z) =
        minimalStoppingCost P₀ P₁ z c ∧
      ∀ ψ ∈ feasibleStoppingPolicies X c, ∀ δ : DecisionPolicy X,
        weightedError P₀ P₁ z (optStoppingPolicy P₀ P₁ hP z c hc)
          (optLRDecisionPolicy P₀ P₁ z) ≤ weightedError P₀ P₁ z ψ δ := by
  have heq : weightedError P₀ P₁ z (optStoppingPolicy P₀ P₁ hP z c hc)
      (optLRDecisionPolicy P₀ P₁ z) = minimalStoppingCost P₀ P₁ z c := by
    rw [weightedError_eq_stoppingCost_of_isOptimalLRDecisionPolicy hP hz _
        (optLRDecisionPolicy_isOptimalLRDecisionPolicy P₀ P₁ z),
      stoppingCost_optStoppingPolicy hP hz hc]
  refine ⟨heq, fun ψ hψ δ ↦ ?_⟩
  rw [heq]
  exact (minimalStoppingCost_le_stoppingCost P₀ P₁ hz hψ).trans
    (stoppingCost_le_weightedError hP hz ψ δ)

/-- **Lemma 3.3 (`\label{lm:existence}`)**: there exists a stopping policy in
`feasibleStoppingPolicies X c` minimizing `stoppingCost P₀ P₁ z`. -/
theorem exists_isMinOn_stoppingCost {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    ∃ ψ ∈ feasibleStoppingPolicies X c,
      IsMinOn (stoppingCost P₀ P₁ z) (feasibleStoppingPolicies X c) ψ :=
  ⟨optStoppingPolicy P₀ P₁ hP z c hc,
    optStoppingPolicy_mem_feasibleStoppingPolicies P₀ P₁ hP z c hc,
    isMinOn_stoppingCost_optStoppingPolicy hP hz hc⟩

/-- **Lemma 3.3 (joint policy attainment for Eq. (6))**: there exist `ψ* ∈ I_c^∞` and `δ*`
attaining the double infimum in `\eqref{eq:nonpa_kiwei}`. -/
theorem exists_isMinOn_weightedError {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    ∃ ψ ∈ feasibleStoppingPolicies X c, ∃ δ : DecisionPolicy X,
      weightedError P₀ P₁ z ψ δ = minimalStoppingCost P₀ P₁ z c ∧
        ∀ ψ' ∈ feasibleStoppingPolicies X c, ∀ δ' : DecisionPolicy X,
          weightedError P₀ P₁ z ψ δ ≤ weightedError P₀ P₁ z ψ' δ' :=
  ⟨optStoppingPolicy P₀ P₁ hP z c hc,
    optStoppingPolicy_mem_feasibleStoppingPolicies P₀ P₁ hP z c hc,
    optLRDecisionPolicy P₀ P₁ z, isMinOn_weightedError_optStoppingPolicy hP hz hc⟩

/-- **Section 5 Bullet 4 (Mixture Optimality on `[n, n + 1]`)**: for any `c ∈ [n, n + 1]`, mixing
the optimal policies at `n` and `n + 1` with weight `γ = (n + 1 : ℝ) - c` yields a feasible
optimal policy for budget `c`. -/
theorem isMinOn_stoppingCost_mix_floor_ceil {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) {n : ℕ} {c : ℝ}
    (hc : c ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :
    let γ : ℝ := ((n + 1 : ℕ) : ℝ) - c
    let hγ : γ ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [γ]
      have h1 : (n : ℝ) ≤ c := hc.1; have h2 : c ≤ ((n + 1 : ℕ) : ℝ) := hc.2
      push_cast at h2 ⊢; exact ⟨by linarith, by linarith⟩
    let ψmix := mixStoppingPolicy
      (optStoppingPolicy P₀ P₁ hP z (n : ℝ) (Nat.cast_nonneg n))
      (optStoppingPolicy P₀ P₁ hP z ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg (n + 1))) γ hγ
    ψmix ∈ feasibleStoppingPolicies X c ∧
      IsMinOn (stoppingCost P₀ P₁ z) (feasibleStoppingPolicies X c) ψmix := by
  intro γ hγ ψmix
  have hcomb : γ * (n : ℝ) + (1 - γ) * ((n + 1 : ℕ) : ℝ) = c := by
    dsimp only [γ]; push_cast; ring
  have hmem : ψmix ∈ feasibleStoppingPolicies X c := by
    rw [← hcomb]
    exact mixStoppingPolicy_mem_feasibleStoppingPolicies (Nat.cast_nonneg n)
      (Nat.cast_nonneg (n + 1))
      (optStoppingPolicy_mem_feasibleStoppingPolicies P₀ P₁ hP z (n : ℝ) (Nat.cast_nonneg n))
      (optStoppingPolicy_mem_feasibleStoppingPolicies P₀ P₁ hP z ((n + 1 : ℕ) : ℝ)
        (Nat.cast_nonneg (n + 1))) γ hγ
  refine ⟨hmem, fun ψ hψ ↦ ?_⟩
  rw [stoppingCost_mixStoppingPolicy P₀ P₁ hz _ _ γ hγ,
    stoppingCost_optStoppingPolicy hP hz (Nat.cast_nonneg n),
    stoppingCost_optStoppingPolicy hP hz (Nat.cast_nonneg (n + 1))]
  have hlin := minimalStoppingCost_eq_of_mem_Icc hP hz hc
  have hγ_eq : 1 - (c - (n : ℝ)) = γ := by dsimp only [γ]; push_cast; ring
  have h1γ_eq : c - (n : ℝ) = 1 - γ := by dsimp only [γ]; push_cast; ring
  rw [hγ_eq, h1γ_eq] at hlin
  rw [← hlin]
  exact minimalStoppingCost_le_stoppingCost P₀ P₁ hz hψ

/-- Log-domain optimal sample-budget function `m^*(a^\lambda)` from Section 5
(`manuscript.tex:432`). -/
noncomputable def mStarLLR (P₀ P₁ : Measure X) (a lam : ℝ) : ℕ := mStar P₀ P₁ (a ^ lam)

/-- Definitional unfolding of `mStarLLR`. -/
theorem mStarLLR_def (P₀ P₁ : Measure X) (a lam : ℝ) :
    mStarLLR P₀ P₁ a lam = mStar P₀ P₁ (a ^ lam) := by rfl

/-- Positivity `1 ≤ mStarLLR P₀ P₁ a lam`. -/
theorem one_le_mStarLLR (P₀ P₁ : Measure X) (a lam : ℝ) : 1 ≤ mStarLLR P₀ P₁ a lam :=
  one_le_mStar P₀ P₁ (a ^ lam)

/-- `mStarLLR P₀ P₁ a lam` attains the supremum in the log-domain Bellman equation
`\eqref{eq:rho_bellman_discrete_llr}` for `n = 1`. -/
theorem minimalStoppingCostLLR_gain_mStarLLR_eq {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁) {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (lam : ℝ) :
    (kwCap (a ^ lam) - ∫ x₀, minimalStoppingCostLLR P₀ P₁ a
        (lam + logStepLR P₀ P₁ a x₀) (mStarLLR P₀ P₁ a lam - 1) ∂P₀) /
        (mStarLLR P₀ P₁ a lam : ℝ) =
      kwCap (a ^ lam) - minimalStoppingCostLLR P₀ P₁ a lam 1 := by
  have hmax := unlimitedRandGain_mStar_eq_supUnlimitedRandGain hP (Real.rpow_nonneg ha.le lam)
  have hbell0 := minimalStoppingCost_bellman hP (Real.rpow_nonneg ha.le lam) zero_lt_one
  rw [max_self] at hbell0
  rw [← hbell0, div_one, ← Nat.cast_one (R := ℝ),
    ← minimalStoppingCostLLR_apply P₀ P₁ a lam 1] at hmax
  rw [unlimitedRandGain_apply] at hmax
  have hm1 := one_le_mStar P₀ P₁ (a ^ lam)
  have hcongr : ∫ x₀, minimalStoppingCost P₀ P₁ (a ^ lam * stepLR P₀ P₁ x₀)
        ((mStar P₀ P₁ (a ^ lam) : ℝ) - 1) ∂P₀ =
      ∫ x₀, minimalStoppingCostLLR P₀ P₁ a
        (lam + logStepLR P₀ P₁ a x₀) (mStarLLR P₀ P₁ a lam - 1) ∂P₀ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_stepLR_pos_of_ac hP₀] with x₀ hx₀
    rw [minimalStoppingCostLLR_apply, mStarLLR_def, Nat.cast_sub hm1, Nat.cast_one,
      Real.rpow_add ha, logStepLR_apply, Real.rpow_logb ha ha1 hx₀]
  rwa [← hcongr, ← mStarLLR_def]

end OptimalStoppingTheorem

/-! ### 4. Section 5 Constrained Dual Formulation (`\label{eq:nonpa_kiwei_alternative}`) -/

section DualFormulation

variable {X : Type*} [MeasurableSpace X]

/-- Under `P₁ ≪ P₀` and `0 < klDiv P₀ P₁`, the Hellinger affinity `∫ √(stepLR P₀ P₁) ∂P₀` lies
strictly in `[0, 1)`. -/
private lemma integral_sqrt_stepLR_lt_one {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hkl : 0 < klDiv P₀ P₁) :
    ∫ x, Real.sqrt (stepLR P₀ P₁ x) ∂P₀ < 1 := by
  let s : X → ℝ := fun x ↦ Real.sqrt (stepLR P₀ P₁ x)
  have hs_meas : Measurable s := (measurable_stepLR P₀ P₁).sqrt
  have hs_int : Integrable s P₀ := by
    refine (((integrable_stepLR P₀ P₁).add (integrable_const 1)).div_const 2).mono'
      hs_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Pi.add_apply]
    have hsq : 0 ≤ (s x - 1) ^ 2 := sq_nonneg _
    have hs2 : s x ^ 2 = stepLR P₀ P₁ x := Real.sq_sqrt (stepLR_nonneg P₀ P₁ x)
    nlinarith
  have hsq_int : Integrable (fun x ↦ (s x - 1) ^ 2) P₀ := by
    have hrew : (fun x ↦ (s x - 1) ^ 2) = fun x ↦ stepLR P₀ P₁ x - 2 * s x + 1 := funext fun x ↦ by
      have hs2 : s x ^ 2 = stepLR P₀ P₁ x := Real.sq_sqrt (stepLR_nonneg P₀ P₁ x)
      nlinarith
    rw [hrew]
    exact ((integrable_stepLR P₀ P₁).sub (hs_int.const_mul 2)).add (integrable_const 1)
  have hident : ∫ x, (s x - 1) ^ 2 ∂P₀ = 2 - 2 * ∫ x, s x ∂P₀ := by
    have hrew : (fun x ↦ (s x - 1) ^ 2) = fun x ↦ stepLR P₀ P₁ x - 2 * s x + 1 := funext fun x ↦ by
      have hs2 : s x ^ 2 = stepLR P₀ P₁ x := Real.sq_sqrt (stepLR_nonneg P₀ P₁ x)
      nlinarith
    rw [hrew,
      integral_add (f := fun x ↦ stepLR P₀ P₁ x - 2 * s x) (g := fun _ ↦ (1 : ℝ))
        ((integrable_stepLR P₀ P₁).sub (hs_int.const_mul 2)) (integrable_const 1),
      integral_sub (f := stepLR P₀ P₁) (g := fun x ↦ 2 * s x)
        (integrable_stepLR P₀ P₁) (hs_int.const_mul 2),
      integral_stepLR_eq_one hP, integral_const_mul, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul]
    ring
  have hle : ∫ x, s x ∂P₀ ≤ 1 := by
    have h0 : 0 ≤ ∫ x, (s x - 1) ^ 2 ∂P₀ := integral_nonneg fun x ↦ sq_nonneg _
    linarith
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hzero : ∫ x, (s x - 1) ^ 2 ∂P₀ = 0 := by linarith
  have hae : (fun x ↦ (s x - 1) ^ 2) =ᵐ[P₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp hzero
  have hlr : P₁.rnDeriv P₀ =ᵐ[P₀] 1 := by
    filter_upwards [hae, Measure.rnDeriv_lt_top P₁ P₀] with x hx htop
    have hs1 : s x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hstep1 : stepLR P₀ P₁ x = 1 := by
      rw [← Real.sq_sqrt (stepLR_nonneg P₀ P₁ x)]; change s x ^ 2 = 1; rw [hs1, one_pow]
    rw [stepLR_apply] at hstep1
    exact ENNReal.ofReal_toReal htop.ne ▸ hstep1 ▸ ENNReal.ofReal_one
  have hP_eq : P₁ = P₀ := by
    rw [← Measure.withDensity_rnDeriv_eq P₁ P₀ hP, withDensity_congr_ae hlr, withDensity_one]
  rw [hP_eq, klDiv_self] at hkl
  exact lt_irrefl 0 hkl

private lemma kwCap_le_sqrt {a : ℝ} (ha : 0 ≤ a) : kwCap a ≤ Real.sqrt a := by
  by_cases ha1 : a ≤ 1
  · rw [kwCap_of_le_one ha1]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · rw [kwCap_of_one_le (le_of_not_ge ha1)]
    exact Real.le_sqrt_of_sq_le (by linarith [le_of_not_ge ha1])

private lemma tendsto_minimalStoppingCost_atTop_zero {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hkl : 0 < klDiv P₀ P₁)
    {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun c : ℝ ↦ minimalStoppingCost P₀ P₁ z c) atTop (𝓝 0) := by
  let θ : ℝ := ∫ x, Real.sqrt (stepLR P₀ P₁ x) ∂P₀
  have hθ0 : 0 ≤ θ := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hθ1 : θ < 1 := integral_sqrt_stepLR_lt_one hP hkl
  have hpow : Tendsto (fun N : ℕ ↦ Real.sqrt z * θ ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul (Real.sqrt z)
  have hN : ∀ N : ℕ, minimalStoppingCost P₀ P₁ z (N : ℝ) ≤ Real.sqrt z * θ ^ N := fun N ↦ by
    refine (minimalStoppingCost_le_stoppingCost P₀ P₁ hz
      (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies le_rfl)).trans ?_
    rw [stoppingCost_fixedSampleStoppingPolicy_eq_integral]
    have hprod_eq : (fun x : ℕ → X ↦ Real.sqrt (z * seqLR P₀ P₁ N x)) =
        fun x ↦ Real.sqrt z * ∏ i : Fin N, Real.sqrt (stepLR P₀ P₁ ((seqPrefix N x) i)) := by
      ext x
      rw [Real.sqrt_mul hz, seqLR_apply, prefixLR_apply, Real.sqrt_prod Finset.univ
        fun i _ ↦ stepLR_nonneg P₀ P₁ _]
    have hint_sqrt : Integrable (fun u : Fin N → X ↦
        ∏ i : Fin N, Real.sqrt (stepLR P₀ P₁ (u i))) (Measure.pi fun _ : Fin N ↦ P₀) := by
      refine Integrable.fin_nat_prod fun i ↦
        (((integrable_stepLR P₀ P₁).add (integrable_const 1)).div_const 2).mono'
          (measurable_stepLR P₀ P₁).sqrt.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      simp only [Pi.add_apply]
      have hsq : 0 ≤ (Real.sqrt (stepLR P₀ P₁ y) - 1) ^ 2 := sq_nonneg _
      have hs2 := Real.sq_sqrt (stepLR_nonneg P₀ P₁ y)
      nlinarith
    have hint_seq : Integrable (fun x ↦ Real.sqrt (z * seqLR P₀ P₁ N x)) (iidSeqMeasure P₀) := by
      rw [hprod_eq]
      have hp : Integrable (fun u : Fin N → X ↦
          Real.sqrt z * ∏ i : Fin N, Real.sqrt (stepLR P₀ P₁ (u i)))
          ((iidSeqMeasure P₀).map (seqPrefix N)) :=
        (iidSeqMeasure_map_seqPrefix P₀ N).symm ▸ (hint_sqrt.const_mul _)
      exact (integrable_map_measure hp.aestronglyMeasurable
        (measurable_seqPrefix N).aemeasurable).mp hp
    have hint_kwCap : Integrable (fun x ↦ kwCap (z * seqLR P₀ P₁ N x)) (iidSeqMeasure P₀) :=
      Integrable.of_mem_Icc 0 1
        (measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ N))).aemeasurable
        (Eventually.of_forall fun x ↦
          ⟨kwCap_nonneg (mul_nonneg hz (seqLR_nonneg P₀ P₁ N x)), kwCap_le_one _⟩)
    calc ∫ x, kwCap (z * seqLR P₀ P₁ N x) ∂(iidSeqMeasure P₀)
        ≤ ∫ x, Real.sqrt (z * seqLR P₀ P₁ N x) ∂(iidSeqMeasure P₀) :=
          integral_mono hint_kwCap hint_seq fun x ↦
            kwCap_le_sqrt (mul_nonneg hz (seqLR_nonneg P₀ P₁ N x))
      _ = Real.sqrt z * ∫ x, ∏ i : Fin N, Real.sqrt (stepLR P₀ P₁ ((seqPrefix N x) i))
            ∂(iidSeqMeasure P₀) := by rw [hprod_eq, integral_const_mul]
      _ = Real.sqrt z * ∫ u, ∏ i : Fin N, Real.sqrt (stepLR P₀ P₁ (u i))
            ∂(Measure.pi fun _ : Fin N ↦ P₀) := by
          rw [integral_seqPrefix_iidSeqMeasure P₀ N hint_sqrt.aestronglyMeasurable]
      _ = Real.sqrt z * θ ^ N := by
          rw [integral_fin_nat_prod_eq_prod (f := fun _ x ↦ Real.sqrt (stepLR P₀ P₁ x))]
          simp [θ]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hpow.comp tendsto_nat_floor_atTop)
    (Eventually.of_forall fun c ↦ minimalStoppingCost_nonneg P₀ P₁ hz c)
    ((eventually_ge_atTop (0 : ℝ)).mono fun c hc ↦ ?_)
  exact (antitone_minimalStoppingCost_c P₀ P₁ hz (Nat.floor_le hc)).trans (hN ⌊c⌋₊)

private lemma minimalStoppingCost_pos_of_ac {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁) {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) :
    0 < minimalStoppingCost P₀ P₁ z c := by
  let ψ := optStoppingPolicy P₀ P₁ hP z c hc
  rw [← stoppingCost_optStoppingPolicy hP hz.le hc, stoppingCost_def]
  have hfeas := optStoppingPolicy_mem_feasibleStoppingPolicies P₀ P₁ hP z c hc
  have hae_pos : ∀ᵐ x ∂(iidSeqMeasure P₀), ∀ t : ℕ, 0 < seqLR P₀ P₁ t x := by
    rw [ae_all_iff]; intro t
    have hae_pi : ∀ᵐ u ∂(Measure.pi fun _ : Fin t ↦ P₀), ∀ i : Fin t, 0 < stepLR P₀ P₁ (u i) := by
      rw [eventually_all]; intro i
      exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin t ↦ P₀) (i := i)).eventually
        (ae_stepLR_pos_of_ac hP₀)
    have hae_map : ∀ᵐ u ∂((iidSeqMeasure P₀).map (seqPrefix t)),
        ∀ i : Fin t, 0 < stepLR P₀ P₁ (u i) := (iidSeqMeasure_map_seqPrefix P₀ t).symm ▸ hae_pi
    filter_upwards [ae_of_ae_map (measurable_seqPrefix t).aemeasurable hae_map] with x hx
    rw [seqLR_apply, prefixLR_apply]; exact Finset.prod_pos fun i _ ↦ hx i
  have hint_pos : Integrable (fun x ↦ ∑' t : ℕ, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x)
      (iidSeqMeasure P₀) := by
    refine Integrable.of_mem_Icc 0 1 (Measurable.tsum fun t ↦
      (measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ t))).mul
        (measurable_stopMass ψ t)).aemeasurable (Eventually.of_forall fun x ↦ ⟨tsum_nonneg fun t ↦
      mul_nonneg (kwCap_nonneg (mul_nonneg hz.le (seqLR_nonneg P₀ P₁ t x)))
        (stopMass_nonneg ψ t x), ?_⟩)
    have hsumm : Summable (fun t : ℕ ↦ kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x) :=
      Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hz.le
        (seqLR_nonneg P₀ P₁ t x))) (stopMass_nonneg ψ t x))
        (fun t ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t x) (kwCap_le_one _))
        (summable_stopMass ψ x)
    exact (hsumm.tsum_le_tsum (fun t ↦ mul_le_of_le_one_left (stopMass_nonneg ψ t x)
      (kwCap_le_one _)) (summable_stopMass ψ x)).trans (tsum_stopMass_le_one ψ x)
  refine lt_of_le_of_ne (integral_nonneg fun x ↦ tsum_nonneg fun t ↦
    mul_nonneg (kwCap_nonneg (mul_nonneg hz.le (seqLR_nonneg P₀ P₁ t x))) (stopMass_nonneg ψ t x))
    fun hzero ↦ ?_
  have hae_zero : (fun x ↦ ∑' t : ℕ, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x) =ᵐ[
      iidSeqMeasure P₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ tsum_nonneg fun t ↦
      mul_nonneg (kwCap_nonneg (mul_nonneg hz.le (seqLR_nonneg P₀ P₁ t x))) (stopMass_nonneg ψ t x))
      hint_pos).mp hzero.symm
  obtain ⟨x, hx_lr, hx_zero⟩ := (hae_pos.and hae_zero).exists
  have h1 := tsum_stopMass_eq_one_of_mem_feasibleStoppingPolicies hfeas x
  have hnz : ∃ t : ℕ, stopMass ψ t x ≠ 0 := by
    by_contra hall; push Not at hall
    rw [show (fun t ↦ stopMass ψ t x) = fun _ ↦ (0 : ℝ) from funext hall, tsum_zero] at h1
    norm_num at h1
  obtain ⟨t, ht⟩ := hnz
  have hpos_sm : 0 < stopMass ψ t x := lt_of_le_of_ne (stopMass_nonneg ψ t x) (Ne.symm ht)
  have hpos_term : 0 < kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x := by
    rw [kwCap_def]
    exact mul_pos (lt_min zero_lt_one (mul_pos hz (hx_lr t))) hpos_sm
  have hsumm : Summable (fun s : ℕ ↦ kwCap (z * seqLR P₀ P₁ s x) * stopMass ψ s x) :=
    Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hz.le
      (seqLR_nonneg P₀ P₁ s x))) (stopMass_nonneg ψ s x))
      (fun s ↦ mul_le_of_le_one_left (stopMass_nonneg ψ s x) (kwCap_le_one _))
      (summable_stopMass ψ x)
  have hle_sum : kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x ≤
      ∑' s : ℕ, kwCap (z * seqLR P₀ P₁ s x) * stopMass ψ s x :=
    hsumm.le_tsum t fun s _ ↦
      mul_nonneg (kwCap_nonneg (mul_nonneg hz.le (seqLR_nonneg P₀ P₁ s x))) (stopMass_nonneg ψ s x)
  have hsum0 : ∑' s : ℕ, kwCap (z * seqLR P₀ P₁ s x) * stopMass ψ s x = 0 := hx_zero
  linarith

/-- Under the standing Section 2 assumptions (`P₁ ≪ P₀`, `P₀ ≪ P₁`, `0 < klDiv P₀ P₁`) and
`0 < z`, `c ↦ minimalStoppingCost P₀ P₁ z c` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_minimalStoppingCost_c {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁) (hkl : 0 < klDiv P₀ P₁) {z : ℝ}
    (hz : 0 < z) :
    StrictAntiOn (fun c ↦ minimalStoppingCost P₀ P₁ z c) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  refine lt_of_le_of_ne (antitone_minimalStoppingCost_c P₀ P₁ hz.le hlt.le) fun heq ↦ ?_
  have hpos : 0 < minimalStoppingCost P₀ P₁ z c₂ := minimalStoppingCost_pos_of_ac hP hP₀ hz hc₂
  have hflat : ∀ c ≥ c₂, minimalStoppingCost P₀ P₁ z c = minimalStoppingCost P₀ P₁ z c₂ := by
    intro c hc
    refine le_antisymm (antitone_minimalStoppingCost_c P₀ P₁ hz.le hc) ?_
    rcases eq_or_lt_of_le hc with rfl | h2c
    · exact le_rfl
    · have hc1_lt : c₁ < c := hlt.trans h2c
      let θ : ℝ := (c₂ - c₁) / (c - c₁)
      have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hc1_lt)
      have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hc1_lt)).mpr (by linarith)
      have hcv := (convexOn_minimalStoppingCost_c P₀ P₁ hz.le).2 hc₁ (hc₂.trans hc)
        (sub_nonneg.mpr hθ1) hθ_pos.le (by ring)
      simp only [smul_eq_mul] at hcv
      have hcomb : (1 - θ) * c₁ + θ * c = c₂ := by
        dsimp only [θ]; field_simp [(sub_pos.mpr hc1_lt).ne']; ring
      have heq' : minimalStoppingCost P₀ P₁ z c₁ = minimalStoppingCost P₀ P₁ z c₂ := heq.symm
      rw [hcomb, heq'] at hcv
      have hmul : θ * minimalStoppingCost P₀ P₁ z c₂ ≤ θ * minimalStoppingCost P₀ P₁ z c := by
        linarith
      exact le_of_mul_le_mul_left hmul hθ_pos
  obtain ⟨C, hC⟩ := eventually_atTop.mp
    ((tendsto_minimalStoppingCost_atTop_zero hP hkl hz.le).eventually (Iio_mem_nhds hpos))
  linarith [hflat (max c₂ C) (le_max_left _ _), hC (max c₂ C) (le_max_right _ _)]

/-- **Appendix H Erratum (`manuscript.tex:1043`)**: under the standing Section 2 assumptions and
`0 < z`, `c ↦ \rho(z, c)` is **not** non-decreasing on `[m*(z), ∞)` (contrary to the claim in
Appendix H that convexity implies `\rho(z, \bullet)` is non-decreasing on `\Rbb_{\ge m^*(z)}`). -/
theorem not_monotoneOn_minimalStoppingCost_c_Ici_mStar {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁)
    (hkl : 0 < klDiv P₀ P₁) {z : ℝ} (hz : 0 < z) :
    ¬ MonotoneOn (fun c ↦ minimalStoppingCost P₀ P₁ z c)
        (Set.Ici (mStar P₀ P₁ z : ℝ)) := by
  intro hmono
  have hm0 : (0 : ℝ) ≤ (mStar P₀ P₁ z : ℝ) := Nat.cast_nonneg _
  have hm1_mem : (mStar P₀ P₁ z : ℝ) + 1 ∈ Set.Ici (mStar P₀ P₁ z : ℝ) := by simp
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hm1_mem (le_add_of_nonneg_right zero_le_one)
  have hlt := strictAntiOn_minimalStoppingCost_c hP hP₀ hkl hz hm0 (add_nonneg hm0 zero_le_one)
    (lt_add_one (mStar P₀ P₁ z : ℝ))
  exact hlt.not_ge hle

/-- Minimax expected sample size of the constrained dual problem
`\eqref{eq:nonpa_kiwei_alternative}`:
`\inf_{\psi, \delta : \alpha \le \bar{\alpha},\, \beta \le \bar{\beta}}` of
`\sup_{\Pb} \mathbb{E}_{\Pb, \psi}[T]`. -/
noncomputable def minimaxExpectedSampleSize (P₀ P₁ : Measure X) (αbar βbar : ℝ) : ℝ≥0∞ :=
  ⨅ (ψ : StoppingPolicy X) (δ : DecisionPolicy X)
    (_ : typeIError P₀ ψ δ ≤ αbar) (_ : typeIIError P₁ ψ δ ≤ βbar),
    ⨆ (P : Measure (ℕ → X)) (_ : IsProbabilityMeasure P), expectedSampleSize P ψ

/-- Definitional unfolding of `minimaxExpectedSampleSize`. -/
theorem minimaxExpectedSampleSize_def (P₀ P₁ : Measure X) (αbar βbar : ℝ) :
    minimaxExpectedSampleSize P₀ P₁ αbar βbar =
      ⨅ (ψ : StoppingPolicy X) (δ : DecisionPolicy X)
        (_ : typeIError P₀ ψ δ ≤ αbar) (_ : typeIIError P₁ ψ δ ≤ βbar),
        ⨆ (P : Measure (ℕ → X)) (_ : IsProbabilityMeasure P), expectedSampleSize P ψ := by rfl

/-- Under the standing Section 2 assumptions (`P₁ ≪ P₀`, `P₀ ≪ P₁`, `0 < klDiv P₀ P₁`) and
`0 < z`, `0 ≤ c`, any optimal policy `ψ* ∈ I_c^∞` attaining `weightedError P₀ P₁ z ψ* δ* = ρ(z, c)`
has worst-case expected sample size identically equal to `ENNReal.ofReal c`. -/
theorem expectedSampleSize_sup_eq_of_isOptimal {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁) (hkl : 0 < klDiv P₀ P₁)
    {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) {ψ : StoppingPolicy X} {δ : DecisionPolicy X}
    (hψ : ψ ∈ feasibleStoppingPolicies X c)
    (hopt : weightedError P₀ P₁ z ψ δ = minimalStoppingCost P₀ P₁ z c) :
    (⨆ (P : Measure (ℕ → X)) (_ : IsProbabilityMeasure P), expectedSampleSize P ψ) =
      ENNReal.ofReal c := by
  rw [feasibleStoppingPolicies_def] at hψ
  refine le_antisymm (iSup₂_le fun P hP_meas ↦ hψ P hP_meas) ?_
  by_contra hlt
  have hlt' : (⨆ (P : Measure (ℕ → X)) (_ : IsProbabilityMeasure P), expectedSampleSize P ψ) <
      ENNReal.ofReal c := lt_of_not_ge hlt
  have hc_pos : 0 < c := by
    by_contra hle; have hc0 : c = 0 := le_antisymm (not_lt.mp hle) hc
    subst hc0; rw [ENNReal.ofReal_zero] at hlt'; exact not_lt_zero hlt'
  let S := ⨆ (P : Measure (ℕ → X)) (_ : IsProbabilityMeasure P), expectedSampleSize P ψ
  have hS_ne_top : S ≠ ⊤ := (hlt'.trans ENNReal.ofReal_lt_top).ne
  have hS_lt_c : S.toReal < c := by
    change S < ENNReal.ofReal c at hlt'
    rw [← ENNReal.ofReal_toReal hS_ne_top] at hlt'
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hlt'
  have hmem_S : ψ ∈ feasibleStoppingPolicies X S.toReal := by
    rw [feasibleStoppingPolicies_def]
    intro P hP_meas
    rw [ENNReal.ofReal_toReal hS_ne_top]
    exact le_iSup₂ (f := fun P (_ : IsProbabilityMeasure P) ↦ expectedSampleSize P ψ) P hP_meas
  have hstrict := strictAntiOn_minimalStoppingCost_c hP hP₀ hkl hz
    (ENNReal.toReal_nonneg) hc hS_lt_c
  have hle_cost := (minimalStoppingCost_le_stoppingCost P₀ P₁ hz.le hmem_S).trans
    ((stoppingCost_le_weightedError hP hz.le ψ δ).trans_eq hopt)
  linarith

/-- **Section 5 Bullet 6 (Constrained Dual Lower Bound)**: under the standing Section 2
assumptions and `0 < z`, `0 ≤ c`, if `(ψ*, δ*)` attains `weightedError P₀ P₁ z ψ* δ* = ρ(z, c)`
with `typeIError P₀ ψ* δ* = αbar` and `typeIIError P₁ ψ* δ* = βbar`, then every testing policy
`(ψ, δ)` satisfying `typeIError P₀ ψ δ ≤ αbar` and `typeIIError P₁ ψ δ ≤ βbar` has worst-case
expected sample size at least `ENNReal.ofReal c`. -/
theorem le_iSup_expectedSampleSize_of_error_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁) (hkl : 0 < klDiv P₀ P₁)
    {z c αbar βbar : ℝ} (hz : 0 < z) (hc : 0 ≤ c)
    {ψStar : StoppingPolicy X} {δStar : DecisionPolicy X}
    (hopt : weightedError P₀ P₁ z ψStar δStar = minimalStoppingCost P₀ P₁ z c)
    (hαStar : typeIError P₀ ψStar δStar = αbar)
    (hβStar : typeIIError P₁ ψStar δStar = βbar)
    {ψ : StoppingPolicy X} {δ : DecisionPolicy X}
    (hα : typeIError P₀ ψ δ ≤ αbar) (hβ : typeIIError P₁ ψ δ ≤ βbar) :
    ENNReal.ofReal c ≤
      ⨆ (P : Measure (ℕ → X)) (_ : IsProbabilityMeasure P), expectedSampleSize P ψ := by
  by_contra hlt
  have hlt' : (⨆ (P : Measure (ℕ → X)) (_ : IsProbabilityMeasure P), expectedSampleSize P ψ) <
      ENNReal.ofReal c := lt_of_not_ge hlt
  have hc_pos : 0 < c := by
    by_contra hle; have hc0 : c = 0 := le_antisymm (not_lt.mp hle) hc
    subst hc0; rw [ENNReal.ofReal_zero] at hlt'; exact not_lt_zero hlt'
  let S := ⨆ (P : Measure (ℕ → X)) (_ : IsProbabilityMeasure P), expectedSampleSize P ψ
  have hS_ne_top : S ≠ ⊤ := (hlt'.trans ENNReal.ofReal_lt_top).ne
  have hS_lt_c : S.toReal < c := by
    change S < ENNReal.ofReal c at hlt'
    rw [← ENNReal.ofReal_toReal hS_ne_top] at hlt'
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hlt'
  have hmem_S : ψ ∈ feasibleStoppingPolicies X S.toReal := by
    rw [feasibleStoppingPolicies_def]
    intro P hP_meas
    rw [ENNReal.ofReal_toReal hS_ne_top]
    exact le_iSup₂ (f := fun P (_ : IsProbabilityMeasure P) ↦ expectedSampleSize P ψ) P hP_meas
  have hwe_le : weightedError P₀ P₁ z ψ δ ≤ minimalStoppingCost P₀ P₁ z c := by
    rw [← hopt, weightedError_def, weightedError_def, hαStar, hβStar]
    exact add_le_add hα (mul_le_mul_of_nonneg_left hβ hz.le)
  have hstrict := strictAntiOn_minimalStoppingCost_c hP hP₀ hkl hz ENNReal.toReal_nonneg hc hS_lt_c
  have hle_cost := (minimalStoppingCost_le_stoppingCost P₀ P₁ hz.le hmem_S).trans
    ((stoppingCost_le_weightedError hP hz.le ψ δ).trans hwe_le)
  linarith

/-- **Section 5 Bullet 6 (Constrained Dual Attainment, Eq. (23))**: any saddle-point pair
`(ψ*, δ*)` optimal for `(z, c)` (`0 < z`, `0 ≤ c`) that saturates `α = αbar, β = βbar` solves
`\eqref{eq:nonpa_kiwei_alternative}` with optimal minimax expected sample size
`ENNReal.ofReal c`. -/
theorem isMinOn_minimaxExpectedSampleSize {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁) (hkl : 0 < klDiv P₀ P₁)
    {z c αbar βbar : ℝ} (hz : 0 < z) (hc : 0 ≤ c)
    {ψStar : StoppingPolicy X} {δStar : DecisionPolicy X}
    (hψStar : ψStar ∈ feasibleStoppingPolicies X c)
    (hopt : weightedError P₀ P₁ z ψStar δStar = minimalStoppingCost P₀ P₁ z c)
    (hαStar : typeIError P₀ ψStar δStar = αbar)
    (hβStar : typeIIError P₁ ψStar δStar = βbar) :
    (⨆ (P : Measure (ℕ → X)) (_ : IsProbabilityMeasure P), expectedSampleSize P ψStar) =
        ENNReal.ofReal c ∧
      minimaxExpectedSampleSize P₀ P₁ αbar βbar = ENNReal.ofReal c := by
  have hsup := expectedSampleSize_sup_eq_of_isOptimal hP hP₀ hkl hz hc hψStar hopt
  refine ⟨hsup, le_antisymm ?_ ?_⟩
  · refine (iInf₂_le ψStar δStar).trans ((iInf₂_le hαStar.le hβStar.le).trans_eq hsup)
  · exact le_iInf₂ fun ψ δ ↦ le_iInf₂ fun hα hβ ↦
      le_iSup_expectedSampleSize_of_error_le hP hP₀ hkl hz hc hopt hαStar hβStar hα hβ

end DualFormulation

end Papers.arxiv_2605_31465
