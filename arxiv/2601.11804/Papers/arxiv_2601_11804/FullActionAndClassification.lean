module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Dadlani, John S. McAlister, Tahra L.
   Eissa, Nina H. Fefferman, "Classification of dynamics for a two person model of planned
   behavior", arXiv:2601.11804, https://arxiv.org/abs/2601.11804, DOI:
   https://doi.org/10.1103/l3vx-x5yf. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2601_11804.Model
public import Papers.arxiv_2601_11804.Preliminary
public import Papers.arxiv_2601_11804.TwoPersonExplicit
public import Papers.arxiv_2601_11804.PoincareMap

/-!
# Full-Action Classification, Table 2 & Parameter-Space Partition

This file formalizes Theorem 3 (`thm:FullAction`), Corollary 6 (`Cor:PartialActionFull`),
Table 2 (`tab:Classification`), and Sections 4–5 of Dadlani, McAlister, Eissa, and Fefferman,
*"Classification of dynamics for a two person model of planned behavior"* (`arXiv:2601.11804v1`):

- **Full-action and partial-action classification** (`twoPerson_fullAction_of_invariant_pos`,
  **Theorem 3**; `twoPerson_invariant_nonpos_of_isPartialAction`,
  `twoPerson_partialAction_iff_invariant_nonpos`, `twoPerson_partialAction_iff_of_margin`,
  **Corollary 6**): under $(h_1)$ and $M > 0$, individual 2 acts countably infinitely often from
  any initial state `s₀`; conversely, partial action forces $M \le 0$, yielding the repaired
  equivalence `p.IsPartialAction s₀ ↔ p.twoPersonInvariant ≤ 0` under the subthreshold or
  algebraic margin hypothesis.
- **Section 4 boundary regimes** (`twoPerson_fullAction_of_autonomousRate_zero`,
  `twoPerson_partialAction_of_strong_negative_attitude`): when $\dot{x}_2(0) = 0$
  ($\sigma_A \alpha_2 - \sigma_S \mu_S = 0$), $M > 0$ and `IsFullAction` hold unconditionally;
  when $\sigma_A \alpha_2 - \sigma_S \mu_S \le -\sigma_S$, $\dot{x}_2(t) \le 0$ for all $t \ge 0$,
  so $M < 0$ and `IsPartialAction` holds.
- **Table 2 & Section 5 triple junction** (`twoPerson_classification_table`,
  `twoPerson_classification_table_of_margin`, `twoPerson_triple_junction`): complete regime
  partition of $(\alpha_1, \alpha_2) \in [0, 1]^2$, local $\varepsilon$-neighborhood coexistence of
  all three regimes at the corner $\sigma_A \alpha_1 - \sigma_S \mu_S = \sigma_A \alpha_2 -
  \sigma_S \mu_S = 0$, and non-vacuity witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2601_11804

open Set Filter Topology

namespace TPBParams

private lemma twoPerson_isNoAction_of_both_nonpos (p : TPBParams 2) (s₀ : TPBState 2)
    (h₁_le : p.σA * p.α 0 - p.σS * p.μS ≤ 0)
    (h₂_le : p.σA * p.α 1 - p.σS * p.μS ≤ 0)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ) :
    p.IsNoAction s₀ := by
  have hall : ∀ j : Fin 2, p.σA * p.α j - p.σS * p.μS ≤ 0 := by
    intro j; fin_cases j <;> dsimp only
    · exact h₁_le
    · exact h₂_le
  have hinv : ∀ k : ℕ, ∀ j : Fin 2,
      (p.eventStep s₀ k).2.x j ≤ s₀.x j ∧ (p.eventStep s₀ k).2.y j = 0 := by
    intro k
    induction k with
    | zero =>
      intro j
      have hx_lt : s₀.x j < p.τ := by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [h₃.1]; exact p.hτ_pos
        · exact h₄
      have hy0 : s₀.y j = 0 := by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
        · exact h₃.2.1
        · exact h₃.2.2
      simp [eventStep_zero, hy0, not_le.mpr hx_lt]
    | succ k ih =>
      intro j
      have hγj : p.perceivedControl (p.eventStep s₀ k).2.y j = 0 := by
        rw [perceivedControl_def]
        split_ifs with hn
        · rfl
        · simp [fun l ↦ (ih l).2]
      have hδ_pos : 0 < p.nextStepDelta (p.eventStep s₀ k).2 :=
        p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k)
      have hflow_le : p.freeFlowX (p.eventStep s₀ k).2
          (p.nextStepDelta (p.eventStep s₀ k).2) j ≤ (p.eventStep s₀ k).2.x j := by
        rw [p.freeFlowX_of_perceivedControl_zero _ j hγj]
        have hA : p.autonomousRate j ≤ 0 := by
          rw [autonomousRate_def]
          exact mul_nonpos_of_nonpos_of_nonneg (hall j) (mul_nonneg p.hσC p.hμC)
        have harg : p.autonomousRate j * p.nextStepDelta (p.eventStep s₀ k).2 +
            Real.artanh ((p.eventStep s₀ k).2.x j) ≤
            Real.artanh ((p.eventStep s₀ k).2.x j) := by
          nlinarith
        have hmono := Real.tanh_strictMono.monotone harg
        rwa [Real.tanh_artanh (mem_Ioo.mpr
          ⟨(p.eventStep s₀ k).2.hx_gt j, (p.eventStep s₀ k).2.hx_lt j⟩)] at hmono
      have hx_lt : (p.eventStep s₀ k).2.x j < p.τ := by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
        · linarith [(ih 0).1, h₃.1, p.hτ_pos]
        · linarith [(ih 1).1, h₄]
      rw [p.eventStep_succ s₀ k]
      dsimp only
      rw [resetState_x, resetState_y, freeFlowState_x, freeFlowState_y]
      split_ifs with hge
      · linarith [p.hτ_pos]
      · exact ⟨le_trans hflow_le (ih j).1, by simp [freeFlowY_def, (ih j).2]⟩
  intro i
  refine p.neverActs_of_autonomousRate_nonpos_of_zero_nudge s₀ i ?_ (hall i) (fun k ↦ ?_)
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [h₃.1]; exact p.hτ_pos
    · exact h₄
  · rw [perceivedControl_def]
    split_ifs with hn
    · rfl
    · simp [fun l ↦ (hinv k l).2]

private lemma twoPersonPhase_antitone_of_nonpos_at_zero (p : TPBParams 2) (hr : 0 < p.r)
    (h₂_nudge : p.σA * p.α 1 + p.σS * (1 - p.μS) ≤ 0) {a b : ℝ} (ha : 0 ≤ a) :
    AntitoneOn (fun v ↦ p.twoPersonPhase v 0) (Icc a b) := by
  have hcont : Continuous (fun v ↦ p.twoPersonPhase v 0) := by
    rw [funext (fun v ↦ p.twoPersonPhase_def v 0)]; fun_prop
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont.continuousOn
    (fun s _ ↦ (p.hasDerivAt_twoPersonPhase hr 0 s).hasDerivWithinAt.mono interior_subset)
    (fun s hs ↦ ?_)
  have hexp_le : Real.exp (-p.r * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [(interior_subset hs).1, ha, p.hr])
  have ha1 : p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS) ≤ 0 := by nlinarith [p.hσS]
  have ha2 : 0 ≤ p.σC * (Real.exp (-p.r * s) + p.μC) :=
    mul_nonneg p.hσC (by linarith [Real.exp_nonneg (-p.r * s), p.hμC])
  exact mul_nonpos_of_nonpos_of_nonneg ha1 ha2

private lemma twoPersonPhase_pos_of_Ioc (p : TPBParams 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (hM : 0 < p.twoPersonInvariant) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ p.twoPersonPeriod) :
    0 < p.twoPersonPhase δ 0 := by
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
  have hphase_T_eq : p.twoPersonPhase p.twoPersonPeriod 0 = p.twoPersonInvariant := by
    simp only [twoPersonPhase_def, twoPersonInvariant_def, twoPersonD_def, Real.artanh_zero]
    ring
  have hcont : Continuous (fun v ↦ p.twoPersonPhase v 0) := by
    rw [funext (fun v ↦ p.twoPersonPhase_def v 0)]; fun_prop
  have h0_eq : p.twoPersonPhase 0 0 = 0 := by
    simp [twoPersonPhase_def, twoPersonD_def, Real.artanh_zero]
  by_cases h₂_nonneg : 0 ≤ p.σA * p.α 1 - p.σS * p.μS
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ) hcont.continuousOn
      (fun s _ ↦ (p.hasDerivAt_twoPersonPhase hr 0 s).hasDerivWithinAt.mono interior_subset)
      (fun s _ ↦ by
        have hf1 : 0 ≤ p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS) := by
          nlinarith [Real.exp_nonneg (-p.r * s), p.hσS]
        have hf2 : 0 ≤ p.σC * (Real.exp (-p.r * s) + p.μC) :=
          mul_nonneg p.hσC (by linarith [Real.exp_nonneg (-p.r * s), p.hμC])
        exact mul_nonneg hf1 hf2)
    have hd0_pos : 0 < (p.σA * p.α 1 + p.σS * (Real.exp (-p.r * 0) - p.μS)) *
        (p.σC * (Real.exp (-p.r * 0) + p.μC)) := by
      have hf1 : 0 < p.σA * p.α 1 + p.σS * (Real.exp (-p.r * 0) - p.μS) := by
        simp only [mul_zero, Real.exp_zero]
        by_contra hle; push Not at hle
        have hant :=
          p.twoPersonPhase_antitone_of_nonpos_at_zero hr (b := p.twoPersonPeriod) hle le_rfl
        have hle_T := hant (left_mem_Icc.mpr (le_of_lt hT_pos))
          (right_mem_Icc.mpr (le_of_lt hT_pos)) (le_of_lt hT_pos)
        linarith
      have hf2 : 0 < p.σC * (Real.exp (-p.r * 0) + p.μC) :=
        mul_pos hσC (by simp; linarith [p.hμC])
      exact mul_pos hf1 hf2
    obtain ⟨δ', hδ'_pos, hδ'⟩ := exists_gt_of_eq_of_hasDerivAt_gt h0_eq
      (p.hasDerivAt_twoPersonPhase hr 0 0) (hasDerivAt_const 0 (0 : ℝ)) hd0_pos
    set u := min (δ / 2) (δ' / 2)
    have hu_pos : 0 < u := lt_min (half_pos hδ_pos) (half_pos hδ'_pos)
    have hu_lt_δ : u < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hu_lt_δ' : u < δ' := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ'_pos)
    have hu_gt : 0 < p.twoPersonPhase u 0 := hδ' u ⟨hu_pos, by linarith⟩
    have hge2 := hmono ⟨le_of_lt hu_pos, le_of_lt hu_lt_δ⟩
      (right_mem_Icc.mpr (le_of_lt hδ_pos)) (le_of_lt hu_lt_δ)
    linarith
  · push Not at h₂_nonneg
    have h₂_pos_nudge : 0 < p.σA * p.α 1 + p.σS * (1 - p.μS) := by
      by_contra hle; push Not at hle
      have hanti :=
        p.twoPersonPhase_antitone_of_nonpos_at_zero hr (b := p.twoPersonPeriod) hle le_rfl
      have hle_M := hanti (left_mem_Icc.mpr (le_of_lt hT_pos))
        (right_mem_Icc.mpr (le_of_lt hT_pos)) (le_of_lt hT_pos)
      dsimp only at hle_M
      rw [h0_eq, hphase_T_eq] at hle_M
      linarith
    obtain ⟨_, hroot, _⟩ := p.twoPersonCriticalTime_spec hr h₂_nonneg h₂_pos_nudge
    have hσS_pos : 0 < p.σS := by
      by_contra h0; push Not at h0
      have h0' : p.σS = 0 := le_antisymm h0 p.hσS
      rw [h0'] at h₂_nonneg h₂_pos_nudge; linarith
    have hexp_tc : Real.exp (-p.r * p.twoPersonCriticalTime) =
        p.μS - p.σA * p.α 1 / p.σS := by
      field_simp [ne_of_gt hσS_pos] at hroot ⊢; linarith
    by_cases hle_tc : δ ≤ p.twoPersonCriticalTime
    · have hd0_pos : 0 < (p.σA * p.α 1 + p.σS * (Real.exp (-p.r * 0) - p.μS)) *
          (p.σC * (Real.exp (-p.r * 0) + p.μC)) := by
        have hf1 : 0 < p.σA * p.α 1 + p.σS * (Real.exp (-p.r * 0) - p.μS) := by simp; linarith
        have hf2 : 0 < p.σC * (Real.exp (-p.r * 0) + p.μC) :=
          mul_pos hσC (by simp; linarith [p.hμC])
        exact mul_pos hf1 hf2
      obtain ⟨δ', hδ'_pos, hδ'⟩ := exists_gt_of_eq_of_hasDerivAt_gt h0_eq
        (p.hasDerivAt_twoPersonPhase hr 0 0) (hasDerivAt_const 0 (0 : ℝ)) hd0_pos
      set u := min (δ / 2) (δ' / 2)
      have hu_pos : 0 < u := lt_min (half_pos hδ_pos) (half_pos hδ'_pos)
      have hu_lt_δ : u < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have hu_lt_δ' : u < δ' := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ'_pos)
      have hu_gt : 0 < p.twoPersonPhase u 0 := hδ' u ⟨hu_pos, by linarith⟩
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u δ) hcont.continuousOn
        (fun s _ ↦ (p.hasDerivAt_twoPersonPhase hr 0 s).hasDerivWithinAt.mono interior_subset)
        (fun s hs ↦ by
          have hexp_ge : p.μS - p.σA * p.α 1 / p.σS ≤ Real.exp (-p.r * s) := by
            rw [← hexp_tc, Real.exp_le_exp]
            nlinarith [(interior_subset hs).2, hle_tc, p.hr]
          have hf1 : 0 ≤ p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS) := by
            have hsub : -(p.σA * p.α 1 / p.σS) ≤ Real.exp (-p.r * s) - p.μS := by linarith
            have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hσS_pos)
            rw [mul_neg, mul_div_cancel₀ _ (ne_of_gt hσS_pos)] at hmul
            linarith
          have hf2 : 0 ≤ p.σC * (Real.exp (-p.r * s) + p.μC) :=
            mul_nonneg p.hσC (by linarith [Real.exp_nonneg (-p.r * s), p.hμC])
          exact mul_nonneg hf1 hf2)
      have hge := hmono (left_mem_Icc.mpr (le_of_lt hu_lt_δ))
        (right_mem_Icc.mpr (le_of_lt hu_lt_δ)) (le_of_lt hu_lt_δ)
      linarith
    · push Not at hle_tc
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc δ p.twoPersonPeriod)
        hcont.continuousOn
        (fun s _ ↦ (p.hasDerivAt_twoPersonPhase hr 0 s).hasDerivWithinAt.mono interior_subset)
        (fun s hs ↦ by
          have hexp_le : Real.exp (-p.r * s) ≤ p.μS - p.σA * p.α 1 / p.σS := by
            rw [← hexp_tc, Real.exp_le_exp]
            nlinarith [(interior_subset hs).1, hle_tc, p.hr]
          have hf1 : p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS) ≤ 0 := by
            have hsub : Real.exp (-p.r * s) - p.μS ≤ -(p.σA * p.α 1 / p.σS) := by linarith
            have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hσS_pos)
            rw [mul_neg, mul_div_cancel₀ _ (ne_of_gt hσS_pos)] at hmul
            linarith
          have hf2 : 0 ≤ p.σC * (Real.exp (-p.r * s) + p.μC) :=
            mul_nonneg p.hσC (by linarith [Real.exp_nonneg (-p.r * s), p.hμC])
          exact mul_nonpos_of_nonpos_of_nonneg hf1 hf2)
      have hge := hanti (left_mem_Icc.mpr hδ_le) (right_mem_Icc.mpr hδ_le) hδ_le
      dsimp only at hge
      rw [hphase_T_eq] at hge
      linarith

private lemma twoPersonPhase_ge_min_endpoints (p : TPBParams 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS) (hM : 0 < p.twoPersonInvariant)
    {T' δ : ℝ} (hT'_pos : 0 < T') (hδ_ge : T' ≤ δ) (hδ_le : δ ≤ p.twoPersonPeriod) :
    min (p.twoPersonPhase T' 0) (p.twoPersonPhase p.twoPersonPeriod 0) ≤ p.twoPersonPhase δ 0 := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le hT'_pos hδ_ge
  have hcont : Continuous (fun v ↦ p.twoPersonPhase v 0) := by
    rw [funext (fun v ↦ p.twoPersonPhase_def v 0)]; fun_prop
  by_cases h₂_nonneg : 0 ≤ p.σA * p.α 1 - p.σS * p.μS
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T' δ) hcont.continuousOn
      (fun s _ ↦ (p.hasDerivAt_twoPersonPhase hr 0 s).hasDerivWithinAt.mono interior_subset)
      (fun s _ ↦ by
        have hf1 : 0 ≤ p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS) := by
          nlinarith [Real.exp_nonneg (-p.r * s), p.hσS]
        have hf2 : 0 ≤ p.σC * (Real.exp (-p.r * s) + p.μC) :=
          mul_nonneg p.hσC (by linarith [Real.exp_nonneg (-p.r * s), p.hμC])
        exact mul_nonneg hf1 hf2)
    have hge := hmono (left_mem_Icc.mpr hδ_ge) (right_mem_Icc.mpr hδ_ge) hδ_ge
    exact le_trans (min_le_left _ _) hge
  · push Not at h₂_nonneg
    have h₂_pos_nudge : 0 < p.σA * p.α 1 + p.σS * (1 - p.μS) := by
      have hpos := p.twoPersonPhase_pos_of_Ioc hr hσC hμC h₁ hM hδ_pos hδ_le
      by_contra hle; push Not at hle
      have hanti := p.twoPersonPhase_antitone_of_nonpos_at_zero hr (b := δ) hle le_rfl
      have hle_0 := hanti (left_mem_Icc.mpr (le_of_lt hδ_pos))
        (right_mem_Icc.mpr (le_of_lt hδ_pos)) (le_of_lt hδ_pos)
      have h0_eq : p.twoPersonPhase 0 0 = 0 := by
        simp [twoPersonPhase_def, twoPersonD_def, Real.artanh_zero]
      linarith
    have hσS_pos : 0 < p.σS := by
      by_contra h0; push Not at h0
      have h0' : p.σS = 0 := le_antisymm h0 p.hσS
      rw [h0'] at h₂_nonneg h₂_pos_nudge; linarith
    have hexp_tc : Real.exp (-p.r * p.twoPersonCriticalTime) =
        p.μS - p.σA * p.α 1 / p.σS := by
      have hroot := (p.twoPersonCriticalTime_spec hr h₂_nonneg h₂_pos_nudge).2.1
      field_simp [ne_of_gt hσS_pos] at hroot ⊢; linarith
    by_cases hδ_le_tc : δ ≤ p.twoPersonCriticalTime
    · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T' δ) hcont.continuousOn
        (fun s _ ↦ (p.hasDerivAt_twoPersonPhase hr 0 s).hasDerivWithinAt.mono interior_subset)
        (fun s hs ↦ by
          have hexp_ge : p.μS - p.σA * p.α 1 / p.σS ≤ Real.exp (-p.r * s) := by
            rw [← hexp_tc, Real.exp_le_exp]
            nlinarith [(interior_subset hs).2, hδ_le_tc, p.hr]
          have hf1 : 0 ≤ p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS) := by
            have hsub : -(p.σA * p.α 1 / p.σS) ≤ Real.exp (-p.r * s) - p.μS := by linarith
            have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hσS_pos)
            rw [mul_neg, mul_div_cancel₀ _ (ne_of_gt hσS_pos)] at hmul
            linarith
          have hf2 : 0 ≤ p.σC * (Real.exp (-p.r * s) + p.μC) :=
            mul_nonneg p.hσC (by linarith [Real.exp_nonneg (-p.r * s), p.hμC])
          exact mul_nonneg hf1 hf2)
      have hge := hmono (left_mem_Icc.mpr hδ_ge) (right_mem_Icc.mpr hδ_ge) hδ_ge
      exact le_trans (min_le_left _ _) hge
    · push Not at hδ_le_tc
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc δ p.twoPersonPeriod)
        hcont.continuousOn
        (fun s _ ↦ (p.hasDerivAt_twoPersonPhase hr 0 s).hasDerivWithinAt.mono interior_subset)
        (fun s hs ↦ by
          have hexp_le : Real.exp (-p.r * s) ≤ p.μS - p.σA * p.α 1 / p.σS := by
            rw [← hexp_tc, Real.exp_le_exp]
            nlinarith [(interior_subset hs).1, hδ_le_tc, p.hr]
          have hf1 : p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS) ≤ 0 := by
            have hsub : Real.exp (-p.r * s) - p.μS ≤ -(p.σA * p.α 1 / p.σS) := by linarith
            have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hσS_pos)
            rw [mul_neg, mul_div_cancel₀ _ (ne_of_gt hσS_pos)] at hmul
            linarith
          have hf2 : 0 ≤ p.σC * (Real.exp (-p.r * s) + p.μC) :=
            mul_nonneg p.hσC (by linarith [Real.exp_nonneg (-p.r * s), p.hμC])
          exact mul_nonpos_of_nonpos_of_nonneg hf1 hf2)
      have hge := hanti (left_mem_Icc.mpr hδ_le) (right_mem_Icc.mpr hδ_le) hδ_le
      exact le_trans (min_le_right _ _) hge

/-- **Theorem 3** (`thm:FullAction`): under $(h_1)$ (and in particular $(h_1)$–$(h_3)$),
$r > 0, \sigma_C > 0, \mu_C > 0$, and $M > 0$, individual 2 acts countably infinitely often from
any initial state `s₀`, establishing the full action state (`p.IsFullAction s₀`). -/
theorem twoPerson_fullAction_of_invariant_pos (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (hM : 0 < p.twoPersonInvariant) :
    p.ActsInfinitelyOften s₀ 1 ∧ p.IsFullAction s₀ := by
  have hinf0 : p.ActsInfinitelyOften s₀ 0 :=
    p.actsInfinitelyOften_of_autonomousRate_pos s₀ 0 h₁ hσC hμC
  have hinf1 : p.ActsInfinitelyOften s₀ 1 := by
    rw [p.actsInfinitelyOften_iff_infinite_steps]
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    set k₀ := N + 1
    have hno : ∀ k : ℕ, k₀ ≤ k → ¬p.ActsAtStep s₀ 1 k := by
      intro k hk hact
      have hle : k ≤ N := hN hact
      omega
    obtain ⟨t_m₀, ht_m₀, m₀, hm₀_ge, hact0_m₀⟩ :=
      hinf0 (p.eventStep s₀ (k₀ + 1)).1
        ((p.eventStep_time_strictMono s₀).monotone (Nat.zero_le (k₀ + 1)))
    have hm₀_ge_k₀ : k₀ ≤ m₀ := by
      by_contra hlt; push Not at hlt
      have hlt_time := p.eventStep_time_strictMono s₀ (by omega : m₀ + 1 < k₀ + 1)
      rw [← hm₀_ge] at ht_m₀
      have hle_m₀ : (p.eventStep s₀ (k₀ + 1)).1 ≤ (p.eventStep s₀ (m₀ + 1)).1 := ht_m₀
      linarith
    have hex_next : ∀ m : ℕ, m₀ ≤ m → p.ActsAtStep s₀ 0 m →
        ∃ m' : ℕ, m < m' ∧ p.ActsAtStep s₀ 0 m' ∧
          ∀ j : ℕ, m < j → j < m' → ¬p.ActsAtStep s₀ 0 j := by
      intro m hm hact_m
      have hpred : ∃ n : ℕ, m < n ∧ p.ActsAtStep s₀ 0 n := by
        obtain ⟨t_n, ht_n, n, hn_ge, hact_n⟩ := hinf0 (p.eventStep s₀ (m + 2)).1
          ((p.eventStep_time_strictMono s₀).monotone (Nat.zero_le (m + 2)))
        refine ⟨n, ?_, hact_n⟩
        by_contra hle; push Not at hle
        have hlt_time := p.eventStep_time_strictMono s₀ (by omega : n + 1 < m + 2)
        rw [← hn_ge] at ht_n
        have hle_n : (p.eventStep s₀ (m + 2)).1 ≤ (p.eventStep s₀ (n + 1)).1 := ht_n
        linarith
      classical
      exact ⟨Nat.find hpred, (Nat.find_spec hpred).1, (Nat.find_spec hpred).2,
        fun j hmj hjm' hact_j ↦ Nat.find_min hpred hjm' ⟨hmj, hact_j⟩⟩
    set T' := p.minInterActionTime 0
    have hT'_pos : 0 < T' := p.minInterActionTime_pos 0 h₁ hσC
    set η := min (p.twoPersonPhase T' 0) (p.twoPersonPhase p.twoPersonPeriod 0)
    have hphase_T_eq : p.twoPersonPhase p.twoPersonPeriod 0 = p.twoPersonInvariant := by
      simp only [twoPersonPhase_def, twoPersonInvariant_def, twoPersonD_def, Real.artanh_zero]
      ring
    have hη_pos : 0 < η := by
      refine lt_min (p.twoPersonPhase_pos_of_Ioc hr hσC hμC h₁ hM hT'_pos ?_)
        (by rwa [hphase_T_eq])
      obtain ⟨m₁, hm₁_gt, hact0_m₁, hno_mid⟩ := hex_next m₀ le_rfl hact0_m₀
      have hge_T' : T' ≤ (p.eventStep s₀ (m₁ + 1)).1 - (p.eventStep s₀ (m₀ + 1)).1 :=
        p.interActionTime_ge_minBound s₀ 0 h₁ hσC hm₁_gt hact0_m₀ hact0_m₁
      have hx0_m₀1 : (p.eventStep s₀ (m₀ + 1)).2.x 0 = 0 := by
        rw [p.eventStep_succ]; simp [show p.τ ≤
          p.freeFlowX (p.eventStep s₀ m₀).2 (p.nextStepDelta (p.eventStep s₀ m₀).2) 0 from hact0_m₀]
      obtain ⟨t, _, ht_le, k_rel, ht_eq, hact_rel⟩ :=
        p.firstActionTime_le_autonomousPeriod (p.eventStep s₀ (m₀ + 1)).2 0 hx0_m₀1 h₁ hσC hμC
      have hact_tot : p.ActsAtStep s₀ 0 ((m₀ + 1) + k_rel) :=
        (p.actsAtStep_shift s₀ 0 (m₀ + 1) k_rel).mpr hact_rel
      have hm₁_le : m₁ ≤ (m₀ + 1) + k_rel := by
        by_contra hlt; push Not at hlt
        exact hno_mid ((m₀ + 1) + k_rel) (by omega) hlt hact_tot
      have htime_le := (p.eventStep_time_strictMono s₀).monotone
        (by omega : m₁ + 1 ≤ (m₀ + 1) + (k_rel + 1))
      rw [(p.eventStep_shift s₀ (m₀ + 1) (k_rel + 1)).1, ht_eq] at htime_le
      rw [twoPersonPeriod_def]
      linarith
    have hgrow_seq : ∀ q : ℕ, ∃ a : ℕ, m₀ ≤ a ∧ p.ActsAtStep s₀ 0 a ∧
        Real.artanh ((p.eventStep s₀ (m₀ + 1)).2.x 1) + (q : ℝ) * η ≤
          Real.artanh ((p.eventStep s₀ (a + 1)).2.x 1) := by
      intro q
      induction q with
      | zero => exact ⟨m₀, le_rfl, hact0_m₀, by simp⟩
      | succ q ih =>
        obtain ⟨a, ha_ge, hact_a, hgrow_a⟩ := ih
        obtain ⟨b, hab, hact_b, hno_ab⟩ := hex_next a ha_ge hact_a
        have hδ_ge : T' ≤ (p.eventStep s₀ (b + 1)).1 - (p.eventStep s₀ (a + 1)).1 :=
          p.interActionTime_ge_minBound s₀ 0 h₁ hσC hab hact_a hact_b
        have hy0_a1 : (p.eventStep s₀ (a + 1)).2.y 0 = 1 := by
          rw [p.eventStep_succ]; simp [show p.τ ≤
            p.freeFlowX (p.eventStep s₀ a).2 (p.nextStepDelta (p.eventStep s₀ a).2) 0 from hact_a]
        have hx0_a1 : (p.eventStep s₀ (a + 1)).2.x 0 = 0 := by
          rw [p.eventStep_succ]; simp [show p.τ ≤
            p.freeFlowX (p.eventStep s₀ a).2 (p.nextStepDelta (p.eventStep s₀ a).2) 0 from hact_a]
        obtain ⟨t, _, ht_le, k_rel, ht_eq, hact_rel⟩ :=
          p.firstActionTime_le_autonomousPeriod (p.eventStep s₀ (a + 1)).2 0 hx0_a1 h₁ hσC hμC
        have hact_tot : p.ActsAtStep s₀ 0 ((a + 1) + k_rel) :=
          (p.actsAtStep_shift s₀ 0 (a + 1) k_rel).mpr hact_rel
        have hb_le : b ≤ (a + 1) + k_rel := by
          by_contra hlt; push Not at hlt
          exact hno_ab ((a + 1) + k_rel) (by omega) hlt hact_tot
        have htime_le := (p.eventStep_time_strictMono s₀).monotone
          (by omega : b + 1 ≤ (a + 1) + (k_rel + 1))
        rw [(p.eventStep_shift s₀ (a + 1) (k_rel + 1)).1, ht_eq] at htime_le
        have hδ_le : (p.eventStep s₀ (b + 1)).1 - (p.eventStep s₀ (a + 1)).1 ≤
            p.twoPersonPeriod := by
          rw [twoPersonPeriod_def]; linarith
        have hflow_ab : ∀ d : ℕ, a + 1 + d ≤ b →
            (∀ j : Fin 2, (p.eventStep s₀ (a + 1 + d)).2.x j =
              p.freeFlowX (p.eventStep s₀ (a + 1)).2
                ((p.eventStep s₀ (a + 1 + d)).1 - (p.eventStep s₀ (a + 1)).1) j) ∧
            (∀ j : Fin 2, (p.eventStep s₀ (a + 1 + d)).2.y j =
              p.freeFlowY (p.eventStep s₀ (a + 1)).2
                ((p.eventStep s₀ (a + 1 + d)).1 - (p.eventStep s₀ (a + 1)).1) j) := by
          intro d hd
          induction d with
          | zero =>
            refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
            · simp only [Nat.add_zero, sub_self, freeFlowX_zero]
            · simp only [Nat.add_zero, sub_self, freeFlowY_def, mul_zero, Real.exp_zero, mul_one]
          | succ d ihd =>
            obtain ⟨ihx, ihy⟩ := ihd (by omega)
            set idx := a + 1 + d
            have hidx_gt_a : a < idx := by omega
            have hidx_lt_b : idx < b := by omega
            have hidx_ge_k₀ : k₀ ≤ idx := le_trans hm₀_ge_k₀ (le_trans ha_ge (le_of_lt hidx_gt_a))
            have hno0_idx : ¬p.τ ≤
                p.freeFlowX (p.eventStep s₀ idx).2 (p.nextStepDelta (p.eventStep s₀ idx).2) 0 :=
              hno_ab idx hidx_gt_a hidx_lt_b
            have hno1_idx : ¬p.τ ≤
                p.freeFlowX (p.eventStep s₀ idx).2 (p.nextStepDelta (p.eventStep s₀ idx).2) 1 :=
              hno idx hidx_ge_k₀
            have hidx_succ : a + 1 + (d + 1) = idx + 1 := by omega
            set δ₁ := (p.eventStep s₀ idx).1 - (p.eventStep s₀ (a + 1)).1
            set δ₂ := p.nextStepDelta (p.eventStep s₀ idx).2
            have hδ₁_nonneg : 0 ≤ δ₁ :=
              sub_nonneg.mpr ((p.eventStep_time_strictMono s₀).monotone (by omega : a + 1 ≤ idx))
            have ht_succ : (p.eventStep s₀ (idx + 1)).1 - (p.eventStep s₀ (a + 1)).1 =
                δ₁ + δ₂ := by
              rw [p.eventStep_succ s₀ idx]; dsimp only [δ₁, δ₂]; ring
            refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
            · rw [hidx_succ, ht_succ, p.eventStep_succ s₀ idx]
              have hxj : (resetState p (p.freeFlowState (p.eventStep s₀ idx).2
                  (le_of_lt (p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ idx))))).x j =
                  p.freeFlowX (p.eventStep s₀ idx).2 δ₂ j := by
                fin_cases j <;> simp [hno0_idx, hno1_idx, δ₂]
              rw [hxj, p.freeFlowX_add (p.eventStep s₀ (a + 1)).2 hδ₁_nonneg δ₂ j]
              have hy_eq : (p.eventStep s₀ idx).2.y = p.freeFlowY (p.eventStep s₀ (a + 1)).2 δ₁ :=
                funext ihy
              simp only [freeFlowX_def, freePhase_def, freeFlowState_x, freeFlowState_y, ihx, hy_eq]
            · rw [hidx_succ, ht_succ, p.eventStep_succ s₀ idx]
              have hyj : (resetState p (p.freeFlowState (p.eventStep s₀ idx).2
                  (le_of_lt (p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ idx))))).y j =
                  p.freeFlowY (p.eventStep s₀ idx).2 δ₂ j := by
                fin_cases j <;> simp [hno0_idx, hno1_idx, δ₂]
              rw [hyj, p.freeFlowY_add (p.eventStep s₀ (a + 1)).2 hδ₁_nonneg δ₂]
              simp only [freeFlowY_def, freeFlowState_y, ihy]
        set δ := (p.eventStep s₀ (b + 1)).1 - (p.eventStep s₀ (a + 1)).1
        have hx1_b1 : (p.eventStep s₀ (b + 1)).2.x 1 =
            p.freeFlowX (p.eventStep s₀ (a + 1)).2 δ 1 := by
          have hb_no1 : ¬p.τ ≤
              p.freeFlowX (p.eventStep s₀ b).2 (p.nextStepDelta (p.eventStep s₀ b).2) 1 :=
            hno b (le_trans hm₀_ge_k₀ (le_trans ha_ge (le_of_lt hab)))
          rw [p.eventStep_succ s₀ b]
          simp only [resetState_x, freeFlowState_x, hb_no1, ↓reduceIte]
          obtain ⟨hfbx, hfby⟩ := hflow_ab (b - (a + 1)) (by omega)
          have hba_eq : a + 1 + (b - (a + 1)) = b := by omega
          have hbx : ∀ j : Fin 2, (p.eventStep s₀ b).2.x j =
              p.freeFlowX (p.eventStep s₀ (a + 1)).2
                ((p.eventStep s₀ b).1 - (p.eventStep s₀ (a + 1)).1) j := by
            intro j; simpa [hba_eq] using hfbx j
          have hby : ∀ j : Fin 2, (p.eventStep s₀ b).2.y j =
              p.freeFlowY (p.eventStep s₀ (a + 1)).2
                ((p.eventStep s₀ b).1 - (p.eventStep s₀ (a + 1)).1) j := by
            intro j; simpa [hba_eq] using hfby j
          set δ₁ := (p.eventStep s₀ b).1 - (p.eventStep s₀ (a + 1)).1
          set δ₂ := p.nextStepDelta (p.eventStep s₀ b).2
          have hδ₁_nonneg : 0 ≤ δ₁ :=
            sub_nonneg.mpr ((p.eventStep_time_strictMono s₀).monotone (by omega : a + 1 ≤ b))
          have hδ_eq : δ = δ₁ + δ₂ := by
            dsimp only [δ, δ₁, δ₂]; rw [p.eventStep_succ s₀ b]; ring
          rw [hδ_eq, p.freeFlowX_add (p.eventStep s₀ (a + 1)).2 hδ₁_nonneg δ₂ 1]
          have hy_eq : (p.eventStep s₀ b).2.y = p.freeFlowY (p.eventStep s₀ (a + 1)).2 δ₁ :=
            funext hby
          simp only [freeFlowX_def, freePhase_def, freeFlowState_x, freeFlowState_y, hbx, hy_eq]
        have hstep_b1 : (p.eventStep s₀ (b + 1)).2.x 1 =
            p.twoPersonStepFun δ ((p.eventStep s₀ (a + 1)).2.x 1) := by
          rw [hx1_b1, p.twoPerson_explicitSolution hr (p.eventStep s₀ (a + 1)).2 hy0_a1 δ]
        have hartanh_b1 : Real.artanh ((p.eventStep s₀ (b + 1)).2.x 1) =
            Real.artanh ((p.eventStep s₀ (a + 1)).2.x 1) + p.twoPersonPhase δ 0 := by
          rw [hstep_b1, twoPersonStepFun_def, Real.artanh_tanh]
          simp only [twoPersonPhase_def, twoPersonD_def, Real.artanh_zero]
          ring
        have hphase_ge : η ≤ p.twoPersonPhase δ 0 :=
          p.twoPersonPhase_ge_min_endpoints hr hσC hμC h₁ hM hT'_pos hδ_ge hδ_le
        refine ⟨b, le_trans ha_ge (le_of_lt hab), hact_b, ?_⟩
        push_cast
        linarith
    obtain ⟨q, hq⟩ := exists_nat_gt
      ((Real.artanh p.τ - Real.artanh ((p.eventStep s₀ (m₀ + 1)).2.x 1)) / η)
    rw [div_lt_iff₀ hη_pos] at hq
    obtain ⟨a, _, _, hgrow_a⟩ := hgrow_seq q
    have hartanh_gt : Real.artanh p.τ <
        Real.artanh ((p.eventStep s₀ (a + 1)).2.x 1) := by
      linarith
    have hx_gt_τ : p.τ < (p.eventStep s₀ (a + 1)).2.x 1 := by
      have hlt := Real.tanh_strictMono hartanh_gt
      rw [Real.tanh_artanh (mem_Ioo.mpr ⟨by linarith [p.hτ_pos], p.hτ_lt_one⟩),
        Real.tanh_artanh (mem_Ioo.mpr ⟨(p.eventStep s₀ (a + 1)).2.hx_gt 1,
          (p.eventStep s₀ (a + 1)).2.hx_lt 1⟩)] at hlt
      exact hlt
    have hx_lt_τ := p.eventStep_state_lt_τ s₀ (a + 1) 1
    linarith
  refine ⟨hinf1, fun i ↦ ?_⟩
  fin_cases i <;> dsimp only
  · exact hinf0
  · exact hinf1

/-- **Corollary 6 (`→` direction, `Cor:PartialActionFull`)**: if $r > 0, \sigma_C > 0, \mu_C > 0$,
$\sigma_A \alpha_1 - \sigma_S \mu_S > 0$, and the two-person system is in the partial-action
regime (`p.IsPartialAction s₀`), then necessarily $M \le 0$. -/
theorem twoPerson_invariant_nonpos_of_isPartialAction (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (hpart : p.IsPartialAction s₀) :
    p.twoPersonInvariant ≤ 0 := by
  by_contra hM
  push Not at hM
  exact p.isPartialAction_not_isFullAction s₀ hpart
    (p.twoPerson_fullAction_of_invariant_pos s₀ hr hσC hμC h₁ hM).2

/-- **Corollary 6 (repaired equivalence under subthreshold first period, `Cor:PartialActionFull`)**:
under $(h_1)$–$(h_4)$, $r > 0, \sigma_C > 0, \mu_C > 0$, and the subthreshold condition on $[T,
2T]$,
the system is in the partial-action regime if and only if $M \le 0$. -/
theorem twoPerson_partialAction_iff_invariant_nonpos (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂ : p.σA * p.α 1 - p.σS * p.μS ≤ 0)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hsub_first : ∀ t ∈ Icc 0 p.twoPersonPeriod,
      p.twoPersonStepFun t ((p.eventStep s₀ 1).2.x 1) < p.τ) :
    p.IsPartialAction s₀ ↔ p.twoPersonInvariant ≤ 0 :=
  ⟨p.twoPerson_invariant_nonpos_of_isPartialAction s₀ hr hσC hμC h₁,
   fun hM ↦ (p.twoPerson_partialAction_of_subthreshold s₀ hr hσC hμC h₁ h₂ h₃ h₄ hM
     hsub_first).2⟩

/-- **Corollary 6 (repaired equivalence under sharp algebraic margin, `Cor:PartialActionFull`)**:
under $(h_1)$–$(h_4)$, $r > 0, \sigma_C > 0, \mu_C > 0$, $\sigma_A \alpha_2 - \sigma_S \mu_S < 0$,
$\dot{x}_2(T^+) > 0$, and the sharp algebraic margin condition
$\mathrm{artanh}(s_0.x_2) + A_2 T + \mathrm{twoPersonPhase}\; t_{\mathrm{crit}}\; 0 <
\mathrm{artanh}(\tau)$, the system is in the partial-action regime if and only if $M \le 0$. -/
theorem twoPerson_partialAction_iff_of_margin (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂_neg : p.σA * p.α 1 - p.σS * p.μS < 0)
    (h₂_pos_nudge : 0 < p.σA * p.α 1 + p.σS * (1 - p.μS))
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hmargin : Real.artanh (s₀.x 1) + p.autonomousRate 1 * p.twoPersonPeriod +
      p.twoPersonPhase p.twoPersonCriticalTime 0 < Real.artanh p.τ) :
    p.IsPartialAction s₀ ↔ p.twoPersonInvariant ≤ 0 :=
  ⟨p.twoPerson_invariant_nonpos_of_isPartialAction s₀ hr hσC hμC h₁,
   fun hM ↦ (p.twoPerson_partialAction_of_margin s₀ hr hσC hμC h₁ h₂_neg h₂_pos_nudge
     h₃ h₄ hM hmargin).2⟩

/-! ### Section 4 Extreme Remarks, Table 2 Classification & Section 5 Triple Junction -/

/-- **Section 4 Extreme Remark 1**: when $\sigma_A \alpha_1 - \sigma_S \mu_S > 0$ and
$\sigma_A \alpha_2 - \sigma_S \mu_S = 0$ (so $\dot{x}_2(0) = 0$ under $(h_3)$), we have $M > 0$
automatically whenever $r > 0, \sigma_C > 0, \mu_C > 0, \sigma_S > 0$, hence the system is in the
full action state. -/
theorem twoPerson_fullAction_of_autonomousRate_zero (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂ : p.σA * p.α 1 - p.σS * p.μS = 0)
    (hσS : 0 < p.σS) :
    0 < p.twoPersonInvariant ∧ p.IsFullAction s₀ := by
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
  have hA2 : p.autonomousRate 1 = 0 := by rw [autonomousRate_def, h₂]; ring
  have hB_neg : p.twoPersonB < 0 := by
    rw [twoPersonB_def, h₂]
    have hnum : 0 < p.σS * p.σC * p.μC := mul_pos (mul_pos hσS hσC) hμC
    have hdiv : 0 < p.σS * p.σC * p.μC / p.r := div_pos hnum hr
    have hrew : -(1 / p.r) * (0 * p.σC + p.σS * p.σC * p.μC) = -(p.σS * p.σC * p.μC / p.r) := by
      ring
    linarith
  have hC_neg : p.twoPersonC < 0 := by
    rw [twoPersonC_def]
    have hnum : 0 < p.σS * p.σC := mul_pos hσS hσC
    have h2r : 0 < 2 * p.r := mul_pos two_pos hr
    have hdiv : 0 < p.σS * p.σC / (2 * p.r) := div_pos hnum h2r
    have hrew : -(p.σS * p.σC) / (2 * p.r) = -(p.σS * p.σC / (2 * p.r)) := by ring
    linarith
  have he1 : Real.exp (-p.r * p.twoPersonPeriod) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [hr, hT_pos])
  have he2 : Real.exp (-2 * p.r * p.twoPersonPeriod) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [hr, hT_pos])
  have hM : 0 < p.twoPersonInvariant := by
    rw [twoPersonInvariant_def, hA2, zero_mul, zero_add]
    nlinarith
  exact ⟨hM, (p.twoPerson_fullAction_of_invariant_pos s₀ hr hσC hμC h₁ hM).2⟩

/-- **Section 4 Extreme Remark 2**: when $\sigma_A \alpha_1 - \sigma_S \mu_S > 0$ and
$\sigma_A \alpha_2 - \sigma_S \mu_S \le -\sigma_S$ (clarifying the printed sign in Section 4),
$\dot{x}_2(t) \le 0$ for all $t \ge 0$ regardless of $\gamma_2 \in [0, 1]$, so $M < 0$ and the
system is in the partial action state. -/
theorem twoPerson_partialAction_of_strong_negative_attitude (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂_strong : p.σA * p.α 1 - p.σS * p.μS ≤ -p.σS)
    (hσS : 0 < p.σS)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ) :
    p.twoPersonInvariant < 0 ∧ p.IsPartialAction s₀ := by
  have h₂_neg : p.σA * p.α 1 - p.σS * p.μS < 0 := by linarith
  have h₂_nudge : p.σA * p.α 1 + p.σS * (1 - p.μS) ≤ 0 := by linarith
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
  have hM_neg : p.twoPersonInvariant < 0 := by
    have h0_eq : p.twoPersonPhase 0 0 = 0 := by
      simp [twoPersonPhase_def, twoPersonD_def, Real.artanh_zero]
    have hT_eq : p.twoPersonPhase p.twoPersonPeriod 0 = p.twoPersonInvariant := by
      simp only [twoPersonPhase_def, twoPersonInvariant_def, twoPersonD_def, Real.artanh_zero]
      ring
    have hderiv := p.hasDerivAt_twoPersonPhase hr 0
    have hanti := p.twoPersonPhase_antitone_of_nonpos_at_zero hr (b := p.twoPersonPeriod)
      h₂_nudge le_rfl
    have hlt_0 : deriv (fun v ↦ p.twoPersonPhase v 0) p.twoPersonPeriod < 0 := by
      rw [(hderiv p.twoPersonPeriod).deriv]
      have hexp_lt : Real.exp (-p.r * p.twoPersonPeriod) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [hr, hT_pos])
      have hf1 : p.σA * p.α 1 + p.σS * (Real.exp (-p.r * p.twoPersonPeriod) - p.μS) < 0 := by
        nlinarith
      have hf2 : 0 < p.σC * (Real.exp (-p.r * p.twoPersonPeriod) + p.μC) :=
        mul_pos hσC (by linarith [Real.exp_nonneg (-p.r * p.twoPersonPeriod), p.hμC])
      exact mul_neg_of_neg_of_pos hf1 hf2
    have hle := hanti (left_mem_Icc.mpr (le_of_lt hT_pos))
      (right_mem_Icc.mpr (le_of_lt hT_pos)) (le_of_lt hT_pos)
    dsimp only at hle
    rw [h0_eq, hT_eq] at hle
    have hne : p.twoPersonInvariant ≠ 0 := by
      intro h0
      have hconst : ∀ s ∈ Icc 0 p.twoPersonPeriod, p.twoPersonPhase s 0 = 0 := by
        intro s hs
        have h1 := hanti (left_mem_Icc.mpr (le_of_lt hT_pos)) hs hs.1
        have h2 := hanti hs (right_mem_Icc.mpr (le_of_lt hT_pos)) hs.2
        dsimp only at h1 h2
        rw [h0_eq] at h1
        rw [hT_eq, h0] at h2
        linarith
      have hderiv_zero : HasDerivWithinAt (fun v ↦ p.twoPersonPhase v 0) 0
          (Icc 0 p.twoPersonPeriod) p.twoPersonPeriod := by
        refine (hasDerivWithinAt_const p.twoPersonPeriod (Icc 0 p.twoPersonPeriod) (0 : ℝ)).congr
          hconst (hconst p.twoPersonPeriod (right_mem_Icc.mpr (le_of_lt hT_pos)))
      have hu := uniqueDiffOn_Icc hT_pos p.twoPersonPeriod
        (right_mem_Icc.mpr (le_of_lt hT_pos))
      have heq := congrArg (fun f ↦ f 1)
        (hu.eq hderiv_zero (hderiv p.twoPersonPeriod).hasDerivWithinAt)
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at heq
      rw [(hderiv p.twoPersonPeriod).deriv] at hlt_0
      linarith
    exact lt_of_le_of_ne hle hne
  exact ⟨hM_neg, (p.twoPerson_partialAction_of_nonpos_nudge_rate s₀ hr hσC hμC h₁
    (le_of_lt h₂_neg) h₂_nudge h₃ h₄ (le_of_lt hM_neg)).2⟩

/-- **Table 2 (`tab:Classification`) & Section 5 Parameter-Space Partition**: complete
classification of two-person trajectories for $\alpha_1 \ge \alpha_2$, $r > 0, \sigma_C > 0,
\mu_C > 0, \sigma_S > 0$, and initial states satisfying $(h_3)$–$(h_4)$ and the subthreshold
condition when $\dot{x}_2(T^+) > 0$ and $M \le 0$. -/
theorem twoPerson_classification_table (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (hα_ord : p.α 1 ≤ p.α 0)
    (hσS : 0 < p.σS)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hsub : 0 < p.σA * p.α 0 - p.σS * p.μS →
      p.σA * p.α 1 - p.σS * p.μS < 0 →
      p.twoPersonInvariant ≤ 0 →
      ∀ t ∈ Icc 0 p.twoPersonPeriod,
        p.twoPersonStepFun t ((p.eventStep s₀ 1).2.x 1) < p.τ) :
    (p.σA * p.α 0 - p.σS * p.μS ≤ 0 → p.IsNoAction s₀) ∧
    (0 < p.σA * p.α 0 - p.σS * p.μS → 0 ≤ p.σA * p.α 1 - p.σS * p.μS → p.IsFullAction s₀) ∧
    (0 < p.σA * p.α 0 - p.σS * p.μS → p.σA * p.α 1 - p.σS * p.μS < 0 →
      0 < p.twoPersonInvariant → p.IsFullAction s₀) ∧
    (0 < p.σA * p.α 0 - p.σS * p.μS → p.σA * p.α 1 - p.σS * p.μS < 0 →
      p.twoPersonInvariant ≤ 0 → p.IsPartialAction s₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h₁_le
    exact p.twoPerson_isNoAction_of_both_nonpos s₀ h₁_le (by nlinarith [p.hσA]) h₃ h₄
  · intro h₁ h₂_ge
    rcases lt_or_eq_of_le h₂_ge with h₂_pos | h₂_eq
    · refine p.isFullAction_of_all_autonomousRate_pos s₀ hσC hμC (fun i ↦ ?_)
      fin_cases i <;> dsimp only
      · exact h₁
      · exact h₂_pos
    · exact (p.twoPerson_fullAction_of_autonomousRate_zero s₀ hr hσC hμC h₁ h₂_eq.symm hσS).2
  · intro h₁ _ hM
    exact (p.twoPerson_fullAction_of_invariant_pos s₀ hr hσC hμC h₁ hM).2
  · intro h₁ h₂_neg hM
    exact (p.twoPerson_partialAction_of_subthreshold s₀ hr hσC hμC h₁ (le_of_lt h₂_neg) h₃ h₄ hM
      (hsub h₁ h₂_neg hM)).2

/-- **Table 2 (`tab:Classification`, algebraic-margin form)**: companion to
`twoPerson_classification_table` replacing the trajectory subthreshold hypothesis with the explicit
algebraic disjunction $\sigma_A \alpha_2 + \sigma_S(1 - \mu_S) \le 0$ or
$\mathrm{artanh}(s_0.x_2) + A_2 T + \mathrm{twoPersonPhase}\; t_{\mathrm{crit}}\; 0 <
\mathrm{artanh}(\tau)$. -/
theorem twoPerson_classification_table_of_margin (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (hα_ord : p.α 1 ≤ p.α 0)
    (hσS : 0 < p.σS)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hmargin : 0 < p.σA * p.α 0 - p.σS * p.μS →
      p.σA * p.α 1 - p.σS * p.μS < 0 →
      p.twoPersonInvariant ≤ 0 →
      p.σA * p.α 1 + p.σS * (1 - p.μS) ≤ 0 ∨
        Real.artanh (s₀.x 1) + p.autonomousRate 1 * p.twoPersonPeriod +
          p.twoPersonPhase p.twoPersonCriticalTime 0 < Real.artanh p.τ) :
    (p.σA * p.α 0 - p.σS * p.μS ≤ 0 → p.IsNoAction s₀) ∧
    (0 < p.σA * p.α 0 - p.σS * p.μS → 0 ≤ p.σA * p.α 1 - p.σS * p.μS → p.IsFullAction s₀) ∧
    (0 < p.σA * p.α 0 - p.σS * p.μS → p.σA * p.α 1 - p.σS * p.μS < 0 →
      0 < p.twoPersonInvariant → p.IsFullAction s₀) ∧
    (0 < p.σA * p.α 0 - p.σS * p.μS → p.σA * p.α 1 - p.σS * p.μS < 0 →
      p.twoPersonInvariant ≤ 0 → p.IsPartialAction s₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h₁_le
    exact p.twoPerson_isNoAction_of_both_nonpos s₀ h₁_le (by nlinarith [p.hσA]) h₃ h₄
  · intro h₁ h₂_ge
    rcases lt_or_eq_of_le h₂_ge with h₂_pos | h₂_eq
    · refine p.isFullAction_of_all_autonomousRate_pos s₀ hσC hμC (fun i ↦ ?_)
      fin_cases i <;> dsimp only
      · exact h₁
      · exact h₂_pos
    · exact (p.twoPerson_fullAction_of_autonomousRate_zero s₀ hr hσC hμC h₁ h₂_eq.symm hσS).2
  · intro h₁ _ hM
    exact (p.twoPerson_fullAction_of_invariant_pos s₀ hr hσC hμC h₁ hM).2
  · intro h₁ h₂_neg hM
    rcases hmargin h₁ h₂_neg hM with hnonpos | hpos_margin
    · exact (p.twoPerson_partialAction_of_nonpos_nudge_rate s₀ hr hσC hμC h₁ (le_of_lt h₂_neg)
        hnonpos h₃ h₄ hM).2
    · by_cases hnudge : p.σA * p.α 1 + p.σS * (1 - p.μS) ≤ 0
      · exact (p.twoPerson_partialAction_of_nonpos_nudge_rate s₀ hr hσC hμC h₁ (le_of_lt h₂_neg)
          hnudge h₃ h₄ hM).2
      · push Not at hnudge
        exact (p.twoPerson_partialAction_of_margin s₀ hr hσC hμC h₁ h₂_neg hnudge
          h₃ h₄ hM hpos_margin).2

/-- **Section 5 Triple Junction** (`sec:Discussion`): at the critical corner
$\sigma_A \alpha_1 - \sigma_S \mu_S = 0$ and $\sigma_A \alpha_2 - \sigma_S \mu_S = 0$, the
two-person system lies in `IsNoAction`, while every $\varepsilon$-neighborhood of $(\alpha_1,
\alpha_2)$ contains parameters in `IsFullAction` (perturbing $\alpha_1$ upward) and parameters in
`IsPartialAction` (perturbing $\alpha_2$ downward and $\alpha_1$ slightly upward). -/
theorem twoPerson_triple_junction (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσA : 0 < p.σA) (hσS : 0 < p.σS) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (hcorner₁ : p.σA * p.α 0 - p.σS * p.μS = 0)
    (hcorner₂ : p.σA * p.α 1 - p.σS * p.μS = 0)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ) :
    p.IsNoAction s₀ ∧
    (∀ ε > 0, ∃ pFull : TPBParams 2,
      pFull.r = p.r ∧ pFull.τ = p.τ ∧ pFull.σA = p.σA ∧ pFull.σS = p.σS ∧
      pFull.σC = p.σC ∧ pFull.μS = p.μS ∧ pFull.μC = p.μC ∧
      (∀ i : Fin 2, |pFull.α i - p.α i| < ε) ∧
      pFull.IsFullAction s₀) ∧
    (∀ ε > 0, ∃ pPart : TPBParams 2,
      pPart.r = p.r ∧ pPart.τ = p.τ ∧ pPart.σA = p.σA ∧ pPart.σS = p.σS ∧
      pPart.σC = p.σC ∧ pPart.μS = p.μS ∧ pPart.μC = p.μC ∧
      (∀ i : Fin 2, |pPart.α i - p.α i| < ε) ∧
      pPart.IsPartialAction s₀) := by
  refine ⟨p.twoPerson_isNoAction_of_both_nonpos s₀ (le_of_eq hcorner₁) (le_of_eq hcorner₂) h₃ h₄,
    ?_, ?_⟩
  · intro ε hε
    set δ := min (ε / 2) ((1 - p.α 0) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (by linarith [p.hα_lt 0]))
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ_le_half : δ ≤ (1 - p.α 0) / 2 := min_le_right _ _
    let pFull : TPBParams 2 := {
      r := p.r, hr := p.hr, τ := p.τ, hτ_pos := p.hτ_pos, hτ_lt_one := p.hτ_lt_one,
      α := ![p.α 0 + δ, p.α 1],
      hα_gt := fun i ↦ by
        fin_cases i
        · change -1 < p.α 0 + δ; linarith [p.hα_gt 0]
        · change -1 < p.α 1; exact p.hα_gt 1,
      hα_lt := fun i ↦ by
        fin_cases i
        · change p.α 0 + δ < 1; linarith [p.hα_lt 0]
        · change p.α 1 < 1; exact p.hα_lt 1,
      σA := p.σA, hσA := p.hσA, σS := p.σS, hσS := p.hσS, σC := p.σC, hσC := p.hσC,
      μS := p.μS, hμS_nonneg := p.hμS_nonneg, hμS_le_one := p.hμS_le_one,
      μC := p.μC, hμC := p.hμC
    }
    have h₁' : 0 < pFull.σA * pFull.α 0 - pFull.σS * pFull.μS := by
      change 0 < p.σA * (p.α 0 + δ) - p.σS * p.μS
      have heq : p.σA * (p.α 0 + δ) - p.σS * p.μS =
          (p.σA * p.α 0 - p.σS * p.μS) + p.σA * δ := by ring
      rw [heq, hcorner₁, zero_add]
      exact mul_pos hσA hδ_pos
    have h₂' : pFull.σA * pFull.α 1 - pFull.σS * pFull.μS = 0 := hcorner₂
    refine ⟨pFull, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i ↦ ?_,
      (pFull.twoPerson_fullAction_of_autonomousRate_zero s₀ hr hσC hμC h₁' h₂' hσS).2⟩
    fin_cases i
    · change |p.α 0 + δ - p.α 0| < ε
      rw [add_sub_cancel_left, abs_of_pos hδ_pos]
      exact hδ_lt_ε
    · change |p.α 1 - p.α 1| < ε
      simpa using hε
  · intro ε hε
    set δ₂ := min (ε / 2) ((p.α 1 + 1) / 2)
    have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hε) (half_pos (by linarith [p.hα_gt 1]))
    have hδ₂_lt_ε : δ₂ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ₂_le_half : δ₂ ≤ (p.α 1 + 1) / 2 := min_le_right _ _
    have hδ₂_lt_two : δ₂ < 2 := lt_of_le_of_lt hδ₂_le_half (by linarith [p.hα_lt 1])
    set K₀ : ℝ :=
      (2 * p.σA * p.σC + p.σS * p.σC * p.μC) / p.r + (p.σS * p.σC) / (2 * p.r)
    have hK₀_nonneg : 0 ≤ K₀ := by positivity
    set M₀ : ℝ := |Real.artanh (s₀.x 1)| + K₀ + 1
    have hM₀_pos : 0 < M₀ := by linarith [abs_nonneg (Real.artanh (s₀.x 1))]
    have hτ_artanh_pos : 0 < Real.artanh p.τ := by
      rw [← Real.artanh_zero]
      exact Real.artanh_lt_artanh (by norm_num) p.hτ_lt_one p.hτ_pos
    set δ₁ := min (ε / 2) (min ((1 - p.α 0) / 2) (δ₂ * Real.artanh p.τ / (2 * M₀)))
    have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hε)
      (lt_min (half_pos (by linarith [p.hα_lt 0]))
        (div_pos (mul_pos hδ₂_pos hτ_artanh_pos) (by linarith)))
    have hδ₁_lt_ε : δ₁ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ₁_le_half : δ₁ ≤ (1 - p.α 0) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ₁_le_bound : δ₁ ≤ δ₂ * Real.artanh p.τ / (2 * M₀) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    let pPart : TPBParams 2 := {
      r := p.r, hr := p.hr, τ := p.τ, hτ_pos := p.hτ_pos, hτ_lt_one := p.hτ_lt_one,
      α := ![p.α 0 + δ₁, p.α 1 - δ₂],
      hα_gt := fun i ↦ by
        fin_cases i
        · change -1 < p.α 0 + δ₁; linarith [p.hα_gt 0]
        · change -1 < p.α 1 - δ₂; linarith [p.hα_gt 1],
      hα_lt := fun i ↦ by
        fin_cases i
        · change p.α 0 + δ₁ < 1; linarith [p.hα_lt 0]
        · change p.α 1 - δ₂ < 1; linarith [p.hα_lt 1],
      σA := p.σA, hσA := p.hσA, σS := p.σS, hσS := p.hσS, σC := p.σC, hσC := p.hσC,
      μS := p.μS, hμS_nonneg := p.hμS_nonneg, hμS_le_one := p.hμS_le_one,
      μC := p.μC, hμC := p.hμC
    }
    have h₁' : 0 < pPart.σA * pPart.α 0 - pPart.σS * pPart.μS := by
      change 0 < p.σA * (p.α 0 + δ₁) - p.σS * p.μS
      have heq : p.σA * (p.α 0 + δ₁) - p.σS * p.μS =
          (p.σA * p.α 0 - p.σS * p.μS) + p.σA * δ₁ := by ring
      rw [heq, hcorner₁, zero_add]
      exact mul_pos hσA hδ₁_pos
    have h₂' : pPart.σA * pPart.α 1 - pPart.σS * pPart.μS < 0 := by
      change p.σA * (p.α 1 - δ₂) - p.σS * p.μS < 0
      have heq : p.σA * (p.α 1 - δ₂) - p.σS * p.μS =
          (p.σA * p.α 1 - p.σS * p.μS) - p.σA * δ₂ := by ring
      rw [heq, hcorner₂, zero_sub]
      exact neg_lt_zero.mpr (mul_pos hσA hδ₂_pos)
    have hA₀_eq : pPart.autonomousRate 0 = p.σA * δ₁ * (p.σC * p.μC) := by
      rw [autonomousRate_def]
      change (p.σA * (p.α 0 + δ₁) - p.σS * p.μS) * (p.σC * p.μC) = _
      linear_combination (p.σC * p.μC) * hcorner₁
    have hA₁_eq : pPart.autonomousRate 1 = -(p.σA * δ₂ * (p.σC * p.μC)) := by
      rw [autonomousRate_def]
      change (p.σA * (p.α 1 - δ₂) - p.σS * p.μS) * (p.σC * p.μC) = _
      linear_combination (p.σC * p.μC) * hcorner₂
    have hA₁_nonpos : pPart.autonomousRate 1 ≤ 0 := by
      rw [hA₁_eq]
      have : 0 ≤ p.σA * δ₂ * (p.σC * p.μC) := by positivity
      linarith
    have hAT_le : pPart.autonomousRate 1 * pPart.twoPersonPeriod ≤ -2 * M₀ := by
      have hT_eq : pPart.twoPersonPeriod = Real.artanh p.τ / (p.σA * δ₁ * (p.σC * p.μC)) := by
        rw [twoPersonPeriod_def, autonomousPeriod_def, Real.artanh_zero, sub_zero, hA₀_eq]
      have hprod : pPart.autonomousRate 1 * pPart.twoPersonPeriod =
          -(δ₂ * Real.artanh p.τ / δ₁) := by
        rw [hA₁_eq, hT_eq]
        field_simp [ne_of_gt hσA, ne_of_gt hσC, ne_of_gt hμC, ne_of_gt hδ₁_pos]
      have hmul : δ₁ * (2 * M₀) ≤ δ₂ * Real.artanh p.τ :=
        (le_div_iff₀ (by linarith)).mp hδ₁_le_bound
      have hdiv : 2 * M₀ ≤ δ₂ * Real.artanh p.τ / δ₁ :=
        (le_div_iff₀ hδ₁_pos).mpr (by linarith)
      rw [hprod]
      linarith
    have hB_abs : |pPart.twoPersonB| ≤ (2 * p.σA * p.σC + p.σS * p.σC * p.μC) / p.r := by
      have hB_eq : pPart.twoPersonB = -((-(p.σA * δ₂) * p.σC + p.σS * p.σC * p.μC) / p.r) := by
        rw [twoPersonB_def]
        change -(1 / p.r) * ((p.σA * (p.α 1 - δ₂) - p.σS * p.μS) * p.σC +
          p.σS * p.σC * p.μC) = _
        linear_combination -(p.σC / p.r) * hcorner₂
      rw [hB_eq, abs_neg, abs_div, abs_of_pos hr]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hr)
      have htri : |-(p.σA * δ₂) * p.σC + p.σS * p.σC * p.μC| ≤
          |-(p.σA * δ₂) * p.σC| + |p.σS * p.σC * p.μC| := abs_add_le _ _
      have ht1 : |-(p.σA * δ₂) * p.σC| ≤ 2 * p.σA * p.σC := by
        rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
        nlinarith [mul_pos hσA hσC]
      have ht2 : |p.σS * p.σC * p.μC| = p.σS * p.σC * p.μC :=
        abs_of_nonneg (by positivity)
      linarith
    have hC_abs : |pPart.twoPersonC| = (p.σS * p.σC) / (2 * p.r) := by
      rw [twoPersonC_def]
      change |-(p.σS * p.σC) / (2 * p.r)| = (p.σS * p.σC) / (2 * p.r)
      rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
    have hosc_le : ∀ t : ℝ, 0 ≤ t →
        pPart.twoPersonB * (Real.exp (-p.r * t) - 1) +
          pPart.twoPersonC * (Real.exp (-2 * p.r * t) - 1) ≤ K₀ := by
      intro t ht
      have he1 : |Real.exp (-p.r * t) - 1| ≤ 1 := abs_le.mpr
        ⟨by linarith [Real.exp_pos (-p.r * t)],
         by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -p.r * t ≤ 0)]⟩
      have he2 : |Real.exp (-2 * p.r * t) - 1| ≤ 1 := abs_le.mpr
        ⟨by linarith [Real.exp_pos (-2 * p.r * t)],
         by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -2 * p.r * t ≤ 0)]⟩
      have hb : pPart.twoPersonB * (Real.exp (-p.r * t) - 1) ≤
          (2 * p.σA * p.σC + p.σS * p.σC * p.μC) / p.r := by
        calc pPart.twoPersonB * (Real.exp (-p.r * t) - 1)
            ≤ |pPart.twoPersonB * (Real.exp (-p.r * t) - 1)| := le_abs_self _
          _ = |pPart.twoPersonB| * |Real.exp (-p.r * t) - 1| := abs_mul _ _
          _ ≤ ((2 * p.σA * p.σC + p.σS * p.σC * p.μC) / p.r) * 1 :=
            mul_le_mul hB_abs he1 (abs_nonneg _) (by positivity)
          _ = (2 * p.σA * p.σC + p.σS * p.σC * p.μC) / p.r := mul_one _
      have hc : pPart.twoPersonC * (Real.exp (-2 * p.r * t) - 1) ≤ (p.σS * p.σC) / (2 * p.r) := by
        calc pPart.twoPersonC * (Real.exp (-2 * p.r * t) - 1)
            ≤ |pPart.twoPersonC * (Real.exp (-2 * p.r * t) - 1)| := le_abs_self _
          _ = |pPart.twoPersonC| * |Real.exp (-2 * p.r * t) - 1| := abs_mul _ _
          _ ≤ ((p.σS * p.σC) / (2 * p.r)) * 1 := by
            rw [hC_abs]; exact mul_le_mul_of_nonneg_left he2 (by positivity)
          _ = (p.σS * p.σC) / (2 * p.r) := mul_one _
      exact add_le_add hb hc
    have hT_pos : 0 < pPart.twoPersonPeriod := pPart.twoPersonPeriod_pos hσC hμC h₁'
    have hM_neg : pPart.twoPersonInvariant < 0 := by
      have hinv_eq : pPart.twoPersonInvariant = pPart.autonomousRate 1 * pPart.twoPersonPeriod +
          (pPart.twoPersonB * (Real.exp (-p.r * pPart.twoPersonPeriod) - 1) +
            pPart.twoPersonC * (Real.exp (-2 * p.r * pPart.twoPersonPeriod) - 1)) := by
        rw [twoPersonInvariant_def]
        ring
      rw [hinv_eq]
      have hosc := hosc_le pPart.twoPersonPeriod (le_of_lt hT_pos)
      linarith [abs_nonneg (Real.artanh (s₀.x 1))]
    have hpart_act : pPart.IsPartialAction s₀ := by
      by_cases hnudge : pPart.σA * pPart.α 1 + pPart.σS * (1 - pPart.μS) ≤ 0
      · exact (pPart.twoPerson_partialAction_of_nonpos_nudge_rate s₀ hr hσC hμC h₁'
          (le_of_lt h₂') hnudge h₃ h₄ (le_of_lt hM_neg)).2
      · push Not at hnudge
        obtain ⟨htcrit_pos, _, _⟩ := pPart.twoPersonCriticalTime_spec hr h₂' hnudge
        have hphase_le : pPart.twoPersonPhase pPart.twoPersonCriticalTime 0 ≤ K₀ := by
          have hpeq : pPart.twoPersonPhase pPart.twoPersonCriticalTime 0 =
              pPart.autonomousRate 1 * pPart.twoPersonCriticalTime +
                (pPart.twoPersonB * (Real.exp (-p.r * pPart.twoPersonCriticalTime) - 1) +
                  pPart.twoPersonC * (Real.exp (-2 * p.r * pPart.twoPersonCriticalTime) - 1)) := by
            rw [twoPersonPhase_def, twoPersonD_def, Real.artanh_zero]
            ring
          rw [hpeq]
          have hlin : pPart.autonomousRate 1 * pPart.twoPersonCriticalTime ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hA₁_nonpos (le_of_lt htcrit_pos)
          linarith [hosc_le pPart.twoPersonCriticalTime (le_of_lt htcrit_pos)]
        have hmargin : Real.artanh (s₀.x 1) + pPart.autonomousRate 1 * pPart.twoPersonPeriod +
            pPart.twoPersonPhase pPart.twoPersonCriticalTime 0 < Real.artanh pPart.τ := by
          have h1 : Real.artanh (s₀.x 1) ≤ |Real.artanh (s₀.x 1)| := le_abs_self _
          change Real.artanh (s₀.x 1) + pPart.autonomousRate 1 * pPart.twoPersonPeriod +
            pPart.twoPersonPhase pPart.twoPersonCriticalTime 0 < Real.artanh p.τ
          linarith [abs_nonneg (Real.artanh (s₀.x 1))]
        exact (pPart.twoPerson_partialAction_of_margin s₀ hr hσC hμC h₁' h₂' hnudge
          h₃ h₄ (le_of_lt hM_neg) hmargin).2
    refine ⟨pPart, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i ↦ ?_, hpart_act⟩
    fin_cases i
    · change |p.α 0 + δ₁ - p.α 0| < ε
      rw [add_sub_cancel_left, abs_of_pos hδ₁_pos]
      exact hδ₁_lt_ε
    · change |p.α 1 - δ₂ - p.α 1| < ε
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ₂_pos]
      exact hδ₂_lt_ε

end TPBParams

private lemma artanh_half_eq : Real.artanh (1 / 2 : ℝ) = 1 / 2 * Real.log 3 := by
  apply Real.tanh_strictMono.injective
  rw [Real.tanh_artanh (by norm_num), Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set s := Real.exp (1 / 2 * Real.log 3)
  have hs_pos : 0 < s := Real.exp_pos _
  have hs_sq : s ^ 2 = 3 := by
    dsimp only [s]
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 * Real.log 3) = Real.log 3 by
      push_cast; ring, Real.exp_log (by norm_num)]
  rw [Real.exp_neg]
  change 1 / 2 = (s - s⁻¹) / 2 / ((s + s⁻¹) / 2)
  field_simp [ne_of_gt hs_pos]
  nlinarith

private noncomputable def mkWitnessParams (a₀ a₁ : ℝ)
    (ha₀ : -1 < a₀ ∧ a₀ < 1) (ha₁ : -1 < a₁ ∧ a₁ < 1) :
    TPBParams 2 where
  r := 1
  hr := by norm_num
  τ := 1 / 2
  hτ_pos := by norm_num
  hτ_lt_one := by norm_num
  α := ![a₀, a₁]
  hα_gt i := by fin_cases i <;> [exact ha₀.1; exact ha₁.1]
  hα_lt i := by fin_cases i <;> [exact ha₀.2; exact ha₁.2]
  σA := 2
  hσA := by norm_num
  σS := 1
  hσS := by norm_num
  σC := 1
  hσC := by norm_num
  μS := 1 / 2
  hμS_nonneg := by norm_num
  hμS_le_one := by norm_num
  μC := 1 / 2
  hμC := by norm_num

private def zeroWitnessState : TPBState 2 where
  x := ![0, 0]
  hx_gt i := by fin_cases i <;> norm_num
  hx_lt i := by fin_cases i <;> norm_num
  y := ![0, 0]
  hy_nonneg i := by fin_cases i <;> norm_num
  hy_le_one i := by fin_cases i <;> norm_num

private lemma mkWitnessParams_period_eq_log3 {a₁ : ℝ} (ha₁ : -1 < a₁ ∧ a₁ < 1) :
    (mkWitnessParams (3 / 4) a₁ (by norm_num) ha₁).twoPersonPeriod = Real.log 3 := by
  let p := mkWitnessParams (3 / 4) a₁ (by norm_num) ha₁
  change p.twoPersonPeriod = Real.log 3
  rw [TPBParams.twoPersonPeriod_def, TPBParams.autonomousPeriod_def, Real.artanh_zero, sub_zero,
    TPBParams.autonomousRate_def]
  have hA0 : (p.σA * p.α 0 - p.σS * p.μS) * (p.σC * p.μC) = 1 / 2 := by
    dsimp [p, mkWitnessParams]; norm_num
  rw [hA0, show p.τ = 1 / 2 from rfl, artanh_half_eq]
  ring

private lemma exp_neg_log3 : Real.exp (-1 * Real.log 3) = 1 / 3 := by
  rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private lemma exp_neg_two_log3 : Real.exp (-2 * 1 * Real.log 3) = 1 / 9 := by
  rw [show (-2 : ℝ) * 1 * Real.log 3 = -(2 * Real.log 3) by ring,
    Real.exp_neg, ← Real.log_rpow (by norm_num) 2, Real.exp_log (by positivity)]
  norm_num

/-- Non-vacuity witness showing the mixed-regime full-action hypotheses ($A_1 > 0, A_2 < 0,
M > 0$) are jointly satisfiable. -/
theorem mixed_fullAction_hypotheses_nonempty :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.r ∧ 0 < p.σA ∧ 0 < p.σS ∧ 0 < p.σC ∧ 0 < p.μS ∧ p.μS < 1 ∧ 0 < p.μC ∧
      0 < p.σA * p.α 0 - p.σS * p.μS ∧ p.σA * p.α 1 - p.σS * p.μS < 0 ∧
      0 < p.twoPersonInvariant ∧
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) ∧ s₀.x 1 < p.τ := by
  let p := mkWitnessParams (3 / 4) (3 / 20) (by norm_num) (by norm_num)
  have hT : p.twoPersonPeriod = Real.log 3 := mkWitnessParams_period_eq_log3 (by norm_num)
  have hlog3_le : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hM : 0 < p.twoPersonInvariant := by
    rw [TPBParams.twoPersonInvariant_def, show p.r = 1 from rfl, hT, exp_neg_log3,
      exp_neg_two_log3, TPBParams.autonomousRate_def, TPBParams.twoPersonB_def,
      TPBParams.twoPersonC_def]
    dsimp [p, mkWitnessParams]
    linarith
  refine ⟨p, zeroWitnessState, ?_⟩
  dsimp [p, mkWitnessParams, zeroWitnessState]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hM, ⟨rfl, rfl, rfl⟩, by norm_num⟩

/-- Non-vacuity witness showing the mixed-regime partial-action hypotheses ($A_1 > 0, A_2 < 0,
M < 0$, and subthreshold first nudged period) are jointly satisfiable. -/
theorem mixed_partialAction_hypotheses_nonempty :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.r ∧ 0 < p.σA ∧ 0 < p.σS ∧ 0 < p.σC ∧ 0 < p.μS ∧ p.μS < 1 ∧ 0 < p.μC ∧
      0 < p.σA * p.α 0 - p.σS * p.μS ∧ p.σA * p.α 1 - p.σS * p.μS < 0 ∧
      p.twoPersonInvariant < 0 ∧
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) ∧ s₀.x 1 < p.τ ∧
      ∀ t ∈ Icc 0 p.twoPersonPeriod, p.twoPersonStepFun t ((p.eventStep s₀ 1).2.x 1) < p.τ := by
  let p := mkWitnessParams (3 / 4) (-(3 / 4)) (by norm_num) (by norm_num)
  have hr : 0 < p.r := by dsimp [p, mkWitnessParams]; norm_num
  have hσC : 0 < p.σC := by dsimp [p, mkWitnessParams]; norm_num
  have hμC : 0 < p.μC := by dsimp [p, mkWitnessParams]; norm_num
  have h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS := by dsimp [p, mkWitnessParams]; norm_num
  have h₂ : p.σA * p.α 1 - p.σS * p.μS < 0 := by dsimp [p, mkWitnessParams]; norm_num
  have h₂_nudge : p.σA * p.α 1 + p.σS * (1 - p.μS) ≤ 0 := by
    dsimp [p, mkWitnessParams]; norm_num
  have h₃ : zeroWitnessState.x 0 = 0 ∧ zeroWitnessState.y 0 = 0 ∧ zeroWitnessState.y 1 = 0 :=
    ⟨rfl, rfl, rfl⟩
  have h₄ : zeroWitnessState.x 1 < p.τ := by
    dsimp [p, mkWitnessParams, zeroWitnessState]; norm_num
  have hT : p.twoPersonPeriod = Real.log 3 := mkWitnessParams_period_eq_log3 (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hM : p.twoPersonInvariant < 0 := by
    rw [TPBParams.twoPersonInvariant_def, show p.r = 1 from rfl, hT, exp_neg_log3,
      exp_neg_two_log3, TPBParams.autonomousRate_def, TPBParams.twoPersonB_def,
      TPBParams.twoPersonC_def]
    dsimp [p, mkWitnessParams]
    linarith
  have hsub : ∀ t ∈ Icc 0 p.twoPersonPeriod,
      p.twoPersonStepFun t ((p.eventStep zeroWitnessState 1).2.x 1) < p.τ := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, _, hx1_le⟩ :=
      p.twoPerson_first_period_step zeroWitnessState hσC hμC h₁ (le_of_lt h₂) h₃ h₄
    have hanti := p.twoPersonPhase_antitone_of_nonpos_at_zero hr (b := p.twoPersonPeriod)
      h₂_nudge le_rfl
    have hphase_le : p.twoPersonPhase t 0 ≤ p.twoPersonPhase 0 0 :=
      hanti (left_mem_Icc.mpr (le_trans ht.1 ht.2)) ht ht.1
    have hphase0 : p.twoPersonPhase 0 0 = 0 := by
      simp [TPBParams.twoPersonPhase_def, TPBParams.twoPersonD_def, Real.artanh_zero]
    rw [hphase0] at hphase_le
    have hstep_le : p.twoPersonStepFun t ((p.eventStep zeroWitnessState 1).2.x 1) ≤
        (p.eventStep zeroWitnessState 1).2.x 1 := by
      rw [TPBParams.twoPersonStepFun_def]
      have harg : p.twoPersonPhase t ((p.eventStep zeroWitnessState 1).2.x 1) ≤
          Real.artanh ((p.eventStep zeroWitnessState 1).2.x 1) := by
        have hsplit : p.twoPersonPhase t ((p.eventStep zeroWitnessState 1).2.x 1) =
            p.twoPersonPhase t 0 + Real.artanh ((p.eventStep zeroWitnessState 1).2.x 1) := by
          simp only [TPBParams.twoPersonPhase_def, TPBParams.twoPersonD_def, Real.artanh_zero]
          ring
        linarith
      have hmono := Real.tanh_strictMono.monotone harg
      rwa [Real.tanh_artanh (mem_Ioo.mpr
        ⟨(p.eventStep zeroWitnessState 1).2.hx_gt 1,
          (p.eventStep zeroWitnessState 1).2.hx_lt 1⟩)] at hmono
    exact lt_of_le_of_lt (le_trans hstep_le hx1_le) h₄
  refine ⟨p, zeroWitnessState, hr, ?_, ?_, hσC, ?_, ?_, hμC, h₁, h₂, hM, h₃, h₄, hsub⟩ <;>
    · dsimp [p, mkWitnessParams]; norm_num

/-- Non-vacuity witness showing the mixed-regime partial-action margin hypotheses ($A_1 > 0$,
$A_2 < 0$, positive nudge derivative $\sigma_A \alpha_2 + \sigma_S(1 - \mu_S) > 0$, $M < 0$, and
the algebraic margin condition) are jointly satisfiable. -/
theorem mixed_partialAction_margin_hypotheses_nonempty :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.r ∧ 0 < p.σA ∧ 0 < p.σS ∧ 0 < p.σC ∧ 0 < p.μS ∧ p.μS < 1 ∧ 0 < p.μC ∧
      0 < p.σA * p.α 0 - p.σS * p.μS ∧
      p.σA * p.α 1 - p.σS * p.μS < 0 ∧
      0 < p.σA * p.α 1 + p.σS * (1 - p.μS) ∧
      p.twoPersonInvariant < 0 ∧
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) ∧
      s₀.x 1 < p.τ ∧
      Real.artanh (s₀.x 1) + p.autonomousRate 1 * p.twoPersonPeriod +
        p.twoPersonPhase p.twoPersonCriticalTime 0 < Real.artanh p.τ := by
  let p := mkWitnessParams (3 / 10) 0 (by norm_num) (by norm_num)
  have hT : p.twoPersonPeriod = 10 * Real.log 3 := by
    rw [TPBParams.twoPersonPeriod_def, TPBParams.autonomousPeriod_def, Real.artanh_zero, sub_zero,
      TPBParams.autonomousRate_def]
    have hA0 : (p.σA * p.α 0 - p.σS * p.μS) * (p.σC * p.μC) = 1 / 20 := by
      dsimp [p, mkWitnessParams]; norm_num
    rw [hA0, show p.τ = 1 / 2 from rfl, artanh_half_eq]
    ring
  have hlog3_ge : (2 / 3 : ℝ) ≤ Real.log 3 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hA1 : p.autonomousRate 1 = -(1 / 4) := by
    rw [TPBParams.autonomousRate_def]; dsimp [p, mkWitnessParams]; norm_num
  have hB : p.twoPersonB = 0 := by
    rw [TPBParams.twoPersonB_def]; dsimp [p, mkWitnessParams]; norm_num
  have hC : p.twoPersonC = -(1 / 2) := by
    rw [TPBParams.twoPersonC_def]; dsimp [p, mkWitnessParams]; norm_num
  have hexp_pos : 0 < Real.exp (-2 * p.r * (10 * Real.log 3)) := Real.exp_pos _
  have hM : p.twoPersonInvariant < 0 := by
    rw [TPBParams.twoPersonInvariant_def, hA1, hB, hC, hT]
    linarith
  have htcrit : p.twoPersonCriticalTime = Real.log 2 := by
    rw [TPBParams.twoPersonCriticalTime_def]
    have harg : p.μS - p.σA * p.α 1 / p.σS = (2 : ℝ)⁻¹ := by
      dsimp [p, mkWitnessParams]; norm_num
    have hr1 : p.r = 1 := rfl
    rw [harg, hr1, Real.log_inv]
    ring
  have hphase : p.twoPersonPhase p.twoPersonCriticalTime 0 = -(1 / 4) * Real.log 2 + 3 / 8 := by
    rw [TPBParams.twoPersonPhase_def, TPBParams.twoPersonD_def, Real.artanh_zero, hA1, hB, hC,
      htcrit, show p.r = 1 from rfl]
    have he2 : Real.exp (-2 * 1 * Real.log 2) = 1 / 4 := by
      rw [show (-2 : ℝ) * 1 * Real.log 2 = -(2 * Real.log 2) by ring,
        Real.exp_neg, ← Real.log_rpow (by norm_num) 2, Real.exp_log (by positivity)]
      norm_num
    rw [he2]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmargin : Real.artanh (zeroWitnessState.x 1) + p.autonomousRate 1 * p.twoPersonPeriod +
      p.twoPersonPhase p.twoPersonCriticalTime 0 < Real.artanh p.τ := by
    have hx0 : zeroWitnessState.x 1 = 0 := rfl
    rw [hx0, Real.artanh_zero, hA1, hT, hphase, show p.τ = 1 / 2 from rfl, artanh_half_eq]
    linarith
  refine ⟨p, zeroWitnessState, ?_⟩
  dsimp [p, mkWitnessParams, zeroWitnessState]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hM, ⟨rfl, rfl, rfl⟩, by norm_num, hmargin⟩

/-- Non-vacuity witness showing the Section 5 triple-junction corner hypotheses are jointly
satisfiable. -/
theorem triple_junction_corner_nonempty :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.r ∧ 0 < p.σA ∧ 0 < p.σS ∧ 0 < p.σC ∧ 0 < p.μS ∧ p.μS < 1 ∧ 0 < p.μC ∧
      p.σA * p.α 0 - p.σS * p.μS = 0 ∧ p.σA * p.α 1 - p.σS * p.μS = 0 ∧
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) ∧ s₀.x 1 < p.τ := by
  refine ⟨mkWitnessParams (1 / 4) (1 / 4) (by norm_num) (by norm_num), zeroWitnessState, ?_⟩
  dsimp [mkWitnessParams, zeroWitnessState]
  norm_num

end Papers.arxiv_2601_11804

