module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.RadialTrackingAndFTL
public import Papers.arxiv_2610_36097.Tuning

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Switching Extension Invariants, Regret Guarantees, and Endpoint Constants

Formalization of `algLpHybrid_state_spec`, Proposition `prop:tuning` part (ii),
`lem:calibrated-cost`, `lem:single-safe` (parts (a), (b), (c)), the zero-slack FTL coincidence
result, the finite small-loss coefficient `hybridFiniteCoeff`, and the sharp `p = 2` constant `159`
for Algorithm 2 (`alg:lp-hybrid`) in `arXiv:2610.36097v1` (`olo_paper_ftl_core.tex`,
`olo_paper_tuning.tex`, `olo_paper_one_clock_proofs.tex:585-862`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. State Invariants, Causality, and `prop:tuning` (ii) -/

section SwitchingInvariants

/-- State invariants, feasibility, FTRL shifted-loss sum identity, and causality of Algorithm 2
(`alg:lp-hybrid`). -/
theorem algLpHybrid_state_spec {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    (∀ t, (algLpHybridState p θ t).y = negCumLoss θ t ∧
      (algLpHybridState p θ t).U = ∑ s ∈ Finset.range t,
        (if (algLpHybridState p θ s).mode = .ftl then 0
          else shiftedLoss p (algLpHybridAction p θ s) (θ s)) ∧
      0 ≤ (algLpHybridState p θ t).U ∧
      algLpHybridAction p θ t ∈ lpBall d p) ∧
    IsCausalAction d (lpBall d p) (fun t θ' ↦ algLpHybridAction p θ' t) := by
  have hp1 : 1 < p := by linarith
  have hinv_for : ∀ (θ' : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ),
      (algLpHybridState p θ' t).y = negCumLoss θ' t ∧
      (algLpHybridState p θ' t).U = ∑ s ∈ Finset.range t,
        (if (algLpHybridState p θ' s).mode = .ftl then 0
          else shiftedLoss p (algLpHybridAction p θ' s) (θ' s)) ∧
      0 ≤ (algLpHybridState p θ' t).U ∧
      algLpHybridAction p θ' t ∈ lpBall d p := by
    intro θ' t
    induction t with
    | zero =>
      simp only [algLpHybridState_zero, negCumLoss_zero, Finset.range_zero, Finset.sum_empty,
        le_rfl, true_and]
      rw [algLpHybridAction_apply, hybridStateAction_apply, algLpHybridState_zero]
      simp only [↓reduceIte]
      exact ftlSelect_mem_lpBall hp1 _
    | succ k ih =>
      obtain ⟨ihy, ihU, ihU_nn, ihmem⟩ := ih
      have hU_succ : (algLpHybridState p θ' (k + 1)).U =
          (algLpHybridState p θ' k).U +
            if (algLpHybridState p θ' k).mode = .ftl then 0
            else shiftedLoss p (algLpHybridAction p θ' k) (θ' k) := by
        rw [algLpHybridState_succ]
        cases hm : (algLpHybridState p θ' k).mode with
        | ftl => rw [hybridStep_ftl p hm]; simp
        | ftrl =>
          rw [hybridStep_ftrl p hm]
          have hact : algLpHybridAction p θ' k =
              actionOf p (algLpHybridState p θ' k).U (algLpHybridState p θ' k).y := by
            rw [algLpHybridAction_apply, hybridStateAction_apply]; simp [hm]
          simp [hact]
      have hU_eq : (algLpHybridState p θ' (k + 1)).U = ∑ s ∈ Finset.range (k + 1),
          (if (algLpHybridState p θ' s).mode = .ftl then 0
            else shiftedLoss p (algLpHybridAction p θ' s) (θ' s)) := by
        rw [Finset.sum_range_succ, ← ihU, hU_succ]
      have hU_nn : 0 ≤ (algLpHybridState p θ' (k + 1)).U := by
        rw [hU_succ]
        split_ifs
        · simpa using ihU_nn
        · exact add_nonneg ihU_nn (shiftedLoss_nonneg hp1 ihmem (θ' k))
      have hmem : algLpHybridAction p θ' (k + 1) ∈ lpBall d p := by
        rw [algLpHybridAction_apply, hybridStateAction_apply]
        split_ifs
        · exact ftlSelect_mem_lpBall hp1 _
        · exact (beta_pos_and_actionOf_mem hd hp hU_nn _).2.2
      exact ⟨algLpHybridState_y p θ' (k + 1), hU_eq, hU_nn, hmem⟩
  have hcaus : ∀ t (θ₁ θ₂ : ℕ → EuclideanSpace ℝ (Fin d)), (∀ s < t, θ₁ s = θ₂ s) →
      algLpHybridState p θ₁ t = algLpHybridState p θ₂ t := by
    intro t
    induction t with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro θ₁ θ₂ h
      rw [algLpHybridState_succ, algLpHybridState_succ,
        ih θ₁ θ₂ fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h k (Nat.lt_succ_self k)]
  refine ⟨hinv_for θ, (isCausalAction_def _ _ _).2 ⟨fun t θ' ↦ (hinv_for θ' t).2.2.2,
    fun t θ₁ θ₂ h ↦ ?_⟩⟩
  rw [algLpHybridAction_apply, algLpHybridAction_apply, hcaus t θ₁ θ₂ h]

/-- Proposition `prop:tuning` part (ii): calibrated switching budget for Algorithm 2:
`c + M_T ≤ 2 Υ W_p(U_T, d_*) + 3 C(U_T)` and
`Reg_T ≤ 5 (2 Υ W_p(U_T, d_*) + 3 C(U_T)) + 2 - c`. -/
theorem algLpHybrid_calibrated_budget {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    let U_T := (algLpHybridState p θ T).U
    let M_T := (algLpHybridState p θ T).M
    hybridC p + M_T ≤
        2 * (tuningUpsilon p * realWidthProfile p U_T (dStar d p)) + 3 * tuningCap d p U_T ∧
      regret p (algLpHybridAction p θ) θ T ≤
        5 * (2 * (tuningUpsilon p * realWidthProfile p U_T (dStar d p)) +
          3 * tuningCap d p U_T) + 2 - hybridC p := by
  have hsp := (algLpHybrid_state_spec hd hp θ).1
  let U : ℕ → ℝ := fun t ↦ (algLpHybridState p θ t).U
  let E : ℕ → ℝ := fun t ↦ tuningCharge d p (U t)
  let C : ℕ → ℝ := fun t ↦ tuningCap d p (U t)
  have hU_nn : ∀ t, 0 ≤ U t := fun t ↦ (hsp t).2.2.1
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun t ↦ by
    dsimp [U]
    rw [algLpHybridState_succ]
    cases hm : (algLpHybridState p θ t).mode with
    | ftl => rw [hybridStep_ftl p hm]
    | ftrl =>
      rw [hybridStep_ftrl p hm]
      have hact : actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y ∈
          lpBall d p := by
        have hmem := (hsp t).2.2.2
        rwa [algLpHybridAction_apply, hybridStateAction_apply, ite_eq_right (by simp [hm])] at hmem
      exact le_add_of_nonneg_right (shiftedLoss_nonneg (by linarith) hact (θ t))
  have hx_ftrl : ∀ t < T, (algLpHybridState p θ t).mode = .ftrl →
      actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y ∈ lpBall d p :=
    fun t _ _ ↦ (beta_pos_and_actionOf_mem hd hp (hU_nn t) _).2.2
  have hdstar_nn : 0 ≤ dStar d p := zero_le_one.trans (dStar_identities hd hp).2.2.2.1
  have hE0 : E 0 = 0 := by simp [E, U, tuningCharge_zero hd hp]
  have hE_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ T → E i ≤ E j :=
    fun i j hij _ ↦ tuningCharge_mono hd hp (hU_nn i) (hU_mono hij)
  have hC_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ T → C i ≤ C j := fun i j hij _ ↦ by
    dsimp [C]
    rw [tuningCap_apply, tuningCap_apply, ← realWidthProfile_apply, ← realWidthProfile_apply]
    gcongr
    exact realWidthProfile_mono hp hdstar_nn (hU_nn i) (hU_mono hij)
  have hC_ge : ∀ t ≤ T, hybridC p ≤ C t := fun t _ ↦ by
    dsimp [C]
    rw [tuningCap_apply, ← realWidthProfile_apply]
    have hW := realWidthProfile_nonneg p (hU_nn t) hdstar_nn
    have hsq : 0 ≤ 1 / Real.sqrt 2 := by positivity
    nlinarith
  have hBlk : ∀ a b, a ≤ b → b ≤ T →
      (∀ t ∈ Finset.Ico a b, (algLpHybridState p θ t).mode = .ftrl) →
      (algLpHybridState p θ b).Q - (algLpHybridState p θ a).Q ≤ E b - E a + C b := by
    intro a b hab hb hmode
    let x : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ actionOf p (U t) (negCumLoss θ t)
    have hQ_eq : ∀ {k}, a ≤ k → k ≤ b → (algLpHybridState p θ k).Q - (algLpHybridState p θ a).Q =
        ∑ t ∈ Finset.Ico a k, (supportFun p (negCumLoss θ (t + 1)) -
          supportFun p (negCumLoss θ t) + ⟪x t, θ t⟫_ℝ) := by
      intro k hak hkb
      induction k, hak using Nat.le_induction with
      | base => simp
      | succ m ham ih =>
        have hmt : (algLpHybridState p θ m).mode = .ftrl :=
          hmode m (Finset.mem_Ico.2 ⟨ham, hkb⟩)
        have hm_eq : (algLpHybridState p θ (m + 1)).Q = (algLpHybridState p θ m).Q +
            (supportFun p (negCumLoss θ (m + 1)) - supportFun p (negCumLoss θ m) +
              ⟪x m, θ m⟫_ℝ) := by
          rw [algLpHybridState_succ, hybridStep_ftrl p hmt]
          dsimp [x, U]
          rw [(hsp m).1, negCumLoss_succ]
          ring
        rw [Finset.sum_Ico_succ_top ham, ← ih (Nat.le_of_succ_le hkb), hm_eq]
        ring
    have hbud := tuning_block_budget hd hp θ x U a b hab hU_nn hU_mono
      (fun t ht ↦ hθ t ((Finset.mem_Ico.1 ht).2.trans_le hb))
      (fun _ _ ↦ rfl)
      (fun t ht ↦ by
        have hmt : (algLpHybridState p θ t).mode = .ftrl := hmode t ht
        rw [show U (t + 1) = (algLpHybridState p θ (t + 1)).U from rfl,
          algLpHybridState_succ, hybridStep_ftrl p hmt]
        dsimp [x, U]
        rw [(hsp t).1])
    rw [← hQ_eq hab le_rfl] at hbud
    exact hbud
  obtain ⟨hM, hreg⟩ := algLpHybrid_switch_accounting hp θ T hθ hx_ftrl E C
    hE0 hE_mono hC_mono hC_ge hBlk
  have hET : E T ≤ tuningUpsilon p * realWidthProfile p (U T) (dStar d p) :=
    tuningCharge_le hd hp (hU_nn T)
  exact ⟨hM.trans (by linarith), hreg.trans (by linarith)⟩

/-- Lemma `lem:calibrated-cost`:
`regret p (algLpHybridAction p θ) θ T ≤ hybridAsw p + hybridBsw p * W_p(U_T, d_*)`. -/
theorem algLpHybrid_calibrated_cost {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    regret p (algLpHybridAction p θ) θ T ≤
      hybridAsw p + hybridBsw p * realWidthProfile p (algLpHybridState p θ T).U (dStar d p) := by
  have hbud := (algLpHybrid_calibrated_budget hd hp θ T hθ).2
  rw [tuningCap_apply, ← realWidthProfile_apply] at hbud
  rw [hybridAsw_apply, hybridBsw_apply]
  linarith

end SwitchingInvariants

/-! ### 2. `lem:single-safe` Constants, Comparisons, and Zero-Slack Exactness -/

section SingleSafeAndConstants

/-- Lemma `lem:single-safe` part (a): `regret p (algLpHybridAction p θ) θ T ≤ 2 * ftlRegret p θ T`.
-/
theorem algLpHybrid_regret_le_two_ftlRegret {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    regret p (algLpHybridAction p θ) θ T ≤ 2 * ftlRegret p θ T := by
  have hp1 : 1 < p := by linarith
  have hsp := (algLpHybrid_state_spec hd hp θ).1
  have hx_ftrl : ∀ t < T, (algLpHybridState p θ t).mode = .ftrl →
      actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y ∈ lpBall d p :=
    fun t _ _ ↦ (beta_pos_and_actionOf_mem hd hp (hsp t).2.2.1 _).2.2
  have hinv := algLpHybrid_switch_invariants hp θ T hθ hx_ftrl
  have hA_le := algLpHybrid_A_le_ftlRegret hp1 θ T
  have hreg_eq := algLpHybrid_regret_eq_add hp1 θ T
  by_cases hex : ∃ t < T, (algLpHybridState p θ t).mode = .ftrl
  · obtain ⟨t, htT, hmt⟩ := hex
    have htr := algLpHybrid_isHybridSwitchTrace hp θ T hθ hx_ftrl
    obtain ⟨hc1, hc2⟩ := one_lt_hybridC_lt_two hp
    have h2c : 2 * (hybridC p + (algLpHybridState p θ t).M) ≤ (algLpHybridState p θ t).A :=
      (hinv t htT.le).2.2.2 hmt
    have hMt_nn : 0 ≤ (algLpHybridState p θ t).M := htr.nonneg_M htT.le
    have hA_mono : (algLpHybridState p θ t).A ≤ (algLpHybridState p θ T).A :=
      htr.mono_A htT.le le_rfl
    have hAT_gt : 2 * hybridC p ≤ (algLpHybridState p θ T).A := by linarith
    have hQT_le : (algLpHybridState p θ T).Q ≤ (algLpHybridState p θ T).A / 2 + 2 - hybridC p :=
      (hinv T le_rfl).1.trans (hinv T le_rfl).2.1
    linarith
  · have hQ_zero : ∀ t ≤ T, (algLpHybridState p θ t).Q = 0 := by
      intro t ht
      induction t with
      | zero => simp
      | succ k ih =>
        have hkt : k < T := ht
        have hmk : (algLpHybridState p θ k).mode = .ftl := by
          cases hm : (algLpHybridState p θ k).mode with
          | ftl => rfl
          | ftrl => exact False.elim (hex ⟨k, hkt, hm⟩)
        rw [algLpHybridState_succ, hybridStep_ftl p hmk]
        exact ih hkt.le
    have hFTL_nn : 0 ≤ ftlRegret p θ T := ftlRegret_nonneg hp1 θ T
    linarith [hQ_zero T le_rfl]

/-- Lemma `lem:single-safe` part (b):
`(algLpHybridState p θ T).U ≤ slack p θ T + ftlRegret p θ T / 2 + 1`. -/
theorem algLpHybrid_U_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    (algLpHybridState p θ T).U ≤ slack p θ T + ftlRegret p θ T / 2 + 1 := by
  have hp1 : 1 < p := by linarith
  have hsp := (algLpHybrid_state_spec hd hp θ).1
  have hx_ftrl : ∀ t < T, (algLpHybridState p θ t).mode = .ftrl →
      actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y ∈ lpBall d p :=
    fun t _ _ ↦ (beta_pos_and_actionOf_mem hd hp (hsp t).2.2.1 _).2.2
  have hinv := algLpHybrid_switch_invariants hp θ T hθ hx_ftrl T le_rfl
  have hU_decomp : ∀ k, (algLpHybridState p θ k).U = (algLpHybridState p θ k).Q +
      ∑ t ∈ Finset.range k, if (algLpHybridState p θ t).mode = .ftl then 0
        else slack p θ (t + 1) - slack p θ t := by
    intro k
    induction k with
    | zero => simp
    | succ t ih =>
      rw [algLpHybridState_succ, Finset.sum_range_succ]
      cases hm : (algLpHybridState p θ t).mode with
      | ftl =>
        rw [hybridStep_ftl p hm]
        simp only [↓reduceIte, add_zero]
        exact ih
      | ftrl =>
        rw [hybridStep_ftrl p hm]
        simp only [reduceCtorEq, ↓reduceIte]
        have hstep_eq : shiftedLoss p (actionOf p (algLpHybridState p θ t).U
              (algLpHybridState p θ t).y) (θ t) =
            (supportFun p ((algLpHybridState p θ t).y - θ t) -
              supportFun p (algLpHybridState p θ t).y +
              ⟪actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y, θ t⟫_ℝ) +
            (slack p θ (t + 1) - slack p θ t) := by
          rw [(hsp t).1, shiftedLoss_apply, slack_apply, slack_apply, cumLossNorm_succ,
            negCumLoss_succ]
          ring
        linarith [hstep_eq]
  have hslack_sum : ∑ t ∈ Finset.range T, (if (algLpHybridState p θ t).mode = .ftl then 0
      else slack p θ (t + 1) - slack p θ t) ≤ slack p θ T := by
    have hterm : ∀ t ∈ Finset.range T, (if (algLpHybridState p θ t).mode = .ftl then 0
        else slack p θ (t + 1) - slack p θ t) ≤ slack p θ (t + 1) - slack p θ t := by
      intro t _
      split_ifs
      · exact sub_nonneg.2 (slack_mono hp1 θ (Nat.le_succ t))
      · exact le_rfl
    have htele : ∑ t ∈ Finset.range T, (slack p θ (t + 1) - slack p θ t) =
        slack p θ T := by
      rw [Finset.sum_range_sub (fun k ↦ slack p θ k) T]
      simp_rw [slack_apply]
      rw [cumLossNorm_zero, negCumLoss_zero, supportFun_zero hp1, sub_zero, sub_zero]
    exact (Finset.sum_le_sum hterm).trans_eq htele
  have hQ_le : (algLpHybridState p θ T).Q ≤ ftlRegret p θ T / 2 + 1 := by
    have h1 := (one_lt_hybridC_lt_two hp).1
    have hA := algLpHybrid_A_le_ftlRegret hp1 θ T
    linarith [hinv.1, hinv.2.1]
  linarith [hU_decomp T]

/-- Uniform bound `hybridAsw p < 45` for `2 ≤ p`. -/
theorem hybridAsw_lt_45 {p : ℝ} (hp : 2 ≤ p) : hybridAsw p < 45 := by
  have hc := one_lt_hybridC_lt_two hp
  have hsq2_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  have hinv_sq2 : 1 / Real.sqrt 2 < 10 / 14 :=
    (div_lt_div_of_pos_left zero_lt_one (by norm_num) hsq2_gt).trans_eq (by norm_num)
  rw [hybridAsw_apply]
  linarith

/-- Uniform bound `hybridBsw p < 155` for `2 ≤ p`. -/
theorem hybridBsw_lt_155 {p : ℝ} (hp : 2 ≤ p) : hybridBsw p < 155 := by
  have hups := (tuningUpsilon_bounds hp).1
  have hsq3 : Real.sqrt 3 < 1733 / 1000 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hexp_18 : Real.exp (1 / 8 : ℝ) < 1143 / 1000 := by
    have hexp_m : Real.exp (-(1 / 8 : ℝ)) ≥ 1 - 1 / 8 := Real.one_sub_le_exp_neg (1 / 8)
    rw [Real.exp_neg] at hexp_m
    have hmul : (7 / 8 : ℝ) * Real.exp (1 / 8 : ℝ) ≤ 1 := by
      have h78 : (7 / 8 : ℝ) ≤ (Real.exp (1 / 8 : ℝ))⁻¹ := by linarith
      have := mul_le_mul_of_nonneg_right h78 (Real.exp_pos (1 / 8 : ℝ)).le
      rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
    linarith
  have hups_lt : tuningUpsilon p < 5 * (1733 / 1000) * (1143 / 1000) + 3 := by
    have hprod : 5 * Real.sqrt 3 * Real.exp (1 / 8 : ℝ) < 5 * (1733 / 1000) * (1143 / 1000) :=
      mul_lt_mul (by linarith) hexp_18.le (Real.exp_pos _) (by positivity)
    linarith
  have hsq2_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  have hinv_sq2 : 1 / Real.sqrt 2 < 1000 / 1414 :=
    (div_lt_div_of_pos_left zero_lt_one (by norm_num) hsq2_gt).trans_eq (by norm_num)
  rw [hybridBsw_apply]
  linarith

/-- Lemma `lem:single-safe` part (c):
`regret p (algLpHybridAction p θ) θ T ≤ 155 * (1 + W_p(U_T, d_*))`. -/
theorem algLpHybrid_width_rate {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    regret p (algLpHybridAction p θ) θ T ≤
      155 * (1 + realWidthProfile p (algLpHybridState p θ T).U (dStar d p)) := by
  have hcost := algLpHybrid_calibrated_cost hd hp θ T hθ
  have hA := hybridAsw_lt_45 hp
  have hB := hybridBsw_lt_155 hp
  have hdstar_nn : 0 ≤ dStar d p := zero_le_one.trans (dStar_identities hd hp).2.2.2.1
  have hW_nn : 0 ≤ realWidthProfile p (algLpHybridState p θ T).U (dStar d p) :=
    realWidthProfile_nonneg p ((algLpHybrid_state_spec hd hp θ).1 T).2.2.1 hdstar_nn
  linarith [mul_le_mul_of_nonneg_right hB.le hW_nn]

/-- Exact zero-slack alignment property (`thm:main` aligned-loss remark): when `slack p θ T = 0`,
`algLpHybrid` stays in `.ftl` mode through `T`, coincides with `ftlSeq` on all `t ≤ T`, and
achieves `regret p (algLpHybridAction p θ) θ T = ftlRegret p θ T ≤ 1`. -/
theorem algLpHybrid_of_slack_zero {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hΔ : slack p θ T = 0) :
    (∀ t ≤ T, (algLpHybridState p θ t).mode = .ftl ∧
      algLpHybridAction p θ t = ftlSeq p θ t) ∧
    regret p (algLpHybridAction p θ) θ T = ftlRegret p θ T ∧
    regret p (algLpHybridAction p θ) θ T ≤ 1 := by
  have hp1 : 1 < p := by linarith
  have hΔ_zero : ∀ t ≤ T, slack p θ t = 0 := fun t ht ↦
    le_antisymm (hΔ ▸ slack_mono hp1 θ ht) (slack_nonneg hp1 θ t)
  have hftl_le1 : ∀ t ≤ T, ftlRegret p θ t ≤ 1 := by
    intro t ht
    by_cases hex : ∃ s < t, θ s ≠ 0
    · let S := (Finset.range t).filter fun s ↦ θ s ≠ 0
      have hSne : S.Nonempty := by
        obtain ⟨s, hst, hs⟩ := hex
        exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hst, hs⟩⟩
      let s0 := S.min' hSne
      have hs0_mem := Finset.mem_filter.1 (S.min'_mem hSne)
      have hs0_lt : s0 < t := Finset.mem_range.1 hs0_mem.1
      have hs0_ne : θ s0 ≠ 0 := hs0_mem.2
      have hbefore : ∀ r < s0, θ r = 0 := by
        intro r hrs
        by_contra hne
        have hr_mem : r ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (hrs.trans hs0_lt), hne⟩
        exact absurd (S.min'_le r hr_mem) (not_le.2 hrs)
      have hY0 : ∀ r ≤ s0, negCumLoss θ r = 0 ∧ ftlRegret p θ r = 0 := by
        intro r hr
        induction r with
        | zero => exact ⟨negCumLoss_zero θ, ftlRegret_zero hp1 θ⟩
        | succ k ih =>
          obtain ⟨ihY, ihR⟩ := ih (Nat.le_of_succ_le hr)
          have hk0 : θ k = 0 := hbefore k hr
          have hYk : negCumLoss θ (k + 1) = 0 := by rw [negCumLoss_succ, ihY, hk0, sub_zero]
          refine ⟨hYk, ?_⟩
          have hinc := ftlRegret_succ hp1 θ k
          rw [ihY, hYk, ihR, supportBregman_apply, ftlSelect_zero, inner_zero_left,
            supportFun_zero hp1, sub_zero, sub_zero] at hinc
          exact hinc
      obtain ⟨hYs0, hRs0⟩ := hY0 s0 le_rfl
      have hs0_T : s0 < T := hs0_lt.trans_le ht
      have hRs01 : ftlRegret p θ (s0 + 1) ≤ 1 := by
        have hinc := ftlRegret_succ hp1 θ s0
        rw [hYs0, hRs0, sub_zero, supportBregman_apply, ftlSelect_zero, inner_zero_left,
          sub_zero, negCumLoss_succ, hYs0, zero_sub, supportFun_neg] at hinc
        rw [hinc]
        exact hθ s0 hs0_T
      have hH_pos : ∀ k, s0 + 1 ≤ k → k ≤ T → 0 < supportFun p (negCumLoss θ k) := by
        intro k hk hkT
        have hs0_pos : 0 < supportFun p (θ s0) := (supportFun_pos_iff hp1 _).2 hs0_ne
        have hH_ge : supportFun p (θ s0) ≤ cumLossNorm p θ k := by
          rw [cumLossNorm_apply]
          exact Finset.single_le_sum (fun i _ ↦ supportFun_nonneg p (θ i))
            (Finset.mem_range.2 hk)
        have hslk := hΔ_zero k hkT
        rw [slack_apply] at hslk
        linarith
      have hstep0 : ∀ k, s0 + 1 ≤ k → k < t →
          ftlRegret p θ (k + 1) - ftlRegret p θ k = 0 := fun k hk hkt ↦ by
        rw [ftlRegret_succ hp1 θ k]
        by_cases hθk : θ k = 0
        · rw [negCumLoss_succ, hθk, sub_zero, supportBregman_apply, inner_ftlSelect_self hp1,
            sub_self]
        · have hYk_pos : 0 < supportFun p (negCumLoss θ k) := hH_pos k hk (hkt.le.trans ht)
          have hθk_pos : 0 < supportFun p (θ k) := (supportFun_pos_iff hp1 _).2 hθk
          have hrad := radius_ftl_stability hp hYk_pos hθk_pos
          have hsl_diff : slack p θ (k + 1) - slack p θ k = 0 := by
            rw [hΔ_zero (k + 1) (hkt.trans_le ht), hΔ_zero k (hkt.le.trans ht), sub_self]
          have hnum : supportFun p (negCumLoss θ k) + supportFun p (θ k) -
              supportFun p (negCumLoss θ k - θ k) = 0 := by
            rw [slack_apply, slack_apply, cumLossNorm_succ, negCumLoss_succ] at hsl_diff
            linarith
          rw [hnum, zero_div] at hrad
          rw [negCumLoss_succ]
          exact le_antisymm hrad (supportBregman_nonneg hp1 _ _)
      have hconst : ∀ k, s0 + 1 ≤ k → k ≤ t → ftlRegret p θ k = ftlRegret p θ (s0 + 1) := by
        intro k hk hkt
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ m hm ih =>
          have h0 := hstep0 m hm hkt
          linarith [ih (Nat.le_of_succ_le hkt)]
      rw [hconst t hs0_lt le_rfl]
      exact hRs01
    · have hY_zero : ∀ k ≤ t, negCumLoss θ k = 0 ∧ ftlRegret p θ k = 0 := by
        intro k hk
        induction k with
        | zero => exact ⟨negCumLoss_zero θ, ftlRegret_zero hp1 θ⟩
        | succ m ih =>
          obtain ⟨ihY, ihR⟩ := ih (Nat.le_of_succ_le hk)
          have hm0 : θ m = 0 := by
            by_contra hne; exact hex ⟨m, hk, hne⟩
          have hYm : negCumLoss θ (m + 1) = 0 := by rw [negCumLoss_succ, ihY, hm0, sub_zero]
          refine ⟨hYm, ?_⟩
          have hinc := ftlRegret_succ hp1 θ m
          rw [ihY, hYm, ihR, supportBregman_apply, ftlSelect_zero, inner_zero_left,
            supportFun_zero hp1, sub_zero, sub_zero] at hinc
          exact hinc
      rw [(hY_zero t le_rfl).2]
      exact zero_le_one
  have hmode : ∀ t ≤ T, (algLpHybridState p θ t).mode = .ftl ∧
      (algLpHybridState p θ t).Q = 0 := by
    intro t ht
    induction t with
    | zero => simp
    | succ k ih =>
      obtain ⟨ihm, ihQ⟩ := ih (Nat.le_of_succ_le ht)
      have hc1 : 1 < hybridC p := (one_lt_hybridC_lt_two hp).1
      have hsp := (algLpHybrid_state_spec hd hp θ).1
      have hx_ftrl : ∀ s < T, (algLpHybridState p θ s).mode = .ftrl →
          actionOf p (algLpHybridState p θ s).U (algLpHybridState p θ s).y ∈ lpBall d p :=
        fun s _ _ ↦ (beta_pos_and_actionOf_mem hd hp (hsp s).2.2.1 _).2.2
      have htr := algLpHybrid_isHybridSwitchTrace hp θ T hθ hx_ftrl
      have hM_nn : 0 ≤ (algLpHybridState p θ k).M := htr.nonneg_M (Nat.le_of_succ_le ht)
      have hA_le : (algLpHybridState p θ (k + 1)).A ≤ ftlRegret p θ (k + 1) :=
        algLpHybrid_A_le_ftlRegret hp1 θ (k + 1)
      have hA_le1 : (algLpHybridState p θ (k + 1)).A ≤ 1 := hA_le.trans (hftl_le1 (k + 1) ht)
      have hfail : ¬ 4 * (hybridC p + (algLpHybridState p θ k).M) <
          (algLpHybridState p θ (k + 1)).A := by linarith
      rw [algLpHybridState_succ, hybridStep_ftl p ihm]
      refine ⟨?_, ihQ⟩
      dsimp only
      have hA_step : (algLpHybridState p θ (k + 1)).A =
          (algLpHybridState p θ k).A +
            supportFun p ((algLpHybridState p θ k).y - θ k) -
            supportFun p (algLpHybridState p θ k).y +
            ⟪ftlSelect p (algLpHybridState p θ k).y, θ k⟫_ℝ := by
        rw [algLpHybridState_succ, hybridStep_ftl p ihm]
      rw [← hA_step, ite_eq_right hfail]
  have hact : ∀ t ≤ T, (algLpHybridState p θ t).mode = .ftl ∧
      algLpHybridAction p θ t = ftlSeq p θ t := fun t ht ↦ by
    refine ⟨(hmode t ht).1, ?_⟩
    rw [algLpHybridAction_apply, hybridStateAction_apply, ite_eq_left (hmode t ht).1,
      algLpHybridState_y, ftlSeq_apply]
  have hreg_eq : regret p (algLpHybridAction p θ) θ T = ftlRegret p θ T := by
    rw [regret_apply, ftlRegret_apply, regret_apply]
    have hsum : ∑ t ∈ Finset.range T, ⟪algLpHybridAction p θ t, θ t⟫_ℝ =
        ∑ t ∈ Finset.range T, ⟪ftlSeq p θ t, θ t⟫_ℝ :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(hact t (Finset.mem_range.1 ht).le).2]
    rw [hsum]
  exact ⟨hact, hreg_eq, hreg_eq.symm ▸ hftl_le1 T le_rfl⟩

/-- Explicit finite small-loss coefficient for Algorithm 2 (`alg:lp-hybrid`). -/
def hybridFiniteCoeff (p : ℝ) : ℝ :=
  let N := 1 + ftlConst p / 2
  max (hybridAsw p) (hybridBsw p) * (1 + max (N ^ (1 / dualExp p)) (Real.sqrt (mp p * N)))

/-- Finite small-loss regret bound for Algorithm 2 (`thm:main` finite coefficient):
`regret p (algLpHybridAction p θ) θ T ≤ hybridFiniteCoeff p * (1 + widthProfile p (slack p θ T) d)`.
-/
theorem algLpHybrid_finite_regret {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    regret p (algLpHybridAction p θ) θ T ≤
      hybridFiniteCoeff p * (1 + widthProfile p (slack p θ T) d) := by
  have hp1 : 1 < p := by linarith
  have hΔ_nn : 0 ≤ slack p θ T := slack_nonneg hp1 θ T
  have hFTL_nn : 0 ≤ ftlRegret p θ T := ftlRegret_nonneg hp1 θ T
  have hU_nn : 0 ≤ (algLpHybridState p θ T).U := (algLpHybrid_state_spec hd hp θ).1 T |>.2.2.1
  have hdstar_nn : 0 ≤ dStar d p := zero_le_one.trans (dStar_identities hd hp).2.2.2.1
  have hftl_bd := ftl_regret_const_le hp θ T hθ
  have hU_le := algLpHybrid_U_le hd hp θ T hθ
  set N : ℝ := 1 + ftlConst p / 2
  have hC_nn : 0 ≤ ftlConst p := by
    have h0 := ftl_regret_const_le hp (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin d))) 0
      (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
    rw [ftlRegret_zero hp1, slack_apply, cumLossNorm_zero, negCumLoss_zero,
      supportFun_zero hp1, sub_zero, add_zero, mul_one] at h0
    exact h0
  have hN_nn : 0 ≤ N := by dsimp [N]; positivity
  have hU_le_N : (algLpHybridState p θ T).U ≤ N * (1 + slack p θ T) := by
    have h1 : (algLpHybridState p θ T).U ≤ slack p θ T + ftlConst p * (1 + slack p θ T) / 2 + 1 :=
      by linarith
    calc (algLpHybridState p θ T).U
        ≤ slack p θ T + ftlConst p * (1 + slack p θ T) / 2 + 1 := h1
      _ = N * (1 + slack p θ T) := by dsimp [N]; ring
  have hW_mono := realWidthProfile_mono hp hdstar_nn hU_nn hU_le_N
  have hW_scale := realWidthProfile_scale hd hp hN_nn (by linarith : 0 ≤ 1 + slack p θ T)
  have hW_add := widthProfile_one_add_le hd hp hΔ_nn
  have hW_fin : realWidthProfile p (algLpHybridState p θ T).U (dStar d p) ≤
      max (N ^ (1 / dualExp p)) (Real.sqrt (mp p * N)) * (1 + widthProfile p (slack p θ T) d) := by
    have hM_nn : 0 ≤ max (N ^ (1 / dualExp p)) (Real.sqrt (mp p * N)) :=
      le_max_of_le_left (Real.rpow_nonneg hN_nn _)
    exact hW_mono.trans (hW_scale.trans (mul_le_mul_of_nonneg_left hW_add hM_nn))
  have hcost := algLpHybrid_calibrated_cost hd hp θ T hθ
  have hA_nn : 0 ≤ hybridAsw p := by
    have hc := one_lt_hybridC_lt_two hp
    rw [hybridAsw_apply]
    linarith [one_div_nonneg.2 (Real.sqrt_nonneg 2)]
  have hB_nn : 0 ≤ hybridBsw p := by
    have hups0 : 0 ≤ tuningUpsilon p := by
      rw [tuningUpsilon_apply, tuningUpsilon0_def]
      refine add_nonneg (le_max_of_le_left
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
          (Real.rpow_nonneg (epsP_bounds hp).1.le _))) ?_
      split_ifs
      · exact mul_nonneg (by norm_num) (epsP_bounds hp).1.le
      · exact le_rfl
    rw [hybridBsw_apply]
    linarith [one_div_nonneg.2 (Real.sqrt_nonneg 2)]
  have hW_Δ_nn : 0 ≤ widthProfile p (slack p θ T) d := by
    rw [← realWidthProfile_nat]; exact realWidthProfile_nonneg p hΔ_nn (Nat.cast_nonneg d)
  set K : ℝ := max (hybridAsw p) (hybridBsw p)
  have hK_nn : 0 ≤ K := le_max_of_le_left hA_nn
  have hM_nn : 0 ≤ max (N ^ (1 / dualExp p)) (Real.sqrt (mp p * N)) :=
    le_max_of_le_left (Real.rpow_nonneg hN_nn _)
  have hW_U_nn : 0 ≤ realWidthProfile p (algLpHybridState p θ T).U (dStar d p) :=
    realWidthProfile_nonneg p hU_nn hdstar_nn
  have hAK : hybridAsw p ≤ K := le_max_left _ _
  have hBK : hybridBsw p ≤ K := le_max_right _ _
  have h1 : hybridBsw p * realWidthProfile p (algLpHybridState p θ T).U (dStar d p) ≤
      K * (max (N ^ (1 / dualExp p)) (Real.sqrt (mp p * N)) *
        (1 + widthProfile p (slack p θ T) d)) :=
    mul_le_mul hBK hW_fin hW_U_nn hK_nn
  have h2 : K ≤ K * (1 + widthProfile p (slack p θ T) d) :=
    le_mul_of_one_le_right hK_nn (by linarith)
  rw [hybridFiniteCoeff]
  have hcomb : regret p (algLpHybridAction p θ) θ T ≤
      K * (1 + widthProfile p (slack p θ T) d) +
      K * (max (N ^ (1 / dualExp p)) (Real.sqrt (mp p * N)) *
        (1 + widthProfile p (slack p θ T) d)) :=
    hcost.trans (add_le_add (hAK.trans h2) h1)
  refine hcomb.trans_eq ?_
  dsimp [N]
  ring

/-- Endpoint regret bound at `p = 2` (`thm:main` constant `159`):
`regret 2 (algLpHybridAction 2 θ) θ T ≤ 159 * (1 + widthProfile 2 (slack 2 θ T) d)`. -/
theorem algLpHybrid_regret_two {d : ℕ} (hd : 1 ≤ d) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (hθ : ∀ t < T, supportFun 2 (θ t) ≤ 1) :
    regret 2 (algLpHybridAction 2 θ) θ T ≤ 159 * (1 + widthProfile 2 (slack 2 θ T) d) := by
  have hp : (2 : ℝ) ≤ 2 := le_rfl
  have hp1 : (1 : ℝ) < 2 := by norm_num
  have hΔ_nn : 0 ≤ slack 2 θ T := slack_nonneg hp1 θ T
  have hc2 : hybridC 2 = Real.sqrt 2 := by
    rw [hybridC_apply, dualExp_two, Real.sqrt_eq_rpow]
  have hups2 : tuningUpsilon 2 = 5 := (tuningUpsilon_bounds hp).2.2
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hsq2_lt : Real.sqrt 2 < 14143 / 10000 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  have hinv_sq2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hsq2_pos.ne' two_ne_zero, one_mul, Real.mul_self_sqrt zero_le_two]
  have hAsw_lt : hybridAsw 2 < 325 / 10 := by
    rw [hybridAsw_apply, hc2, hinv_sq2]; linarith
  have hBsw_lt : hybridBsw 2 < 757 / 10 := by
    rw [hybridBsw_apply, hups2, hinv_sq2]; linarith
  have hexp_ge : (2716 / 1000 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 6
    have hnum : (2716 / 1000 : ℝ) < ∑ k ∈ Finset.range 6, (1 : ℝ) ^ k / (Nat.factorial k) := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    exact hnum.trans_le hsum
  have hexp_le : Real.exp 1 < 27183 / 10000 :=
    Real.exp_one_lt_d9.trans (by norm_num)
  have hlog_gt : (40 / 31 : ℝ) < Real.log (2 + Real.exp 1) := by
    have h1 := Real.one_sub_le_exp_neg (9 / 31 : ℝ)
    rw [Real.exp_neg] at h1
    have hexp_frac : Real.exp (9 / 31 : ℝ) ≤ 31 / 22 := by
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith : (22 / 31 : ℝ) ≤ (Real.exp (9 / 31 : ℝ))⁻¹)
        (Real.exp_pos (9 / 31 : ℝ)).le
      rw [inv_mul_cancel₀ (Real.exp_pos (9 / 31 : ℝ)).ne'] at hmul
      linarith
    have hpow : Real.exp (40 / 31 : ℝ) = Real.exp 1 * Real.exp (9 / 31 : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlt : Real.exp (40 / 31 : ℝ) < 2 + Real.exp 1 := by
      rw [hpow]
      have hmul := mul_lt_mul hexp_le hexp_frac (Real.exp_pos (9 / 31 : ℝ)) (by norm_num)
      linarith
    exact (Real.lt_log_iff_exp_lt (by linarith)).2 hlt
  have hlog_lt : Real.log (2 + Real.exp 1) < 5041 / 3240 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 555 / 1000) 5
    have hnum : (1741 / 1000 : ℝ) <
        ∑ k ∈ Finset.range 5, (555 / 1000 : ℝ) ^ k / (Nat.factorial k) := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have hexp_frac : (1741 / 1000 : ℝ) < Real.exp (555 / 1000 : ℝ) := hnum.trans_le hsum
    have hpow : Real.exp (1 + 555 / 1000 : ℝ) = Real.exp 1 * Real.exp (555 / 1000 : ℝ) :=
      Real.exp_add 1 (555 / 1000)
    have hgt : 2 + Real.exp 1 < Real.exp (5041 / 3240 : ℝ) := by
      have hmono : Real.exp (1 + 555 / 1000 : ℝ) ≤ Real.exp (5041 / 3240 : ℝ) :=
        Real.exp_le_exp.2 (by norm_num)
      have hmul := mul_lt_mul hexp_ge hexp_frac.le (by positivity) (Real.exp_pos _).le
      linarith
    exact (Real.log_lt_iff_lt_exp (by linarith)).2 hgt
  have hR_lt : ftlCutoffR 2 < 31 / 40 := by
    rw [ftlCutoffR_apply, show (2 : ℝ) - 1 = 1 by norm_num,
      show (2 : ℝ) * 2 - 2 + Real.exp 1 = 2 + Real.exp 1 by ring]
    exact (div_lt_iff₀ (by linarith)).2 (by linarith)
  have hR_gt : (3240 / 5041 : ℝ) < ftlCutoffR 2 := by
    rw [ftlCutoffR_apply, show (2 : ℝ) - 1 = 1 by norm_num,
      show (2 : ℝ) * 2 - 2 + Real.exp 1 = 2 + Real.exp 1 by ring]
    exact (lt_div_iff₀ (by linarith)).2 (by linarith)
  have hB_lt : ftlCutoffB 2 (ftlCutoffR 2) < 355 / 100 := by
    rw [ftlCutoffB_apply, show (1 : ℝ) / (2 * 2 - 2) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    have h1R_sq : (91 / 71 : ℝ) ^ 2 < 1 + ftlCutoffR 2 := by nlinarith
    have hrt_gt : (91 / 71 : ℝ) < Real.sqrt (1 + ftlCutoffR 2) :=
      Real.lt_sqrt_of_sq_lt h1R_sq
    exact (div_lt_iff₀ (by linarith)).2 (by linarith)
  have hC2_lt : ftlConst 2 < 355 / 100 := by
    rw [ftlConst_def]
    exact max_lt (by linarith) hB_lt
  have hU_le : (algLpHybridState 2 θ T).U ≤ (2775 / 1000 : ℝ) * (1 + slack 2 θ T) := by
    have h1 := algLpHybrid_U_le hd hp θ T hθ
    have hftl := ftl_regret_const_le hp θ T hθ
    have hN : 1 + ftlConst 2 / 2 < 2775 / 1000 := by linarith
    have hmul : (1 + ftlConst 2 / 2) * (1 + slack 2 θ T) ≤
        (2775 / 1000 : ℝ) * (1 + slack 2 θ T) :=
      mul_le_mul_of_nonneg_right hN.le (by linarith)
    nlinarith
  have hW_eq : ∀ u d' : ℝ, realWidthProfile 2 u d' = Real.sqrt u := fun u d' ↦ by
    rw [realWidthProfile_apply, dualExp_two]
    norm_num [Real.sqrt_eq_rpow]
  have hW_Δ : widthProfile 2 (slack 2 θ T) d = Real.sqrt (slack 2 θ T) := by
    rw [← realWidthProfile_nat, hW_eq]
  have hrt_1 : Real.sqrt (1 + slack 2 θ T) ≤ 1 + Real.sqrt (slack 2 θ T) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hΔ_nn, Real.sqrt_nonneg (slack 2 θ T)]
  have hrt_U : Real.sqrt (algLpHybridState 2 θ T).U ≤
      (1666 / 1000 : ℝ) * (1 + Real.sqrt (slack 2 θ T)) := by
    have hsq_2775 : Real.sqrt (2775 / 1000 : ℝ) < 1666 / 1000 := by
      nlinarith [Real.sqrt_nonneg (2775 / 1000 : ℝ),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2775 / 1000)]
    calc Real.sqrt (algLpHybridState 2 θ T).U
        ≤ Real.sqrt ((2775 / 1000 : ℝ) * (1 + slack 2 θ T)) := Real.sqrt_le_sqrt hU_le
      _ = Real.sqrt (2775 / 1000 : ℝ) * Real.sqrt (1 + slack 2 θ T) :=
          Real.sqrt_mul (by norm_num) _
      _ ≤ (1666 / 1000 : ℝ) * (1 + Real.sqrt (slack 2 θ T)) :=
          mul_le_mul hsq_2775.le hrt_1 (Real.sqrt_nonneg _) (by positivity)
  have hcost := algLpHybrid_calibrated_cost hd hp θ T hθ
  rw [hW_eq] at hcost
  have hAsw_nn : 0 ≤ hybridAsw 2 := by
    have hc := one_lt_hybridC_lt_two hp
    rw [hybridAsw_apply]
    linarith [one_div_nonneg.2 (Real.sqrt_nonneg 2)]
  have hBsw_nn : 0 ≤ hybridBsw 2 := by
    have h1 := one_div_nonneg.2 (Real.sqrt_nonneg 2)
    rw [hybridBsw_apply, hups2]
    linarith
  have hcomb : hybridAsw 2 + hybridBsw 2 * Real.sqrt (algLpHybridState 2 θ T).U ≤
      159 * (1 + Real.sqrt (slack 2 θ T)) := by
    calc hybridAsw 2 + hybridBsw 2 * Real.sqrt (algLpHybridState 2 θ T).U
        ≤ (325 / 10 : ℝ) + (757 / 10 : ℝ) * ((1666 / 1000 : ℝ) * (1 + Real.sqrt (slack 2 θ T))) :=
          add_le_add hAsw_lt.le (mul_le_mul hBsw_lt.le hrt_U (Real.sqrt_nonneg _) (by positivity))
      _ ≤ (325 / 10 : ℝ) * (1 + Real.sqrt (slack 2 θ T)) +
            (757 / 10 : ℝ) * ((1666 / 1000 : ℝ) * (1 + Real.sqrt (slack 2 θ T))) := by
          gcongr; linarith [Real.sqrt_nonneg (slack 2 θ T)]
      _ ≤ 159 * (1 + Real.sqrt (slack 2 θ T)) := by
          nlinarith [Real.sqrt_nonneg (slack 2 θ T)]
  rw [hW_Δ]
  exact hcost.trans hcomb

end SingleSafeAndConstants

end Papers.arxiv_2610_36097
