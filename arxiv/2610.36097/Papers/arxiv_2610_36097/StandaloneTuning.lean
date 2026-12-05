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

public import Papers.arxiv_2610_36097.Tuning

/-!
# Standalone One-Clock Invariants, `prop:tuning` (i), and Finite Small-Loss Bound

Formalization of `algOneClock_state_spec`, Proposition `prop:tuning` part (i)
(`standalone_regret_tuning_bound`), and the standalone finite-coefficient small-loss bound
(including `71` at `p = 2`) for `algOneClock` in `arXiv:2610.36097v1`
(`olo_paper_tuning.tex`, `olo_paper_one_clock_proofs.tex:1-207`,
`olo_paper_p_dependence.tex:537-582`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

section StandaloneRegret

/-- State invariants, feasibility, and causality of Algorithm 1 (`alg:one-clock`). -/
theorem algOneClock_state_spec {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    (∀ t, (algOneClockState p θ t).y = negCumLoss θ t ∧
      (algOneClockState p θ t).shiftedSum = shiftedLossSum p (algOneClockAction p θ) θ t ∧
      0 ≤ (algOneClockState p θ t).shiftedSum ∧
      algOneClockAction p θ t ∈ lpBall d p) ∧
    IsCausalAction d (lpBall d p) (fun t θ' ↦ algOneClockAction p θ' t) := by
  have hp1 : 1 < p := by linarith
  have hinv : ∀ t, (algOneClockState p θ t).y = negCumLoss θ t ∧
      (algOneClockState p θ t).shiftedSum = shiftedLossSum p (algOneClockAction p θ) θ t ∧
      0 ≤ (algOneClockState p θ t).shiftedSum ∧
      algOneClockAction p θ t ∈ lpBall d p := by
    intro t
    induction t with
    | zero =>
      simp only [algOneClockState_zero, negCumLoss_zero, shiftedLossSum_apply, Finset.range_zero,
        Finset.sum_empty, le_rfl, true_and]
      rw [algOneClockAction_apply, algOneClockState_zero]
      exact (beta_pos_and_actionOf_mem hd hp le_rfl 0).2.2
    | succ k ih =>
      obtain ⟨ih_y, ih_S, ih_S_nn, ih_mem⟩ := ih
      have hy_s : (algOneClockState p θ (k + 1)).y = negCumLoss θ (k + 1) := by
        simp [oneClockStep_apply, ih_y]
      have hS_s : (algOneClockState p θ (k + 1)).shiftedSum =
          shiftedLossSum p (algOneClockAction p θ) θ (k + 1) := by
        rw [algOneClockState_succ, oneClockStep_apply, shiftedLossSum_apply,
          Finset.sum_range_succ, ← shiftedLossSum_apply, ← ih_S, algOneClockAction_apply]
      have hS_nn : 0 ≤ (algOneClockState p θ (k + 1)).shiftedSum := by
        rw [hS_s, shiftedLossSum_apply, Finset.sum_range_succ, ← shiftedLossSum_apply, ← ih_S]
        exact add_nonneg ih_S_nn (shiftedLoss_nonneg hp1 ih_mem (θ k))
      have hmem_s : algOneClockAction p θ (k + 1) ∈ lpBall d p := by
        rw [algOneClockAction_apply]
        exact (beta_pos_and_actionOf_mem hd hp hS_nn _).2.2
      exact ⟨hy_s, hS_s, hS_nn, hmem_s⟩
  have hcaus : ∀ t (θ₁ θ₂ : ℕ → EuclideanSpace ℝ (Fin d)), (∀ s < t, θ₁ s = θ₂ s) →
      algOneClockState p θ₁ t = algOneClockState p θ₂ t := by
    intro t
    induction t with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro θ₁ θ₂ h
      simp only [algOneClockState_succ, oneClockStep_apply]
      rw [ih θ₁ θ₂ fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h k (Nat.lt_succ_self k)]
  refine ⟨hinv, (isCausalAction_def _ _ _).2 ⟨fun t θ' ↦ ?_, fun t θ₁ θ₂ h ↦ ?_⟩⟩
  · rw [algOneClockAction_apply]
    exact (beta_pos_and_actionOf_mem hd hp (by
      have hS : ∀ k, 0 ≤ (algOneClockState p θ' k).shiftedSum := by
        intro k
        induction k with
        | zero => simp
        | succ m ihm =>
          simp only [algOneClockState_succ, oneClockStep_apply]
          have hm := (beta_pos_and_actionOf_mem hd hp ihm (algOneClockState p θ' m).y).2.2
          exact add_nonneg ihm (shiftedLoss_nonneg hp1 hm (θ' m))
      exact hS t) _).2.2
  · rw [algOneClockAction_apply, algOneClockAction_apply, hcaus t θ₁ θ₂ h]

/-- Proposition `prop:tuning` part (i): standalone regret bound for Algorithm 1 (`alg:one-clock`):
`Reg_T ≤ tuningUpsilon p * W_p(S_T, d_*) + tuningCap d p S_T`. -/
theorem standalone_regret_tuning_bound {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    let S_T := shiftedLossSum p (algOneClockAction p θ) θ T
    regret p (algOneClockAction p θ) θ T ≤
      tuningUpsilon p * realWidthProfile p S_T (dStar d p) + tuningCap d p S_T := by
  have hsp := (algOneClock_state_spec hd hp θ).1
  let U : ℕ → ℝ := shiftedLossSum p (algOneClockAction p θ) θ
  have hU_nn : ∀ t, 0 ≤ U t := fun t ↦ by
    dsimp [U]; rw [← (hsp t).2.1]; exact (hsp t).2.2.1
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun t ↦ by
    dsimp [U]
    rw [shiftedLossSum_apply, shiftedLossSum_apply, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (shiftedLoss_nonneg (by linarith) (hsp t).2.2.2 (θ t))
  have hbud := tuning_block_budget hd hp θ (algOneClockAction p θ) U 0 T (Nat.zero_le T)
    hU_nn hU_mono (fun t ht ↦ hθ t (Finset.mem_Ico.1 ht).2)
    (fun t _ ↦ by rw [algOneClockAction_apply, (hsp t).1, (hsp t).2.1])
    (fun t _ ↦ by simp [U, shiftedLossSum_apply, Finset.sum_range_succ])
  have hreg_eq : ∑ t ∈ Finset.Ico 0 T, (supportFun p (negCumLoss θ (t + 1)) -
      supportFun p (negCumLoss θ t) + ⟪algOneClockAction p θ t, θ t⟫_ℝ) =
      regret p (algOneClockAction p θ) θ T := by
    rw [← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_range_sub
        (fun k ↦ supportFun p (negCumLoss θ k)) T, negCumLoss_zero,
      supportFun_zero (by linarith), sub_zero, regret_apply, add_comm]
  have hU0 : U 0 = 0 := by simp [U, shiftedLossSum_apply]
  have hchg := (tuningCharge_le hd hp (hU_nn T)).trans' le_rfl
  rw [hreg_eq, hU0, tuningCharge_zero hd hp, sub_zero] at hbud
  exact hbud.trans (add_le_add hchg le_rfl)

/-- Standalone regret bound at `p = 2` (`thm:main` constant `71`):
`regret 2 (algOneClockAction 2 θ) θ T ≤ 71 * (1 + widthProfile 2 (slack 2 θ T) d)`. -/
theorem algOneClock_regret_two {d : ℕ} (hd : 1 ≤ d) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (hθ : ∀ t < T, supportFun 2 (θ t) ≤ 1) :
    regret 2 (algOneClockAction 2 θ) θ T ≤ 71 * (1 + widthProfile 2 (slack 2 θ T) d) := by
  have hp : (2 : ℝ) ≤ 2 := le_rfl
  have hp1 : (1 : ℝ) < 2 := by norm_num
  have hbud := standalone_regret_tuning_bound hd hp θ T hθ
  dsimp only at hbud
  set S := shiftedLossSum 2 (algOneClockAction 2 θ) θ T
  set Δ := slack 2 θ T
  set R := regret 2 (algOneClockAction 2 θ) θ T
  have hS_eq : S = Δ + R := shiftedLossSum_eq_slack_add_regret 2 (algOneClockAction 2 θ) θ T
  have hS_nn : 0 ≤ S := by
    dsimp [S]
    rw [← ((algOneClock_state_spec hd hp θ).1 T).2.1]
    exact ((algOneClock_state_spec hd hp θ).1 T).2.2.1
  have hΔ_nn : 0 ≤ Δ := slack_nonneg hp1 θ T
  have hW_eq : realWidthProfile 2 S (dStar d 2) = Real.sqrt S := by
    rw [realWidthProfile_apply, dualExp_two]
    norm_num [Real.sqrt_eq_rpow]
  have hW_Δ : widthProfile 2 Δ d = Real.sqrt Δ := by
    rw [← realWidthProfile_nat, realWidthProfile_apply, dualExp_two]
    norm_num [Real.sqrt_eq_rpow]
  have hc2 : hybridC 2 = Real.sqrt 2 := by
    rw [hybridC_apply, dualExp_two, Real.sqrt_eq_rpow]
  have hups2 : tuningUpsilon 2 = 5 := (tuningUpsilon_bounds hp).2.2
  rw [hW_eq, tuningCap_apply, ← realWidthProfile_apply, hW_eq, hups2, hc2] at hbud
  set A : ℝ := Real.sqrt 2 + 1 / Real.sqrt 2
  set B : ℝ := 6 + 1 / Real.sqrt 2
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hR_le : R ≤ A + B * Real.sqrt (Δ + R) := by
    rw [← hS_eq]
    linarith
  have hcl := exact_closure hA_nn hB_nn hΔ_nn (hS_eq ▸ hS_nn) hR_le
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hinv_sq2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [hsq2_pos.ne']; exact (Real.sq_sqrt zero_le_two).symm
  have h45 : 45 * Real.sqrt 2 < 64 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  have hC1 : (3 / 2 : ℝ) * (A + B ^ 2) ≤ 71 := by
    dsimp [A, B]
    rw [hinv_sq2]
    nlinarith [Real.sq_sqrt zero_le_two, h45]
  have hC2 : B ≤ 71 := by
    dsimp [B]; rw [hinv_sq2]; linarith
  rw [hW_Δ]
  nlinarith [Real.sqrt_nonneg Δ]

/-- Explicit finite small-loss coefficient `C(p)` for Algorithm 1 (`alg:one-clock`). -/
def oneClockFiniteCoeff (p : ℝ) : ℝ :=
  let A := hybridC p + 1 / Real.sqrt 2
  let B := tuningUpsilon p + 1 + 1 / Real.sqrt 2
  max (max (2 * A + (2 * B) ^ p) (2 * B))
    ((3 / 2 : ℝ) * A + (3 / 2 : ℝ) * B ^ 2 * mp p + B * Real.sqrt (mp p))

/-- Nonnegativity of `oneClockFiniteCoeff p` for `2 ≤ p`. -/
theorem oneClockFiniteCoeff_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ oneClockFiniteCoeff p := by
  dsimp only [oneClockFiniteCoeff]
  have hups0 : 0 ≤ tuningUpsilon p := by
    rw [tuningUpsilon_apply, tuningUpsilon0_def]
    refine add_nonneg (le_max_of_le_left
      (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (epsP_bounds hp).1.le _))) ?_
    split_ifs
    · exact mul_nonneg (by norm_num) (epsP_bounds hp).1.le
    · exact le_rfl
  have hB : 0 ≤ tuningUpsilon p + 1 + 1 / Real.sqrt 2 := by positivity
  exact le_trans (mul_nonneg zero_le_two hB)
    ((le_max_right _ _).trans (le_max_left _ _))

/-- Standalone finite small-loss regret bound for Algorithm 1 (`thm:main`):
`regret p (algOneClockAction p θ) θ T ≤`
`oneClockFiniteCoeff p * (1 + widthProfile p (slack p θ T) d)`. -/
theorem algOneClock_finite_regret {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    regret p (algOneClockAction p θ) θ T ≤
      oneClockFiniteCoeff p * (1 + widthProfile p (slack p θ T) d) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set R := regret p (algOneClockAction p θ) θ T
  set Δ := slack p θ T
  set S := shiftedLossSum p (algOneClockAction p θ) θ T
  have hΔ_nn : 0 ≤ Δ := slack_nonneg hp1 θ T
  have hW_nn : 0 ≤ widthProfile p Δ d := by
    rw [← realWidthProfile_nat]; exact realWidthProfile_nonneg p hΔ_nn hd_pos.le
  have hC_nn : 0 ≤ oneClockFiniteCoeff p := oneClockFiniteCoeff_nonneg hp
  rcases le_or_gt R 0 with hR_le0 | hR_pos
  · exact hR_le0.trans (mul_nonneg hC_nn (by linarith))
  · have hbud := standalone_regret_tuning_bound hd hp θ T hθ
    dsimp only at hbud
    have hS_eq : S = Δ + R := shiftedLossSum_eq_slack_add_regret p (algOneClockAction p θ) θ T
    have hS_nn : 0 ≤ S := by rw [hS_eq]; linarith
    set A : ℝ := hybridC p + 1 / Real.sqrt 2
    set B : ℝ := tuningUpsilon p + 1 + 1 / Real.sqrt 2
    have hA_nn : 0 ≤ A := by
      have := (one_lt_hybridC_lt_two hp).1; positivity
    have hB_nn : 0 ≤ B := by
      have hups0 : 0 ≤ tuningUpsilon p := by
        rw [tuningUpsilon_apply, tuningUpsilon0_def]
        refine add_nonneg (le_max_of_le_left
          (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
            (Real.rpow_nonneg (epsP_bounds hp).1.le _))) ?_
        split_ifs
        · exact mul_nonneg (by norm_num) (epsP_bounds hp).1.le
        · exact le_rfl
      positivity
    have hbud' : R ≤ A + B * realWidthProfile p S (dStar d p) := by
      rw [tuningCap_apply, ← realWidthProfile_apply] at hbud
      dsimp [A, B]; linarith
    rcases le_or_gt Δ d with hΔd | hdΔ
    · have hW_Δ : widthProfile p Δ d = Δ ^ (1 / dualExp p) := by
        rw [← realWidthProfile_nat]; exact (realWidthProfile_branch hp hΔ_nn hd_pos).1 hΔd
      have hW_S : realWidthProfile p S (dStar d p) ≤ S ^ (1 / dualExp p) := by
        rw [realWidthProfile_apply]; exact min_le_left _ _
      obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
      have h1r_pos : 0 < 1 / dualExp p := one_div_pos.2 (zero_lt_one.trans hr1)
      have h1r_le1 : 1 / dualExp p ≤ 1 :=
        (one_div_le (zero_lt_one.trans hr1) zero_lt_one).2 (by linarith)
      have hsub := rpow_add_le_add_rpow hΔ_nn hR_pos.le h1r_pos h1r_le1
      have hR_pow : R ≤ A + B * Δ ^ (1 / dualExp p) + B * R ^ (1 / dualExp p) := by
        have hmul : B * S ^ (1 / dualExp p) ≤ B * (Δ ^ (1 / dualExp p) + R ^ (1 / dualExp p)) :=
          mul_le_mul_of_nonneg_left (hS_eq ▸ hsub) hB_nn
        have h1 := hbud'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hW_S hB_nn))
        linarith
      by_cases hcut : R ≤ 2 * (A + B * Δ ^ (1 / dualExp p))
      · have hC1 : 2 * A ≤ oneClockFiniteCoeff p :=
          le_trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
            ((le_max_left _ _).trans (le_max_left _ _))
        have hC2 : 2 * B ≤ oneClockFiniteCoeff p :=
          (le_max_right _ _).trans (le_max_left _ _)
        calc R ≤ 2 * A + 2 * B * widthProfile p Δ d := by rw [hW_Δ]; linarith
          _ ≤ oneClockFiniteCoeff p + oneClockFiniteCoeff p * widthProfile p Δ d :=
              add_le_add hC1 (mul_le_mul_of_nonneg_right hC2 hW_nn)
          _ = oneClockFiniteCoeff p * (1 + widthProfile p Δ d) := by ring
      · push Not at hcut
        have hR_lt : R < 2 * B * R ^ (1 / dualExp p) := by linarith
        have hexp : 1 / p + 1 / dualExp p = 1 := by
          rw [dualExp_apply]; field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)]; ring
        have hsplit : R ^ (1 / p) * R ^ (1 / dualExp p) = R := by
          rw [← Real.rpow_add hR_pos, hexp, Real.rpow_one]
        have hRp_lt : R ^ (1 / p) < 2 * B := by
          nth_rw 1 [← hsplit] at hR_lt
          exact lt_of_mul_lt_mul_right hR_lt (Real.rpow_pos_of_pos hR_pos _).le
        have hR_le_pow : R ≤ (2 * B) ^ p := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hR_pos.le _) hRp_lt.le hp0.le
          rwa [← Real.rpow_mul hR_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one] at h1
        have hC3 : (2 * B) ^ p ≤ oneClockFiniteCoeff p :=
          le_trans (le_add_of_nonneg_left (by positivity))
            ((le_max_left _ _).trans (le_max_left _ _))
        exact hR_le_pow.trans (hC3.trans (le_mul_of_one_le_right hC_nn (by linarith)))
    · have hW_Δ : widthProfile p Δ d = (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt Δ := by
        rw [← realWidthProfile_nat]; exact (realWidthProfile_branch hp hΔ_nn hd_pos).2 hdΔ.le
      have hW_S : realWidthProfile p S (dStar d p) ≤
          dStar d p ^ (1 / 2 - 1 / p) * Real.sqrt S := by
        rw [realWidthProfile_apply]; exact min_le_right _ _
      obtain ⟨hm1, _, _, _, _, hsqrt_d⟩ := dStar_identities hd hp
      set D : ℝ := (d : ℝ) ^ (1 / 2 - 1 / p)
      set b : ℝ := B * Real.sqrt (mp p) * D
      have hb_nn : 0 ≤ b := by positivity
      have hR_quad : R ≤ A + b * Real.sqrt (Δ + R) := by
        have hmul := mul_le_mul_of_nonneg_left hW_S hB_nn
        rw [hsqrt_d, hS_eq] at hmul
        rw [hS_eq] at hbud'
        calc R ≤ A + B * realWidthProfile p (Δ + R) (dStar d p) := hbud'
          _ ≤ A + B * (Real.sqrt (mp p) * D * Real.sqrt (Δ + R)) := by linarith
          _ = A + b * Real.sqrt (Δ + R) := by dsimp [b]; ring
      have hcl := exact_closure hA_nn hb_nn hΔ_nn (hS_eq ▸ hS_nn) hR_quad
      have hb_sq : b ^ 2 = B ^ 2 * mp p * D ^ 2 := by
        dsimp [b]; rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hm1)]
      have hD_le_sq : D ≤ Real.sqrt Δ := by
        have h1p_pos : (0 : ℝ) < 1 / p := by positivity
        have hpow_le : D ≤ (d : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
        rw [← Real.sqrt_eq_rpow] at hpow_le
        exact hpow_le.trans (Real.sqrt_le_sqrt hdΔ.le)
      have hD2_le : D ^ 2 ≤ widthProfile p Δ d := by
        have hD_nn : 0 ≤ D := by positivity
        rw [hW_Δ, sq]
        exact mul_le_mul_of_nonneg_left hD_le_sq hD_nn
      have hW_sq : Real.sqrt (mp p) * widthProfile p Δ d =
          Real.sqrt (mp p) * D * Real.sqrt Δ := by
        rw [hW_Δ]; ring
      have hC_quad : (3 / 2 : ℝ) * A +
          ((3 / 2 : ℝ) * B ^ 2 * mp p + B * Real.sqrt (mp p)) * widthProfile p Δ d ≤
          oneClockFiniteCoeff p * (1 + widthProfile p Δ d) := by
        have htail_nn : 0 ≤ (3 / 2 : ℝ) * B ^ 2 * mp p + B * Real.sqrt (mp p) :=
          add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hB_nn 2))
            (zero_le_one.trans hm1)) (mul_nonneg hB_nn (Real.sqrt_nonneg _))
        have hC_A : (3 / 2 : ℝ) * A ≤ oneClockFiniteCoeff p := by
          have hmax := le_max_right (max (2 * A + (2 * B) ^ p) (2 * B))
            ((3 / 2 : ℝ) * A + (3 / 2 : ℝ) * B ^ 2 * mp p + B * Real.sqrt (mp p))
          dsimp only [oneClockFiniteCoeff]
          linarith
        have hC_B : (3 / 2 : ℝ) * B ^ 2 * mp p + B * Real.sqrt (mp p) ≤
            oneClockFiniteCoeff p := by
          have hmax := le_max_right (max (2 * A + (2 * B) ^ p) (2 * B))
            ((3 / 2 : ℝ) * A + (3 / 2 : ℝ) * B ^ 2 * mp p + B * Real.sqrt (mp p))
          have hA_nn' : 0 ≤ (3 / 2 : ℝ) * A := mul_nonneg (by norm_num) hA_nn
          dsimp only [oneClockFiniteCoeff]
          linarith
        nlinarith
      calc R ≤ (3 / 2 : ℝ) * (A + b ^ 2) + b * Real.sqrt Δ := hcl
        _ = (3 / 2 : ℝ) * A + (3 / 2 : ℝ) * B ^ 2 * mp p * D ^ 2 +
              B * (Real.sqrt (mp p) * D * Real.sqrt Δ) := by
            rw [hb_sq]; dsimp [b]; ring
        _ ≤ (3 / 2 : ℝ) * A + (3 / 2 : ℝ) * B ^ 2 * mp p * widthProfile p Δ d +
              B * (Real.sqrt (mp p) * widthProfile p Δ d) := by
            rw [← hW_sq]; gcongr
        _ = (3 / 2 : ℝ) * A +
              ((3 / 2 : ℝ) * B ^ 2 * mp p + B * Real.sqrt (mp p)) * widthProfile p Δ d := by
            ring
        _ ≤ oneClockFiniteCoeff p * (1 + widthProfile p Δ d) := hC_quad

/-- Local boundedness of `oneClockFiniteCoeff p` on `[2, P]` (including as `p ↓ 2`). -/
theorem oneClockFiniteCoeff_bdd_on_Icc {P : ℝ} (hP : 2 ≤ P) :
    ∃ M : ℝ, ∀ p ∈ Set.Icc (2 : ℝ) P, oneClockFiniteCoeff p ≤ M := by
  have htkP_nn : 0 ≤ tildeKappa P := by
    rw [tildeKappa_apply]
    exact div_nonneg (add_nonneg (by linarith) (Real.sqrt_nonneg _)) zero_le_two
  refine ⟨max (max (6 + 32 ^ P) 32)
      ((3 / 2 : ℝ) * 3 + (3 / 2 : ℝ) * 16 ^ 2 * tildeKappa P + 16 * Real.sqrt (tildeKappa P)),
    fun p hp ↦ ?_⟩
  have hp2 : 2 ≤ p := hp.1
  have hpP : p ≤ P := hp.2
  have hc_lt : hybridC p < 2 := (one_lt_hybridC_lt_two hp2).2
  have hups_lt : tuningUpsilon p < 13 := (tuningUpsilon_bounds hp2).2.1
  have hsq2_gt : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  have hA_le : hybridC p + 1 / Real.sqrt 2 ≤ 3 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one (zero_lt_one.trans hsq2_gt)).2 hsq2_gt
    linarith
  have hB_le : tuningUpsilon p + 1 + 1 / Real.sqrt 2 ≤ 16 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one (zero_lt_one.trans hsq2_gt)).2 hsq2_gt
    linarith
  have hB_nn : 0 ≤ tuningUpsilon p + 1 + 1 / Real.sqrt 2 := by
    have hups0 : 0 ≤ tuningUpsilon p := by
      rw [tuningUpsilon_apply, tuningUpsilon0_def]
      refine add_nonneg (le_max_of_le_left
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
          (Real.rpow_nonneg (epsP_bounds hp2).1.le _))) ?_
      split_ifs
      · exact mul_nonneg (by norm_num) (epsP_bounds hp2).1.le
      · exact le_rfl
    positivity
  have hpow_le : (2 * (tuningUpsilon p + 1 + 1 / Real.sqrt 2)) ^ p ≤ (32 : ℝ) ^ P := by
    calc (2 * (tuningUpsilon p + 1 + 1 / Real.sqrt 2)) ^ p
        ≤ (32 : ℝ) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ ≤ (32 : ℝ) ^ P := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpP
  have hmp_le : mp p ≤ tildeKappa P := by
    have hbk := one_le_barKappa_lt hp2
    have hm_le : mp p ≤ barKappa p := (dStar_identities le_rfl hp2).2.1
    have hbk_tk : barKappa p ≤ tildeKappa p := by rw [barKappa_def]; exact min_le_left _ _
    have htk_mono : tildeKappa p ≤ tildeKappa P := by
      rw [tildeKappa_apply, tildeKappa_apply]
      gcongr
    exact hm_le.trans (hbk_tk.trans htk_mono)
  have hmp_nn : 0 ≤ mp p := zero_le_one.trans (dStar_identities le_rfl hp2).1
  dsimp only [oneClockFiniteCoeff]
  refine max_le (max_le ?_ ?_) ?_
  · exact le_trans (add_le_add (by linarith) hpow_le)
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  · have : (3 / 2 : ℝ) * (hybridC p + 1 / Real.sqrt 2) +
        (3 / 2 : ℝ) * (tuningUpsilon p + 1 + 1 / Real.sqrt 2) ^ 2 * mp p +
        (tuningUpsilon p + 1 + 1 / Real.sqrt 2) * Real.sqrt (mp p) ≤
        (3 / 2 : ℝ) * 3 + (3 / 2 : ℝ) * 16 ^ 2 * tildeKappa P +
          16 * Real.sqrt (tildeKappa P) := by
      have hsq_le : (tuningUpsilon p + 1 + 1 / Real.sqrt 2) ^ 2 ≤ 16 ^ 2 :=
        pow_le_pow_left₀ hB_nn hB_le 2
      have hrt_le : Real.sqrt (mp p) ≤ Real.sqrt (tildeKappa P) := Real.sqrt_le_sqrt hmp_le
      gcongr
    exact this.trans (le_max_right _ _)

end StandaloneRegret

end Papers.arxiv_2610_36097
