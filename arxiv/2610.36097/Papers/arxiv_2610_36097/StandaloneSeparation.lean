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

public import Papers.arxiv_2610_36097.CollinearBias

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Standalone Separation from FTL (`prop:standalone-separation`)

Formalization of Proposition `prop:standalone-separation` (parts (a) and (b)) from Jack J. Mayo,
*Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls*
(`arXiv:2610.36097v1`, `olo_paper_ftl_core.tex:13-47`,
`olo_paper_one_clock_proofs.tex:474-584`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2610_36097

/-! ### 1. Standalone Separation at `p = 2` (`prop:standalone-separation` (a)) -/

section SeparationTwo

private lemma barKappa_two_eq : barKappa 2 = (2 + Real.sqrt 3) / 2 := by
  have hp2 : (2 : ℝ) ≤ 2 := le_rfl
  have hη_lt := (etaBar_bounds hp2).2
  have hη_pos := (etaBar_bounds hp2).1
  have hMp_pos := Mp_pos hp2
  have hright : 9 / 2 ≤ (1 / 2 : ℝ) * max (etaBar 2)⁻¹ (9 + Mp 2 / (1 - etaBar 2)) := by
    have h1 : 9 ≤ 9 + Mp 2 / (1 - etaBar 2) := by
      have : 0 < 1 - etaBar 2 := by linarith
      exact le_add_of_nonneg_right (div_nonneg hMp_pos.le this.le)
    linarith [le_max_right (etaBar 2)⁻¹ (9 + Mp 2 / (1 - etaBar 2))]
  have hsqrt3 : Real.sqrt 3 < 2 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have htk : tildeKappa 2 = (2 + Real.sqrt 3) / 2 := by
    rw [tildeKappa_apply]; norm_num
  rw [barKappa_def, htk, min_eq_left (by linarith)]

private lemma dStar_one_two_gt : (348 / 100 : ℝ) < dStar 1 2 ∧ dStar 1 2 < (35 / 10 : ℝ) := by
  rw [dStar_apply, ite_eq_left (by norm_num : (2 : ℝ) ≤ 3), barKappa_two_eq, Nat.cast_one,
    one_mul, Real.rpow_two]
  have hsq : ((2 + Real.sqrt 3) / 2) ^ 2 = (7 + 4 * Real.sqrt 3) / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hs_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hs_hi : Real.sqrt 3 < 1733 / 1000 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hsq]; constructor <;> linarith

private lemma epsP_two_eq : epsP 2 = 1 := by
  have hlog : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    simpa [Real.log_exp] using Real.log_lt_log zero_lt_two this
  rw [epsP_apply, min_eq_left ((one_le_div (Real.log_pos one_lt_two)).2 hlog.le)]

private lemma dimOne_supportFun_two (y : EuclideanSpace ℝ (Fin 1)) :
    supportFun 2 y = |y.ofLp 0| := by
  rw [supportFun_two, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma dimOne_actionOf_foc {u R : ℝ} (hu : 0 ≤ u) (hR : 0 ≤ R) :
    let b := beta1 1 2 u
    let q := beta2 1 2 u
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -R)
    ∃ α ∈ Set.Ico (0 : ℝ) 1,
      actionOf 2 u y = WithLp.toLp 2 (fun _ ↦ -α) ∧
      b * (-Real.log (1 - α)) + q * α = R := by
  intro b q y
  obtain ⟨hb_pos, hq_nn, _⟩ := beta_pos_and_actionOf_mem (d := 1) le_rfl le_rfl hu y
  let φ : ℝ → ℝ := fun a ↦ b * (-Real.log (1 - a)) + q * a
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_cont : ContinuousOn φ (Set.Ico 0 1) := by
    refine ContinuousOn.add ?_ (continuous_const.mul continuous_id).continuousOn
    refine continuousOn_const.mul (ContinuousOn.neg ?_)
    refine (Real.continuousOn_log.mono (t := Set.Ioi 0) fun x hx ↦ hx.ne').comp
      (continuous_const.sub continuous_id).continuousOn fun a ha ↦ sub_pos.2 ha.2
  let M : ℝ := 1 - Real.exp (-(R + 1) / b)
  have hM0 : 0 < M := sub_pos.2 (Real.exp_lt_one_iff.2 (by
    rw [neg_div, neg_lt_zero]; positivity))
  have hM1 : M < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hφM : R < φ M := by
    have hlog : -Real.log (1 - M) = (R + 1) / b := by
      dsimp [M]; rw [sub_sub_cancel, Real.log_exp]; ring
    have h1 : b * (-Real.log (1 - M)) = R + 1 := by
      rw [hlog]; exact mul_div_cancel₀ _ hb_pos.ne'
    have h2 : 0 ≤ q * M := mul_nonneg hq_nn hM0.le
    dsimp [φ]; linarith
  have hIVT := intermediate_value_Ico hM0.le (hφ_cont.mono (Set.Icc_subset_Ico_right hM1))
  obtain ⟨α, hα_mem, hα_eq⟩ := hIVT ⟨hφ0.le.trans hR, hφM⟩
  refine ⟨α, ⟨hα_mem.1, lt_trans hα_mem.2 hM1⟩, ?_, hα_eq⟩
  have hα_lt : α < 1 := lt_trans hα_mem.2 hM1
  have hdiff : R - q * α = b * (-Real.log (1 - α)) := by dsimp [φ] at hα_eq; linarith
  have hdiff_nn : 0 ≤ R - q * α := by
    rw [hdiff]
    exact mul_nonneg hb_pos.le
      (neg_nonneg.2 (Real.log_nonpos (sub_pos.2 hα_lt).le (by linarith [hα_mem.1])))
  let x' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -α)
  have heff := potBQ_effective_dual_point (d := 1) (p := 2) (by norm_num) hb_pos hq_nn y
  have hfix : x' = radialAction 2 b (y - q • x') := by
    let w := y - q • x'
    have hw0 : w.ofLp 0 = -(R - q * α) := by simp [w, y, x']; ring
    have hsup : supportFun 2 w = R - q * α := by
      rw [dimOne_supportFun_two, hw0, abs_neg, abs_of_nonneg hdiff_nn]
    have hrad : -supportFun 2 w / b = Real.log (1 - α) := by
      rw [hsup, hdiff, neg_mul_eq_mul_neg, neg_neg, mul_div_cancel_left₀ _ hb_pos.ne']
    ext i
    rw [Fin.fin_one_eq_zero i]
    rw [radialAction_apply, hrad, Real.exp_log (sub_pos.2 hα_lt), sub_sub_cancel]
    rcases eq_or_lt_of_le hdiff_nn with hw_eq0 | hw_pos
    · have hlog0 : Real.log (1 - α) = 0 := by
        have : b * (-Real.log (1 - α)) = 0 := by linarith
        rcases mul_eq_zero.1 this with hb0 | hl0
        · exact absurd hb0 hb_pos.ne'
        · linarith
      have hα0 : α = 0 := by
        have := congrArg Real.exp hlog0
        rw [Real.exp_log (sub_pos.2 hα_lt), Real.exp_zero] at this
        linarith
      simp [x', hα0]
    · have hw_neg : w.ofLp 0 < 0 := by linarith
      have hnv : Convex.lpVecNorm 2 w.ofLp = R - q * α := by
        simpa [supportFun_apply, dualExp_two] using hsup
      change -α = (α • ftlSelect 2 w).ofLp 0
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ftlSelect_apply, WithLp.ofLp_toLp,
        dualExp_two, Convex.lpVecNormGrad_apply, hnv, Convex.lpPowerDeriv_of_neg hw_neg, hw0,
        neg_neg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_div,
        div_self hw_pos.ne', mul_neg_one]
  rw [actionOf_apply]
  exact (heff.2.2.1 x' hfix).symm

private lemma exp_inv_sqrt3_lt : Real.exp (-(1 / Real.sqrt 3)) > 54 / 100 := by
  have hsq3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hfrac : 1 / Real.sqrt 3 ≤ 3 / 5 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]
    linarith
  have hexp5 : Real.exp (3 / 5 : ℝ) ^ 5 < (183 / 100 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul, show (5 : ℕ) * (3 / 5 : ℝ) = (3 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    have he1 := Real.exp_one_lt_d9
    have he3 : Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le three_ne_zero
    norm_num at he3 ⊢
    linarith
  have hexp35 : Real.exp (3 / 5 : ℝ) < 183 / 100 := by
    by_contra h
    push Not at h
    exact hexp5.not_ge (pow_le_pow_left₀ (by norm_num) h 5)
  have hexp_le : Real.exp (1 / Real.sqrt 3) < 183 / 100 :=
    (Real.exp_le_exp.2 hfrac).trans_lt hexp35
  rw [Real.exp_neg]
  calc (54 / 100 : ℝ) < (183 / 100 : ℝ)⁻¹ := by norm_num
    _ < (Real.exp (1 / Real.sqrt 3))⁻¹ := inv_strictAnti₀ (Real.exp_pos _) hexp_le

private def sepTwoSeq (lam : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ if Even t then (1 : ℝ) else -(1 - 2 * lam))

private lemma sepTwoSeq_norm (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 16) (t : ℕ) :
    supportFun 2 (sepTwoSeq lam t) ≤ 1 := by
  rw [dimOne_supportFun_two]; dsimp [sepTwoSeq]
  split_ifs
  · simp
  · rw [abs_neg, abs_le]; constructor <;> linarith

private lemma sepTwoSeq_negCumLoss (lam : ℝ) (n : ℕ) :
    negCumLoss (sepTwoSeq lam) n =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ -(lam * (n : ℝ) + if Even n then 0 else 1 - lam)) := by
  induction n with
  | zero => ext i; simp
  | succ k ih =>
    ext i
    rw [negCumLoss_succ, WithLp.ofLp_sub, Pi.sub_apply, ih]
    dsimp [sepTwoSeq]
    by_cases hk : Even k
    · have hko : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
      rw [ite_eq_left hk, ite_eq_left hk, ite_eq_right hko]
      push_cast; ring
    · have hke : Even (k + 1) := by rwa [Nat.even_add_one]
      rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left hke]
      push_cast; ring

private lemma sepTwoSeq_supportFun (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1 / 16) (n : ℕ) :
    supportFun 2 (negCumLoss (sepTwoSeq lam) n) =
      lam * (n : ℝ) + if Even n then 0 else 1 - lam := by
  rw [sepTwoSeq_negCumLoss, dimOne_supportFun_two, abs_neg, abs_of_nonneg]
  split_ifs <;> nlinarith

private lemma sepTwoSeq_ftlRegret (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1 / 16)
    (t : ℕ) (ht : 1 ≤ t) : ftlRegret 2 (sepTwoSeq lam) t = 1 := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ftlRegret_apply, regret_apply, Finset.range_one, Finset.sum_singleton, ftlSeq_apply,
      negCumLoss_zero, ftlSelect_zero, inner_zero_left, zero_add,
      sepTwoSeq_supportFun lam h0 h1 1]
    simp only [Nat.not_even_one, ↓reduceIte, Nat.cast_one]
    ring
  | succ k hk ih =>
    have hk_pos : 0 < lam * (k : ℝ) + if Even k then 0 else 1 - lam := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      split_ifs <;> nlinarith
    have hneg_y : (negCumLoss (sepTwoSeq lam) k).ofLp 0 < 0 := by
      rw [sepTwoSeq_negCumLoss]; linarith [hk_pos]
    have hf_eq : ftlSelect 2 (negCumLoss (sepTwoSeq lam) k) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ -1) := by
      ext i; rw [Fin.fin_one_eq_zero i, ftlSelect_apply, WithLp.ofLp_toLp,
        Convex.lpVecNormGrad_apply, dualExp_two, Convex.lpVecNorm_apply, Fin.sum_univ_one]
      have hsq : (|(negCumLoss (sepTwoSeq lam) k).ofLp 0| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
          |(negCumLoss (sepTwoSeq lam) k).ofLp 0| := by
        rw [← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      rw [hsq, Convex.lpPowerDeriv_of_neg hneg_y, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.rpow_one, Real.rpow_one, abs_of_neg hneg_y, neg_div]
      exact neg_inj.2 (div_self (neg_ne_zero.2 hneg_y.ne))
    have hstep := ftlRegret_succ (by norm_num : (1 : ℝ) < 2) (sepTwoSeq lam) k
    rw [supportBregman_apply, sepTwoSeq_supportFun lam h0 h1 (k + 1), hf_eq] at hstep
    push_cast at hstep
    have hinn : ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)),
        negCumLoss (sepTwoSeq lam) (k + 1)⟫_ℝ =
        lam * ((k : ℝ) + 1) + if Even (k + 1) then 0 else 1 - lam := by
      rw [sepTwoSeq_negCumLoss, PiLp.inner_apply, Fin.sum_univ_one]
      simp [Nat.cast_add, Nat.cast_one]
    linarith

private lemma beta_two_cases (u : ℝ) :
    (u < dStar 1 2 → beta1 1 2 u = Real.sqrt (u + 2) ∧ beta2 1 2 u = 0) ∧
    (dStar 1 2 ≤ u → beta1 1 2 u = Real.sqrt (2 * (u + 2) / 3) ∧
      beta2 1 2 u = Real.sqrt (2 * (u + 2) / 3)) := by
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · rw [beta1_apply, ite_eq_left hlt, epsP_two_eq, one_mul, dualExp_two, ← Real.sqrt_eq_rpow,
      beta2_apply, ite_eq_right (not_le.2 hlt)]
    exact ⟨rfl, rfl⟩
  · have hq_eq : beta2 1 2 u = Real.sqrt (2 * (u + 2) / 3) := by
      rw [beta2_apply, ite_eq_left hge, show mp 2 = 1 by simp [mp_apply],
        show capF2 1 2 = 3 / 2 by rw [capF2_apply]; norm_num]
      congr 1; ring
    rw [beta1_apply, ite_eq_right (not_lt.2 hge)]
    exact ⟨hq_eq, hq_eq⟩

private lemma sepTwo_init_bounds (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1 / 16) :
    let θ := sepTwoSeq lam
    let x := algOneClockAction 2 θ
    let α : ℕ → ℝ := fun t ↦ -(x t).ofLp 0
    let S : ℕ → ℝ := fun t ↦ (algOneClockState 2 θ t).shiftedSum
    α 0 = 0 ∧ α 1 ≤ 1 / 2 ∧ α 2 ≤ 1 / 2 ∧ α 3 ≤ 1 / 2 ∧ α 2 ≤ α 3 ∧
      dStar 1 2 ≤ S 4 := by
  intro θ x α S
  have hsp := (algOneClock_state_spec (d := 1) le_rfl le_rfl θ).1
  have hY_eq := sepTwoSeq_negCumLoss lam
  have hR_eq := sepTwoSeq_supportFun lam h0 h1
  have hx_eq : ∀ t, x t = WithLp.toLp 2 (fun _ : Fin 1 ↦ -α t) := fun t ↦ by
    ext i; rw [Fin.fin_one_eq_zero i]; simp [α]
  have hfoc : ∀ t, 0 ≤ α t ∧ α t < 1 ∧
      beta1 1 2 (S t) * (-Real.log (1 - α t)) + beta2 1 2 (S t) * α t =
        supportFun 2 (negCumLoss θ t) := fun t ↦ by
    obtain ⟨a, ha_mem, ha_act, ha_foc⟩ :=
      dimOne_actionOf_foc (hsp t).2.2.1 (supportFun_nonneg 2 _)
    have hy_eq :
        negCumLoss θ t = WithLp.toLp 2 (fun _ : Fin 1 ↦ -supportFun 2 (negCumLoss θ t)) := by
      ext i; rw [Fin.fin_one_eq_zero i, hR_eq, hY_eq]
    have hxt : x t = actionOf 2 (S t) (negCumLoss θ t) := by
      dsimp [x, S]; rw [algOneClockAction_apply, (hsp t).1]
    rw [hy_eq, ha_act] at hxt
    have hα_eq : α t = a := by dsimp [α]; rw [hxt]; simp
    rw [hα_eq]; exact ⟨ha_mem.1, ha_mem.2, ha_foc⟩
  have hS_step_even : ∀ k : ℕ, S (2 * k + 1) = S (2 * k) + (1 - α (2 * k)) := fun k ↦ by
    have hS1 := (hsp (2 * k + 1)).2.1
    have hS0 := (hsp (2 * k)).2.1
    dsimp [S]; rw [hS1, hS0, shiftedLossSum_apply, shiftedLossSum_apply, Finset.sum_range_succ,
      shiftedLoss_apply, show algOneClockAction 2 θ (2 * k) = x (2 * k) from rfl, hx_eq (2 * k)]
    have hθ_e : θ (2 * k) = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i; simp [θ, sepTwoSeq, even_two_mul k]
    rw [hθ_e, dimOne_supportFun_two]; simp [PiLp.inner_apply]; ring
  have hS_step_odd : ∀ k : ℕ,
      S (2 * k + 2) = S (2 * k + 1) + (1 - 2 * lam) * (1 + α (2 * k + 1)) := fun k ↦ by
    have hS1 := (hsp (2 * k + 2)).2.1
    have hS0 := (hsp (2 * k + 1)).2.1
    dsimp [S]; rw [hS1, hS0, shiftedLossSum_apply, shiftedLossSum_apply, Finset.sum_range_succ,
      shiftedLoss_apply, show algOneClockAction 2 θ (2 * k + 1) = x (2 * k + 1) from rfl,
      hx_eq (2 * k + 1)]
    have hθ_o : θ (2 * k + 1) = WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 - 2 * lam)) := by
      ext i; simp [θ, sepTwoSeq, Nat.not_even_two_mul_add_one k]
    rw [hθ_o, dimOne_supportFun_two, abs_neg, abs_of_nonneg (by linarith)]
    simp [PiLp.inner_apply]; ring
  have hS0 : S 0 = 0 := by simp [S, (hsp 0).2.1, shiftedLossSum_apply]
  have hα0_eq : α 0 = 0 := by
    have h0' := (hfoc 0).2.2
    rw [hR_eq 0, ite_eq_left (by decide : Even 0), Nat.cast_zero, mul_zero, add_zero] at h0'
    have hb0 := (beta_pos_and_actionOf_mem (d := 1) le_rfl le_rfl (hsp 0).2.2.1 0).1
    have hq0 := (beta_pos_and_actionOf_mem (d := 1) le_rfl le_rfl (hsp 0).2.2.1 0).2.1
    have ha0 := (hfoc 0).1; have ha1 := (hfoc 0).2.1
    have hlog_nn : 0 ≤ -Real.log (1 - α 0) :=
      neg_nonneg.2 (Real.log_nonpos (sub_pos.2 ha1).le (by linarith))
    have hb_zero : beta1 1 2 (S 0) * (-Real.log (1 - α 0)) = 0 := by
      nlinarith [mul_nonneg hq0 ha0]
    rcases mul_eq_zero.1 hb_zero with hb0' | hl0
    · exact absurd hb0' hb0.ne'
    · have h1' : Real.log (1 - α 0) = 0 := by linarith
      have h2' := congrArg Real.exp h1'
      rw [Real.exp_log (sub_pos.2 ha1), Real.exp_zero] at h2'
      linarith
  have hS1 : S 1 = 1 := by simpa [hα0_eq, hS0] using hS_step_even 0
  have hS1_lt : S 1 < dStar 1 2 := by linarith [dStar_one_two_gt.1]
  have hα1_eq : α 1 = 1 - Real.exp (-(1 / Real.sqrt 3)) := by
    obtain ⟨hb1, hq1⟩ := (beta_two_cases (S 1)).1 hS1_lt
    have hf1 := (hfoc 1).2.2
    rw [hR_eq 1, ite_eq_right Nat.not_even_one, hb1, hq1, hS1] at hf1
    simp only [Nat.cast_one, zero_mul, add_zero, show (1 : ℝ) + 2 = 3 by norm_num] at hf1
    have hl : -Real.log (1 - α 1) = 1 / Real.sqrt 3 :=
      eq_div_of_mul_eq (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
        (by linarith : (-Real.log (1 - α 1)) * Real.sqrt 3 = 1)
    have hlog1 : Real.log (1 - α 1) = -(1 / Real.sqrt 3) := by linarith
    have hexp1 := congrArg Real.exp hlog1
    rw [Real.exp_log (sub_pos.2 (hfoc 1).2.1)] at hexp1
    linarith
  have hα1_lt : α 1 < 46 / 100 := by rw [hα1_eq]; linarith [exp_inv_sqrt3_lt]
  have hα1_le : α 1 ≤ 1 / 2 := by linarith
  have hS2_bd : 15 / 8 ≤ S 2 ∧ S 2 ≤ 2 + α 1 := by
    rw [hS_step_odd 0, hS1, show 2 * 0 + 1 = 1 by rfl]
    have hα1_nn := (hfoc 1).1
    have h78 : 7 / 8 ≤ 1 - 2 * lam := by linarith only [h1]
    have h98 : 1 - 2 * lam ≤ 1 := by linarith only [h0]
    exact ⟨by nlinarith only [h78, hα1_nn], by nlinarith only [h98, hα1_nn]⟩
  have hS2_lt : S 2 < dStar 1 2 := by linarith [hS2_bd.2, hα1_lt, dStar_one_two_gt.1]
  have hα2_eq : α 2 = 1 - Real.exp (-(2 * lam / Real.sqrt (S 2 + 2))) := by
    obtain ⟨hb2, hq2⟩ := (beta_two_cases (S 2)).1 hS2_lt
    have hf2 := (hfoc 2).2.2
    rw [hR_eq 2, ite_eq_left (by decide : Even 2), hb2, hq2] at hf2
    simp only [Nat.cast_ofNat, zero_mul, add_zero] at hf2
    have hsb : Real.sqrt (S 2 + 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hlog2 : Real.log (1 - α 2) = -(2 * lam / Real.sqrt (S 2 + 2)) := by
      have heq := eq_div_of_mul_eq hsb
        (by linarith : (-Real.log (1 - α 2)) * Real.sqrt (S 2 + 2) = lam * 2)
      rw [← neg_neg (Real.log (1 - α 2)), heq]; ring
    have hexp2 := congrArg Real.exp hlog2
    rw [Real.exp_log (sub_pos.2 (hfoc 2).2.1)] at hexp2
    linarith
  have hα2_lt : α 2 < 1 / 10 := by
    rw [hα2_eq]
    have hsq : 5 / 4 < Real.sqrt (S 2 + 2) := by
      nlinarith [Real.sqrt_nonneg (S 2 + 2), Real.sq_sqrt (by linarith : 0 ≤ S 2 + 2), hS2_bd.1]
    have harg : 2 * lam / Real.sqrt (S 2 + 2) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlt := Real.add_one_lt_exp (by
      have : 0 < 2 * lam / Real.sqrt (S 2 + 2) := div_pos (by linarith) (by linarith)
      linarith : -(2 * lam / Real.sqrt (S 2 + 2)) ≠ 0)
    linarith
  have hα2_le : α 2 ≤ 1 / 2 := by linarith
  have hS3_bd : 15 / 8 ≤ S 3 ∧ S 3 < dStar 1 2 := by
    rw [hS_step_even 1]
    exact ⟨by linarith [hS2_bd.1, hα2_lt], by linarith [hS2_bd.2, hα1_lt, dStar_one_two_gt.1,
      (hfoc 2).1]⟩
  have hα3_eq : α 3 = 1 - Real.exp (-((1 + 2 * lam) / Real.sqrt (S 3 + 2))) := by
    obtain ⟨hb3, hq3⟩ := (beta_two_cases (S 3)).1 hS3_bd.2
    have hf3 := (hfoc 3).2.2
    rw [hR_eq 3, ite_eq_right (by decide : ¬ Even 3), hb3, hq3] at hf3
    simp only [Nat.cast_ofNat, zero_mul, add_zero] at hf3
    have hsb : Real.sqrt (S 3 + 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hlog3 : Real.log (1 - α 3) = -((1 + 2 * lam) / Real.sqrt (S 3 + 2)) := by
      have heq := eq_div_of_mul_eq hsb (by linarith :
        (-Real.log (1 - α 3)) * Real.sqrt (S 3 + 2) = lam * 3 + (1 - lam))
      rw [← neg_neg (Real.log (1 - α 3)), heq]; ring
    have hexp3 := congrArg Real.exp hlog3
    rw [Real.exp_log (sub_pos.2 (hfoc 3).2.1)] at hexp3
    linarith
  have hα3_le : α 3 ≤ 1 / 2 := by
    rw [hα3_eq]
    have hsq3 : 195 / 100 ≤ Real.sqrt (S 3 + 2) := by
      nlinarith [Real.sqrt_nonneg (S 3 + 2), Real.sq_sqrt (by linarith : 0 ≤ S 3 + 2), hS3_bd.1]
    have hlog2 := Real.log_two_gt_d9
    have harg : (1 + 2 * lam) / Real.sqrt (S 3 + 2) ≤ Real.log 2 := by
      have h1' : (1 + 2 * lam) / Real.sqrt (S 3 + 2) ≤ (9 / 8) / (195 / 100) :=
        div_le_div₀ (by linarith) (by linarith) (by norm_num) hsq3
      linarith
    have hexp_ge : 1 / 2 ≤ Real.exp (-((1 + 2 * lam) / Real.sqrt (S 3 + 2))) := by
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      have hexp2 : Real.exp ((1 + 2 * lam) / Real.sqrt (S 3 + 2)) ≤ 2 := by
        simpa [Real.exp_log zero_lt_two] using Real.exp_le_exp.2 harg
      exact inv_anti₀ (Real.exp_pos _) hexp2
    linarith
  have hα2_le_α3 : α 2 ≤ α 3 := by
    rw [hα2_eq, hα3_eq]
    have hsq2 : 195 / 100 ≤ Real.sqrt (S 2 + 2) := by
      nlinarith [Real.sqrt_nonneg (S 2 + 2), Real.sq_sqrt (by linarith : 0 ≤ S 2 + 2), hS2_bd.1]
    have hsq3 : Real.sqrt (S 3 + 2) ≤ 25 / 10 := by
      nlinarith [Real.sqrt_nonneg (S 3 + 2), Real.sq_sqrt (by linarith : 0 ≤ S 3 + 2),
        hS3_bd.2, dStar_one_two_gt.2]
    have hsq3_pos : 0 < Real.sqrt (S 3 + 2) := Real.sqrt_pos.2 (by linarith [hS3_bd.1])
    have h1' : 2 * lam / Real.sqrt (S 2 + 2) ≤ (1 + 2 * lam) / Real.sqrt (S 3 + 2) := by
      calc 2 * lam / Real.sqrt (S 2 + 2) ≤ (1 / 8) / (195 / 100) := by gcongr; linarith
        _ ≤ 1 / (25 / 10) := by norm_num
        _ ≤ (1 + 2 * lam) / Real.sqrt (S 3 + 2) := div_le_div₀ (by positivity) (by linarith)
            hsq3_pos hsq3
    linarith [Real.exp_le_exp.2 (by linarith : -((1 + 2 * lam) / Real.sqrt (S 3 + 2)) ≤
      -(2 * lam / Real.sqrt (S 2 + 2)))]
  have hreg_pair : ∀ k : ℕ,
      regret 2 x θ (2 * k + 2) - regret 2 x θ (2 * k) =
        2 * lam * (1 - α (2 * k + 1)) + (α (2 * k + 1) - α (2 * k)) := fun k ↦ by
    rw [regret_apply, regret_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      hx_eq (2 * k), hx_eq (2 * k + 1), hR_eq (2 * k + 2), hR_eq (2 * k)]
    have hθ_e : θ (2 * k) = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i; simp [θ, sepTwoSeq, even_two_mul k]
    have hθ_o : θ (2 * k + 1) = WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 - 2 * lam)) := by
      ext i; simp [θ, sepTwoSeq, Nat.not_even_two_mul_add_one k]
    rw [hθ_e, hθ_o]
    simp only [PiLp.inner_apply, Fin.sum_univ_one, Fin.isValue, RCLike.inner_apply,
      conj_trivial, even_two_mul, ↓reduceIte, show 2 * k + 2 = 2 * (k + 1) by ring]
    push_cast; ring
  have hreg2 : lam ≤ regret 2 x θ 2 := by
    have h0' : regret 2 x θ 0 = 0 := by
      simp [regret_apply, supportFun_zero (by norm_num : (1 : ℝ) < 2)]
    have hp0 := hreg_pair 0
    simp only [mul_zero, zero_add] at hp0
    have hα1_nn := (hfoc 1).1
    nlinarith only [hp0, h0', hα1_le, hα1_nn, hα0_eq, h0]
  have hreg4 : 2 * lam ≤ regret 2 x θ 4 := by
    have hp1 := hreg_pair 1
    nlinarith only [hp1, hreg2, hα3_le, hα2_le_α3, h0]
  have hS4_ge : dStar 1 2 ≤ S 4 := by
    have hdec := shiftedLossSum_eq_slack_add_regret 2 x θ 4
    have hS4_eq : S 4 = shiftedLossSum 2 x θ 4 := (hsp 4).2.1
    have hΔ4 : slack 2 θ 4 = 4 - 8 * lam := by
      rw [slack_apply, hR_eq 4, ite_eq_left (by decide : Even 4)]
      have hH4 : cumLossNorm 2 θ 4 = 4 - 4 * lam := by
        rw [cumLossNorm_apply, show (4 : ℕ) = 2 * 2 by rfl]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have he0 : supportFun 2 (θ 0) = 1 := by
          rw [dimOne_supportFun_two]; simp [θ, sepTwoSeq]
        have ho1 : supportFun 2 (θ 1) = 1 - 2 * lam := by
          rw [dimOne_supportFun_two]
          simp only [θ, sepTwoSeq, WithLp.ofLp_toLp, Nat.not_even_one, ↓reduceIte]
          rw [abs_of_nonpos (by linarith)]; ring
        have he2 : supportFun 2 (θ 2) = 1 := by
          rw [dimOne_supportFun_two]; simp [θ, sepTwoSeq, show Even 2 by decide]
        have ho3 : supportFun 2 (θ 3) = 1 - 2 * lam := by
          rw [dimOne_supportFun_two]
          simp only [θ, sepTwoSeq, WithLp.ofLp_toLp, show ¬ Even 3 by decide, ↓reduceIte]
          rw [abs_of_nonpos (by linarith)]; ring
        rw [he0, ho1, he2, ho3]; ring
      rw [hH4]; push_cast; ring
    have : 7 / 2 ≤ S 4 := by linarith [hS4_eq, hdec, hΔ4, hreg4, h1]
    linarith [dStar_one_two_gt.2]
  exact ⟨hα0_eq, hα1_le, hα2_le, hα3_le, hα2_le_α3, hS4_ge⟩

private lemma even_telesc_sum (f : ℕ → ℝ) (M : ℕ) :
    f (M + M) - f 0 = ∑ k ∈ Finset.range M, (f (2 * k + 2) - f (2 * k)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, show m + 1 + (m + 1) = 2 * m + 2 by ring,
      show m + m = 2 * m by ring]
    ring

private lemma three_div_two_lt_three_sqrt_two : (3 / 2 : ℝ) < 3 * Real.sqrt 2 := by
  nlinarith only [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma sepTwoSeq_foc (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1 / 16) (t : ℕ) :
    let α : ℝ := -(algOneClockAction 2 (sepTwoSeq lam) t).ofLp 0
    let S : ℝ := (algOneClockState 2 (sepTwoSeq lam) t).shiftedSum
    0 ≤ α ∧ α < 1 ∧
      beta1 1 2 S * (-Real.log (1 - α)) + beta2 1 2 S * α =
        supportFun 2 (negCumLoss (sepTwoSeq lam) t) := by
  intro α S
  have hsp := (algOneClock_state_spec (d := 1) le_rfl le_rfl (sepTwoSeq lam)).1
  have hY_eq := sepTwoSeq_negCumLoss lam
  have hR_eq := sepTwoSeq_supportFun lam h0 h1
  obtain ⟨a, ha_mem, ha_act, ha_foc⟩ :=
    dimOne_actionOf_foc (hsp t).2.2.1 (supportFun_nonneg 2 _)
  have hy_eq : negCumLoss (sepTwoSeq lam) t =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ -supportFun 2 (negCumLoss (sepTwoSeq lam) t)) := by
    ext i; rw [Fin.fin_one_eq_zero i, hR_eq, hY_eq]
  have hxt : algOneClockAction 2 (sepTwoSeq lam) t =
      actionOf 2 S (negCumLoss (sepTwoSeq lam) t) := by
    dsimp [S]; rw [algOneClockAction_apply, (hsp t).1]
  rw [hy_eq, ha_act] at hxt
  have hα_eq : α = a := by dsimp [α]; rw [hxt]; simp
  rw [hα_eq]
  exact ⟨ha_mem.1, ha_mem.2, ha_foc⟩

private lemma sepTwoSeq_S_mono (lam : ℝ) :
    Monotone (fun t ↦ (algOneClockState 2 (sepTwoSeq lam) t).shiftedSum) := by
  have hsp := (algOneClock_state_spec (d := 1) le_rfl le_rfl (sepTwoSeq lam)).1
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [(hsp (t + 1)).2.1, (hsp t).2.1, shiftedLossSum_apply, shiftedLossSum_apply,
    Finset.sum_range_succ]
  exact le_add_of_nonneg_right (shiftedLoss_nonneg (by norm_num) (hsp t).2.2.2 _)

private lemma sepTwoSeq_S_ge_step (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1 / 16) (n : ℕ)
    (hn : ∀ t < n, -(algOneClockAction 2 (sepTwoSeq lam) t).ofLp 0 ≤ 1 / 2) :
    (3 : ℝ) * (n : ℝ) / 8 ≤ (algOneClockState 2 (sepTwoSeq lam) n).shiftedSum := by
  have hsp := (algOneClock_state_spec (d := 1) le_rfl le_rfl (sepTwoSeq lam)).1
  induction n with
  | zero => simp
  | succ k ih =>
    have ih' := ih fun t ht ↦ hn t (Nat.lt_succ_of_lt ht)
    have hSk : (algOneClockState 2 (sepTwoSeq lam) (k + 1)).shiftedSum =
        (algOneClockState 2 (sepTwoSeq lam) k).shiftedSum +
          shiftedLoss 2 (algOneClockAction 2 (sepTwoSeq lam) k) (sepTwoSeq lam k) := by
      rw [(hsp (k + 1)).2.1, (hsp k).2.1, shiftedLossSum_apply, shiftedLossSum_apply,
        Finset.sum_range_succ]
    have hx_eq : algOneClockAction 2 (sepTwoSeq lam) k =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ -(-(algOneClockAction 2 (sepTwoSeq lam) k).ofLp 0)) := by
      ext i; rw [Fin.fin_one_eq_zero i]; simp
    have hstep : 3 / 8 ≤
        shiftedLoss 2 (algOneClockAction 2 (sepTwoSeq lam) k) (sepTwoSeq lam k) := by
      rw [shiftedLoss_apply, hx_eq, dimOne_supportFun_two]
      dsimp [sepTwoSeq]
      have hαk_le := hn k (Nat.lt_succ_self k)
      have hαk_nn := (sepTwoSeq_foc lam h0 h1 k).1
      split_ifs
      · simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, abs_one]
        linarith only [hαk_le]
      · simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
        rw [abs_neg, abs_of_nonneg (by linarith only [h1])]
        nlinarith only [hαk_le, hαk_nn, h1]
    push_cast; linarith only [ih', hSk, hstep]

private lemma sepTwoSeq_alpha_bound (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1 / 16)
    (T : ℕ) (hlam_T : lam ≤ 1 / (8 * Real.sqrt T))
    (hS4_ge : dStar 1 2 ≤ (algOneClockState 2 (sepTwoSeq lam) 4).shiftedSum)
    (hinit : -(algOneClockAction 2 (sepTwoSeq lam) 0).ofLp 0 = 0 ∧
      -(algOneClockAction 2 (sepTwoSeq lam) 1).ofLp 0 ≤ 1 / 2 ∧
      -(algOneClockAction 2 (sepTwoSeq lam) 2).ofLp 0 ≤ 1 / 2 ∧
      -(algOneClockAction 2 (sepTwoSeq lam) 3).ofLp 0 ≤ 1 / 2)
    (n : ℕ) (hn : n ≤ T) :
    -(algOneClockAction 2 (sepTwoSeq lam) n).ofLp 0 ≤ 1 / 2 := by
  let α : ℕ → ℝ := fun t ↦ -(algOneClockAction 2 (sepTwoSeq lam) t).ofLp 0
  let S : ℕ → ℝ := fun t ↦ (algOneClockState 2 (sepTwoSeq lam) t).shiftedSum
  have hsp := (algOneClock_state_spec (d := 1) le_rfl le_rfl (sepTwoSeq lam)).1
  have hR_eq := sepTwoSeq_supportFun lam h0 h1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | h4n
    · interval_cases n
      · linarith only [hinit.1]
      · exact hinit.2.1
      · exact hinit.2.2.1
      · exact hinit.2.2.2
    · have hprev : ∀ t < n, α t ≤ 1 / 2 := fun t ht ↦ ih t ht (ht.le.trans hn)
      have hSn_ge : 3 * (n : ℝ) / 8 ≤ S n := sepTwoSeq_S_ge_step lam h0 h1 n hprev
      have hSn_ds : dStar 1 2 ≤ S n := hS4_ge.trans (sepTwoSeq_S_mono lam h4n)
      obtain ⟨hb_q, hq_q⟩ := (beta_two_cases (S n)).2 hSn_ds
      have hf := (sepTwoSeq_foc lam h0 h1 n).2.2
      change beta1 1 2 (S n) * (-Real.log (1 - α n)) + beta2 1 2 (S n) * α n =
        supportFun 2 (negCumLoss (sepTwoSeq lam) n) at hf
      rw [hb_q, hq_q] at hf
      have hα_nn := (sepTwoSeq_foc lam h0 h1 n).1
      have hα_lt := (sepTwoSeq_foc lam h0 h1 n).2.1
      have hlog_ge : α n ≤ -Real.log (1 - α n) := by
        linarith only [Real.log_le_sub_one_of_pos (sub_pos.2 hα_lt)]
      set qn := Real.sqrt (2 * (S n + 2) / 3)
      have hqn_pos : 0 < qn := Real.sqrt_pos.2 (by linarith only [(hsp n).2.2.1])
      have h2qα : 2 * qn * α n ≤ supportFun 2 (negCumLoss (sepTwoSeq lam) n) := by
        nlinarith only [hf, hlog_ge, hqn_pos]
      have hR_up : supportFun 2 (negCumLoss (sepTwoSeq lam) n) ≤ lam * (n : ℝ) + 1 := by
        rw [hR_eq]; split_ifs <;> linarith only [h0]
      have hqn_sq : (2 : ℝ) / 3 * (3 * (n : ℝ) / 8 + 2) ≤ qn ^ 2 := by
        dsimp [qn]
        rw [Real.sq_sqrt (by linarith only [(hsp n).2.2.1])]
        linarith only [hSn_ge]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hnum_sq : (lam * (n : ℝ) + 1) ^ 2 ≤ (13 / 24 : ℝ) * (3 * (n : ℝ) / 8 + 2) := by
        have hn_leT : (n : ℝ) ≤ T := by exact_mod_cast hn
        have hT_pos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
        have hlam_n : lam * (n : ℝ) ≤ Real.sqrt n / 8 := by
          have h1' : lam * (n : ℝ) ≤ (1 / (8 * Real.sqrt T)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hlam_T hn_pos.le
          have h2' : Real.sqrt n * Real.sqrt n ≤ Real.sqrt T * Real.sqrt n :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hn_leT) (Real.sqrt_nonneg n)
          rw [Real.mul_self_sqrt hn_pos.le] at h2'
          have h3' : (1 / (8 * Real.sqrt T)) * (n : ℝ) ≤ Real.sqrt n / 8 := by
            rw [one_div_mul_eq_div,
              div_le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 hT_pos)) (by norm_num)]
            linarith only [h2']
          exact h1'.trans h3'
        have hsq1 : (lam * (n : ℝ) + 1) ^ 2 ≤ (Real.sqrt n / 8 + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hlam_n]) 2
        have hsq2 : (Real.sqrt n / 8 + 1) ^ 2 ≤ (13 / 24 : ℝ) * (3 * (n : ℝ) / 8 + 2) := by
          nlinarith only [sq_nonneg (3 * Real.sqrt n - 2), Real.sq_sqrt hn_pos.le]
        exact hsq1.trans hsq2
      have hα_sq_prod : (8 / 3 : ℝ) * (3 * (n : ℝ) / 8 + 2) * α n ^ 2 ≤
          (13 / 24 : ℝ) * (3 * (n : ℝ) / 8 + 2) := by
        have h4q : (8 / 3 : ℝ) * (3 * (n : ℝ) / 8 + 2) ≤ 4 * qn ^ 2 := by linarith only [hqn_sq]
        calc (8 / 3 : ℝ) * (3 * (n : ℝ) / 8 + 2) * α n ^ 2
            ≤ (4 * qn ^ 2) * α n ^ 2 := mul_le_mul_of_nonneg_right h4q (sq_nonneg _)
          _ = (2 * qn * α n) ^ 2 := by ring
          _ ≤ (lam * (n : ℝ) + 1) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (h2qα.trans hR_up) 2
          _ ≤ (13 / 24 : ℝ) * (3 * (n : ℝ) / 8 + 2) := hnum_sq
      have hden_pos : 0 < 3 * (n : ℝ) / 8 + 2 := by positivity
      have hmul : (8 / 3 * α n ^ 2) * (3 * (n : ℝ) / 8 + 2) ≤
          (13 / 24) * (3 * (n : ℝ) / 8 + 2) := by linarith only [hα_sq_prod]
      have hα_sq : α n ^ 2 ≤ 13 / 64 := by linarith only [le_of_mul_le_mul_right hmul hden_pos]
      have : α n < 1 / 2 := by nlinarith only [hα_sq, hα_nn]
      exact this.le

private lemma sepTwoSeq_alpha_inc (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1 / 16)
    (T : ℕ) (hS4_ge : dStar 1 2 ≤ (algOneClockState 2 (sepTwoSeq lam) 4).shiftedSum)
    (hα_bound : ∀ n ≤ T, -(algOneClockAction 2 (sepTwoSeq lam) n).ofLp 0 ≤ 1 / 2)
    (k : ℕ) (hk : 2 ≤ k) (hkt : 2 * k + 1 < T) :
    -(algOneClockAction 2 (sepTwoSeq lam) (2 * k)).ofLp 0 ≤
      -(algOneClockAction 2 (sepTwoSeq lam) (2 * k + 1)).ofLp 0 := by
  let α : ℕ → ℝ := fun t ↦ -(algOneClockAction 2 (sepTwoSeq lam) t).ofLp 0
  let S : ℕ → ℝ := fun t ↦ (algOneClockState 2 (sepTwoSeq lam) t).shiftedSum
  have hsp := (algOneClock_state_spec (d := 1) le_rfl le_rfl (sepTwoSeq lam)).1
  have hR_eq := sepTwoSeq_supportFun lam h0 h1
  have hR_pair : supportFun 2 (negCumLoss (sepTwoSeq lam) (2 * k + 1)) =
      supportFun 2 (negCumLoss (sepTwoSeq lam) (2 * k)) + 1 := by
    rw [hR_eq, hR_eq, ite_eq_left (even_two_mul k),
      ite_eq_right (Nat.not_even_two_mul_add_one k)]
    push_cast; ring
  have hS_step_even : S (2 * k + 1) = S (2 * k) + (1 - α (2 * k)) := by
    dsimp [S]; rw [(hsp (2 * k + 1)).2.1, (hsp (2 * k)).2.1, shiftedLossSum_apply,
      shiftedLossSum_apply, Finset.sum_range_succ, shiftedLoss_apply]
    have hx_e : algOneClockAction 2 (sepTwoSeq lam) (2 * k) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ -α (2 * k)) := by
      ext i; rw [Fin.fin_one_eq_zero i]; simp [α]
    have hθ_e : sepTwoSeq lam (2 * k) = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i; simp [sepTwoSeq, even_two_mul k]
    rw [hx_e, hθ_e, dimOne_supportFun_two]; simp [PiLp.inner_apply]; ring
  have hk4 : 4 ≤ 2 * k := by omega
  have hSk_ds : dStar 1 2 ≤ S (2 * k) := hS4_ge.trans (sepTwoSeq_S_mono lam hk4)
  have hSk1_ds : dStar 1 2 ≤ S (2 * k + 1) := hSk_ds.trans (sepTwoSeq_S_mono lam (Nat.le_succ _))
  obtain ⟨hb0, hq0⟩ := (beta_two_cases (S (2 * k))).2 hSk_ds
  obtain ⟨hb1, hq1⟩ := (beta_two_cases (S (2 * k + 1))).2 hSk1_ds
  set q0 := Real.sqrt (2 * (S (2 * k) + 2) / 3)
  set q1 := Real.sqrt (2 * (S (2 * k + 1) + 2) / 3)
  have hq0_ge : Real.sqrt 2 ≤ q0 := by
    apply Real.sqrt_le_sqrt
    linarith only [dStar_one_two_gt.1, hSk_ds]
  have hq0_pos : 0 < q0 := lt_of_lt_of_le (Real.sqrt_pos.2 zero_lt_two) hq0_ge
  have hq1_ge : q0 ≤ q1 :=
    Real.sqrt_le_sqrt (by linarith only [sepTwoSeq_S_mono lam (Nat.le_succ (2 * k))])
  have hdiff_S : S (2 * k + 1) - S (2 * k) ≤ 1 := by
    linarith only [hS_step_even, (sepTwoSeq_foc lam h0 h1 (2 * k)).1]
  have hq_sq_diff : q1 ^ 2 - q0 ^ 2 ≤ 2 / 3 := by
    dsimp [q1, q0]
    rw [Real.sq_sqrt (by linarith only [dStar_one_two_gt.1, hSk1_ds]),
      Real.sq_sqrt (by linarith only [dStar_one_two_gt.1, hSk_ds])]
    linarith only [hdiff_S]
  have hq_diff : q1 - q0 ≤ 1 / (3 * Real.sqrt 2) := by
    have hsum : 2 * Real.sqrt 2 ≤ q1 + q0 := by linarith only [hq0_ge, hq1_ge]
    have hmul : (q1 - q0) * (2 * Real.sqrt 2) ≤ 2 / 3 := by
      calc (q1 - q0) * (2 * Real.sqrt 2) ≤ (q1 - q0) * (q1 + q0) :=
            mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hq1_ge)
        _ = q1 ^ 2 - q0 ^ 2 := by ring
        _ ≤ 2 / 3 := hq_sq_diff
    rw [le_div_iff₀ (by positivity)]
    linarith only [hmul]
  have hf0 := (sepTwoSeq_foc lam h0 h1 (2 * k)).2.2
  have hf1 := (sepTwoSeq_foc lam h0 h1 (2 * k + 1)).2.2
  change beta1 1 2 (S (2 * k)) * (-Real.log (1 - α (2 * k))) +
    beta2 1 2 (S (2 * k)) * α (2 * k) =
    supportFun 2 (negCumLoss (sepTwoSeq lam) (2 * k)) at hf0
  change beta1 1 2 (S (2 * k + 1)) * (-Real.log (1 - α (2 * k + 1))) +
    beta2 1 2 (S (2 * k + 1)) * α (2 * k + 1) =
    supportFun 2 (negCumLoss (sepTwoSeq lam) (2 * k + 1)) at hf1
  rw [hb0, hq0] at hf0
  rw [hb1, hq1] at hf1
  by_contra hlt
  push Not at hlt
  have hα0_le : α (2 * k) ≤ 1 / 2 := hα_bound (2 * k) (by omega)
  have hα0_lt := (sepTwoSeq_foc lam h0 h1 (2 * k)).2.1
  let g : ℝ → ℝ := fun a ↦ -Real.log (1 - a) + a
  have hg_lt : g (α (2 * k + 1)) < g (α (2 * k)) := by
    have h1' : 0 < 1 - α (2 * k) := sub_pos.2 hα0_lt
    have h2' : 1 - α (2 * k) < 1 - α (2 * k + 1) := by linarith only [hlt]
    have hl : Real.log (1 - α (2 * k)) < Real.log (1 - α (2 * k + 1)) := Real.log_lt_log h1' h2'
    dsimp [g]; linarith only [hl, hlt]
  have hg_le : g (α (2 * k)) ≤ Real.log 2 + 1 / 2 := by
    have h1' : (1 / 2 : ℝ) ≤ 1 - α (2 * k) := by linarith only [hα0_le]
    have hl := Real.log_le_log (by norm_num) h1'
    rw [one_div, Real.log_inv] at hl
    dsimp [g]; linarith only [hl, hα0_le]
  have hlog2_lt : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := by
      linarith only [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    simpa [Real.log_exp] using Real.log_lt_log zero_lt_two this
  have hprod_lt : (q1 - q0) * g (α (2 * k)) < 1 := by
    have hg_nn : 0 ≤ g (α (2 * k)) := by
      have ha0 := (sepTwoSeq_foc lam h0 h1 (2 * k)).1
      have hln := Real.log_nonpos (sub_pos.2 hα0_lt).le (by linarith only [ha0])
      dsimp [g]; linarith only [ha0, hln]
    have h3 : (3 / 2 : ℝ) < 3 * Real.sqrt 2 := three_div_two_lt_three_sqrt_two
    calc (q1 - q0) * g (α (2 * k))
        ≤ (1 / (3 * Real.sqrt 2)) * (Real.log 2 + 1 / 2) :=
          mul_le_mul hq_diff hg_le hg_nn (by positivity)
      _ < (1 / (3 * Real.sqrt 2)) * (3 / 2 : ℝ) := by gcongr; linarith only [hlog2_lt]
      _ < 1 := by
          rw [one_div_mul_eq_div, div_lt_one (by positivity)]; exact h3
  have hR0 : q0 * g (α (2 * k)) = supportFun 2 (negCumLoss (sepTwoSeq lam) (2 * k)) := by
    dsimp [g, q0] at *; linarith only [hf0]
  have hR1 : q1 * g (α (2 * k + 1)) = supportFun 2 (negCumLoss (sepTwoSeq lam) (2 * k + 1)) := by
    dsimp [g, q1] at *; linarith only [hf1]
  have hstrict : q1 * g (α (2 * k + 1)) < q1 * g (α (2 * k)) :=
    mul_lt_mul_of_pos_left hg_lt (lt_of_lt_of_le hq0_pos hq1_ge)
  have hdiff_prod : q1 * g (α (2 * k)) - q0 * g (α (2 * k)) =
      (q1 - q0) * g (α (2 * k)) := by ring
  linarith only [hR0, hR1, hstrict, hdiff_prod, hprod_lt, hR_pair]

/-- Proposition `prop:standalone-separation` part (a): at `p = 2, d = 1`, for every even `T ≥ 4`,
the alternating sequence `1, -(1 - 2λ)` with `λ = 1/(8√T)` satisfies `h(Y_t) ≥ λ t`,
`Reg_t^{FTL} = 1` (`1 ≤ t ≤ T`), and `Reg_T ≥ √T / 16` for Algorithm 1. -/
theorem standalone_separation_two (T : ℕ) (hT4 : 4 ≤ T) (hTe : Even T) :
    let lam : ℝ := 1 / (8 * Real.sqrt T)
    let θ : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 (fun _ ↦ if Even t then (1 : ℝ) else -(1 - 2 * lam))
    (∀ t, supportFun 2 (θ t) ≤ 1) ∧
    (∀ t, 1 ≤ t → t ≤ T → lam * (t : ℝ) ≤ supportFun 2 (negCumLoss θ t)) ∧
    (∀ t, 1 ≤ t → ftlRegret 2 θ t = 1) ∧
    Real.sqrt T / 16 ≤ regret 2 (algOneClockAction 2 θ) θ T := by
  intro lam _θ
  change (∀ t, supportFun 2 (sepTwoSeq lam t) ≤ 1) ∧
    (∀ t, 1 ≤ t → t ≤ T → lam * (t : ℝ) ≤ supportFun 2 (negCumLoss (sepTwoSeq lam) t)) ∧
    (∀ t, 1 ≤ t → ftlRegret 2 (sepTwoSeq lam) t = 1) ∧
    Real.sqrt T / 16 ≤ regret 2 (algOneClockAction 2 (sepTwoSeq lam)) (sepTwoSeq lam) T
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqT_ge2 : (2 : ℝ) ≤ Real.sqrt T := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hT4)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_le : lam ≤ 1 / 16 := by
    dsimp [lam]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsqT_ge2]
  have hθ_bd := sepTwoSeq_norm lam hlam_pos.le hlam_le
  have hR_eq := sepTwoSeq_supportFun lam hlam_pos hlam_le
  have hR_ge : ∀ t, 1 ≤ t → t ≤ T → lam * (t : ℝ) ≤ supportFun 2 (negCumLoss (sepTwoSeq lam) t) :=
    fun t _ _ ↦ by rw [hR_eq]; split_ifs <;> linarith only [hlam_le]
  have hftl_eq := sepTwoSeq_ftlRegret lam hlam_pos hlam_le
  let x := algOneClockAction 2 (sepTwoSeq lam)
  let α : ℕ → ℝ := fun t ↦ -(x t).ofLp 0
  have hx_eq : ∀ t, x t = WithLp.toLp 2 (fun _ : Fin 1 ↦ -α t) := fun t ↦ by
    ext i; rw [Fin.fin_one_eq_zero i]; simp [α]
  have hreg_pair : ∀ k : ℕ,
      regret 2 x (sepTwoSeq lam) (2 * k + 2) - regret 2 x (sepTwoSeq lam) (2 * k) =
        2 * lam * (1 - α (2 * k + 1)) + (α (2 * k + 1) - α (2 * k)) := fun k ↦ by
    rw [regret_apply, regret_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      hx_eq (2 * k), hx_eq (2 * k + 1), hR_eq (2 * k + 2), hR_eq (2 * k)]
    have hθ_e : sepTwoSeq lam (2 * k) = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i; simp [sepTwoSeq, even_two_mul k]
    have hθ_o : sepTwoSeq lam (2 * k + 1) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 - 2 * lam)) := by
      ext i; simp [sepTwoSeq, Nat.not_even_two_mul_add_one k]
    rw [hθ_e, hθ_o]
    simp only [PiLp.inner_apply, Fin.sum_univ_one, Fin.isValue, RCLike.inner_apply,
      conj_trivial, even_two_mul, ↓reduceIte, show 2 * k + 2 = 2 * (k + 1) by ring]
    push_cast; ring
  obtain ⟨hα0_eq, hα1_le_half, hα2_le_half, hα3_le_half, hα2_le_α3, hS4_ge⟩ :=
    sepTwo_init_bounds lam hlam_pos hlam_le
  have hα_bound := sepTwoSeq_alpha_bound lam hlam_pos hlam_le T (le_rfl) hS4_ge
    ⟨hα0_eq, hα1_le_half, hα2_le_half, hα3_le_half⟩
  have hpair_ge : ∀ k : ℕ, 2 * k + 2 ≤ T →
      lam ≤ regret 2 x (sepTwoSeq lam) (2 * k + 2) - regret 2 x (sepTwoSeq lam) (2 * k) := by
    intro k hk
    have h1 := hreg_pair k
    have hα_odd : α (2 * k + 1) ≤ 1 / 2 := hα_bound (2 * k + 1) (by omega)
    have hinc : α (2 * k) ≤ α (2 * k + 1) := by
      rcases lt_or_ge k 2 with hk2 | hk2
      · interval_cases k
        · linarith only [hα0_eq, (sepTwoSeq_foc lam hlam_pos hlam_le 1).1]
        · exact hα2_le_α3
      · exact sepTwoSeq_alpha_inc lam hlam_pos hlam_le T hS4_ge hα_bound k hk2 (by omega)
    nlinarith only [h1, hα_odd, hinc, hlam_pos]
  obtain ⟨M, rfl⟩ := hTe
  have hsum_telesc : regret 2 x (sepTwoSeq lam) (M + M) =
      ∑ k ∈ Finset.range M,
        (regret 2 x (sepTwoSeq lam) (2 * k + 2) - regret 2 x (sepTwoSeq lam) (2 * k)) := by
    have h0 : regret 2 x (sepTwoSeq lam) 0 = 0 := by
      simp [regret_apply, supportFun_zero (by norm_num : (1 : ℝ) < 2)]
    linarith only [h0, even_telesc_sum (regret 2 x (sepTwoSeq lam)) M]
  have hmain : Real.sqrt ↑(M + M) / 16 ≤ regret 2 x (sepTwoSeq lam) (M + M) := by
    have h1 : (M : ℝ) * lam ≤ regret 2 x (sepTwoSeq lam) (M + M) := by
      rw [hsum_telesc]
      calc (M : ℝ) * lam = ∑ _k ∈ Finset.range M, lam := by simp
        _ ≤ ∑ k ∈ Finset.range M,
              (regret 2 x (sepTwoSeq lam) (2 * k + 2) - regret 2 x (sepTwoSeq lam) (2 * k)) :=
            Finset.sum_le_sum fun k hk ↦ hpair_ge k (by have := Finset.mem_range.1 hk; omega)
    have hsq_pos : 0 < Real.sqrt ↑(M + M) := Real.sqrt_pos.2 hT_pos
    have heq : (M : ℝ) * lam = Real.sqrt ↑(M + M) / 16 := by
      dsimp [lam]
      have hMM : (↑(M + M) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
      have hsq : Real.sqrt ↑(M + M) * Real.sqrt ↑(M + M) = 2 * (M : ℝ) := by
        rw [Real.mul_self_sqrt hT_pos.le, hMM]
      field_simp [hsq_pos.ne']
      linarith only [hsq]
    linarith only [h1, heq]
  exact ⟨hθ_bd, hR_ge, hftl_eq, hmain⟩

end SeparationTwo

/-! ### 2. Standalone Separation at `p > 2` (`prop:standalone-separation` (b)) -/

section SeparationGtTwo

/-- Direction $\eta(p) = (2, 1) / (2^r + 1)^{1/r}$ used in `prop:standalone-separation`(b). -/
def sepEta (p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let r := dualExp p
  let c := ((2 : ℝ) ^ r + 1) ^ (1 / r)
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 / c else 1 / c)

/-- Coordinate formula for `sepEta`. -/
theorem sepEta_apply (p : ℝ) (i : Fin 2) :
    (sepEta p).ofLp i =
      let r := dualExp p
      let c := ((2 : ℝ) ^ r + 1) ^ (1 / r)
      if i = 0 then 2 / c else 1 / c := by rfl

private lemma sepEta_supportFun_eq_one {p : ℝ} (hp : 1 < p) :
    supportFun p (sepEta p) = 1 := by
  have hr : 0 < dualExp p := (dualExp_holderConjugate hp).symm.pos
  set r := dualExp p
  set c := ((2 : ℝ) ^ r + 1) ^ (1 / r)
  have hc_pos : 0 < c := by positivity
  have hcr : c ^ r = 2 ^ r + 1 := by
    dsimp [c]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
  rw [supportFun_apply, Convex.lpVecNorm_apply, Fin.sum_univ_two]
  have h0 : (sepEta p).ofLp 0 = 2 / c := by simp [sepEta_apply, r, c]
  have h1 : (sepEta p).ofLp 1 = 1 / c := by simp [sepEta_apply, r, c]
  rw [h0, h1, abs_of_pos (div_pos zero_lt_two hc_pos), abs_of_pos (one_div_pos.2 hc_pos),
    Real.div_rpow zero_le_two hc_pos.le, Real.div_rpow zero_le_one hc_pos.le, Real.one_rpow,
    ← add_div, hcr, div_self (by positivity), Real.one_rpow]

private lemma sepEta_pos_coords {p : ℝ} (hp : 1 < p) (i : Fin 2) :
    0 < (sepEta p).ofLp i := by
  have hr : 0 < dualExp p := (dualExp_holderConjugate hp).symm.pos
  fin_cases i
  · rw [sepEta_apply]; dsimp only; split_ifs <;> positivity
  · rw [sepEta_apply]; dsimp only; split_ifs <;> positivity

private lemma sepEta_coord_diff {p : ℝ} (hp : 1 < p) :
    |(sepEta p).ofLp 0| ≠ |(sepEta p).ofLp 1| := by
  have hr : 0 < dualExp p := (dualExp_holderConjugate hp).symm.pos
  set r := dualExp p
  set c := ((2 : ℝ) ^ r + 1) ^ (1 / r)
  have hc_pos : 0 < c := by positivity
  have h0 : (sepEta p).ofLp 0 = 2 / c := by simp [sepEta_apply, r, c]
  have h1 : (sepEta p).ofLp 1 = 1 / c := by simp [sepEta_apply, r, c]
  rw [h0, h1, abs_of_pos (div_pos zero_lt_two hc_pos), abs_of_pos (one_div_pos.2 hc_pos)]
  intro h
  have hm : (2 / c) * c = (1 / c) * c := congrArg (· * c) h
  rw [div_mul_cancel₀ _ hc_pos.ne', div_mul_cancel₀ _ hc_pos.ne'] at hm
  norm_num at hm

private lemma ftlSelect_sepEta_apply {p : ℝ} (hp : 1 < p) (i : Fin 2) :
    (ftlSelect p (sepEta p)).ofLp i = ((sepEta p).ofLp i) ^ (dualExp p - 1) := by
  have h1 := sepEta_supportFun_eq_one hp
  have hpos := sepEta_pos_coords hp i
  rw [ftlSelect_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← supportFun_apply, h1,
    Real.one_rpow, div_one, Convex.lpPowerDeriv_of_pos hpos]

/-- Proposition `prop:standalone-separation` part (b): for `p > 2, d = 2`,
with `η = sepEta p` and `θ_t = η` (even `t`), `-η/2` (odd `t`), we have `h(Y_t) ≥ t/4`,
`Reg_t^{FTL} = 1` for `t ≥ 1`, Algorithm 1 satisfies
`Reg_T / log T → (m_p / \bar F_2) ∇h(η)ᵀ ∇²h(η) ∇h(η) > 0`,
and this limit is `O((p - 2)^2)` as `p ↓ 2`. -/
theorem standalone_separation_gt_two :
    (∀ p : ℝ, 2 < p →
      let η : EuclideanSpace ℝ (Fin 2) := sepEta p
      let θ : ℕ → EuclideanSpace ℝ (Fin 2) :=
        fun t ↦ (if Even t then (1 : ℝ) else -(1 / 2 : ℝ)) • η
      let L : ℝ := (mp p / capF2 2 p) *
        ((ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp))
      (∀ t : ℕ, supportFun p (θ t) ≤ 1) ∧
      (∀ t : ℕ, 1 ≤ t → (t : ℝ) / 4 ≤ supportFun p (negCumLoss θ t)) ∧
      (∀ t : ℕ, 1 ≤ t → ftlRegret p θ t = 1) ∧
      0 < L ∧
      Tendsto (fun T : ℕ ↦ regret p (algOneClockAction p θ) θ T / Real.log T) atTop (𝓝 L)) ∧
    (fun p : ℝ ↦ (mp p / capF2 2 p) *
      ((ftlSelect p (sepEta p)).ofLp ⬝ᵥ
        (supportHessian p (sepEta p) *ᵥ (ftlSelect p (sepEta p)).ofLp)))
      =O[𝓝[>] 2] fun p ↦ (p - 2) ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro p hp η θ L
    have hp1 : 1 < p := by linarith
    have hη : supportFun p η = 1 := sepEta_supportFun_eq_one hp1
    have hη_nz : ∀ i : Fin 2, η.ofLp i ≠ 0 := fun i ↦ (sepEta_pos_coords hp1 i).ne'
    have hη0 : η ≠ 0 := fun h ↦ hη_nz 0 (by simp [h])
    let ξ : ℕ → ℝ := fun t ↦ if Even t then 1 else -(1 / 2 : ℝ)
    have hξ : ∀ t, |ξ t| ≤ 1 := fun t ↦ by dsimp [ξ]; split_ifs <;> norm_num
    have hθ_bd : ∀ t, supportFun p (θ t) ≤ 1 := fun t ↦ by
      dsimp [θ]; rw [supportFun_smul hp1, hη, mul_one]; exact hξ t
    let V : ℕ → ℝ := fun n ↦ (n : ℝ) / 4 + if Even n then 0 else 3 / 4
    have hV_sum : ∀ n : ℕ, ∑ t ∈ Finset.range n, ξ t = V n := by
      intro n
      induction n with
      | zero => simp [V]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [ξ, V]
        by_cases hk : Even k
        · have hko : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
          rw [ite_eq_left hk, ite_eq_left hk, ite_eq_right hko]
          push_cast; ring
        · have hke : Even (k + 1) := by rwa [Nat.even_add_one]
          rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left hke]
          push_cast; ring
    have hY_eq : ∀ n : ℕ, negCumLoss θ n = -(V n • η) := fun n ↦ by
      rw [negCumLoss_apply]
      have hsum : ∑ t ∈ Finset.range n, θ t = V n • η := by
        dsimp [θ]; rw [← Finset.sum_smul]
        change (∑ t ∈ Finset.range n, ξ t) • η = V n • η
        rw [hV_sum n]
      rw [hsum]
    have hR_eq : ∀ n : ℕ, supportFun p (negCumLoss θ n) = V n := fun n ↦ by
      rw [hY_eq, supportFun_neg, supportFun_smul hp1, hη, mul_one, abs_of_nonneg]
      dsimp [V]; split_ifs <;> positivity
    have hR_ge : ∀ t : ℕ, 1 ≤ t → (t : ℝ) / 4 ≤ supportFun p (negCumLoss θ t) := fun t _ ↦ by
      rw [hR_eq]; dsimp [V]; split_ifs <;> linarith
    have hftl_eq : ∀ t : ℕ, 1 ≤ t → ftlRegret p θ t = 1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        rw [ftlRegret_apply, regret_apply, Finset.range_one, Finset.sum_singleton, ftlSeq_apply,
          negCumLoss_zero, ftlSelect_zero, inner_zero_left, zero_add, hR_eq 1]
        simp [V]; norm_num
      | succ k hk ih =>
        have hk_pos : 0 < V k := by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          dsimp [V]; split_ifs <;> linarith
        have hf_eq : ftlSelect p (negCumLoss θ k) = -ftlSelect p η := by
          rw [hY_eq, ftlSelect_neg, ftlSelect_smul_pos hp1 hk_pos]
        have hstep := ftlRegret_succ hp1 θ k
        rw [supportBregman_apply, hR_eq (k + 1), hf_eq, inner_neg_left] at hstep
        have hinn : ⟪ftlSelect p η, negCumLoss θ (k + 1)⟫_ℝ = -V (k + 1) := by
          rw [hY_eq, inner_neg_right, inner_smul_right, inner_ftlSelect_self hp1 η, hη, mul_one]
        linarith
    have hmeanξ : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * ∑ t ∈ Finset.range n, ξ t)
        atTop (𝓝 (1 / 4 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((if Even n then (0 : ℝ) else 3 / 4) / (n : ℝ)))
          atTop (𝓝 0) := by
        have hup : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
          (Eventually.of_forall fun n ↦ by split_ifs <;> positivity)
          (Eventually.of_forall fun n ↦ by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
            split_ifs <;> norm_num)
      have h1 := (tendsto_const_nhds (x := (1 / 4 : ℝ))).add h0
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [hV_sum n]; dsimp [V]; field_simp [hn0]
    have habs_sum : ∀ n : ℕ, ∑ t ∈ Finset.range n, |ξ t| =
        3 * (n : ℝ) / 4 + if Even n then 0 else 1 / 4 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [ξ]
        by_cases hk : Even k
        · have hko : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
          rw [ite_eq_left hk, ite_eq_left hk, ite_eq_right hko, abs_one]
          push_cast; ring
        · have hke : Even (k + 1) := by rwa [Nat.even_add_one]
          rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left hke, abs_neg,
            abs_of_nonneg (by norm_num)]
          push_cast; ring
    have habsξ : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * ∑ t ∈ Finset.range n, |ξ t|)
        atTop (𝓝 (3 / 4 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((if Even n then (0 : ℝ) else 1 / 4) / (n : ℝ)))
          atTop (𝓝 0) := by
        have hup : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
          (Eventually.of_forall fun n ↦ by split_ifs <;> positivity)
          (Eventually.of_forall fun n ↦ by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
            split_ifs <;> norm_num)
      have h1 := (tendsto_const_nhds (x := (3 / 4 : ℝ))).add h0
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [habs_sum n]; field_simp [hn0]
    have hbias := algOneClock_collinear_bias (hd := by norm_num) hp.le η hη (Or.inr hη_nz) ξ hξ
      (1 / 4) (3 / 4) (by norm_num) hmeanξ habsξ
    dsimp only at hbias
    have hL_eq : L = (mp p * (3 / 4 - 1 / 4) / (2 * (1 / 4) * capF2 2 p)) *
        ((ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp)) := by
      dsimp [L]; ring
    rw [← hL_eq] at hbias
    have hL_pos : 0 < L := by
      have hm_pos : 0 < mp p := lt_of_lt_of_le zero_lt_one (dStar_identities (d := 2) (by norm_num)
        hp.le).1
      have hF2_pos : 0 < capF2 2 p := lt_of_le_of_lt (by positivity)
        (capF2_bounds (d := 2) (by norm_num) hp.le).1
      have hQ_nn : 0 ≤ (ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp) :=
        supportHessian_posSemidef hp.le hη0 (Or.inr hη_nz) _
      have hQ_ne : (ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp) ≠ 0 := by
        rw [ne_eq, ftlSelect_quadForm_supportHessian_eq_zero_iff hp.le hη0 (Or.inr hη_nz)]
        push Not
        exact ⟨hp.ne', 0, 1, sepEta_coord_diff hp1⟩
      have hQ_pos : 0 < (ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp) :=
        lt_of_le_of_ne hQ_nn hQ_ne.symm
      dsimp [L]; positivity
    exact ⟨hθ_bd, hR_ge, hftl_eq, hL_pos, hbias⟩
  · let C := 30 * (2 * Real.log 5) ^ 2
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3)] with p hp_mem
    rcases hp_mem with ⟨hp2, hp3⟩
    have hp_ge2 : 2 ≤ p := hp2.le
    have hp1 : 1 < p := by linarith
    have hr : 1 < dualExp p := (dualExp_holderConjugate hp1).symm.lt
    have hr_pos : 0 < dualExp p := zero_lt_one.trans hr
    have hr_lt2 : dualExp p < 2 := by
      rw [dualExp_apply, div_lt_iff₀ (by linarith)]
      linarith
    have hr_gt32 : 3 / 2 < dualExp p := by
      rw [dualExp_apply, lt_div_iff₀ (by linarith)]
      linarith
    set η := sepEta p
    have hη : supportFun p η = 1 := sepEta_supportFun_eq_one hp1
    have hη_nz : ∀ i : Fin 2, η.ofLp i ≠ 0 := fun i ↦ (sepEta_pos_coords hp1 i).ne'
    have hη0 : η ≠ 0 := fun h ↦ hη_nz 0 (by simp [h])
    have hc_pos : 0 < ((2 : ℝ) ^ dualExp p + 1) ^ (1 / dualExp p) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hc_bd : 1 ≤ ((2 : ℝ) ^ dualExp p + 1) ^ (1 / dualExp p) ∧
        ((2 : ℝ) ^ dualExp p + 1) ^ (1 / dualExp p) ≤ 5 := by
      have hbase1 : 1 ≤ (2 : ℝ) ^ dualExp p + 1 := by
        linarith [Real.rpow_pos_of_pos zero_lt_two (dualExp p)]
      have hbase5 : (2 : ℝ) ^ dualExp p + 1 ≤ 5 := by
        have : (2 : ℝ) ^ dualExp p ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hr_lt2.le
        norm_num at this; linarith
      constructor
      · calc (1 : ℝ) = 1 ^ (1 / dualExp p) := (Real.one_rpow _).symm
          _ ≤ ((2 : ℝ) ^ dualExp p + 1) ^ (1 / dualExp p) :=
              Real.rpow_le_rpow zero_le_one hbase1 (by positivity)
      · calc ((2 : ℝ) ^ dualExp p + 1) ^ (1 / dualExp p)
            ≤ (5 : ℝ) ^ (1 / dualExp p) := Real.rpow_le_rpow (by positivity) hbase5 (by positivity)
          _ ≤ (5 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hr_pos).2 hr.le)
          _ = 5 := Real.rpow_one 5
    have hη_bd : ∀ i : Fin 2, 1 / 5 ≤ η.ofLp i ∧ η.ofLp i ≤ 2 := by
      intro i
      fin_cases i
      · change 1 / 5 ≤ η.ofLp 0 ∧ η.ofLp 0 ≤ 2
        have h0 : η.ofLp 0 = 2 / ((2 : ℝ) ^ dualExp p + 1) ^ (1 / dualExp p) := by
          simp [η, sepEta_apply]
        rw [h0]
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hc_pos]; linarith [hc_bd.2]
        · exact div_le_self zero_le_two hc_bd.1
      · change 1 / 5 ≤ η.ofLp 1 ∧ η.ofLp 1 ≤ 2
        have h1 : η.ofLp 1 = 1 / ((2 : ℝ) ^ dualExp p + 1) ^ (1 / dualExp p) := by
          simp [η, sepEta_apply]
        rw [h1]
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hc_pos]; linarith [hc_bd.2]
        · exact (div_le_self zero_le_one hc_bd.1).trans (by norm_num)
    let v := ftlSelect p η - η
    have hdiff_coord : ∀ i : Fin 2, |v.ofLp i| ≤ 2 * Real.log 5 * (p - 2) := fun i ↦ by
      rw [show v.ofLp i = (ftlSelect p η).ofLp i - η.ofLp i from rfl, show η = sepEta p from rfl,
        ftlSelect_sepEta_apply hp1]
      set u := (sepEta p).ofLp i
      have hu_pos : 0 < u := sepEta_pos_coords hp1 i
      have hu_bd := hη_bd i
      have hmvt := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ u ^ t) (fun t ↦ u ^ t * Real.log u)
        (by linarith : dualExp p - 1 < 1)
        (Real.continuous_const_rpow hu_pos.ne').continuousOn
        (fun t _ ↦ (HasDerivAt.const_rpow hu_pos (hasDerivAt_id t)).congr_deriv (by
          simp only [id_eq, mul_one]; ring))
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hmvt
      have hslope : |u ^ (dualExp p - 1) - u| = |u ^ ξ * Real.log u| * (2 - dualExp p) := by
        have h1 : u ^ (1 : ℝ) = u := Real.rpow_one u
        have h2 : 1 - (dualExp p - 1) = 2 - dualExp p := by ring
        rw [eq_div_iff (by linarith : 1 - (dualExp p - 1) ≠ 0), h1, h2] at hξ_eq
        rw [← abs_neg (u ^ (dualExp p - 1) - u), neg_sub, ← hξ_eq, abs_mul,
          abs_of_pos (by linarith : 0 < 2 - dualExp p)]
      have h2mr : 2 - dualExp p ≤ p - 2 := by
        rw [dualExp_apply]
        have h1 : 2 - p / (p - 1) = (p - 2) / (p - 1) := by
          field_simp [(by linarith : p - 1 ≠ 0)]; ring
        rw [h1]
        exact div_le_self (by linarith) (by linarith)
      have huξ : u ^ ξ ≤ 2 := by
        have hξ0 : 0 ≤ ξ := by linarith [hξ_mem.1]
        have hξ1 : ξ ≤ 1 := hξ_mem.2.le
        calc u ^ ξ ≤ (2 : ℝ) ^ ξ := Real.rpow_le_rpow hu_pos.le hu_bd.2 hξ0
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hξ1
          _ = 2 := Real.rpow_one 2
      have hlog_bd : |Real.log u| ≤ Real.log 5 := by
        have hlo : -Real.log 5 ≤ Real.log u := by
          rw [← Real.log_inv]
          exact Real.log_le_log (by norm_num) (by linarith [hu_bd.1])
        have hhi : Real.log u ≤ Real.log 5 := Real.log_le_log hu_pos (hu_bd.2.trans (by norm_num))
        exact abs_le.2 ⟨hlo, hhi⟩
      rw [hslope]
      calc |u ^ ξ * Real.log u| * (2 - dualExp p)
          = u ^ ξ * |Real.log u| * (2 - dualExp p) := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
        _ ≤ 2 * Real.log 5 * (p - 2) := by gcongr
    have hH_symm : (supportHessian p η).IsSymm := supportHessian_isSymm p η
    have hH_mul0 : supportHessian p η *ᵥ η.ofLp = 0 :=
      supportHessian_mulVec_self hp_ge2 hη0 (Or.inr hη_nz)
    have hQ_eq : (ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp) =
        v.ofLp ⬝ᵥ (supportHessian p η *ᵥ v.ofLp) := by
      have hv_sum : (ftlSelect p η).ofLp = η.ofLp + v.ofLp := by
        ext i; simp [v]
      have h0v : η.ofLp ⬝ᵥ (supportHessian p η *ᵥ v.ofLp) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH_symm.eq, hH_mul0,
          zero_dotProduct]
      rw [hv_sum, Matrix.mulVec_add, hH_mul0, zero_add, add_dotProduct, h0v, zero_add]
    have hvec_sq : v.ofLp ⬝ᵥ
        (Matrix.vecMulVec (ftlSelect p η).ofLp (ftlSelect p η).ofLp *ᵥ v.ofLp) =
        ((ftlSelect p η).ofLp ⬝ᵥ v.ofLp) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, sq,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hQ_expand : v.ofLp ⬝ᵥ (supportHessian p η *ᵥ v.ofLp) =
        (dualExp p - 1) * ((v.ofLp ⬝ᵥ fun i ↦ |η.ofLp i| ^ (dualExp p - 2) * v.ofLp i) -
          ((ftlSelect p η).ofLp ⬝ᵥ v.ofLp) ^ 2) := by
      have hdiag : (Matrix.diagonal fun i ↦ |η.ofLp i / 1| ^ (dualExp p - 2)) *ᵥ v.ofLp =
          fun i ↦ |η.ofLp i| ^ (dualExp p - 2) * v.ofLp i :=
        funext fun i ↦ by rw [Matrix.mulVec_diagonal, div_one]
      rw [supportHessian_def, hη, div_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.sub_mulVec, dotProduct_sub, hdiag, hvec_sq]
    have hQ_bd : 0 ≤ (ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp) ∧
        (ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp) ≤
          10 * (2 * Real.log 5) ^ 2 * (p - 2) ^ 2 := by
      refine ⟨supportHessian_posSemidef hp_ge2 hη0 (Or.inr hη_nz) _, ?_⟩
      rw [hQ_eq, hQ_expand]
      have hsub_le : (v.ofLp ⬝ᵥ fun i ↦ |η.ofLp i| ^ (dualExp p - 2) * v.ofLp i) -
          ((ftlSelect p η).ofLp ⬝ᵥ v.ofLp) ^ 2 ≤
          v.ofLp ⬝ᵥ fun i ↦ |η.ofLp i| ^ (dualExp p - 2) * v.ofLp i := by
        nlinarith [sq_nonneg ((ftlSelect p η).ofLp ⬝ᵥ v.ofLp)]
      have hdiag_le : v.ofLp ⬝ᵥ (fun i ↦ |η.ofLp i| ^ (dualExp p - 2) * v.ofLp i) ≤
          5 * ∑ i : Fin 2, (v.ofLp i) ^ 2 := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hupow : |η.ofLp i| ^ (dualExp p - 2) ≤ 5 := by
          rw [abs_of_pos (sepEta_pos_coords hp1 i),
            show dualExp p - 2 = -(2 - dualExp p) by ring,
            Real.rpow_neg (sepEta_pos_coords hp1 i).le,
            ← Real.inv_rpow (sepEta_pos_coords hp1 i).le]
          have hinv : (η.ofLp i)⁻¹ ≤ 5 := (inv_le_comm₀ (sepEta_pos_coords hp1 i) (by norm_num)).2
            (by linarith [(hη_bd i).1])
          calc ((η.ofLp i)⁻¹) ^ (2 - dualExp p)
              ≤ (5 : ℝ) ^ (2 - dualExp p) :=
                Real.rpow_le_rpow (inv_nonneg.2 (sepEta_pos_coords hp1 i).le) hinv
                  (by linarith : 0 ≤ 2 - dualExp p)
            _ ≤ (5 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 5 := Real.rpow_one 5
        calc v.ofLp i * (|η.ofLp i| ^ (dualExp p - 2) * v.ofLp i)
            = |η.ofLp i| ^ (dualExp p - 2) * (v.ofLp i) ^ 2 := by ring
          _ ≤ 5 * (v.ofLp i) ^ 2 := mul_le_mul_of_nonneg_right hupow (sq_nonneg _)
      have hv_sum : ∑ i : Fin 2, (v.ofLp i) ^ 2 ≤ 2 * (2 * Real.log 5 * (p - 2)) ^ 2 := by
        rw [Fin.sum_univ_two]
        have h0 : (v.ofLp 0) ^ 2 ≤ (2 * Real.log 5 * (p - 2)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_coord 0) 2
        have h1 : (v.ofLp 1) ^ 2 ≤ (2 * Real.log 5 * (p - 2)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_coord 1) 2
        linarith
      calc (dualExp p - 1) *
            ((v.ofLp ⬝ᵥ fun i ↦ |η.ofLp i| ^ (dualExp p - 2) * v.ofLp i) -
              ((ftlSelect p η).ofLp ⬝ᵥ v.ofLp) ^ 2)
          ≤ 1 * (5 * (2 * (2 * Real.log 5 * (p - 2)) ^ 2)) := by
            refine mul_le_mul (by linarith) (hsub_le.trans (hdiag_le.trans ?_)) ?_ zero_le_one
            · exact mul_le_mul_of_nonneg_left hv_sum (by norm_num)
            · have := supportHessian_posSemidef hp_ge2 hη0 (Or.inr hη_nz) v
              rw [hQ_expand] at this
              exact nonneg_of_mul_nonneg_right this (by linarith)
        _ = 10 * (2 * Real.log 5) ^ 2 * (p - 2) ^ 2 := by ring
    have hm_le : mp p / capF2 2 p ≤ 3 := by
      have hm_bd : mp p ≤ barKappa p := (dStar_identities (d := 2) (by norm_num) hp_ge2).2.1
      have hbk_bd : barKappa p ≤ tildeKappa p := by
        rw [barKappa_def]; exact min_le_left _ _
      have htk_bd : tildeKappa p ≤ 3 := by
        rw [tildeKappa_apply]
        have hsq : Real.sqrt (p ^ 2 - 1) ≤ 3 := by
          rw [Real.sqrt_le_iff]; constructor <;> [norm_num; nlinarith]
        linarith
      have hF2_ge : 1 ≤ capF2 2 p := by
        rw [capF2_apply]; linarith [Real.rpow_pos_of_pos zero_lt_two (1 - 2 / p)]
      have hm_nn : 0 ≤ mp p := zero_le_one.trans
        (dStar_identities (d := 2) (by norm_num) hp_ge2).1
      calc mp p / capF2 2 p ≤ mp p / 1 := div_le_div_of_nonneg_left hm_nn zero_lt_one hF2_ge
        _ = mp p := div_one _
        _ ≤ 3 := hm_bd.trans (hbk_bd.trans htk_bd)
    have hm_nn : 0 ≤ mp p / capF2 2 p := div_nonneg
      (zero_le_one.trans (dStar_identities (d := 2) (by norm_num) hp_ge2).1)
      (lt_of_le_of_lt (by positivity) (capF2_bounds (d := 2) (by norm_num) hp_ge2).1).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm_nn hQ_bd.1),
      abs_of_nonneg (sq_nonneg (p - 2))]
    calc (mp p / capF2 2 p) *
          ((ftlSelect p η).ofLp ⬝ᵥ (supportHessian p η *ᵥ (ftlSelect p η).ofLp))
        ≤ 3 * (10 * (2 * Real.log 5) ^ 2 * (p - 2) ^ 2) :=
          mul_le_mul hm_le hQ_bd.2 hQ_bd.1 (by norm_num)
      _ = C * (p - 2) ^ 2 := by dsimp [C]; ring

end SeparationGtTwo

end Papers.arxiv_2610_36097
