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

public import Papers.arxiv_2610_36097.AlgebraAndSwitchingCore
public import Papers.arxiv_2610_36097.RadialCore
public import Papers.arxiv_2610_36097.SupportGeometry

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Tracking and Radius-Dependent FTL Regret Bounds

Formalization of `lem:radial-tracking`, `lem:radius-ftl`, and `prop:ftl-log-p` from
`arXiv:2610.36097v1`, under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Radial Tracking on Selected Rounds (`lem:radial-tracking`) -/

section RadialTracking

private lemma riemann_sum_drop_le {φ : ℝ → ℝ} (hφ_anti : Antitone φ) (hφ_cont : Continuous φ)
    (s H : ℕ → ℝ) (hs0 : ∀ t, 0 ≤ s t) (hs1 : ∀ t, s t ≤ 1)
    (hH_succ : ∀ t, H (t + 1) = H t + s t) (T : ℕ) :
    ∑ t ∈ Finset.range T, s t * φ (H t) ≤
      (φ (H 0) - φ (H T)) + ∫ v in H 0..H T, φ v := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hφ_cont.intervalIntegrable (H 0) (H k))
      (hφ_cont.intervalIntegrable (H k) (H (k + 1)))
    have hint_ge : s k * φ (H (k + 1)) ≤ ∫ v in H k..H (k + 1), φ v := by
      have h1 : (H (k + 1) - H k) * φ (H (k + 1)) ≤ ∫ v in H k..H (k + 1), φ v := by
        simpa [intervalIntegral.integral_const, smul_eq_mul] using
          intervalIntegral.integral_mono_on (μ := volume) (a := H k) (b := H (k + 1))
            (by linarith [hH_succ k, hs0 k]) intervalIntegrable_const
            (hφ_cont.intervalIntegrable (H k) (H (k + 1))) fun v hv ↦ hφ_anti hv.2
      have hdiff : H (k + 1) - H k = s k := by rw [hH_succ k, add_sub_cancel_left]
      rwa [hdiff] at h1
    have hdrop : 0 ≤ φ (H k) - φ (H (k + 1)) :=
      sub_nonneg.2 (hφ_anti (by linarith [hH_succ k, hs0 k]))
    have hstep : s k * φ (H k) ≤ (φ (H k) - φ (H (k + 1))) + ∫ v in H k..H (k + 1), φ v :=
      calc s k * φ (H k)
          = s k * (φ (H k) - φ (H (k + 1))) + s k * φ (H (k + 1)) := by ring
        _ ≤ 1 * (φ (H k) - φ (H (k + 1))) + ∫ v in H k..H (k + 1), φ v :=
            add_le_add (mul_le_mul_of_nonneg_right (hs1 k) hdrop) hint_ge
        _ = (φ (H k) - φ (H (k + 1))) + ∫ v in H k..H (k + 1), φ v := by ring
    rw [Finset.sum_range_succ]
    linarith

/-- Lemma `lem:radial-tracking`: if `x_t = f(Y_{t-1})` outside `I` and
`x_t = (1 - exp(-h(Y_{t-1})/β_t)) f(Y_{t-1})` on `I` with `0 < β_t ≤ B`, and `h(θ_t) ≤ 1`,
then `Reg_T ≤ Reg_T^{FTL} + 1 + Δ_T + B`. -/
theorem radial_tracking {d : ℕ} {p : ℝ} (hp : 1 < p)
    (θ x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (I : Finset ℕ) (β : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (hβ : ∀ t ∈ I, 0 < β t ∧ β t ≤ B)
    (hx_out : ∀ t < T, t ∉ I → x t = ftlSelect p (negCumLoss θ t))
    (hx_in : ∀ t < T, t ∈ I → x t = radialAction p (β t) (negCumLoss θ t)) :
    regret p x θ T ≤ ftlRegret p θ T + 1 + slack p θ T + B := by
  let Δ := slack p θ T
  let H : ℕ → ℝ := cumLossNorm p θ
  let s : ℕ → ℝ := fun t ↦ if t < T then supportFun p (θ t) else 0
  let φ : ℝ → ℝ := fun v ↦ Real.exp (-max (v - Δ) 0 / B)
  have hφ_anti : Antitone φ := fun a b hab ↦
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg (max_le_max_right 0
      (sub_le_sub_right hab Δ))) hB.le)
  have hφ_cont : Continuous φ :=
    Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).max continuous_const).neg.div_const B)
  have hφ_nn : ∀ v, 0 ≤ φ v := fun v ↦ (Real.exp_pos _).le
  have hφ_le1 : ∀ v, φ v ≤ 1 := fun v ↦ Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (le_max_right _ 0)) hB.le)
  have hΔ_mono : ∀ t ≤ T, slack p θ t ≤ Δ := fun t ht ↦ slack_mono hp θ ht
  have hterm : ∀ t < T, ⟪x t - ftlSelect p (negCumLoss θ t), θ t⟫_ℝ ≤
      s t * φ (H t) := fun t ht ↦ by
    have hst : s t = supportFun p (θ t) := by dsimp [s]; simp [ht]
    rw [hst]
    by_cases htI : t ∈ I
    · rw [hx_in t ht htI, radialAction_apply]
      set expTerm := Real.exp (-supportFun p (negCumLoss θ t) / β t)
      have hdiff_eq : (1 - expTerm) • ftlSelect p (negCumLoss θ t) -
          ftlSelect p (negCumLoss θ t) = (-expTerm) • ftlSelect p (negCumLoss θ t) := by
        ext i; simp; ring
      rw [hdiff_eq, inner_smul_left, RCLike.conj_to_real]
      have hfn : primalNorm p (ftlSelect p (negCumLoss θ t)) ≤ 1 := by
        by_cases hy : negCumLoss θ t = 0
        · rw [hy, ftlSelect_zero, primalNorm_zero (zero_lt_one.trans hp).ne']; exact zero_le_one
        · exact le_of_eq (primalNorm_ftlSelect_eq_one hp hy)
      have hin_le : -⟪ftlSelect p (negCumLoss θ t), θ t⟫_ℝ ≤ supportFun p (θ t) := by
        have h1 := abs_inner_le_primalNorm_mul_supportFun hp (ftlSelect p (negCumLoss θ t)) (θ t)
        have h2 := neg_le_abs ⟪ftlSelect p (negCumLoss θ t), θ t⟫_ℝ
        nlinarith [supportFun_nonneg p (θ t)]
      have hexp_le : expTerm ≤ φ (H t) := by
        have hbt := hβ t htI
        have hHt : max (H t - Δ) 0 ≤ supportFun p (negCumLoss θ t) := by
          refine max_le ?_ (supportFun_nonneg p _)
          have := hΔ_mono t ht.le
          rw [slack_apply] at this
          linarith
        apply Real.exp_le_exp.2
        have hd1 : -supportFun p (negCumLoss θ t) / β t ≤ -max (H t - Δ) 0 / β t :=
          div_le_div_of_nonneg_right (neg_le_neg hHt) hbt.1.le
        have hd2 : -max (H t - Δ) 0 / β t ≤ -max (H t - Δ) 0 / B := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (le_max_right _ 0) hbt.1 hbt.2
        exact hd1.trans hd2
      calc (-expTerm) * ⟪ftlSelect p (negCumLoss θ t), θ t⟫_ℝ
          = expTerm * (-⟪ftlSelect p (negCumLoss θ t), θ t⟫_ℝ) := by ring
        _ ≤ expTerm * supportFun p (θ t) :=
            mul_le_mul_of_nonneg_left hin_le (Real.exp_pos _).le
        _ ≤ φ (H t) * supportFun p (θ t) :=
            mul_le_mul_of_nonneg_right hexp_le (supportFun_nonneg p (θ t))
        _ = supportFun p (θ t) * φ (H t) := mul_comm _ _
    · rw [hx_out t ht htI, sub_self, inner_zero_left]
      exact mul_nonneg (supportFun_nonneg p (θ t)) (hφ_nn _)
  let H' : ℕ → ℝ := fun t ↦ ∑ i ∈ Finset.range t, s i
  have hH_eq : ∀ t ≤ T, H' t = H t := fun t ht ↦ by
    simp only [H', H, cumLossNorm_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiT : i < T := (Finset.mem_range.1 hi).trans_le ht
    dsimp [s]; simp [hiT]
  have hsum_riem := riemann_sum_drop_le hφ_anti hφ_cont s H'
    (fun t ↦ by dsimp [s]; split_ifs; exacts [supportFun_nonneg p _, le_rfl])
    (fun t ↦ by dsimp [s]; split_ifs with h; exacts [hθ t h, zero_le_one])
    (fun t ↦ by simp [H', Finset.sum_range_succ]) T
  rw [hH_eq 0 (Nat.zero_le T), hH_eq T le_rfl] at hsum_riem
  have hHT_nn : 0 ≤ H T := by
    simp only [H, cumLossNorm_apply]
    exact Finset.sum_nonneg fun i _ ↦ supportFun_nonneg p (θ i)
  have hΔ_nn : 0 ≤ Δ := slack_nonneg hp θ T
  have hint_total : ∫ v in H 0..H T, φ v ≤ Δ + B := by
    rw [show H 0 = 0 from cumLossNorm_zero p θ]
    rcases le_or_gt (H T) Δ with hHT_le | hΔ_lt
    · have h1 : ∫ v in (0 : ℝ)..H T, φ v ≤ ∫ _ in (0 : ℝ)..H T, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hHT_nn (hφ_cont.intervalIntegrable 0 (H T))
          intervalIntegrable_const fun v _ ↦ hφ_le1 v
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
      linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable 0 Δ) (hφ_cont.intervalIntegrable Δ (H T))]
      have h1 : ∫ v in (0 : ℝ)..Δ, φ v ≤ Δ := by
        have hle : ∫ v in (0 : ℝ)..Δ, φ v ≤ ∫ _ in (0 : ℝ)..Δ, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (μ := volume) hΔ_nn
            (hφ_cont.intervalIntegrable 0 Δ) intervalIntegrable_const fun v _ ↦ hφ_le1 v
        simpa [sub_zero, smul_eq_mul] using hle
      have h2 : ∫ v in Δ..H T, φ v ≤ B := by
        let G : ℝ → ℝ := fun v ↦ -B * Real.exp (-(v - Δ) / B)
        have hG : ∀ v ∈ Set.uIcc Δ (H T), HasDerivAt G (Real.exp (-(v - Δ) / B)) v := fun v _ ↦ by
          have hd : HasDerivAt (fun w : ℝ ↦ -(w - Δ) / B) (-B⁻¹) v := by
            refine (((hasDerivAt_id' v).sub_const Δ).neg.div_const B).congr_deriv ?_
            ring
          have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-(w - Δ) / B))
              (Real.exp (-(v - Δ) / B) * (-B⁻¹)) v := hd.exp
          have hmul : HasDerivAt G (-B * (Real.exp (-(v - Δ) / B) * (-B⁻¹))) v :=
            hexp.const_mul (-B)
          exact hmul.congr_deriv (by field_simp [hB.ne'])
        have heq_int : ∫ v in Δ..H T, φ v = ∫ v in Δ..H T, Real.exp (-(v - Δ) / B) := by
          refine intervalIntegral.integral_congr fun v hv ↦ ?_
          rw [Set.uIcc_of_le hΔ_lt.le] at hv
          simp only [φ, max_eq_left (sub_nonneg.2 hv.1)]
        rw [heq_int, intervalIntegral.integral_eq_sub_of_hasDerivAt hG
          ((Real.continuous_exp.comp
            (((continuous_id.sub continuous_const).neg).div_const B)).intervalIntegrable _ _)]
        simp only [G, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
        nlinarith [Real.exp_pos (-(H T - Δ) / B)]
      linarith
  have hdiff_reg : regret p x θ T - ftlRegret p θ T =
      ∑ t ∈ Finset.range T, ⟪x t - ftlSelect p (negCumLoss θ t), θ t⟫_ℝ := by
    rw [regret_sub_ftlRegret]
    refine Finset.sum_congr rfl fun t _ ↦ by rw [ftlSeq_apply]
  have hφ0 : φ (H 0) - φ (H T) ≤ 1 := by
    have hH0 : H 0 = 0 := cumLossNorm_zero p θ
    have hφ_at0 : φ 0 = 1 := by simp [φ, hΔ_nn]
    rw [hH0, hφ_at0]
    linarith [hφ_nn (H T)]
  have hsum_bd : ∑ t ∈ Finset.range T, ⟪x t - ftlSelect p (negCumLoss θ t), θ t⟫_ℝ ≤ 1 + Δ + B := by
    calc ∑ t ∈ Finset.range T, ⟪x t - ftlSelect p (negCumLoss θ t), θ t⟫_ℝ
        ≤ ∑ t ∈ Finset.range T, s t * φ (H t) :=
          Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_range.1 ht)
      _ = ∑ t ∈ Finset.range T, s t * φ (H' t) :=
          Finset.sum_congr rfl fun t ht ↦ by rw [hH_eq t (Finset.mem_range.1 ht).le]
      _ ≤ (φ (H 0) - φ (H T)) + ∫ v in H 0..H T, φ v := hsum_riem
      _ ≤ 1 + Δ + B := by linarith
  linarith

end RadialTracking

/-! ### 2. Radius-Dependent FTL Stability (`lem:radius-ftl`) & FTL Regret (`prop:ftl-log-p`) -/

section RadiusFTL

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.toContinuousLinearMap)

@[simp] private lemma coordCLM_apply {d : ℕ} (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    coordCLM i w = w.ofLp i := rfl

/-- Lemma `lem:radius-ftl`: for `2 ≤ p` and `y, θ` with `h(y), h(θ) > 0`,
`D_h(y - θ, y) ≤ (h(y) + h(θ) - h(y - θ)) / ((1 + h(y) / h(θ)) ^ (1 / (2 * p - 2)) - 1)`. -/
theorem radius_ftl_stability {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {y θ : EuclideanSpace ℝ (Fin d)} (hy : 0 < supportFun p y) (hθ : 0 < supportFun p θ) :
    supportBregman p (y - θ) y ≤
      (supportFun p y + supportFun p θ - supportFun p (y - θ)) /
        ((1 + supportFun p y / supportFun p θ) ^ (1 / (2 * p - 2)) - 1) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp
  set r := dualExp p
  set R := supportFun p y
  set s := supportFun p θ
  set u := R⁻¹ • y
  set v := (-s⁻¹) • θ
  set t := s / (R + s)
  set m := (1 - t) • u + t • v
  have hRs : 0 < R + s := add_pos hy hθ
  have ht_pos : 0 < t := div_pos hθ hRs
  have ht_lt1 : t < 1 := (div_lt_one hRs).2 (by linarith)
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Convex.lpPowerSum r z.ofLp
  let gP : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (fun i ↦ Convex.lpPowerDeriv r (z.ofLp i))
  have hP_grad : ∀ z : EuclideanSpace ℝ (Fin d), HasGradientAt P (gP z) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, Convex.lpPower r (w.ofLp i))
        (∑ i : Fin d, Convex.lpPowerDeriv r (z.ofLp i) • coordCLM i) z := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      exact (Convex.hasDerivAt_lpPower hr1 (z.ofLp i)).comp_hasFDerivAt z (coordCLM i).hasFDerivAt
    have hP_eq : P = fun w : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, Convex.lpPower r (w.ofLp i) :=
      funext fun w ↦ by dsimp only [P]; rw [Convex.lpPowerSum_apply]
    rw [hP_eq]
    refine hsum.congr_fderiv ?_
    ext w
    simp only [sum_apply, smul_apply, coordCLM_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, gP,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hP_diff : DifferentiableOn ℝ P Set.univ := fun z _ ↦
    (hP_grad z).differentiableAt.differentiableWithinAt
  have hP_conv : ConvexOn ℝ Set.univ P := by
    refine ⟨convex_univ, fun a _ b _ α β hα hβ hαβ ↦ ?_⟩
    simp only [P, Convex.lpPowerSum_apply]
    have h1 : ∀ i, Convex.lpPower r ((α • a + β • b).ofLp i) ≤
        α * Convex.lpPower r (a.ofLp i) + β * Convex.lpPower r (b.ofLp i) := fun i ↦ by
      have hdiff_lp : Differentiable ℝ (Convex.lpPower r) := fun x ↦
        (Convex.hasDerivAt_lpPower hr1 x).differentiableAt
      have hmono_lp : Monotone (deriv (Convex.lpPower r)) := by
        rw [show deriv (Convex.lpPower r) = Convex.lpPowerDeriv r from
          funext fun x ↦ (Convex.hasDerivAt_lpPower hr1 x).deriv]
        exact (Convex.strictMono_lpPowerDeriv hr1).monotone
      have hcv : ConvexOn ℝ Set.univ (Convex.lpPower r) :=
        MonotoneOn.convexOn_of_deriv convex_univ hdiff_lp.continuous.continuousOn
          hdiff_lp.differentiableOn (by rw [interior_univ]; exact hmono_lp.monotoneOn _)
      simpa [smul_eq_mul] using hcv.2 (Set.mem_univ _) (Set.mem_univ _) hα hβ hαβ
    calc ∑ i, Convex.lpPower r ((α • a + β • b).ofLp i)
        ≤ ∑ i, (α * Convex.lpPower r (a.ofLp i) + β * Convex.lpPower r (b.ofLp i)) :=
          Finset.sum_le_sum fun i _ ↦ h1 i
      _ = α * ∑ i, Convex.lpPower r (a.ofLp i) + β * ∑ i, Convex.lpPower r (b.ofLp i) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hbreg_eq : ∀ a b : EuclideanSpace ℝ (Fin d),
      bregmanDiv P a b = Convex.lpPowerSumBregman r a.ofLp b.ofLp := fun a b ↦ by
    rw [bregmanDiv_apply, (hP_grad b).gradient, Convex.lpPowerSumBregman_apply,
      show P a = Convex.lpPowerSum r a.ofLp from rfl,
      show P b = Convex.lpPowerSum r b.ofLp from rfl,
      Convex.lpPowerSum_apply, Convex.lpPowerSum_apply, PiLp.inner_apply]
    simp only [gP, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Convex.lpPowerBregman_apply]; ring
  have hA : (0 : ℝ) < 2 * p - 2 := by linarith
  have h2p2 : 2 / (r - 1) = 2 * p - 2 := by
    have : r - 1 = 1 / (p - 1) := by
      dsimp [r]; rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith]; ring
    rw [this]; field_simp
  have hsymm : ∀ s' ∈ Set.Ioc (0 : ℝ) 1,
      (2 * p - 2)⁻¹ * bregmanDiv P (u + s' • (v - u)) u ≤
        bregmanDiv P u (u + s' • (v - u)) := fun s' _ ↦ by
    rw [hbreg_eq, hbreg_eq]
    have hsy := Convex.lpPowerSum_bregman_symm_le (ι := Fin d) hr1 hr2
      u.ofLp (u + s' • (v - u)).ofLp
    rw [h2p2] at hsy
    exact (inv_mul_le_iff₀' hA).2 (hsy.trans_eq (mul_comm _ _))
  have hcontr := bregmanDiv_segment_contraction isOpen_univ hP_conv hP_diff (Set.mem_univ u)
    (Set.mem_univ v) hA hsymm t ⟨ht_pos.le, ht_lt1.le⟩
  have h_subgrad_P : ∀ w : EuclideanSpace ℝ (Fin d),
      P w - P u - ⟪ftlSelect p y, w - u⟫_ℝ = bregmanDiv P w u := fun w ↦ by
    have hfu : ftlSelect p y = gP u := by
      have h1 : ftlSelect p y = ftlSelect p u := (ftlSelect_smul_pos hp1 (inv_pos.2 hy) y).symm
      have hu_n : Convex.lpVecNorm r u.ofLp = 1 := by
        rw [← supportFun_apply, supportFun_smul hp1, abs_of_pos (inv_pos.2 hy),
          inv_mul_cancel₀ hy.ne']
      rw [h1, ftlSelect_apply]
      ext i
      simp only [gP, Convex.lpVecNormGrad_apply]
      change Convex.lpPowerDeriv r (u.ofLp i) / Convex.lpVecNorm r u.ofLp ^ (r - 1) =
        Convex.lpPowerDeriv r (u.ofLp i)
      rw [hu_n, Real.one_rpow, div_one]
    rw [hfu, bregmanDiv_apply, (hP_grad u).gradient]
  have hP_norm : ∀ w : EuclideanSpace ℝ (Fin d), P w = supportFun p w ^ r / r := fun w ↦ by
    dsimp [P]; rw [Convex.lpPowerSum_apply, supportFun_apply, Convex.lpVecNorm_rpow (by linarith),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Convex.lpPower_apply]
  have hm_eq : u + t • (v - u) = m := by dsimp [m]; module
  have hcontr' : supportFun p m ^ r / r - supportFun p u ^ r / r - ⟪ftlSelect p y, m - u⟫_ℝ ≤
      1 * t ^ (1 + 1 / (2 * p - 2)) *
        (supportFun p v ^ r / r - supportFun p u ^ r / r - ⟪ftlSelect p y, v - u⟫_ℝ) := by
    rw [one_mul, ← hP_norm m, ← hP_norm u, ← hP_norm v, h_subgrad_P m, h_subgrad_P v, ← hm_eq]
    exact hcontr
  have hfb : ∀ z, supportFun p z ≥ supportFun p y + ⟪ftlSelect p y, z - y⟫_ℝ := fun z ↦ by
    have h1 := (le_abs_self _).trans (abs_inner_le_primalNorm_mul_supportFun hp1 (ftlSelect p y) z)
    have hy_ne : y ≠ 0 := fun hy0 ↦ by
      dsimp [R] at hy; rw [hy0, supportFun_zero hp1] at hy; exact hy.false
    have hfn := primalNorm_ftlSelect_eq_one hp1 hy_ne
    rw [hfn, one_mul] at h1
    rw [inner_sub_right, inner_ftlSelect_self hp1 y]; linarith
  have hnc := norm_increment_part_c (supportFun_nonneg p) (supportFun_smul hp1) hr1.le hy hθ
    hfb hcontr'
  have hnb := norm_increment_part_b (supportFun_smul hp1) r hy hθ hfb
  set τ := supportFun p (y - θ) - ⟪ftlSelect p y, y - θ⟫_ℝ
  set δ := R + s - supportFun p (y - θ)
  have hτ_eq : supportBregman p (y - θ) y = τ := by rw [supportBregman_apply]
  have h_pow : 1 * t ^ ((1 + 1 / (2 * p - 2)) - 1) = t ^ (1 / (2 * p - 2)) := by
    rw [one_mul, add_sub_cancel_left]
  dsimp only at hnc hnb
  rw [h_pow] at hnc
  set lam := t ^ (1 / (2 * p - 2))
  have hlam_lt : lam < 1 := Real.rpow_lt_one ht_pos.le ht_lt1 (by positivity)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos ht_pos _
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam_lt
  have hτ_le1 : τ ≤ lam * (δ + τ) := by rw [hnb.1]; exact hnc
  have hτ_le2 : τ ≤ (lam / (1 - lam)) * δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mlam]; linarith
  have hratio : lam / (1 - lam) = 1 / ((1 + R / s) ^ (1 / (2 * p - 2)) - 1) := by
    have ht_inv : t⁻¹ = 1 + R / s := by dsimp [t]; field_simp [hθ.ne', hRs.ne']; ring
    have hlam_inv : lam⁻¹ = (1 + R / s) ^ (1 / (2 * p - 2)) := by
      dsimp [lam]; rw [← Real.inv_rpow ht_pos.le, ht_inv]
    rw [← hlam_inv]
    field_simp [hlam_pos.ne']
  rw [hratio, one_div_mul_eq_div] at hτ_le2
  exact hτ_eq.trans_le hτ_le2

/-- Proposition `prop:ftl-log-p` (cutoff form `eq:ftl-radius-cut`): for every `2 ≤ p` and
`Rbar > 0`, if `h(θ_t) ≤ 1` for all `t < T`, then
`Reg_T^{FTL} ≤ 2(Rbar + 1) + max 1 (ftlCutoffB p Rbar) * Δ_T`. -/
theorem ftl_regret_cutoff_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p) {Rbar : ℝ} (hRbar : 0 < Rbar)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    ftlRegret p θ T ≤
      2 * (Rbar + 1) + max 1 (ftlCutoffB p Rbar) * slack p θ T := by
  have hp1 : 1 < p := by linarith
  rcases eq_or_ne T 0 with rfl | hT0
  · rw [ftlRegret_zero hp1 θ, slack_apply, cumLossNorm_zero, negCumLoss_zero,
      supportFun_zero hp1, sub_zero, mul_zero, add_zero]
    linarith
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
    let S := (Finset.range T).filter fun t ↦ supportFun p (negCumLoss θ t) ≤ Rbar
    have h0_mem : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hTpos, by
      rw [negCumLoss_zero, supportFun_zero hp1]; exact hRbar.le⟩
    let j := S.max' ⟨0, h0_mem⟩
    have hj_mem := Finset.mem_filter.1 (S.max'_mem ⟨0, h0_mem⟩)
    have hj_lt : j < T := Finset.mem_range.1 hj_mem.1
    have hj_le : supportFun p (negCumLoss θ j) ≤ Rbar := hj_mem.2
    have hgt_Rbar : ∀ t, j < t → t < T → Rbar < supportFun p (negCumLoss θ t) := by
      intro t hjt htT
      by_contra hle; push Not at hle
      have : t ≤ j := S.le_max' t (Finset.mem_filter.2 ⟨Finset.mem_range.2 htT, hle⟩)
      omega
    have hj1_norm : supportFun p (negCumLoss θ (j + 1)) ≤ Rbar + 1 := by
      rw [negCumLoss_succ, sub_eq_add_neg]
      calc supportFun p (negCumLoss θ j + -θ j)
          ≤ supportFun p (negCumLoss θ j) + supportFun p (-θ j) := supportFun_add_le hp1 _ _
        _ = supportFun p (negCumLoss θ j) + supportFun p (θ j) := by rw [supportFun_neg]
        _ ≤ Rbar + 1 := add_le_add hj_le (hθ j hj_lt)
    have hj1_reg : ftlRegret p θ (j + 1) ≤ slack p θ (j + 1) + 2 * (Rbar + 1) := by
      rw [ftlRegret_apply, regret_apply, slack_apply, cumLossNorm_apply]
      have hsum_le : ∑ t ∈ Finset.range (j + 1), ⟪ftlSeq p θ t, θ t⟫_ℝ ≤
          ∑ t ∈ Finset.range (j + 1), supportFun p (θ t) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [ftlSeq_apply]
        exact inner_le_supportFun_of_mem_lpBall hp1 (ftlSelect_mem_lpBall hp1 _)
      linarith
    have htail_step : ∀ t, j + 1 ≤ t → t < T →
        ftlRegret p θ (t + 1) - ftlRegret p θ t ≤
          ftlCutoffB p Rbar * (slack p θ (t + 1) - slack p θ t) := fun t hjt htT ↦ by
      rw [ftlRegret_succ hp1 θ t]
      have hΔ_step : slack p θ (t + 1) - slack p θ t =
          supportFun p (negCumLoss θ t) + supportFun p (θ t) -
            supportFun p (negCumLoss θ (t + 1)) := by
        simp only [slack_apply, cumLossNorm_succ]; ring
      rw [hΔ_step]
      have hYt_pos : 0 < supportFun p (negCumLoss θ t) := hRbar.trans (hgt_Rbar t hjt htT)
      rcases eq_or_lt_of_le (supportFun_nonneg p (θ t)) with hs0 | hs_pos
      · have hθ0 : θ t = 0 := (supportFun_eq_zero_iff hp1 _).1 hs0.symm
        have hsb0 : ∀ a : EuclideanSpace ℝ (Fin d), supportBregman p a a = 0 := fun a ↦ by
          rw [supportBregman_apply, inner_ftlSelect_self hp1 a, sub_self]
        simp [hθ0, hsb0, supportFun_zero hp1]
      · have hrad := radius_ftl_stability hp hYt_pos hs_pos
        rw [← negCumLoss_succ θ t] at hrad
        have hdenom_pos : 0 < (1 + Rbar) ^ (1 / (2 * p - 2)) - 1 := by
          rw [sub_pos]
          exact Real.one_lt_rpow (by linarith) (div_pos zero_lt_one (by linarith))
        have hdenom_le : (1 + Rbar) ^ (1 / (2 * p - 2)) - 1 ≤
            (1 + supportFun p (negCumLoss θ t) / supportFun p (θ t)) ^ (1 / (2 * p - 2)) - 1 := by
          refine sub_le_sub_right (Real.rpow_le_rpow (by positivity) ?_
            (div_nonneg zero_le_one (by linarith))) 1
          have h1 : Rbar ≤ supportFun p (negCumLoss θ t) / supportFun p (θ t) :=
            (le_div_iff₀ hs_pos).2 (by nlinarith [hgt_Rbar t hjt htT, hθ t htT])
          linarith
        have hinv := one_div_le_one_div_of_le hdenom_pos hdenom_le
        have hdiff_nn : 0 ≤ supportFun p (negCumLoss θ t) + supportFun p (θ t) -
            supportFun p (negCumLoss θ (t + 1)) := by
          rw [← hΔ_step]
          have := slack_mono hp1 θ (Nat.le_succ t)
          linarith
        rw [ftlCutoffB_apply]
        calc supportBregman p (negCumLoss θ (t + 1)) (negCumLoss θ t)
            ≤ (supportFun p (negCumLoss θ t) + supportFun p (θ t) -
                supportFun p (negCumLoss θ (t + 1))) /
                ((1 + supportFun p (negCumLoss θ t) / supportFun p (θ t)) ^
                  (1 / (2 * p - 2)) - 1) := hrad
          _ = (1 / ((1 + supportFun p (negCumLoss θ t) / supportFun p (θ t)) ^
                (1 / (2 * p - 2)) - 1)) * (supportFun p (negCumLoss θ t) + supportFun p (θ t) -
                supportFun p (negCumLoss θ (t + 1))) := by ring
          _ ≤ (1 / ((1 + Rbar) ^ (1 / (2 * p - 2)) - 1)) *
                (supportFun p (negCumLoss θ t) + supportFun p (θ t) -
                  supportFun p (negCumLoss θ (t + 1))) := mul_le_mul_of_nonneg_right hinv hdiff_nn
    have htail_sum : ∀ k, j + 1 ≤ k → k ≤ T →
        ftlRegret p θ k - ftlRegret p θ (j + 1) ≤
          ftlCutoffB p Rbar * (slack p θ k - slack p θ (j + 1)) := fun k hjk hkT ↦ by
      induction k, hjk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have ih' := ih (Nat.le_of_succ_le hkT)
        have hstep := htail_step m hm (Nat.lt_of_succ_le hkT)
        linarith
    have hT := htail_sum T hj_lt le_rfl
    have hΔ_j1_le : slack p θ (j + 1) ≤ slack p θ T := slack_mono hp1 θ hj_lt
    have hΔ_j1_nn : 0 ≤ slack p θ (j + 1) := slack_nonneg hp1 θ (j + 1)
    have hb_max1 : 1 ≤ max 1 (ftlCutoffB p Rbar) := le_max_left _ _
    have hb_max2 : ftlCutoffB p Rbar ≤ max 1 (ftlCutoffB p Rbar) := le_max_right _ _
    have hcomb1 : slack p θ (j + 1) ≤ max 1 (ftlCutoffB p Rbar) * slack p θ (j + 1) :=
      le_mul_of_one_le_left hΔ_j1_nn hb_max1
    have hcomb2 : ftlCutoffB p Rbar * (slack p θ T - slack p θ (j + 1)) ≤
        max 1 (ftlCutoffB p Rbar) * (slack p θ T - slack p θ (j + 1)) :=
      mul_le_mul_of_nonneg_right hb_max2 (sub_nonneg.2 hΔ_j1_le)
    linarith

/-- Proposition `prop:ftl-log-p` (explicit constant form): for `2 ≤ p`,
`Reg_T^{FTL} ≤ ftlConst p * (1 + Δ_T)`. -/
theorem ftl_regret_const_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    ftlRegret p θ T ≤ ftlConst p * (1 + slack p θ T) := by
  have hR_pos : 0 < ftlCutoffR p := by
    rw [ftlCutoffR_apply]
    refine div_pos (by linarith) (Real.log_pos ?_)
    have he := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h1 := ftl_regret_cutoff_le hp hR_pos θ T hθ
  have h2R : 1 ≤ 2 * ftlCutoffR p + 2 := by linarith
  have hb_le : max 1 (ftlCutoffB p (ftlCutoffR p)) ≤ ftlConst p := by
    rw [ftlConst_def]
    exact max_le (h2R.trans (le_max_left _ _)) (le_max_right _ _)
  have h2R_le : 2 * (ftlCutoffR p + 1) ≤ ftlConst p := by
    rw [ftlConst_def]; exact le_trans (by linarith) (le_max_left _ _)
  have hΔ_nn := slack_nonneg (by linarith : 1 < p) θ T
  nlinarith

/-- Asymptotic leading behavior of `ftlConst p` (`prop:ftl-log-p`):
`C_p^{FTL} ~ 2 * p / log p` as `p → ∞`. -/
theorem ftlConst_asymptotic :
    Tendsto (fun p : ℝ ↦ ftlConst p * Real.log p / (2 * p)) atTop (𝓝 1) := by
  have hlin : Tendsto (fun p : ℝ ↦ (p - 1) / p) atTop (𝓝 1) := by
    have h : (fun p : ℝ ↦ (p - 1) / p) =ᶠ[atTop] fun p ↦ 1 - p⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp; field_simp [hp.ne']
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).congr' h.symm
  have hlog_eq : (fun p : ℝ ↦ Real.log (2 * p - 2 + Real.exp 1) / Real.log p) =ᶠ[atTop]
      fun p ↦ 1 + Real.log (2 + (Real.exp 1 - 2) / p) / Real.log p := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hp0 : 0 < p := zero_lt_one.trans hp
    have harg : 0 < 2 + (Real.exp 1 - 2) / p := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      have hge : (0 : ℝ) < Real.exp 1 - 2 := by linarith
      positivity
    rw [show 2 * p - 2 + Real.exp 1 = p * (2 + (Real.exp 1 - 2) / p) by
      field_simp [hp0.ne']; ring, Real.log_mul hp0.ne' harg.ne', add_div,
      div_self (Real.log_pos hp).ne']
  have hlog_lim :
      Tendsto (fun p : ℝ ↦ Real.log (2 * p - 2 + Real.exp 1) / Real.log p) atTop (𝓝 1) := by
    refine Tendsto.congr' hlog_eq.symm ?_
    have harg_lim : Tendsto (fun p : ℝ ↦ 2 + (Real.exp 1 - 2) / p) atTop (𝓝 2) := by
      have h1 := tendsto_const_nhds (x := (2 : ℝ)) |>.add
        ((tendsto_const_nhds (x := Real.exp 1 - 2)).mul tendsto_inv_atTop_zero)
      simpa [div_eq_mul_inv] using h1
    have hl2 :
        Tendsto (fun p : ℝ ↦ Real.log (2 + (Real.exp 1 - 2) / p)) atTop (𝓝 (Real.log 2)) :=
      (Real.continuousAt_log two_ne_zero).tendsto.comp harg_lim
    simpa using tendsto_const_nhds.add (hl2.div_atTop Real.tendsto_log_atTop)
  have hlog_inv :
      Tendsto (fun p : ℝ ↦ Real.log p / Real.log (2 * p - 2 + Real.exp 1)) atTop (𝓝 1) := by
    simpa using (hlog_lim.inv₀ one_ne_zero).congr fun p ↦ inv_div ..
  have hlog_div_p : Tendsto (fun p : ℝ ↦ Real.log p / p) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hR_ratio :
      Tendsto (fun p : ℝ ↦ (2 * ftlCutoffR p + 2) * Real.log p / (2 * p)) atTop (𝓝 1) := by
    have h1 := (hlin.mul hlog_inv).add hlog_div_p
    rw [one_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    rw [ftlCutoffR_apply]; ring
  have hlogR_lim :
      Tendsto (fun p : ℝ ↦ Real.log (1 + ftlCutoffR p) / Real.log p) atTop (𝓝 1) := by
    have hp_prod : Tendsto (fun p : ℝ ↦ ((p - 1) / p) *
        (Real.log p / Real.log (2 * p - 2 + Real.exp 1))) atTop (𝓝 1) := by
      simpa using hlin.mul hlog_inv
    have hlo_bnd : ∀ᶠ p in atTop, p / (2 * Real.log p) ≤ 1 + ftlCutoffR p := by
      have hhalf := hp_prod.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      filter_upwards [hhalf, eventually_gt_atTop (1 : ℝ)] with p hp_half hp1
      have hlp : 0 < Real.log p := Real.log_pos hp1
      have heq : ftlCutoffR p = (p / Real.log p) * (((p - 1) / p) *
          (Real.log p / Real.log (2 * p - 2 + Real.exp 1))) := by
        rw [ftlCutoffR_apply]; field_simp [hp1.ne', hlp.ne']
      have h1 : p / (2 * Real.log p) ≤ ftlCutoffR p := by
        rw [heq, show p / (2 * Real.log p) = (p / Real.log p) * (1 / 2) by ring]
        exact mul_le_mul_of_nonneg_left hp_half.le (div_nonneg (zero_lt_one.trans hp1).le hlp.le)
      linarith
    have hhi_bnd : ∀ᶠ p in atTop, 1 + ftlCutoffR p ≤ p := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp2
      have hge1 : 1 ≤ Real.log (2 * p - 2 + Real.exp 1) := by
        nth_rw 1 [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith)
      have hle : ftlCutoffR p ≤ p - 1 := by
        rw [ftlCutoffR_apply]; exact div_le_self (by linarith) hge1
      linarith
    have hlow_ev : ∀ᶠ p in atTop,
        1 - Real.log (2 * Real.log p) / Real.log p ≤ Real.log (1 + ftlCutoffR p) / Real.log p := by
      filter_upwards [hlo_bnd, eventually_gt_atTop (Real.exp 1)] with p hlo hpe
      have hlp : 1 < Real.log p := by
        nth_rw 1 [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hpe
      have hp1 : 1 < p := lt_of_lt_of_le
        (by have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith) hpe.le
      have hdiv_pos : 0 < p / (2 * Real.log p) := div_pos (zero_lt_one.trans hp1) (by linarith)
      have hlg := Real.log_le_log hdiv_pos hlo
      rw [Real.log_div (zero_lt_one.trans hp1).ne' (by linarith)] at hlg
      have h1 : (Real.log p - Real.log (2 * Real.log p)) / Real.log p ≤
          Real.log (1 + ftlCutoffR p) / Real.log p :=
        div_le_div_of_nonneg_right hlg (by linarith)
      rwa [sub_div, div_self (by linarith)] at h1
    have hhigh_ev : ∀ᶠ p in atTop, Real.log (1 + ftlCutoffR p) / Real.log p ≤ 1 := by
      filter_upwards [hlo_bnd, hhi_bnd, eventually_gt_atTop (1 : ℝ)] with p hlo hhi hp1
      have hlp : 0 < Real.log p := Real.log_pos hp1
      have h1p : 0 < 1 + ftlCutoffR p := lt_of_lt_of_le (by positivity) hlo
      exact (div_le_one hlp).2 (Real.log_le_log h1p hhi)
    have hlog2_lim :
        Tendsto (fun p : ℝ ↦ 1 - Real.log (2 * Real.log p) / Real.log p) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log (2 * x) / x) atTop (𝓝 0) := by
        have heq : (fun x : ℝ ↦ Real.log (2 * x) / x) =ᶠ[atTop]
            fun x ↦ Real.log 2 / x + Real.log x / x := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Real.log_mul two_ne_zero hx.ne', add_div]
        refine Tendsto.congr' heq.symm ?_
        have hadd := ((tendsto_const_nhds (x := Real.log 2)).mul tendsto_inv_atTop_zero).add
          hlog_div_p
        simpa [div_eq_mul_inv] using hadd
      simpa using tendsto_const_nhds.sub (h1.comp Real.tendsto_log_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog2_lim tendsto_const_nhds hlow_ev hhigh_ev
  have hlogR_pos : ∀ᶠ p in atTop, 0 < Real.log (1 + ftlCutoffR p) := by
    filter_upwards [hlogR_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop (1 : ℝ)] with p hp1 hpg1
    have hlp : 0 < Real.log p := Real.log_pos hpg1
    nlinarith [(lt_div_iff₀ hlp).1 hp1]
  have hu_lim : Tendsto (fun p : ℝ ↦ Real.log (1 + ftlCutoffR p) / (2 * p - 2)) atTop (𝓝 0) := by
    have heq : (fun p : ℝ ↦ Real.log (1 + ftlCutoffR p) / (2 * p - 2)) =ᶠ[atTop] fun p ↦
        (Real.log (1 + ftlCutoffR p) / Real.log p) * (Real.log p / p) * (p / (2 * p - 2)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp1
      have hlp : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
      field_simp [hlp, hp0]
    have hp2 : Tendsto (fun p : ℝ ↦ p / (2 * p - 2)) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 := (hlin.inv₀ one_ne_zero).mul_const (1 / 2 : ℝ)
      rw [inv_one, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp1
      rw [inv_div]; field_simp [show p - 1 ≠ 0 by linarith]
    simpa using ((hlogR_lim.mul hlog_div_p).mul hp2).congr' heq.symm
  have hexp_slope : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    rw [Real.exp_zero] at hd
    refine hd.congr fun t ↦ by simp [div_eq_inv_mul]
  have hu_ne : ∀ᶠ p in atTop, Real.log (1 + ftlCutoffR p) / (2 * p - 2) ≠ 0 := by
    filter_upwards [hlogR_pos, eventually_gt_atTop (1 : ℝ)] with p hp1 hpg1
    exact (div_pos hp1 (by linarith)).ne'
  have he_lim : Tendsto (fun p : ℝ ↦ (Real.exp (Real.log (1 + ftlCutoffR p) / (2 * p - 2)) - 1) /
      (Real.log (1 + ftlCutoffR p) / (2 * p - 2))) atTop (𝓝 1) :=
    hexp_slope.comp (tendsto_nhdsWithin_iff.2 ⟨hu_lim, hu_ne⟩)
  have hB_ratio :
      Tendsto (fun p : ℝ ↦ ftlCutoffB p (ftlCutoffR p) * Real.log p / (2 * p)) atTop (𝓝 1) := by
    have h1 := (hlin.mul (hlogR_lim.inv₀ one_ne_zero)).mul (he_lim.inv₀ one_ne_zero)
    rw [inv_one, mul_one, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hlogR_pos, eventually_gt_atTop (1 : ℝ)] with p hlr hp1
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have h1R_pos : 0 < 1 + ftlCutoffR p := by
      have hft_pos : 0 < ftlCutoffR p := by
        rw [ftlCutoffR_apply]
        refine div_pos (by linarith) (Real.log_pos ?_)
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      linarith
    rw [ftlCutoffB_apply, Real.rpow_def_of_pos h1R_pos, mul_one_div, inv_div, inv_div]
    have h2p2 : 2 * p - 2 ≠ 0 := by linarith
    have hexp_ne : Real.exp (Real.log (1 + ftlCutoffR p) / (2 * p - 2)) - 1 ≠ 0 :=
      (sub_pos.2 (Real.one_lt_exp_iff.2 (div_pos hlr (by linarith)))).ne'
    field_simp [hp0.ne', hlr.ne', h2p2, hexp_ne]
  have hmax : Tendsto (fun p : ℝ ↦ max ((2 * ftlCutoffR p + 2) * Real.log p / (2 * p))
      (ftlCutoffB p (ftlCutoffR p) * Real.log p / (2 * p))) atTop (𝓝 1) := by
    simpa using hR_ratio.max hB_ratio
  refine hmax.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp1
  have hfac : 0 ≤ Real.log p / (2 * p) := div_nonneg (Real.log_pos hp1).le (by linarith)
  rw [ftlConst_def, mul_div_assoc, mul_div_assoc, mul_div_assoc, ← max_mul_of_nonneg _ _ hfac]

end RadiusFTL

end Papers.arxiv_2610_36097
